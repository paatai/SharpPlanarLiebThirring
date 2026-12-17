import LTFixedRank.Screen.Component.Depth
import LTFixedRank.Screen.Component.Setup
import LTFixedRank.Screen.Component.StarNorm

/-!
# The exterior kernel of one component from `(response_norm)`

Paper, Section 3.1: with `w = √W` and `d_x = √W (Φ_x / b(x) - 1)`, the kernel identity
`resolventKernel_eq_bsInv` reads `2πΓ - Φ = 2π G(x) G(y) ⟪w + d_x, S (w + d_y)⟫`. Since
`⟪w, S w⟫ = -2π/τ` by the definition of the depth, the correction `- b(x) b(y)/τ` is exact and the
error is the three cross terms. They are bounded in the `‖·‖_*` norm: `‖w‖_*² = 2π/τ` (`√W` is a
charge, so `X w = 0`) and `‖d_x‖_*² ≤ ε/T` by `(response_norm)`; with `τ ≤ C T` from
`depth_bounds` the error is `o(1) b(x) b(y)/τ`.

The helpers in `PointSourceScreen` duplicate lemmas of `Scatter.lean`, which imports
`PointSource.lean` and so cannot be imported here.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace PointSourceScreen

theorem toL2Fun_eq {f : Plane → ℝ} (hf : MemLp f 2 volume) : toL2Fun f = hf.toLp f := by
  simp [toL2Fun, hf]

theorem toL2Fun_add {f g : Plane → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    toL2Fun (fun x => f x + g x) = toL2Fun f + toL2Fun g := by
  have hfg : MemLp (fun x => f x + g x) 2 volume := hf.add hg
  rw [toL2Fun_eq hf, toL2Fun_eq hg, toL2Fun_eq hfg]
  exact MemLp.toLp_add hf hg

theorem toL2Fun_smul (c : ℝ) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    toL2Fun (fun x => c * f x) = c • toL2Fun f := by
  rw [toL2Fun_eq hf, toL2Fun_eq (hf.const_mul c)]
  exact MemLp.toLp_const_smul c hf

theorem toL2Fun_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    toL2Fun (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, toL2Fun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [toL2Fun_eq (MemLp.zero' : MemLp (fun _ : Plane => (0 : ℝ)) 2 volume)]
    exact MemLp.toLp_zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : MemLp (fun x => ∑ i ∈ s, f i x) 2 volume :=
      memLp_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [toL2Fun_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem memLp_sqrt {V : Plane → ℝ} (hV : Integrable V) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) :
    MemLp (fun x => Real.sqrt (V x)) 2 volume := by
  refine (memLp_two_iff_integrable_sq hVm.sqrt.aestronglyMeasurable).2 ?_
  exact hV.congr (Filter.Eventually.of_forall fun z => by simp [Real.sq_sqrt (hV0 z)])

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

/-- `√W` is a charge: `√W = Σ_i √W_i` (disjoint supports). -/
theorem sqrtL2_mem_chargeSpace (H : ComponentHyp γ W k S S' h₀) (n : ℕ) :
    sqrtL2 (W n) ∈ chargeSpace (H.cell n) := by
  have hpt : (fun x => Real.sqrt (W n x)) = fun x => ∑ i, Real.sqrt (H.cell n i x) := by
    funext x
    rw [H.sum_cells n, Finset.sum_apply]
    by_cases hall : ∀ i, H.cell n i x = 0
    · simp [hall]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hj : ∀ j, j ≠ i → H.cell n j x = 0 := by
        intro j hji
        by_contra hj
        exact Set.disjoint_left.1 (H.cells_disjoint n hji) hj hi
      rw [Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp),
        Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, Real.sqrt_zero]) (by simp)]
  rw [sqrtL2, hpt, toL2Fun_sum _ fun i _ => memLp_sqrt (H.cell_integrable n i)
    (H.cell_admissible n i).1 (H.cell_admissible n i).2.1]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩

/-- No eigenvalue at the testing level. -/
theorem noEigenAt (H : ComponentHyp γ W k S S' h₀) {n : ℕ} (hk : k n < 1 / 2) :
    NoEigenAt (W n) (k n) := by
  intro j hj heq
  have hk0 := H.k_pos n
  have hlt : ENNReal.ofReal (k n ^ 2) < ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; nlinarith
  by_cases hjh : j ≤ h₀
  · have := (kSq_antitone (W n) hjh).trans_eq heq
    exact absurd ((H.count n).1.trans this) (not_le.2 hlt)
  · have h1 : kSq (W n) j ≤ kSq (W n) (h₀ + 1) := kSq_antitone (W n) (by omega)
    rw [(H.count n).2, nonpos_iff_eq_zero, heq, ENNReal.ofReal_eq_zero] at h1
    nlinarith

theorem abs_inner_S_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B Sk X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ} (hset : StarNorm.Setup B Sk X C δ)
    (hs : StarNorm.SchurNonpos B C) (f g : E) :
    |⟪f, Sk g⟫_ℝ| ≤ Real.sqrt (StarNorm.starSq Sk X f) * Real.sqrt (StarNorm.starSq Sk X g) := by
  rw [← Real.sqrt_mul (hset.starSq_nonneg hs f)]
  exact Real.abs_le_sqrt (hset.inner_S_sq_le_starSq hs f g)

theorem sqrtWG_decomp {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    (hV1 : Integrable V) {s κ : ℝ} (hs : 0 ≤ s) (hsupp : ∀ x, V x ≠ 0 → ‖x‖ ≤ s) (hκ : 0 < κ)
    {x : Plane} (hx : s < ‖x‖) :
    sqrtWG V κ x = freeKernel κ x • (sqrtL2 V +
      toL2Fun fun z => Real.sqrt (V z) * (freeKernel κ (x - z) / freeKernel κ x - 1)) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hG := freeKernel_pos hκ hx0
  have hsq := memLp_sqrt hV1 hVm hV0
  have hGm : Measurable fun z : Plane => freeKernel κ (x - z) :=
    measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_const.sub measurable_id).norm))
  have hbound : ∀ z, ‖Real.sqrt (V z) * freeKernel κ (x - z)‖ ≤
      (2 * Real.pi)⁻¹ * besselK0 (κ * (‖x‖ - s)) * ‖Real.sqrt (V z)‖ := by
    intro z
    by_cases hz : V z = 0
    · simp [hz]
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hzs := hsupp z hz
      have hd : ‖x‖ - s ≤ ‖x - z‖ := by
        have := norm_sub_norm_le x z; linarith
      have hpos : 0 < κ * (‖x‖ - s) := mul_pos hκ (by linarith)
      rw [Real.norm_of_nonneg (freeKernel_nonneg _ _), freeKernel]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact besselK0_antitoneOn hpos (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_left hd hκ.le))
        (mul_le_mul_of_nonneg_left hd hκ.le)
  have hmem : MemLp (fun z => Real.sqrt (V z) * freeKernel κ (x - z)) 2 volume :=
    hsq.of_le_mul (hVm.sqrt.aestronglyMeasurable.mul hGm.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
  have hd : MemLp (fun z => Real.sqrt (V z) * (freeKernel κ (x - z) / freeKernel κ x - 1))
      2 volume := by
    have := (hmem.const_mul (freeKernel κ x)⁻¹).sub hsq
    refine this.ae_eq (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; field_simp
  have e : sqrtWG V κ x = toL2Fun fun z => Real.sqrt (V z) * freeKernel κ (x - z) := by
    simp [sqrtWG, toL2Fun, hmem]
  have hsd : MemLp (fun z => Real.sqrt (V z) +
      Real.sqrt (V z) * (freeKernel κ (x - z) / freeKernel κ x - 1)) 2 volume := hsq.add hd
  rw [e, sqrtL2, ← toL2Fun_add hsq hd, ← toL2Fun_smul _ hsd]
  congr 1
  funext z
  field_simp
  ring

/-- The three cross terms of the point-source kernel. -/
theorem cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B Sk X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ} (hset : StarNorm.Setup B Sk X C δ)
    (hs : StarNorm.SchurNonpos B C) {w d₁ d₂ : E} {a e : ℝ}
    (hw : StarNorm.starSq Sk X w = a) (hd₁ : StarNorm.starSq Sk X d₁ ≤ e)
    (hd₂ : StarNorm.starSq Sk X d₂ ≤ e) :
    |⟪d₁, Sk w⟫_ℝ + ⟪w, Sk d₂⟫_ℝ + ⟪d₁, Sk d₂⟫_ℝ| ≤
      2 * Real.sqrt e * Real.sqrt a + e := by
  have h1 := abs_inner_S_le hset hs d₁ w
  have h2 := abs_inner_S_le hset hs w d₂
  have h3 := abs_inner_S_le hset hs d₁ d₂
  rw [hw] at h1 h2
  have s1 : Real.sqrt (StarNorm.starSq Sk X d₁) ≤ Real.sqrt e := Real.sqrt_le_sqrt hd₁
  have s2 : Real.sqrt (StarNorm.starSq Sk X d₂) ≤ Real.sqrt e := Real.sqrt_le_sqrt hd₂
  have ha := Real.sqrt_nonneg a
  have he := Real.sqrt_nonneg e
  have hn1 := Real.sqrt_nonneg (StarNorm.starSq Sk X d₁)
  have hn2 := Real.sqrt_nonneg (StarNorm.starSq Sk X d₂)
  have he0 : 0 ≤ e := (hset.starSq_nonneg hs d₁).trans hd₁
  calc |⟪d₁, Sk w⟫_ℝ + ⟪w, Sk d₂⟫_ℝ + ⟪d₁, Sk d₂⟫_ℝ|
      ≤ |⟪d₁, Sk w⟫_ℝ| + |⟪w, Sk d₂⟫_ℝ| + |⟪d₁, Sk d₂⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Real.sqrt e * Real.sqrt a + Real.sqrt a * Real.sqrt e + Real.sqrt e * Real.sqrt e := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right s1 ha)
        · exact h2.trans (mul_le_mul_of_nonneg_left s2 ha)
        · exact h3.trans (mul_le_mul s1 s2 hn2 he)
    _ = _ := by rw [Real.mul_self_sqrt he0]; ring

end PointSourceScreen

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

open PointSourceScreen in
/-- `component_screen` from `(response_norm)` in the form of `PointSource.lean`. -/
theorem component_screen_of_response_norm (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀)
    (hresp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) →
      ∀ x : Plane, S n < ‖x‖ →
      StarNorm.starSq (bsInv (W n) (k n)) X
        (toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (x - z) / freeKernel (k n) x - 1))
        ≤ ε / Real.log (1 / k n)) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      S n ≤ ‖p.1‖ → S n ≤ ‖p.2‖ →
      |2 * Real.pi * resolventKernel (W n) (k n) p.1 p.2 - besselK0 (k n * ‖p.1 - p.2‖) +
          besselK0 (k n * ‖p.1‖) * besselK0 (k n * ‖p.2‖) / responseDepth (W n) (k n)| ≤
        ε * besselK0 (k n * ‖p.1‖) * besselK0 (k n * ‖p.2‖) / responseDepth (W n) (k n) := by
  intro ε hε
  obtain ⟨hdlow, Cτ0, hCτ⟩ := depth_bounds H hh
  set Cτ := max Cτ0 1
  have hCτpos : 0 < Cτ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε' := min (Real.pi * ε / Cτ) (Real.pi * ε ^ 2 / (8 * Cτ))
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨c, hc, hell⟩ := H.ell0
  filter_upwards [H.eventually_k_lt_half, component_setup H hh, hresp ε' hε'0, hCτ,
    hdlow (1 / 2) (by norm_num)] with n hk2 hset hrn hτup hτlow
  obtain ⟨X, hS, hSn⟩ := hset
  -- basic facts at `n`
  have hk := H.k_pos n
  set T := Real.log (1 / k n)
  set τ := responseDepth (W n) (k n)
  have hT : 0 < T := Real.log_pos (by rw [lt_div_iff₀ hk]; linarith)
  have hτ : 0 < τ := by
    have h1 := hell n
    have h2 : Real.log (S' n) ≤ Real.log (S n) :=
      Real.log_le_log (by linarith [(H.radii n).1]) (H.radii n).2.le
    have : 0 < T - Real.log (S' n) := by nlinarith
    nlinarith
  have hτT : τ ≤ Cτ * T := hτup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
  have hW := H.admissible n
  have hW1 := H.integrable n
  have hS0 : 0 ≤ S n := by linarith [(H.radii n).1, (H.radii n).2]
  -- `√W` is a charge
  set w := sqrtL2 (W n) with hw_def
  have hwC := sqrtL2_mem_chargeSpace H n
  have hXw : X w = 0 := hS.X_eq_zero fun v hv =>
    Submodule.inner_right_of_mem_orthogonal hwC hv
  have hτdef : τ = -(2 * Real.pi) / ⟪w, bsInv (W n) (k n) w⟫_ℝ := rfl
  have hI : ⟪w, bsInv (W n) (k n) w⟫_ℝ = -(2 * Real.pi) / τ := by
    have hI0 : ⟪w, bsInv (W n) (k n) w⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hτdef
      linarith
    rw [hτdef]
    field_simp
  have hwstar : StarNorm.starSq (bsInv (W n) (k n)) X w = 2 * Real.pi / τ := by
    simp only [StarNorm.starSq, hXw, inner_zero_right, mul_zero, zero_sub, hI]
    ring
  -- the kernel identity, off the null spheres
  have hker := resolventKernel_eq_bsInv (H.γ_pos n) hW.2.2.1 hW1 hW.1 hW.2.1 hk (noEigenAt H hk2)
  have hsph : ∀ᵐ x : Plane ∂volume, ‖x‖ ≠ S n := by
    rcases hS0.eq_or_lt with h0 | h0
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Plane))] with x hx
      rw [← h0]; exact norm_ne_zero_iff.2 hx
    · have : volume (Metric.sphere (0 : Plane) (S n)) = 0 :=
        Measure.addHaar_sphere_of_ne_zero _ _ h0.ne'
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
      simpa using hx
  have hsph1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hsph
  have hsph2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hsph
  filter_upwards [hker, hsph1, hsph2] with p hp hp1 hp2 hSx hSy
  set x := p.1
  set y := p.2
  have hx' : S n < ‖x‖ := lt_of_le_of_ne hSx (Ne.symm hp1)
  have hy' : S n < ‖y‖ := lt_of_le_of_ne hSy (Ne.symm hp2)
  set Gx := freeKernel (k n) x with hGx_def
  set Gy := freeKernel (k n) y with hGy_def
  have hGx0 : 0 ≤ Gx := freeKernel_nonneg _ _
  have hGy0 : 0 ≤ Gy := freeKernel_nonneg _ _
  set dx := toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (x - z) / Gx - 1) with hdx_def
  set dy := toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (y - z) / Gy - 1) with hdy_def
  have hdx := hrn X hS x hx'
  have hdy := hrn X hS y hy'
  have hgx := sqrtWG_decomp hW.2.1 hW.1 hW1 hS0 (H.support n) hk hx'
  have hgy := sqrtWG_decomp hW.2.1 hW.1 hW1 hS0 (H.support n) hk hy'
  have hbx : besselK0 (k n * ‖x‖) = 2 * Real.pi * Gx := by
    simp only [Gx, freeKernel]; field_simp
  have hby : besselK0 (k n * ‖y‖) = 2 * Real.pi * Gy := by
    simp only [Gy, freeKernel]; field_simp
  have hbxy : besselK0 (k n * ‖x - y‖) = 2 * Real.pi * freeKernel (k n) (x - y) := by
    simp only [freeKernel]; field_simp
  set cross := ⟪dx, bsInv (W n) (k n) w⟫_ℝ + ⟪w, bsInv (W n) (k n) dy⟫_ℝ +
    ⟪dx, bsInv (W n) (k n) dy⟫_ℝ with hcross_def
  have hid : 2 * Real.pi * resolventKernel (W n) (k n) x y - besselK0 (k n * ‖x - y‖) +
      besselK0 (k n * ‖x‖) * besselK0 (k n * ‖y‖) / τ = 2 * Real.pi * Gx * Gy * cross := by
    rw [hp, hgx, hgy, ← hw_def, ← hGx_def, ← hGy_def, ← hdx_def, ← hdy_def, hbx, hby, hbxy]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hI, hcross_def]
    field_simp
    ring
  rw [hid]
  -- the cross terms
  have hcr := cross_bound hS hSn hwstar hdx hdy
  set e := ε' / T
  set a := 2 * Real.pi / τ
  have he0 : 0 ≤ e := by positivity
  have ha0 : 0 ≤ a := by positivity
  have heT : e ≤ ε' * Cτ / τ := by
    simp only [e]
    rw [div_le_div_iff₀ hT hτ]; nlinarith
  have hε'1 : ε' ≤ Real.pi * ε / Cτ := min_le_left _ _
  have hε'2 : ε' ≤ Real.pi * ε ^ 2 / (8 * Cτ) := min_le_right _ _
  have hea : e * a ≤ (Real.pi * ε / (2 * τ)) ^ 2 := by
    calc e * a ≤ ε' * Cτ / τ * a := mul_le_mul_of_nonneg_right heT ha0
      _ = 2 * Real.pi * (ε' * Cτ) / τ ^ 2 := by simp only [a]; field_simp
      _ ≤ 2 * Real.pi * (Real.pi * ε ^ 2 / 8) / τ ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by positivity)] at hε'2; linarith
      _ = (Real.pi * ε / (2 * τ)) ^ 2 := by field_simp; ring
  have hsea : Real.sqrt e * Real.sqrt a ≤ Real.pi * ε / (2 * τ) := by
    rw [← Real.sqrt_mul he0]
    calc Real.sqrt (e * a) ≤ Real.sqrt ((Real.pi * ε / (2 * τ)) ^ 2) := Real.sqrt_le_sqrt hea
      _ = _ := Real.sqrt_sq (by positivity)
  have he1 : e ≤ Real.pi * ε / τ := by
    refine heT.trans (div_le_div_of_nonneg_right ?_ hτ.le)
    rw [le_div_iff₀ hCτpos] at hε'1; linarith
  have hnum : 2 * Real.sqrt e * Real.sqrt a + e ≤ 2 * Real.pi * ε / τ := by
    have : 2 * Real.sqrt e * Real.sqrt a ≤ Real.pi * ε / τ := by
      have := hsea; rw [mul_assoc]
      calc 2 * (Real.sqrt e * Real.sqrt a) ≤ 2 * (Real.pi * ε / (2 * τ)) := by gcongr
        _ = Real.pi * ε / τ := by field_simp
    have h2 : Real.pi * ε / τ + Real.pi * ε / τ = 2 * Real.pi * ε / τ := by ring
    linarith
  rw [hbx, hby, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * Gx * Gy)]
  calc 2 * Real.pi * Gx * Gy * |cross| ≤ 2 * Real.pi * Gx * Gy * (2 * Real.pi * ε / τ) :=
        mul_le_mul_of_nonneg_left (hcr.trans hnum) (by positivity)
    _ = ε * (2 * Real.pi * Gx) * (2 * Real.pi * Gy) / τ := by field_simp

end LTFixedRank
