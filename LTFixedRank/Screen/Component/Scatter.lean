import LTFixedRank.Screen.Component.PointSource
import LTFixedRank.Screen.Component.Depth
import LTFixedRank.Screen.Component.Harmtest

/-!
# Scattering of an incident field by one component (interface)

Paper, Section 3.1: `(harmtest)` `‖v(h - h(0))‖_* ≤ C (S/R) ‖h‖_∞` for `k`-harmonic `h` on
`B(0, R)`, with `(response_norm)`, the kernel identity `integral_resolventKernel_mul` and
`depth_bounds`, gives the scattered field of a source outside `B(0, R)`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

namespace Scatter

theorem toL2Fun_eq {f : Plane → ℝ} (hf : MemLp f 2 volume) : toL2Fun f = hf.toLp f := by
  simp [toL2Fun, hf]

theorem coeFn_toL2Fun {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (toL2Fun f : Plane → ℝ) =ᵐ[volume] f := by
  rw [toL2Fun_eq hf]; exact hf.coeFn_toLp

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

theorem norm_sq_toL2Fun {g : Plane → ℝ} (hg : MemLp g 2 volume) :
    ‖toL2Fun g‖ ^ 2 = ∫ z, g z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2Fun hg] with z hz
  simp [hz, pow_two]

/-- `(harmtest)`: `‖√W (h - h(0))‖_*² ≤ C (S/R)² M²` for a `k`-harmonic `h` on `B(0, R)`, from
`(capenergy)` on the cutoff `ψ` of `harmtest_cutoff` and `⟪f, X f⟫ ≤ 2 ‖f‖²`. -/
theorem harm_starSq_le {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    (hV1 : Integrable V) {s r κ M : ℝ} (hsupp : ∀ x, V x ≠ 0 → ‖x‖ ≤ s) (hs1 : 1 ≤ s)
    (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hsr : 16 * s ≤ r) (hκr : κ * r ≤ 1)
    {Sk X : L2 →L[ℝ] L2}
    (hcap : ∀ φ ∈ testFunctions, -⟪toL2Fun (fun x => Real.sqrt (V x) * φ x),
        Sk (toL2Fun fun x => Real.sqrt (V x) * φ x)⟫_ℝ ≤ 2 * Real.pi * capEnergy κ (1 / 2) φ)
    (hX : ∀ f : L2, ⟪f, X f⟫_ℝ ≤ ‖f‖ ^ 2 / (1 / 2))
    {h : Plane → ℝ} (hh : KHarmonicOn κ h 0 r) (hM : ∀ x ∈ Metric.ball (0 : Plane) r, |h x| ≤ M) :
    StarNorm.starSq Sk X (toL2Fun fun z => Real.sqrt (V z) * (h z - h 0)) ≤
      (11 * harmtest_cutoff.choose + 4 * kHarmonic_lipschitz.choose ^ 2 * ∫ z, V z) *
        (s / r) ^ 2 * M ^ 2 := by
  set Ch := harmtest_cutoff.choose
  obtain ⟨hCh, hcut⟩ := harmtest_cutoff.choose_spec
  set C₀ := kHarmonic_lipschitz.choose
  obtain ⟨hC₀, hlip⟩ := kHarmonic_lipschitz.choose_spec
  have hs : 0 < s := by linarith
  have hr : 0 < r := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Metric.mem_ball_self hr))
  obtain ⟨ψ, hψ, -, hψeq, hΔ, hgrad, hmass⟩ := hcut hκ hs hsr hκr hh hM
  obtain ⟨hL, -⟩ := hlip hκ hr hh hM
  -- `√V (h - h(0)) = √V ψ`
  have hfun : (fun z => Real.sqrt (V z) * (h z - h 0)) = fun z => Real.sqrt (V z) * ψ z := by
    funext z
    by_cases hz : V z = 0
    · simp [hz]
    · rw [hψeq z (by simpa using hsupp z hz)]
  -- pointwise bound on the support
  have hpt : ∀ z, |Real.sqrt (V z) * ψ z| ≤ C₀ * M * s / r * |Real.sqrt (V z)| := by
    intro z
    by_cases hz : V z = 0
    · simp [hz]
    · have hzs : ‖z‖ ≤ s := hsupp z hz
      have hzb : z ∈ Metric.ball (0 : Plane) (r / 8) := by
        rw [mem_ball_zero_iff]; linarith
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [hψeq z (by simpa using hzs)]
      refine (hL z hzb 0 (Metric.mem_ball_self (by linarith))).trans ?_
      rw [sub_zero]
      have : C₀ * M * ‖z‖ ≤ C₀ * M * s := mul_le_mul_of_nonneg_left hzs (by positivity)
      exact div_le_div_of_nonneg_right this hr.le
  have hψc : Continuous ψ := hψ.1.continuous
  have hmem : MemLp (fun z => Real.sqrt (V z) * ψ z) 2 volume :=
    (memLp_sqrt hV1 hVm hV0).of_le_mul (c := C₀ * M * s / r)
      (hVm.sqrt.aestronglyMeasurable.mul hψc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hpt z)
  rw [hfun]
  set f := toL2Fun fun z => Real.sqrt (V z) * ψ z
  -- `‖f‖² ≤ (C₀ M s / r)² ∫ V`
  have hnorm : ‖f‖ ^ 2 ≤ C₀ ^ 2 * (s / r) ^ 2 * M ^ 2 * ∫ z, V z := by
    rw [norm_sq_toL2Fun hmem]
    calc ∫ z, (Real.sqrt (V z) * ψ z) ^ 2 ≤ ∫ z, (C₀ * M * s / r) ^ 2 * V z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _)
            (hV1.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
          have h1 := hpt z
          have h2 : (Real.sqrt (V z) * ψ z) ^ 2 ≤ (C₀ * M * s / r * |Real.sqrt (V z)|) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          refine h2.trans_eq ?_
          rw [mul_pow, sq_abs, Real.sq_sqrt (hV0 z)]
      _ = C₀ ^ 2 * (s / r) ^ 2 * M ^ 2 * ∫ z, V z := by
          rw [integral_const_mul]; ring
  -- `2π 𝓔(ψ) ≤ 11 Ch (s/r)² M²`
  have hcapE : 2 * Real.pi * capEnergy κ (1 / 2) ψ ≤ 11 * Ch * (s / r) ^ 2 * M ^ 2 := by
    have hA0 : 0 ≤ ∫ x, (Δ ψ x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hG0 : 0 ≤ gradSq ψ := integral_nonneg fun x => sq_nonneg _
    have hm0 : 0 ≤ massSq ψ := integral_nonneg fun x => sq_nonneg _
    have hA : ∫ x, (Δ ψ x) ^ 2 ≤ Ch * (s / r) ^ 2 * M ^ 2 := by
      have h1 : M ^ 2 / r ^ 2 ≤ (s / r) ^ 2 * M ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_left (sq_nonneg M) (one_le_pow₀ hs1)
      calc ∫ x, (Δ ψ x) ^ 2 ≤ Ch * M ^ 2 / r ^ 2 := hΔ
        _ = Ch * (M ^ 2 / r ^ 2) := by ring
        _ ≤ Ch * ((s / r) ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_left h1 hCh.le
        _ = _ := by ring
    have hκs : κ ^ 2 * s ^ 2 ≤ 1 := by
      have : κ * s ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hκ.le hs.le]
    have hmass' : κ ^ 2 * massSq ψ ≤ Ch * (s / r) ^ 2 * M ^ 2 := by
      have hP : 0 ≤ Ch * (s / r) ^ 2 * M ^ 2 := by positivity
      calc κ ^ 2 * massSq ψ ≤ κ ^ 2 * (Ch * s ^ 2 * (s / r) ^ 2 * M ^ 2) :=
            mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
        _ = (κ ^ 2 * s ^ 2) * (Ch * (s / r) ^ 2 * M ^ 2) := by ring
        _ ≤ 1 * (Ch * (s / r) ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_right hκs hP
        _ = _ := one_mul _
    have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
    set P := Ch * (s / r) ^ 2 * M ^ 2
    have hP : 0 ≤ P := by positivity
    set A := ∫ x, (Δ ψ x) ^ 2
    set G := ∫ x, ‖fderiv ℝ ψ x‖ ^ 2
    set Ms := ∫ x, ψ x ^ 2
    have hG : G ≤ P := hgrad
    have hG0' : 0 ≤ G := hG0
    have hcE : capEnergy κ (1 / 2) ψ =
        (A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms) /
          (2 * Real.pi * ((1 / 2) ^ 2 - κ ^ 2)) := rfl
    have hN : A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms ≤ 25 / 16 * P := by
      have e1 : ((1 / 2) ^ 2 + κ ^ 2) * G ≤ 5 / 16 * P := by nlinarith
      have e2 : (1 / 2) ^ 2 * κ ^ 2 * Ms ≤ 1 / 4 * P := by
        have : κ ^ 2 * Ms ≤ P := hmass'
        nlinarith
      linarith
    have hd : 3 / 16 ≤ (1 / 2 : ℝ) ^ 2 - κ ^ 2 := by nlinarith
    have hN0 : 0 ≤ A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms := by
      have : 0 ≤ κ ^ 2 * Ms := mul_nonneg (sq_nonneg _) hm0
      nlinarith
    rw [hcE]
    have hpi := Real.pi_pos
    rw [show 2 * Real.pi * ((A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms) /
        (2 * Real.pi * ((1 / 2) ^ 2 - κ ^ 2))) =
        (A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms) / ((1 / 2) ^ 2 - κ ^ 2) by
      field_simp]
    calc (A + ((1 / 2) ^ 2 + κ ^ 2) * G + (1 / 2) ^ 2 * κ ^ 2 * Ms) / ((1 / 2) ^ 2 - κ ^ 2)
        ≤ 25 / 16 * P / (3 / 16) := div_le_div₀ (by linarith) hN (by norm_num) hd
      _ = 25 / 3 * P := by ring
      _ ≤ 11 * P := by linarith
      _ = 11 * Ch * (s / r) ^ 2 * M ^ 2 := by simp only [P]; ring
  have hcf := hcap ψ hψ
  have hXf := hX f
  unfold StarNorm.starSq
  have : 2 * ⟪f, X f⟫_ℝ ≤ 4 * (C₀ ^ 2 * (s / r) ^ 2 * M ^ 2 * ∫ z, V z) := by
    have e : ‖f‖ ^ 2 / (1 / 2) = 2 * ‖f‖ ^ 2 := by ring
    rw [e] at hXf
    linarith
  calc 2 * ⟪f, X f⟫_ℝ - ⟪f, Sk f⟫_ℝ
      ≤ 4 * (C₀ ^ 2 * (s / r) ^ 2 * M ^ 2 * ∫ z, V z) + 11 * Ch * (s / r) ^ 2 * M ^ 2 := by
        linarith
    _ = _ := by ring

/-- `|⟪f, S g⟫| ≤ √(‖f‖_*²) √(‖g‖_*²)`. -/
theorem abs_inner_S_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B Sk X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ} (hset : StarNorm.Setup B Sk X C δ)
    (hs : StarNorm.SchurNonpos B C) (f g : E) :
    |⟪f, Sk g⟫_ℝ| ≤ Real.sqrt (StarNorm.starSq Sk X f) * Real.sqrt (StarNorm.starSq Sk X g) := by
  rw [← Real.sqrt_mul (hset.starSq_nonneg hs f)]
  exact Real.abs_le_sqrt (hset.inner_S_sq_le_starSq hs f g)

/-- The error terms of the scattered field. -/
theorem core_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B Sk X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ} (hset : StarNorm.Setup B Sk X C δ)
    (hs : StarNorm.SchurNonpos B C) {w d φ : E} {a e P : ℝ}
    (hw : StarNorm.starSq Sk X w = a) (hd : StarNorm.starSq Sk X d ≤ e)
    (hφ : StarNorm.starSq Sk X φ ≤ P) {h0 M : ℝ} (hh0 : |h0| ≤ M) :
    |h0 * ⟪d, Sk w⟫_ℝ + ⟪w, Sk φ⟫_ℝ + ⟪d, Sk φ⟫_ℝ| ≤
      M * Real.sqrt e * Real.sqrt a + (Real.sqrt a + Real.sqrt e) * Real.sqrt P := by
  have h1 := abs_inner_S_le hset hs d w
  have h2 := abs_inner_S_le hset hs w φ
  have h3 := abs_inner_S_le hset hs d φ
  rw [hw] at h1 h2
  have sd : Real.sqrt (StarNorm.starSq Sk X d) ≤ Real.sqrt e := Real.sqrt_le_sqrt hd
  have sφ : Real.sqrt (StarNorm.starSq Sk X φ) ≤ Real.sqrt P := Real.sqrt_le_sqrt hφ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hh0
  have ha := Real.sqrt_nonneg a
  have he := Real.sqrt_nonneg e
  have hdn := Real.sqrt_nonneg (StarNorm.starSq Sk X d)
  have hφn := Real.sqrt_nonneg (StarNorm.starSq Sk X φ)
  calc |h0 * ⟪d, Sk w⟫_ℝ + ⟪w, Sk φ⟫_ℝ + ⟪d, Sk φ⟫_ℝ|
      ≤ |h0| * |⟪d, Sk w⟫_ℝ| + |⟪w, Sk φ⟫_ℝ| + |⟪d, Sk φ⟫_ℝ| := by
        rw [← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * (Real.sqrt e * Real.sqrt a) + Real.sqrt a * Real.sqrt P +
        Real.sqrt e * Real.sqrt P := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right sd ha)
        · exact h2.trans (mul_le_mul_of_nonneg_left sφ ha)
        · exact h3.trans (mul_le_mul sd sφ hφn he)
    _ = _ := by ring

theorem eventually_k_lt {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}
    (H : ComponentHyp γ W k S S' h₀) {a : ℝ} (ha : 0 < a) : ∀ᶠ n in (𝔘 : Filter ℕ), k n < a := by
  obtain ⟨c, hc, hT⟩ := H.depth_large
  by_cases ha1 : 1 ≤ a
  · filter_upwards [H.eventually_k_lt_half] with n hn
    linarith
  push Not at ha1
  have hlog : 0 < Real.log (1 / a) := Real.log_pos (by rw [lt_div_iff₀ ha]; linarith)
  filter_upwards [H.γ_lim.eventually (gt_mem_nhds (div_pos hc hlog))] with n hn
  have hγ := H.γ_pos n
  have hk := H.k_pos n
  have h1 : Real.log (1 / a) < Real.log (1 / k n) := by
    have := hT n
    rw [lt_div_iff₀ hlog] at hn
    nlinarith
  have h2 : 1 / a < 1 / k n := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h1
  rwa [one_div_lt_one_div ha hk] at h2

/-- The final numerical step. -/
theorem final_numeric {G M ρ τ T ε ε' Cτ Kh : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hτ : 0 < τ) (hT : 0 < T) (hCτ : 0 < Cτ) (hKh : 0 ≤ Kh) (hTτ : τ ≤ Cτ * T)
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1) (hε' : ε' * Cτ * (2 * Real.pi) ≤ (2 * Real.pi * ε) ^ 2)
    (hε : 0 < ε) :
    G * (M * Real.sqrt (ε' / T) * Real.sqrt (2 * Real.pi / τ) +
        (Real.sqrt (2 * Real.pi / τ) + Real.sqrt (ε' / T)) * Real.sqrt (Kh * ρ ^ 2 * M ^ 2)) ≤
      (ε + (Real.sqrt (2 * Real.pi) + Real.sqrt Cτ) * Real.sqrt Kh / (2 * Real.pi) *
          Real.sqrt τ * ρ) * (2 * Real.pi * G) * M / τ := by
  have hpi := Real.pi_pos
  set u := Real.sqrt τ with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 hτ
  have hτu : τ = u ^ 2 := (Real.sq_sqrt hτ.le).symm
  have hP : Real.sqrt (Kh * ρ ^ 2 * M ^ 2) = Real.sqrt Kh * ρ * M := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKh, Real.sqrt_sq hρ, Real.sqrt_sq hM]
  have ha : Real.sqrt (2 * Real.pi / τ) = Real.sqrt (2 * Real.pi) / u := by
    rw [Real.sqrt_div' _ hτ.le]
  have he : Real.sqrt (ε' / T) ≤ Real.sqrt (ε' * Cτ) / u := by
    rw [← Real.sqrt_div' _ hτ.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hT hτ]
    nlinarith
  have he1 : Real.sqrt (ε' * Cτ) ≤ Real.sqrt Cτ :=
    Real.sqrt_le_sqrt (by nlinarith)
  have he2 : Real.sqrt (ε' * Cτ) * Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi * ε := by
    rw [← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (ε' * Cτ * (2 * Real.pi)) ≤ Real.sqrt ((2 * Real.pi * ε) ^ 2) :=
          Real.sqrt_le_sqrt hε'
      _ = 2 * Real.pi * ε := Real.sqrt_sq (by positivity)
  rw [hP, ha]
  have hs1 := Real.sqrt_nonneg (ε' / T)
  have hs2 := Real.sqrt_nonneg (2 * Real.pi)
  have hs3 := Real.sqrt_nonneg Kh
  have hs4 := Real.sqrt_nonneg Cτ
  have hs5 := Real.sqrt_nonneg (ε' * Cτ)
  have hKρM : 0 ≤ Real.sqrt Kh * ρ * M := by positivity
  have hlhs : M * Real.sqrt (ε' / T) * (Real.sqrt (2 * Real.pi) / u) +
      (Real.sqrt (2 * Real.pi) / u + Real.sqrt (ε' / T)) * (Real.sqrt Kh * ρ * M) ≤
      M * (2 * Real.pi * ε) / u ^ 2 +
        (Real.sqrt (2 * Real.pi) + Real.sqrt Cτ) / u * (Real.sqrt Kh * ρ * M) := by
    have t1 : M * Real.sqrt (ε' / T) * (Real.sqrt (2 * Real.pi) / u) ≤
        M * (2 * Real.pi * ε) / u ^ 2 := by
      calc M * Real.sqrt (ε' / T) * (Real.sqrt (2 * Real.pi) / u)
          ≤ M * (Real.sqrt (ε' * Cτ) / u) * (Real.sqrt (2 * Real.pi) / u) := by gcongr
        _ = M * (Real.sqrt (ε' * Cτ) * Real.sqrt (2 * Real.pi)) / u ^ 2 := by
            field_simp
        _ ≤ M * (2 * Real.pi * ε) / u ^ 2 := by gcongr
    have t2 : (Real.sqrt (2 * Real.pi) / u + Real.sqrt (ε' / T)) * (Real.sqrt Kh * ρ * M) ≤
        (Real.sqrt (2 * Real.pi) + Real.sqrt Cτ) / u * (Real.sqrt Kh * ρ * M) := by
      refine mul_le_mul_of_nonneg_right ?_ hKρM
      calc Real.sqrt (2 * Real.pi) / u + Real.sqrt (ε' / T)
          ≤ Real.sqrt (2 * Real.pi) / u + Real.sqrt Cτ / u :=
            add_le_add le_rfl (he.trans (div_le_div_of_nonneg_right he1 hu0.le))
        _ = _ := by ring
    linarith
  calc G * (M * Real.sqrt (ε' / T) * (Real.sqrt (2 * Real.pi) / u) +
        (Real.sqrt (2 * Real.pi) / u + Real.sqrt (ε' / T)) * (Real.sqrt Kh * ρ * M))
      ≤ G * (M * (2 * Real.pi * ε) / u ^ 2 +
        (Real.sqrt (2 * Real.pi) + Real.sqrt Cτ) / u * (Real.sqrt Kh * ρ * M)) :=
        mul_le_mul_of_nonneg_left hlhs hG
    _ = _ := by
        rw [hτu]
        field_simp

/-- `√W h ∈ L²` for `h` bounded by `M` and continuous on `B(0, R) ⊇ supp W`. -/
theorem memLp_sqrt_mul {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    (hV1 : Integrable V) {s r M : ℝ} (hsupp : ∀ x, V x ≠ 0 → ‖x‖ ≤ s) (hsr : s < r)
    (hr : 0 < r) {h : Plane → ℝ} (hc : ContinuousOn h (Metric.ball 0 r))
    (hM : ∀ x ∈ Metric.ball (0 : Plane) r, |h x| ≤ M) :
    MemLp (fun z => Real.sqrt (V z) * h z) 2 volume := by
  have hfun : (fun z => Real.sqrt (V z) * h z) =
      fun z => Real.sqrt (V z) * (Metric.ball (0 : Plane) r).indicator h z := by
    funext z
    by_cases hz : V z = 0
    · simp [hz]
    · rw [Set.indicator_of_mem (by rw [mem_ball_zero_iff]; linarith [hsupp z hz])]
  rw [hfun]
  have hind : AEStronglyMeasurable ((Metric.ball (0 : Plane) r).indicator h) volume :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  refine (memLp_sqrt hV1 hVm hV0).of_le_mul (c := M) (hVm.sqrt.aestronglyMeasurable.mul hind)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hz : z ∈ Metric.ball (0 : Plane) r
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hM z hz
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact (abs_nonneg _).trans (hM 0 (Metric.mem_ball_self hr))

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

theorem sqrtW_h_decomp {V h : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    (hV1 : Integrable V) (hmem : MemLp (fun z => Real.sqrt (V z) * h z) 2 volume) :
    hmem.toLp _ = h 0 • sqrtL2 V + toL2Fun fun z => Real.sqrt (V z) * (h z - h 0) := by
  have hsq := memLp_sqrt hV1 hVm hV0
  have hd : MemLp (fun z => Real.sqrt (V z) * (h z - h 0)) 2 volume := by
    have := hmem.sub (hsq.const_mul (h 0))
    refine this.ae_eq (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  rw [← toL2Fun_eq hmem, sqrtL2, ← toL2Fun_smul _ hsq, ← toL2Fun_add (hsq.const_mul _) hd]
  congr 1
  funext z
  ring

end Scatter

open Scatter in
/-- `component_scatter` from `(response_norm)`, uniformly in the source radius `R` (the constant
`Cs` does not depend on `R`). -/
theorem component_scatter_unif_of_response_norm (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀)
    (hresp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) →
      ∀ x : Plane, S n < ‖x‖ →
      StarNorm.starSq (bsInv (W n) (k n)) X
        (toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (x - z) / freeKernel (k n) x - 1))
        ≤ ε / Real.log (1 / k n)) :
    ∃ Cs : ℝ, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ R : ℝ, 16 * S n ≤ R → k n * R ≤ 1 →
      ∀ f : Plane → ℝ, Integrable f →
      HasCompactSupport f → (∀ z, f z ≠ 0 → R ≤ ‖z‖) → ∀ M : ℝ,
      (∀ x, ‖x‖ < R → |∫ z, freeKernel (k n) (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S n ≤ ‖x‖ →
        |scattered (W n) (k n) (fun y => ∫ z, freeKernel (k n) (y - z) * f z) x +
            besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) /
              responseDepth (W n) (k n)| ≤
          (ε + Cs * Real.sqrt (responseDepth (W n) (k n)) * S n / R) *
            besselK0 (k n * ‖x‖) * M / responseDepth (W n) (k n) := by
  obtain ⟨hdlow, Cτ0, hCτ⟩ := depth_bounds H hh
  set Cτ := max Cτ0 1
  have hCτpos : 0 < Cτ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cm, hCm⟩ := H.mass_le
  set Bm := |Cm| * h₀
  set Kh := 11 * harmtest_cutoff.choose + 4 * kHarmonic_lipschitz.choose ^ 2 * Bm
  have hKh : 0 ≤ Kh := by
    have := harmtest_cutoff.choose_spec.1
    have : 0 ≤ Bm := by positivity
    positivity
  refine ⟨(Real.sqrt (2 * Real.pi) + Real.sqrt Cτ) * Real.sqrt Kh / (2 * Real.pi),
    fun ε hε => ?_⟩
  set ε' := min 1 (2 * Real.pi * ε ^ 2 / Cτ)
  have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
  obtain ⟨c, hc, hell⟩ := H.ell0
  filter_upwards [eventually_k_lt H (by norm_num : (0 : ℝ) < 1 / 4), component_setup H hh,
    capenergy H hh, hresp ε' hε'0, hCτ, hdlow (1 / 2) (by norm_num),
    H.γ_lim.eventually (gt_mem_nhds one_pos)] with n hk4 hset hcap hrn hτup hτlow hγ1
  obtain ⟨X, hS, hSn⟩ := hset
  intro R hRS hkR f hf hcs hsuppf M hM
  -- basic facts at `n`
  have hk := H.k_pos n
  set T := Real.log (1 / k n)
  set τ := responseDepth (W n) (k n)
  have hT : 0 < T := Real.log_pos (by rw [lt_div_iff₀ hk]; linarith)
  have hS1 : 1 ≤ S n := (H.radii n).1.trans (H.radii n).2.le
  have hτ : 0 < τ := by
    have h1 := hell n
    have h2 : Real.log (S' n) ≤ Real.log (S n) :=
      Real.log_le_log (by linarith [(H.radii n).1]) (H.radii n).2.le
    have : 0 < T - Real.log (S' n) := by nlinarith
    nlinarith
  have hτT : τ ≤ Cτ * T := hτup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
  have hW := H.admissible n
  have hW1 := H.integrable n
  have hmass : ∫ z, W n z ≤ Bm := by
    have := hCm n
    simp only [mass, Measure.restrict_univ] at this
    have hγ := H.γ_pos n
    calc ∫ z, W n z ≤ Cm * h₀ * γ n := this
      _ ≤ |Cm| * h₀ * γ n := by gcongr; exact le_abs_self _
      _ ≤ |Cm| * h₀ * 1 := by gcongr
      _ = Bm := mul_one _
  -- the incident field
  set h : Plane → ℝ := fun y => ∫ z, freeKernel (k n) (y - z) * f z
  have hharm : KHarmonicOn (k n) h 0 (R) :=
    kHarmonicOn_freeKernel_conv hk hf hcs fun z hz => by simpa using hsuppf z hz
  have hMb : ∀ x ∈ Metric.ball (0 : Plane) (R), |h x| ≤ M := fun x hx =>
    hM x (mem_ball_zero_iff.1 hx)
  have hR : 0 < R := by linarith [hRS]
  have hh0 : |h 0| ≤ M := hMb 0 (Metric.mem_ball_self hR)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hh0
  have hmemh : MemLp (fun z => Real.sqrt (W n z) * h z) 2 volume :=
    memLp_sqrt_mul hW.2.1 hW.1 hW1 (H.support n) (by linarith [hRS]) hR
      hharm.1.continuousOn hMb
  -- `(harmtest)`
  have hφ := harm_starSq_le hW.2.1 hW.1 hW1 (H.support n) hS1 hk hk4.le (hRS) (hkR) hcap
    hS.X_le hharm hMb
  set φ := toL2Fun fun z => Real.sqrt (W n z) * (h z - h 0) with hφ_def
  have hφ' : StarNorm.starSq (bsInv (W n) (k n)) X φ ≤ Kh * (S n / R) ^ 2 * M ^ 2 := by
    refine hφ.trans ?_
    have : 11 * harmtest_cutoff.choose + 4 * kHarmonic_lipschitz.choose ^ 2 * ∫ z, W n z ≤ Kh := by
      simp only [Kh]; gcongr
    gcongr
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
  -- the kernel identity and the exterior
  have hker := integral_resolventKernel_mul (H.γ_pos n) hW.2.2.1 hW1 hW.1 hW.2.1 hk
    (noEigenAt H (by linarith : k n < 1 / 2)) hmemh
  have hsph : ∀ᵐ x : Plane ∂volume, ‖x‖ ≠ S n := by
    have : volume (Metric.sphere (0 : Plane) (S n)) = 0 :=
      Measure.addHaar_sphere_of_ne_zero _ _ (by linarith)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
    simpa using hx
  filter_upwards [hker, hsph] with x hx hxS hSx
  have hSx' : S n < ‖x‖ := lt_of_le_of_ne hSx (Ne.symm hxS)
  set G := freeKernel (k n) x with hG_def
  have hG0 : 0 ≤ G := freeKernel_nonneg _ _
  set d := toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (x - z) / G - 1) with hd_def
  have hd := hrn X hS x hSx'
  have hg := sqrtWG_decomp hW.2.1 hW.1 hW1 (by linarith) (H.support n) hk hSx'
  have hq := sqrtW_h_decomp hW.2.1 hW.1 hW1 hmemh
  have hb : besselK0 (k n * ‖x‖) = 2 * Real.pi * G := by
    simp only [G, freeKernel]; field_simp
  have hscat : scattered (W n) (k n) h x +
      besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) / τ =
      G * (h 0 * ⟪d, bsInv (W n) (k n) w⟫_ℝ + ⟪w, bsInv (W n) (k n) φ⟫_ℝ +
        ⟪d, bsInv (W n) (k n) φ⟫_ℝ) := by
    rw [scattered, hx.2, hg, hq, ← hw_def, ← hG_def, ← hd_def, ← hφ_def]
    change _ + besselK0 (k n * ‖x‖) * h 0 / τ = _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hI, hb]
    field_simp
    ring
  change |scattered (W n) (k n) h x +
      besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) / τ| ≤ _
  rw [hscat, abs_mul, abs_of_nonneg hG0, hb]
  have hcore := core_bound hS hSn hwstar hd hφ' hh0
  refine (mul_le_mul_of_nonneg_left hcore hG0).trans ?_
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'2 : ε' * Cτ * (2 * Real.pi) ≤ (2 * Real.pi * ε) ^ 2 := by
    have : ε' ≤ 2 * Real.pi * ε ^ 2 / Cτ := min_le_right _ _
    rw [le_div_iff₀ hCτpos] at this
    nlinarith [Real.pi_pos]
  have := final_numeric (ρ := S n / R) hG0 hM0 (div_nonneg (by linarith) hR.le) hτ hT hCτpos
    hKh hτT hε'0.le hε'1 hε'2 hε
  calc G * (M * Real.sqrt (ε' / T) * Real.sqrt (2 * Real.pi / τ) +
        (Real.sqrt (2 * Real.pi / τ) + Real.sqrt (ε' / T)) *
          Real.sqrt (Kh * (S n / R) ^ 2 * M ^ 2))
      ≤ _ := this
    _ = _ := by ring


/-- `component_scatter` from `(response_norm)` for one sequence of source radii. -/
theorem component_scatter_of_response_norm (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀)
    (R : ℕ → ℝ) (hRS : ∀ n, 16 * S n ≤ R n) (hkR : ∀ n, k n * R n ≤ 1)
    (hresp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) →
      ∀ x : Plane, S n < ‖x‖ →
      StarNorm.starSq (bsInv (W n) (k n)) X
        (toL2Fun fun z => Real.sqrt (W n z) * (freeKernel (k n) (x - z) / freeKernel (k n) x - 1))
        ≤ ε / Real.log (1 / k n)) :
    ∃ Cs : ℝ, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f : Plane → ℝ, Integrable f →
      HasCompactSupport f → (∀ z, f z ≠ 0 → R n ≤ ‖z‖) → ∀ M : ℝ,
      (∀ x, ‖x‖ < R n → |∫ z, freeKernel (k n) (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S n ≤ ‖x‖ →
        |scattered (W n) (k n) (fun y => ∫ z, freeKernel (k n) (y - z) * f z) x +
            besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) /
              responseDepth (W n) (k n)| ≤
          (ε + Cs * Real.sqrt (responseDepth (W n) (k n)) * S n / R n) *
            besselK0 (k n * ‖x‖) * M / responseDepth (W n) (k n) := by
  obtain ⟨Cs, h⟩ := component_scatter_unif_of_response_norm H hh hresp
  exact ⟨Cs, fun ε hε => (h ε hε).mono fun n hn => hn (R n) (hRS n) (hkR n)⟩

/-- Scattering of an incident field generated outside `B(0, R)` (from `(harmtest)`). -/
theorem component_scatter (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) (R : ℕ → ℝ)
    (hRS : ∀ n, 16 * S n ≤ R n)
    (hkR : ∀ n, k n * R n ≤ 1) :
    ∃ Cs : ℝ, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f : Plane → ℝ, Integrable f →
      HasCompactSupport f → (∀ z, f z ≠ 0 → R n ≤ ‖z‖) → ∀ M : ℝ,
      (∀ x, ‖x‖ < R n → |∫ z, freeKernel (k n) (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S n ≤ ‖x‖ →
        |scattered (W n) (k n) (fun y => ∫ z, freeKernel (k n) (y - z) * f z) x +
            besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) /
              responseDepth (W n) (k n)| ≤
          (ε + Cs * Real.sqrt (responseDepth (W n) (k n)) * S n / R n) *
            besselK0 (k n * ‖x‖) * M / responseDepth (W n) (k n) := by
  exact component_scatter_of_response_norm H hh R hRS hkR (response_norm H hh)

end LTFixedRank
