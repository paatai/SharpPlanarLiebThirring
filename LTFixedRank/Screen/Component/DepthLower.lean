import LTFixedRank.Screen.Component.Exterior
import LTFixedRank.Analysis.LogCutoff

/-!
# Lower half of `(depth)`

Paper, Section 3.1: `τ ≥ (1 - o(1)) ℓ'`, `ℓ' = T - log S'`, `T = log(1/k)`.

Take the logarithmic cutoff `φ` (`exists_logCutoff`) with `a = S'` and `R = 1/(k ℓ')`, so that
`L = log(R/a) = ℓ' - log ℓ'` and `k² π R² = π/ℓ'²`. Split `√W = √W φ + √W (1 - φ)`.
`(capenergy)` bounds the first piece by
`[C/(S'² L²) + (1/4 + k²) 2π(1+ε₁)/L + π/(4ℓ'²)] / (1/4 - k²)`, the second piece `g` vanishes on
`B(0, S')`, so `‖g‖² ≤ ∫ W_f` (far part) and `‖g‖_*² ≤ (3 + C/S'²) ‖g‖²` (`exterior_bound`).
`StarNorm.Setup.neg_inner_S_le_of_split` then gives `ℓ' (-⟪√W, S √W⟫) ≤ 2π(1 + ε₁) + o(1)`.

Main result: `depth_lower_proof`, which takes the far-mass bound `ComponentHyp.far_mass` as a
hypothesis.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace DepthLower

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

theorem tendsto_T (H : ComponentHyp γ W k S S' h₀) :
    Tendsto (fun n => Real.log (1 / k n)) (𝔘 : Filter ℕ) atTop := by
  obtain ⟨c, hc, hT⟩ := H.depth_large
  have hγ : Tendsto γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨H.γ_lim, Eventually.of_forall H.γ_pos⟩
  have h1 : Tendsto (fun n => c * (γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
    hγ.inv_tendsto_nhdsGT_zero.const_mul_atTop hc
  refine tendsto_atTop_mono (fun n => ?_) h1
  have := hT n
  have hγn := H.γ_pos n
  rw [← div_eq_mul_inv, div_le_iff₀ hγn]
  linarith

theorem tendsto_k (H : ComponentHyp γ W k S S' h₀) : Tendsto k (𝔘 : Filter ℕ) (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_T H)
  refine h.congr fun n => ?_
  have hk := H.k_pos n
  simp [Real.exp_neg, Real.exp_log hk]

/-- `ℓ' = T - log S'`. -/
def ell (k S' : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (1 / k n) - Real.log (S' n)

theorem tendsto_ell (H : ComponentHyp γ W k S S' h₀) :
    Tendsto (ell k S') (𝔘 : Filter ℕ) atTop := by
  obtain ⟨c, hc, hT⟩ := H.ell0
  refine tendsto_atTop_mono (fun n => ?_) ((tendsto_T H).const_mul_atTop hc)
  have h1 := hT n
  have hS' := H.radii n
  have : Real.log (S' n) ≤ Real.log (S n) :=
    Real.log_le_log (by linarith [hS'.1]) hS'.2.le
  simp only [ell]; linarith

/-- `L = ℓ' - log ℓ'`. -/
def bigL (k S' : ℕ → ℝ) (n : ℕ) : ℝ := ell k S' n - Real.log (ell k S' n)

theorem tendsto_ell_div_bigL (H : ComponentHyp γ W k S S' h₀) :
    Tendsto (fun n => ell k S' n / bigL k S' n) (𝔘 : Filter ℕ) (𝓝 1) := by
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_ell H)
  have h1 : Tendsto (fun n => (1 - Real.log (ell k S' n) / ell k S' n)⁻¹) (𝔘 : Filter ℕ)
      (𝓝 1) := by
    have : Tendsto (fun n => 1 - Real.log (ell k S' n) / ell k S' n) (𝔘 : Filter ℕ) (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlog
      simpa using this
    simpa using this.inv₀ one_ne_zero
  refine h1.congr' ?_
  filter_upwards [(tendsto_ell H).eventually_gt_atTop 0] with n hn
  simp only [bigL]
  have : ell k S' n - Real.log (ell k S' n) ≠ 0 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  field_simp

theorem coeFn_toL2Fun' {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (toL2Fun f : Plane → ℝ) =ᵐ[volume] f := by
  have : toL2Fun f = hf.toLp f := by simp [toL2Fun, hf]
  rw [this]; exact hf.coeFn_toLp

/-- The bound `(√(a + 2B) + √(DB))²` whose limit is `a`'s. -/
def bnd (a B D : ℝ) : ℝ := (Real.sqrt (a + 2 * B) + Real.sqrt (D * B)) ^ 2

/-- The far mass `T ∫ W_f`. -/
def farSeq (W : ℕ → Plane → ℝ) (k S' : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (1 / k n) * ∫ x, {x | S' n / 16 ≤ ‖x‖}.indicator (W n) x

/-- The bound on `ℓ'` times the near piece. -/
def aSeq (C₀ ε₁ : ℝ) (k S' : ℕ → ℝ) (n : ℕ) : ℝ :=
  (|C₀| * ((ell k S' n / bigL k S' n) ^ 2 * (ell k S' n)⁻¹) +
      (1 / 4 + k n ^ 2) * (2 * Real.pi * (1 + ε₁)) * (ell k S' n / bigL k S' n) +
      Real.pi / 4 * (ell k S' n)⁻¹) / (1 / 4 - k n ^ 2)

/-- The estimate at one index. -/
theorem key_bound (H : ComponentHyp γ W k S S' h₀) {n : ℕ} {X : L2 →L[ℝ] L2}
    (hS : StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
      (1 / 2))
    (hs : StarNorm.SchurNonpos (1 - bsMul (W n) (k n)) (chargeSpace (H.cell n)))
    (hk : k n < 1 / 2)
    (hcap : ∀ φ ∈ testFunctions,
      -⟪toL2Fun (fun x => Real.sqrt (W n x) * φ x),
          bsInv (W n) (k n) (toL2Fun fun x => Real.sqrt (W n x) * φ x)⟫_ℝ ≤
        2 * Real.pi * capEnergy (k n) (1 / 2) φ)
    {Cx : ℝ} (hext : ∀ g : L2, (∀ᵐ x ∂volume, ‖x‖ < S' n / 8 → g x = 0) →
      (1 - Cx / S' n ^ 2) * ‖g‖ ^ 2 ≤ ⟪g, bsInv (W n) (k n) g⟫_ℝ)
    {ε₁ C₀ : ℝ}
    (hcut : ∀ a R : ℝ, 0 < a → Real.exp 1 * a ≤ R →
      ∃ φ ∈ testFunctions, (∀ x, ‖x‖ ≤ a → φ x = 1) ∧ (∀ x, R ≤ ‖x‖ → φ x = 0) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ gradSq φ ≤ 2 * Real.pi * (1 + ε₁) / Real.log (R / a) ∧
        massSq (Δ φ) ≤ C₀ / (a ^ 2 * Real.log (R / a) ^ 2) ∧ massSq φ ≤ Real.pi * R ^ 2)
    (hℓ : 1 ≤ ell k S' n) :
    ell k S' n * (-⟪sqrtL2 (W n), bsInv (W n) (k n) (sqrtL2 (W n))⟫_ℝ) ≤
      bnd (aSeq C₀ ε₁ k S' n) (farSeq W k S' n) (3 + |Cx|) := by
  set ℓ := ell k S' n
  set L := bigL k S' n
  set T := Real.log (1 / k n)
  have hk0 := H.k_pos n
  have hS'1 : 1 ≤ S' n := (H.radii n).1
  have hS'0 : 0 < S' n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlogℓ := Real.log_le_sub_one_of_pos hℓ0
  have hL1 : 1 ≤ L := by simp only [L, bigL]; linarith
  have hL0 : 0 < L := by linarith
  set R := 1 / (k n * ℓ)
  have hR0 : 0 < R := by positivity
  have hkS : k n * S' n = Real.exp (-ℓ) := by
    simp only [ℓ, ell, neg_sub, Real.exp_sub, Real.exp_log hS'0, Real.exp_log (by positivity :
      (0 : ℝ) < 1 / k n)]
    field_simp
  have hea : Real.exp 1 * S' n ≤ R := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := Real.add_one_le_exp (ℓ - 1)
    have h2 : Real.exp 1 * S' n * (k n * ℓ) = Real.exp 1 * Real.exp (-ℓ) * ℓ := by
      rw [← hkS]; ring
    rw [h2, ← Real.exp_add]
    have h3 : Real.exp (1 + -ℓ) * Real.exp (ℓ - 1) = 1 := by
      rw [← Real.exp_add]; simp only [show 1 + -ℓ + (ℓ - 1) = 0 by ring, Real.exp_zero]
    have h4 : 0 < Real.exp (1 + -ℓ) := Real.exp_pos _
    nlinarith
  have hE : Real.exp ℓ = 1 / (k n * S' n) := by rw [hkS, Real.exp_neg, one_div, inv_inv]
  have hlogRa : Real.log (R / S' n) = L := by
    have : R / S' n = Real.exp ℓ / ℓ := by
      rw [hE]; simp only [R]; field_simp
    rw [this, Real.log_div (Real.exp_pos ℓ).ne' hℓ0.ne', Real.log_exp]; rfl
  obtain ⟨φ, hφmem, hφ1, hφ0, hφ01, hgrad, hlap, hmass⟩ := hcut (S' n) R hS'0 hea
  rw [hlogRa] at hgrad hlap
  -- the near piece
  set e := (C₀ / (S' n ^ 2 * L ^ 2) + (1 / 4 + k n ^ 2) * (2 * Real.pi * (1 + ε₁) / L) +
    Real.pi / (4 * ℓ ^ 2)) / (1 / 4 - k n ^ 2) with he
  have hden : 0 < 1 / 4 - k n ^ 2 := by nlinarith
  have hce : 2 * Real.pi * capEnergy (k n) (1 / 2) φ ≤ e := by
    have e1 : 2 * Real.pi * capEnergy (k n) (1 / 2) φ =
        (massSq (Δ φ) + (1 / 4 + k n ^ 2) * gradSq φ + 1 / 4 * k n ^ 2 * massSq φ) /
          (1 / 4 - k n ^ 2) := by
      unfold capEnergy massSq gradSq
      field_simp
      ring
    rw [e1, he]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have hR2 : 1 / 4 * k n ^ 2 * (Real.pi * R ^ 2) = Real.pi / (4 * ℓ ^ 2) := by
      simp only [R]; field_simp
    have h3 : 1 / 4 * k n ^ 2 * massSq φ ≤ Real.pi / (4 * ℓ ^ 2) := by
      rw [← hR2]; exact mul_le_mul_of_nonneg_left hmass (by positivity)
    have h2 : (1 / 4 + k n ^ 2) * gradSq φ ≤ (1 / 4 + k n ^ 2) * (2 * Real.pi * (1 + ε₁) / L) :=
      mul_le_mul_of_nonneg_left hgrad (by positivity)
    linarith
  -- the split `√W = √W φ + √W (1 - φ)`
  have hW2 := H.memLp_sqrt_W n
  have hφtop : MemLp φ ⊤ volume :=
    (hφmem.1.continuous).memLp_top_of_hasCompactSupport hφmem.2 volume
  have hf2 : MemLp (fun x => Real.sqrt (W n x) * φ x) 2 volume := by
    have := hφtop.fun_mul (r := 2) hW2
    simpa [mul_comm] using this
  set v := sqrtL2 (W n)
  set f := toL2Fun fun x => Real.sqrt (W n x) * φ x
  set g := v - f
  have hgae : (g : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (W n x) * (1 - φ x) := by
    have hv : (v : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (W n x) := coeFn_toL2Fun' hW2
    have hf : (f : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (W n x) * φ x := coeFn_toL2Fun' hf2
    filter_upwards [Lp.coeFn_sub v f, hv, hf] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; ring
  have hgvan : ∀ᵐ x ∂volume, ‖x‖ < S' n / 8 → g x = 0 := by
    filter_upwards [hgae] with x hx hlt
    rw [hx, hφ1 x (by linarith), sub_self, mul_zero]
  have hW0 : ∀ x, 0 ≤ W n x := (H.admissible n).2.1
  set wf := ∫ x, {x | S' n / 16 ≤ ‖x‖}.indicator (W n) x
  have hgnorm : ‖g‖ ^ 2 ≤ wf := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun x => ⟪(g : Plane → ℝ) x, (g : Plane → ℝ) x⟫_ℝ) =ᵐ[volume]
        fun x => W n x * (1 - φ x) ^ 2 := by
      filter_upwards [hgae] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (hW0 x)]
    rw [integral_congr_ae hcongr]
    have hmeas : MeasurableSet {x : Plane | S' n / 16 ≤ ‖x‖} :=
      measurableSet_le measurable_const measurable_norm
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by
        have := hW0 x; positivity) ((H.integrable n).indicator hmeas)
      (Eventually.of_forall fun x => ?_)
    show W n x * (1 - φ x) ^ 2 ≤ _
    by_cases hx : ‖x‖ ≤ S' n
    · rw [hφ1 x hx, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Set.indicator_nonneg (fun y _ => hW0 y) x
    · push Not at hx
      have hmem : x ∈ {x : Plane | S' n / 16 ≤ ‖x‖} := by
        show S' n / 16 ≤ ‖x‖; linarith
      rw [Set.indicator_of_mem hmem]
      have h01 := hφ01 x
      have : (1 - φ x) ^ 2 ≤ 1 := by nlinarith
      nlinarith [hW0 x]
  -- the split bound
  have hfcap : -⟪f, bsInv (W n) (k n) f⟫_ℝ ≤ e := (hcap φ hφmem).trans hce
  have hvfg : v = f + g := by simp [g]
  have hsplit := hS.neg_inner_S_le_of_split hs (H.sqrtL2_orth n) hvfg hfcap
  set w := ‖g‖ ^ 2
  have hw0 : 0 ≤ w := sq_nonneg _
  have hXg : ⟪g, X g⟫_ℝ ≤ 2 * w := by
    have := hS.X_le g
    have e2 : ‖g‖ ^ 2 / (1 / 2) = 2 * w := by simp only [w]; ring
    linarith
  have hS'2 : 1 ≤ S' n ^ 2 := one_le_pow₀ hS'1
  have hCx : Cx / S' n ^ 2 ≤ |Cx| :=
    (div_le_div_of_nonneg_right (le_abs_self Cx) (by positivity)).trans
      (div_le_self (abs_nonneg _) hS'2)
  have hstar : StarNorm.starSq (bsInv (W n) (k n)) X g ≤ (3 + |Cx|) * w := by
    have h := hS.starSq_le_of_inner_S_ge (η := Cx / S' n ^ 2) (hext g hgvan)
    have e2 : (2 / (1 / 2 : ℝ) - 1 + Cx / S' n ^ 2) = 3 + Cx / S' n ^ 2 := by norm_num
    rw [e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hw0)
  set D := 3 + |Cx|
  have hP1 : -⟪v, bsInv (W n) (k n) v⟫_ℝ ≤ (Real.sqrt (e + 2 * w) + Real.sqrt (D * w)) ^ 2 :=
    hsplit.trans (pow_le_pow_left₀ (by positivity)
      (add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hstar)) 2)
  -- comparison with the sequences
  have hlogS' : 0 ≤ Real.log (S' n) := Real.log_nonneg hS'1
  have hℓT : ℓ ≤ T := by simp only [ℓ, ell, T]; linarith
  have hwwf : w ≤ wf := hgnorm
  have hwf0 : 0 ≤ wf := hw0.trans hwwf
  have hB : ℓ * w ≤ farSeq W k S' n := by
    simp only [farSeq]
    exact mul_le_mul hℓT hwwf hw0 (by linarith)
  have hA : ℓ * e ≤ aSeq C₀ ε₁ k S' n := by
    have e3 : ℓ * e = (ℓ * C₀ / (S' n ^ 2 * L ^ 2) + (1 / 4 + k n ^ 2) *
        (2 * Real.pi * (1 + ε₁)) * (ℓ / L) + Real.pi / (4 * ℓ)) / (1 / 4 - k n ^ 2) := by
      simp only [he]; field_simp
    rw [e3, aSeq]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have h4 : ℓ * C₀ / (S' n ^ 2 * L ^ 2) ≤ |C₀| * ((ℓ / L) ^ 2 * ℓ⁻¹) := by
      have e4 : |C₀| * ((ℓ / L) ^ 2 * ℓ⁻¹) = ℓ * |C₀| / L ^ 2 := by field_simp
      rw [e4, show ℓ * C₀ / (S' n ^ 2 * L ^ 2) = ℓ * (C₀ / S' n ^ 2) / L ^ 2 by ring]
      gcongr
      exact (div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
        (div_le_self (abs_nonneg _) hS'2)
    have h5 : Real.pi / (4 * ℓ) = Real.pi / 4 * ℓ⁻¹ := by field_simp
    rw [h5]; linarith
  have hsq : ℓ * (Real.sqrt (e + 2 * w) + Real.sqrt (D * w)) ^ 2 =
      (Real.sqrt (ℓ * (e + 2 * w)) + Real.sqrt (ℓ * (D * w))) ^ 2 := by
    rw [Real.sqrt_mul hℓ0.le, Real.sqrt_mul hℓ0.le, ← mul_add, mul_pow, Real.sq_sqrt hℓ0.le]
  calc ℓ * -⟪v, bsInv (W n) (k n) v⟫_ℝ
      ≤ ℓ * (Real.sqrt (e + 2 * w) + Real.sqrt (D * w)) ^ 2 :=
        mul_le_mul_of_nonneg_left hP1 hℓ0.le
    _ = (Real.sqrt (ℓ * (e + 2 * w)) + Real.sqrt (ℓ * (D * w))) ^ 2 := hsq
    _ ≤ bnd (aSeq C₀ ε₁ k S' n) (farSeq W k S' n) D := by
        unfold bnd
        refine pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt ?_)
          (Real.sqrt_le_sqrt ?_)) 2
        · rw [show ℓ * (e + 2 * w) = ℓ * e + 2 * (ℓ * w) by ring]; linarith
        · have hD : 0 ≤ D := by positivity
          rw [show ℓ * (D * w) = D * (ℓ * w) by ring]
          exact mul_le_mul_of_nonneg_left hB hD

/-- `-⟪√W, S √W⟫ > 0`, so that `τ = 2π / (-⟪√W, S √W⟫)`. -/
theorem neg_inner_pos (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 < -⟪sqrtL2 (W n), bsInv (W n) (k n) (sqrtL2 (W n))⟫_ℝ := by
  filter_upwards [component_setup H hh] with n hset
  obtain ⟨X, hS, hs⟩ := hset
  set v := sqrtL2 (W n)
  have hXv := hS.X_eq_zero (H.sqrtL2_orth n)
  have h := hS.inner_sq_le_neg_inner_S_mul hs (H.sqrtL2_orth n) v
  have hP0 : 0 ≤ -⟪v, bsInv (W n) (k n) v⟫_ℝ := by
    have := hS.inner_S_le_X hs v
    rw [hXv, inner_zero_right] at this
    linarith
  rcases hP0.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  rw [← heq, zero_mul] at h
  have hvv : ⟪v, v⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪v, v⟫_ℝ]
  have hv0 : v = 0 := inner_self_eq_zero.1 hvv
  apply (H.admissible n).2.2.2
  have hv : (v : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (W n x) :=
    coeFn_toL2Fun' (H.memLp_sqrt_W n)
  have hz : (v : Plane → ℝ) =ᵐ[volume] 0 := by rw [hv0]; exact Lp.coeFn_zero _ _ _
  filter_upwards [hv, hz] with x h1 h2
  rw [h1] at h2
  have := Real.sqrt_eq_zero'.1 h2
  exact le_antisymm this ((H.admissible n).2.1 x)

theorem tendsto_bnd (H : ComponentHyp γ W k S S' h₀) {C₀ ε₁ D : ℝ} (hε₁ : 0 ≤ ε₁)
    (hfar : IsO1 (farSeq W k S')) :
    Tendsto (fun n => bnd (aSeq C₀ ε₁ k S' n) (farSeq W k S' n) D) (𝔘 : Filter ℕ)
      (𝓝 (2 * Real.pi * (1 + ε₁))) := by
  have hr := tendsto_ell_div_bigL H
  have hk := tendsto_k H
  have hi : Tendsto (fun n => (ell k S' n)⁻¹) (𝔘 : Filter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_ell H)
  have ha : Tendsto (aSeq C₀ ε₁ k S') (𝔘 : Filter ℕ) (𝓝 (2 * Real.pi * (1 + ε₁))) := by
    have hnum := ((tendsto_const_nhds (x := |C₀|)).mul ((hr.pow 2).mul hi)).add
      ((((tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hk.pow 2)).mul
        (tendsto_const_nhds (x := 2 * Real.pi * (1 + ε₁)))).mul hr) |>.add
      ((tendsto_const_nhds (x := Real.pi / 4)).mul hi)
    have hden := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub (hk.pow 2)
    have := hnum.div hden (by norm_num)
    have hval : (|C₀| * (1 ^ 2 * 0) + (1 / 4 + 0 ^ 2) * (2 * Real.pi * (1 + ε₁)) * 1 +
        Real.pi / 4 * 0) / (1 / 4 - 0 ^ 2 : ℝ) = 2 * Real.pi * (1 + ε₁) := by norm_num
    rw [hval] at this
    exact this.congr fun n => rfl
  have hB : Tendsto (farSeq W k S') (𝔘 : Filter ℕ) (𝓝 0) := hfar
  have h := (((ha.add (hB.const_mul 2)).sqrt).add ((hB.const_mul D).sqrt)).pow 2
  convert h using 2
  · rfl
  · simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (1 + ε₁))]

end DepthLower

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

open DepthLower in
/-- **Lower half of `(depth)`**: `τ ≥ (1 - ε) ℓ'` eventually, for every `ε > 0`.
The hypothesis is `ComponentHyp.far_mass`. -/
theorem depth_lower_proof (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀)
    (hfar : IsO1 fun n => Real.log (1 / k n) * ∫ x, {x | S' n / 16 ≤ ‖x‖}.indicator (W n) x) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (1 - ε) * (Real.log (1 / k n) - Real.log (S' n)) ≤ responseDepth (W n) (k n) := by
  intro ε hε
  set ε₁ := min ε 1 / 4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C₀, hcut⟩ := exists_logCutoff hε₁
  obtain ⟨Cx, hext⟩ := exterior_bound H hh
  have hlim := tendsto_bnd H (C₀ := C₀) (D := 3 + |Cx|) hε₁.le hfar
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ),
      bnd (aSeq C₀ ε₁ k S' n) (farSeq W k S' n) (3 + |Cx|) < 2 * Real.pi * (1 + 2 * ε₁) :=
    hlim.eventually (gt_mem_nhds (by nlinarith [Real.pi_pos]))
  filter_upwards [component_setup H hh, H.eventually_k_lt_half, capenergy H hh, hext,
    (tendsto_ell H).eventually_ge_atTop 1, neg_inner_pos H hh, hev] with
    n hset hk hcap hextn hℓ hP hb
  obtain ⟨X, hS, hs⟩ := hset
  have hkb := key_bound H hS hs hk hcap hextn hcut hℓ
  set P := -⟪sqrtL2 (W n), bsInv (W n) (k n) (sqrtL2 (W n))⟫_ℝ
  have hτ : responseDepth (W n) (k n) = 2 * Real.pi / P := by
    simp only [responseDepth, P]; rw [div_neg, neg_div]
  rw [hτ, le_div_iff₀ hP]
  have hℓP : DepthLower.ell k S' n * P < 2 * Real.pi * (1 + 2 * ε₁) := lt_of_le_of_lt hkb hb
  have hℓP0 : 0 ≤ DepthLower.ell k S' n * P := mul_nonneg (by linarith) hP.le
  change (1 - ε) * DepthLower.ell k S' n * P ≤ 2 * Real.pi
  rcases le_or_gt 1 ε with h1 | h1
  · nlinarith [Real.pi_pos]
  · have he1 : ε₁ = ε / 4 := by simp only [ε₁, min_eq_left h1.le]
    rw [he1] at hℓP
    have hpos : 0 < 1 - ε := by linarith
    calc (1 - ε) * DepthLower.ell k S' n * P = (1 - ε) * (DepthLower.ell k S' n * P) := by ring
      _ ≤ (1 - ε) * (2 * Real.pi * (1 + 2 * (ε / 4))) :=
          mul_le_mul_of_nonneg_left hℓP.le hpos.le
      _ ≤ 2 * Real.pi := by nlinarith [mul_pos Real.pi_pos hε, mul_pos Real.pi_pos (mul_pos hε hε)]

end LTFixedRank
