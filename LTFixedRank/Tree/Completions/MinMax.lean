import LTFixedRank.Optimizer.Existence.Basic
import LTFixedRank.Analysis.GagliardoNirenberg
import LTFixedRank.Spectral.CompactMinMax
import LTFixedRank.Spectral.AbstractBS

/-!
# Min–max under a bounded nonnegative addition

For a measurable `Z` with `0 ≤ Z ≤ M`:

* `kSq_le_kSq_add_bdd`: `k_j(V)² ≤ k_j(V + Z)²`;
* `kSq_add_bdd_le`: `k_j(V + Z)² ≤ k_j(V)² + M`.

Also `eig_le_max_eig_one`: for any bounded `T` and `j ≥ 1`, `eig T j ≤ max (eig T 1) 0`.

No hypothesis on `V` is needed: for a test function `f` the integrand `Z f²` is integrable, so
`V f²` and `(V + Z) f²` are integrable together, and the Bochner integrals behave additively or
both vanish.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

variable {V Z : Plane → ℝ} {M : ℝ}

theorem integrable_mul_sq_of_bdd {f : Plane → ℝ} (hf : f ∈ testFunctions) (hZ : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZM : ∀ x, Z x ≤ M) : Integrable fun x => Z x * f x ^ 2 := by
  refine (integrable_pow hf 1).bdd_mul (c := M) hZ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 x)]
  exact hZM x

theorem energy_add_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (hZ : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZM : ∀ x, Z x ≤ M) : energy (V + Z) f ≤ energy V f := by
  have hi := integrable_mul_sq_of_bdd hf hZ hZ0 hZM
  have e : (fun x => (V + Z) x * f x ^ 2) = fun x => V x * f x ^ 2 + Z x * f x ^ 2 := by
    funext x; simp only [Pi.add_apply]; ring
  unfold energy
  by_cases hV : Integrable fun x => V x * f x ^ 2
  · rw [e, integral_add hV hi]
    have := integral_nonneg (μ := volume) fun x => mul_nonneg (hZ0 x) (sq_nonneg (f x))
    linarith
  · have hVZ : ¬ Integrable fun x => (V + Z) x * f x ^ 2 := by
      rw [e]; intro h
      exact hV ((h.sub hi).congr (Filter.Eventually.of_forall fun x => by simp))
    rw [integral_undef hV, integral_undef hVZ]

theorem energy_sub_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (hZ : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZM : ∀ x, Z x ≤ M) :
    energy V f - M * massSq f ≤ energy (V + Z) f := by
  have hi := integrable_mul_sq_of_bdd hf hZ hZ0 hZM
  have hM : ∫ x, Z x * f x ^ 2 ≤ M * massSq f := by
    rw [massSq, ← integral_const_mul]
    exact integral_mono hi ((integrable_pow hf 1).const_mul M) fun x =>
      mul_le_mul_of_nonneg_right (hZM x) (sq_nonneg _)
  have hM0 : 0 ≤ M * massSq f := (integral_nonneg (μ := volume) fun x =>
    mul_nonneg (hZ0 x) (sq_nonneg (f x))).trans hM
  have e : (fun x => (V + Z) x * f x ^ 2) = fun x => V x * f x ^ 2 + Z x * f x ^ 2 := by
    funext x; simp only [Pi.add_apply]; ring
  unfold energy
  by_cases hV : Integrable fun x => V x * f x ^ 2
  · rw [e, integral_add hV hi]
    linarith
  · have hVZ : ¬ Integrable fun x => (V + Z) x * f x ^ 2 := by
      rw [e]; intro h
      exact hV ((h.sub hi).congr (Filter.Eventually.of_forall fun x => by simp))
    rw [integral_undef hV, integral_undef hVZ]
    linarith

/-- Adding a bounded nonnegative potential does not decrease any min–max value. -/
theorem kSq_le_kSq_add_bdd (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) (hZM : ∀ x, Z x ≤ M) (j : ℕ) :
    kSq V j ≤ kSq (V + Z) j := by
  unfold kSq
  refine iSup_mono fun F => iSup_mono fun hF => iSup_mono fun _ =>
    iInf_mono fun f => iInf_mono fun hfF => iInf_mono fun hf0 => ?_
  have hf := hF hfF
  have hm := massSq_pos hf hf0
  refine ENNReal.ofReal_le_ofReal ?_
  have := energy_add_le (V := V) hf hZ hZ0 hZM
  have : energy (V + Z) f / massSq f ≤ energy V f / massSq f :=
    div_le_div_of_nonneg_right this hm.le
  linarith

/-- Adding a nonnegative potential bounded by `M` raises every min–max value by at most `M`. -/
theorem kSq_add_bdd_le (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) (hZM : ∀ x, Z x ≤ M) (j : ℕ) :
    kSq (V + Z) j ≤ kSq V j + ENNReal.ofReal M := by
  unfold kSq
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hdim => ?_
  refine le_trans ?_ (add_le_add_left
    (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hdim le_rfl))) _)
  simp only [ENNReal.iInf_add]
  refine iInf_mono fun f => iInf_mono fun hfF => iInf_mono fun hf0 => ?_
  have hf := hF hfF
  have hm := massSq_pos hf hf0
  have h := energy_sub_le (V := V) hf hZ hZ0 hZM
  have h' : -(energy (V + Z) f / massSq f) ≤ -(energy V f / massSq f) + M := by
    rw [neg_le, neg_add, neg_neg, le_div_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  have hM0 : 0 ≤ M := (hZ0 0).trans (hZM 0)
  calc ENNReal.ofReal (-(energy (V + Z) f / massSq f))
      ≤ ENNReal.ofReal (-(energy V f / massSq f) + M) := ENNReal.ofReal_le_ofReal h'
    _ ≤ _ := ENNReal.ofReal_add_le

section Eig

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rayleigh_le_eig_one (T : H →L[ℝ] H) {x : H} (hx : x ≠ 0) : rayleigh T x ≤ eig T 1 := by
  refine le_trans ?_ (minRayleigh_le_eig T (finrank_span_singleton hx))
  refine le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx⟩ fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy0
  rw [rayleigh_smul T hc]

/-- The first max–min value dominates the others (or is `0` when they are all negative). -/
theorem eig_le_max_eig_one (T : H →L[ℝ] H) {j : ℕ} (hj : 1 ≤ j) : eig T j ≤ max (eig T 1) 0 := by
  refine eig_le_of_forall (le_max_right _ _) fun V hV => ?_
  obtain ⟨x, hxV, hx0⟩ := exists_ne_zero_of_finrank hV hj
  exact (minRayleigh_le hxV hx0).trans ((rayleigh_le_eig_one T hx0).trans (le_max_left _ _))

end Eig

end LTFixedRank
