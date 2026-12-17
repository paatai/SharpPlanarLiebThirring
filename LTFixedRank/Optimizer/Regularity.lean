import LTFixedRank.Optimizer.EulerLagrange
import LTFixedRank.Bessel.K0
import LTFixedRank.Optimizer.Regularity.Decay

/-!
# Regularity of optimizers (interface)

Prop. `opt`: the optimizer is bounded and decays exponentially, and the eigenfunctions solve
the integral equations `e = G_κ * (V e)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem optimizer_bounded_decay {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hj : 1 ≤ j) (O : Optimizer j γ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, O.V x ≤ C * Real.exp (-(c * ‖x‖)) := by
  obtain ⟨D⟩ := exists_elData hγ hj O
  have hV := O.admissible.isPot
  have hVb := formBounded_of_memLp hγ O.admissible.1 O.admissible.2.2.1
  have hdec : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume,
      |toL2 (D.e i) x| ≤ C * Real.exp (-(D.κ i / 4 * ‖x‖)) := fun i =>
    eigen_decay hγ hV hVb (D.κ_pos i) (D.eigen i)
  choose C hC0 hC using hdec
  have hne : (Finset.univ : Finset (Fin D.M)).Nonempty :=
    ⟨⟨0, by have := D.j_le_M; omega⟩, Finset.mem_univ _⟩
  set c₀ := Finset.univ.inf' hne (fun i => D.κ i / 4) with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, Finset.lt_inf'_iff]
    exact fun i _ => by have := D.κ_pos i; positivity
  have hc₀le : ∀ i, c₀ ≤ D.κ i / 4 := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set a := γ / (Exps.p γ * (L j γ).toReal) with ha
  set K := |a| * ∑ i, |D.w i * D.κ i ^ (2 * γ - 2)| * C i ^ 2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _))
  refine ⟨2 * c₀ / γ, K ^ (1 / γ), by positivity, ?_⟩
  filter_upwards [D.el, ae_all_iff.2 hC] with x hel hx
  have hVx := hV.2.1 x
  have hpow : O.V x ^ γ ≤ K * Real.exp (-(2 * c₀ * ‖x‖)) := by
    rw [hel, hK, mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |toL2 (D.e i) x| ≤ C i * Real.exp (-(c₀ * ‖x‖)) :=
      (hx i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have := hc₀le i
        nlinarith [norm_nonneg x])) (hC0 i))
    calc |toL2 (D.e i) x| ^ 2 ≤ (C i * Real.exp (-(c₀ * ‖x‖))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C i ^ 2 * Real.exp (-(2 * c₀ * ‖x‖)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  calc O.V x = (O.V x ^ γ) ^ (1 / γ) := by
        rw [← Real.rpow_mul hVx, mul_one_div_cancel hγ.ne', Real.rpow_one]
    _ ≤ (K * Real.exp (-(2 * c₀ * ‖x‖))) ^ (1 / γ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hVx _) hpow (by positivity)
    _ = K ^ (1 / γ) * Real.exp (-(2 * c₀ / γ * ‖x‖)) := by
        rw [Real.mul_rpow hK0 (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        field_simp

theorem elData_integral_eq {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ} (D : ELData O)
    (i : Fin D.M) :
    (toL2 (D.e i) : Plane → ℝ) =ᵐ[volume]
      fun x => ∫ y, freeKernel (D.κ i) (x - y) * (O.V y * toL2 (D.e i) y) :=
  eigen_integral_eq O.admissible.1 (formBounded_of_memLp hγ O.admissible.1 O.admissible.2.2.1)
    (D.κ_pos i) (D.e i) (D.eigen i)

/-- The fields `F_i = (γ w_i κ_i^{2γ-2} / (p L_j))^{1/2} e_i`: `V^γ = Σ F_i²` and
`F_i = G_{κ_i} * (V F_i)` almost everywhere. -/
theorem elData_fields {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ} (D : ELData O) :
    ∃ F : Fin D.M → Plane → ℝ, (fun x => O.V x ^ γ) =ᵐ[volume] (fun x => ∑ i, F i x ^ 2) ∧
      ∀ i, F i =ᵐ[volume] fun x => ∫ y, freeKernel (D.κ i) (x - y) * (O.V y * F i y) := by
  set a := γ / (Exps.p γ * (L j γ).toReal) with ha
  have ha0 : 0 ≤ a := div_nonneg hγ.le (mul_nonneg (Exps.p_pos hγ).le ENNReal.toReal_nonneg)
  set c : Fin D.M → ℝ := fun i => a * D.w i * D.κ i ^ (2 * γ - 2) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i =>
    mul_nonneg (mul_nonneg ha0 (D.w_mem i).1) (Real.rpow_nonneg (D.κ_pos i).le _)
  refine ⟨fun i x => Real.sqrt (c i) * toL2 (D.e i) x, ?_, fun i => ?_⟩
  · filter_upwards [D.el] with x hx
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc0 i), hc]
    ring
  · filter_upwards [elData_integral_eq hγ D i] with x hx
    show Real.sqrt (c i) * toL2 (D.e i) x = _
    rw [hx, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring

end LTFixedRank
