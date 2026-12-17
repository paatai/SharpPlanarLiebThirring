import LTFixedRank.Bessel.FreeKernel.Resolvent

/-!
# The Gram matrix of translates of `G_u` is positive definite

For distinct points `y_a` and `u > 0`, the matrix `P(u |y_a - y_b|)` (`besselPInt`, `P(0) = 1`) is
positive definite (`besselPInt_posDef`). It is `4π u²` times the Gram matrix of the translates
`G_u(· - y_a)` in `L²` (`integral_freeKernel_mul_freeKernel`), hence positive semidefinite; a
vanishing combination `F = Σ c_a G_u(· - y_a)` has `c_a = ∫ F (-Δ + u²) φ = 0` for a test
function `φ` with `φ(y_a) = 1` vanishing at the other points (`freeKernel_conv_resolvent`).
-/

open MeasureTheory Real Matrix
open scoped Laplacian

noncomputable section

namespace LTFixedRank

lemma freeKernel_sub_comm (u : ℝ) (x y : Plane) : freeKernel u (x - y) = freeKernel u (y - x) := by
  simp only [freeKernel, norm_sub_rev]

lemma memLp_freeKernel_shift {u : ℝ} (hu : 0 < u) (y : Plane) :
    MemLp (fun x => freeKernel u (x - y)) 2 := by
  have hm : AEStronglyMeasurable (fun x => freeKernel u (x - y)) volume :=
    (integrable_freeKernel hu).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume y)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have h := integral_freeKernel_mul_freeKernel hu y y
  rw [sub_self, norm_zero, mul_zero, besselPInt_zero] at h
  simp_rw [← sq] at h
  by_contra hni
  rw [integral_undef hni] at h
  have : (0 : ℝ) < 1 / (4 * π * u ^ 2) := by positivity
  linarith

/-- `∫ (Σ c_a G(· - y_a))² = Σ c_a c_b P(u|y_a - y_b|) / (4π u²)`. -/
lemma integral_sum_sq {n : ℕ} (y : Fin n → Plane) {u : ℝ} (hu : 0 < u) (c : Fin n → ℝ) :
    Integrable (fun x => (∑ a, c a * freeKernel u (x - y a)) ^ 2) ∧
      ∫ x, (∑ a, c a * freeKernel u (x - y a)) ^ 2 =
        (∑ a, ∑ b, c a * c b * besselPInt (u * ‖y a - y b‖)) / (4 * π * u ^ 2) := by
  have hL := fun a => memLp_freeKernel_shift hu (y a)
  have hint : ∀ a b, Integrable fun x => c a * c b * (freeKernel u (x - y a) * freeKernel u (x - y b)) :=
    fun a b => ((hL a).integrable_mul (hL b)).const_mul _
  have e : (fun x => (∑ a, c a * freeKernel u (x - y a)) ^ 2) =
      fun x => ∑ a, ∑ b, c a * c b * (freeKernel u (x - y a) * freeKernel u (x - y b)) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_freeKernel_mul_freeKernel hu]
  ring

/-- A test function equal to `1` at `p` and vanishing outside `B(p, r)`. -/
lemma exists_test_bump (p : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ φ : Plane → ℝ, φ ∈ testFunctions ∧ φ p = 1 ∧ ∀ x, r ≤ dist x p → φ x = 0 := by
  let b : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, b.one_of_mem_closedBall (by simp; positivity),
    fun x hx => b.zero_of_le_dist hx⟩

/-- `∫ G(x - y) (-Δ + u²) φ(x) dx = φ(y)` and the integrand is integrable. -/
lemma freeKernel_resolvent_pair {u : ℝ} (hu : 0 < u) {φ : Plane → ℝ} (hφ : φ ∈ testFunctions)
    (y : Plane) :
    Integrable (fun x => freeKernel u (x - y) * (-(Δ φ x) + u ^ 2 * φ x)) ∧
      ∫ x, freeKernel u (x - y) * (-(Δ φ x) + u ^ 2 * φ x) = φ y := by
  set S := -Δ (FreeKernel.testSchwartz hφ) + ((u ^ 2 : ℝ) : ℂ) • FreeKernel.testSchwartz hφ
  have hS : ∀ z, -(Δ φ z) + u ^ 2 * φ z = (S z).re := fun z => by
    simp only [S, FreeKernel.resolvent_testSchwartz, Complex.ofReal_re]
  have hcont : Continuous fun z => -(Δ φ z) + u ^ 2 * φ z := by
    simp_rw [hS]; exact Complex.continuous_re.comp S.continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖-(Δ φ z) + u ^ 2 * φ z‖ ≤ C := by
    refine ⟨‖SchwartzMap.toBoundedContinuousFunction S‖, fun z => ?_⟩
    rw [hS]
    refine (Complex.abs_re_le_norm _).trans ?_
    exact (SchwartzMap.toBoundedContinuousFunction S).norm_coe_le_norm z
  have hG : Integrable fun x => freeKernel u (x - y) :=
    (integrable_freeKernel hu).comp_sub_right y
  refine ⟨hG.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hC), ?_⟩
  have h := freeKernel_conv_resolvent hu hφ y
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [freeKernel_sub_comm u x y]

/-- **The Gram matrix of translates is positive definite.** -/
theorem besselPInt_posDef {n : ℕ} {y : Fin n → Plane} (hy : Function.Injective y) {u : ℝ}
    (hu : 0 < u) : (Matrix.of fun a b => besselPInt (u * ‖y a - y b‖)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
  · refine Matrix.IsHermitian.ext fun a b => ?_
    simp [norm_sub_rev]
  set F : Plane → ℝ := fun x => ∑ a, c a * freeKernel u (x - y a)
  obtain ⟨hint, hval⟩ := integral_sum_sq y hu c
  have hq : star c ⬝ᵥ ((Matrix.of fun a b => besselPInt (u * ‖y a - y b‖)) *ᵥ c) =
      ∑ a, ∑ b, c a * c b * besselPInt (u * ‖y a - y b‖) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hq]
  have h4 : (0 : ℝ) < 4 * π * u ^ 2 := by positivity
  have hnn : 0 ≤ ∫ x, F x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    -- `F = 0` a.e.
    have hF0 : F =ᵐ[volume] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (F x)) hint).1 h0.symm
      filter_upwards [this] with x hx
      simpa using hx
    obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    -- separate `y a` from the other points
    obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ b, b ≠ a → r ≤ dist (y b) (y a) := by
      by_cases hn : ∃ b, b ≠ a
      · set s := (Finset.univ.filter fun b => b ≠ a)
        have hs : s.Nonempty := by
          obtain ⟨b, hb⟩ := hn; exact ⟨b, by simp [s, hb]⟩
        refine ⟨s.inf' hs fun b => dist (y b) (y a), ?_, fun b hb => ?_⟩
        · show 0 < _
          rw [Finset.lt_inf'_iff]
          intro b hb
          simp only [s, Finset.mem_filter] at hb
          exact dist_pos.2 fun h => hb.2 (hy h)
        · exact Finset.inf'_le _ (by simp [s, hb])
      · push Not at hn
        exact ⟨1, one_pos, fun b hb => absurd (hn b) hb⟩
    obtain ⟨φ, hφ, hφa, hφ0⟩ := exists_test_bump (y a) hr
    have hpairs := fun b => freeKernel_resolvent_pair hu hφ (y b)
    have hsum : ∫ x, F x * (-(Δ φ x) + u ^ 2 * φ x) = c a := by
      have e : (fun x => F x * (-(Δ φ x) + u ^ 2 * φ x)) =
          fun x => ∑ b, c b * (freeKernel u (x - y b) * (-(Δ φ x) + u ^ 2 * φ x)) := by
        funext x
        simp only [F, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [e, integral_finsetSum _ fun b _ => (hpairs b).1.const_mul _]
      simp_rw [integral_const_mul, fun b => (hpairs b).2]
      rw [Finset.sum_eq_single a]
      · rw [hφa, mul_one]
      · intro b _ hb
        rw [hφ0 _ (hsep b hb), mul_zero]
      · simp
    have hzero : ∫ x, F x * (-(Δ φ x) + u ^ 2 * φ x) = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [hF0] with x hx
        simp [hx]
    exact ha (hsum.symm.trans hzero)
  · rw [hval] at hpos
    have := mul_pos hpos h4
    rwa [div_mul_cancel₀ _ h4.ne'] at this

end LTFixedRank
