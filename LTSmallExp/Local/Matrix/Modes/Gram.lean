import LTSmallExp.Foundations.Resolvent
import LTSmallExp.Local.Separation.Basic
import LTFixedRank.Bessel.Bounds

/-!
# The `L²` norm of exterior fields

For points `y_j` with mutual distances at least `csep`, a momentum `k` with `0 < Re k ≤ 4` and
coefficients `v_j`, the field `Ψ_v(p) = Σ_j K₀(k|p - y_j|) v_j` (`extField`) satisfies
`∫ |Ψ_v|² ≤ C (Re k)⁻⁴ Σ_j |v_j|²` (`integral_norm_extField_sq_le`). Proof: `|K₀(kt)| ≤ K₀(t Re k)`
and the Gram identity `∫ K₀(a|p - y|) K₀(a|p - y'|) dp = π P(a|y - y'|)/a²` with
`P(z) = z K₁(z) ≤ 5 e^{-z/2}`; then Schur's test, with the row sums of `e^{-a|y_j - y_j'|/2}`
bounded by packing.
-/

open MeasureTheory Set Complex Filter
open scoped Real

noncomputable section

namespace LTSmallExp.Local.Modes

open LTFixedRank (besselK0 besselK0C besselPInt freeKernel)

/-- The exterior field `Ψ_v(p) = Σ_j K₀(k|p - y_j|) v_j`. -/
def extField {κ : Type*} [Fintype κ] (k : ℂ) (y : κ → Plane) (v : κ → ℂ) (p : Plane) : ℂ :=
  ∑ j, besselK0C (k * ‖p - y j‖) * v j

theorem integrable_besselK0_mul {a : ℝ} (ha : 0 < a) (y y' : Plane) :
    Integrable fun p : Plane => besselK0 (a * ‖p - y‖) * besselK0 (a * ‖p - y'‖) := by
  refine (Resolvent.integrable_besselK0_mul_besselK0 ha ha y y').congr
    (Eventually.of_forall fun p => ?_)
  simp only [norm_sub_rev y p]

/-- The Gram identity: `∫ K₀(a|p - y|) K₀(a|p - y'|) dp = π P(a|y - y'|)/a²`. -/
theorem integral_besselK0_mul {a : ℝ} (ha : 0 < a) (y y' : Plane) :
    ∫ p : Plane, besselK0 (a * ‖p - y‖) * besselK0 (a * ‖p - y'‖) =
      π * besselPInt (a * ‖y - y'‖) / a ^ 2 := by
  have h := LTFixedRank.integral_freeKernel_mul_freeKernel ha y y'
  have e : ∀ p : Plane, besselK0 (a * ‖p - y‖) * besselK0 (a * ‖p - y'‖) =
      (2 * π) ^ 2 * (freeKernel a (p - y) * freeKernel a (p - y')) := fun p => by
    simp only [freeKernel]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, h]
  field_simp
  ring

theorem besselPInt_le_exp_half {z : ℝ} (hz : 0 ≤ z) : besselPInt z ≤ 5 * Real.exp (-(z / 2)) := by
  refine (LTFixedRank.besselPInt_le hz).trans ?_
  have hez : Real.exp z = Real.exp (z / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hs : √(1 + z) ≤ Real.exp (z / 2) := by
    calc √(1 + z) ≤ √(Real.exp z) := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp z])
      _ = Real.exp (z / 2) := by rw [hez, Real.sqrt_sq (Real.exp_pos _).le]
  have he : Real.exp (-z) * Real.exp (z / 2) = Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  calc 5 * (Real.exp (-z) * √(1 + z)) ≤ 5 * (Real.exp (-z) * Real.exp (z / 2)) := by gcongr
    _ = 5 * Real.exp (-(z / 2)) := by rw [he]

theorem norm_extField_le {κ : Type*} [Fintype κ] (k : ℂ) (y : κ → Plane) (v : κ → ℂ)
    (p : Plane) : ‖extField k y v p‖ ≤ ∑ j, besselK0 (k.re * ‖p - y j‖) * ‖v j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (Resolvent.norm_besselK0C_mul_le _ _) (norm_nonneg _)

theorem measurable_extField {κ : Type*} [Fintype κ] (k : ℂ) (y : κ → Plane) (v : κ → ℂ) :
    Measurable (extField k y v) := by
  unfold extField
  exact Finset.measurable_sum _ fun j _ => (Resolvent.measurable_besselK0C_mul' k (y j)).mul_const _

/-- **The `L²` bound for exterior fields**: `∫ |Ψ_v|² ≤ C (Re k)⁻⁴ Σ_j |v_j|²` for
`csep`-separated centres and `0 < Re k ≤ 4`. -/
theorem integral_norm_extField_sq_le {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {κ : Type*} [Fintype κ] (y : κ → Plane) (k : ℂ) (v : κ → ℂ),
      (∀ j j', j ≠ j' → csep ≤ ‖y j - y j'‖) → 0 < k.re → k.re ≤ 4 →
      Integrable (fun p => ‖extField k y v p‖ ^ 2) ∧
        ∫ p, ‖extField k y v p‖ ^ 2 ≤ C / k.re ^ 4 * ∑ j, ‖v j‖ ^ 2 := by
  refine ⟨1000 * π * (2 / csep + 4) ^ 2, by positivity, ?_⟩
  intro κ _ y k v hsep ha ha4
  classical
  set a := k.re with ha_def
  set s : κ → ℝ := fun j => ‖v j‖ with hs_def
  set Kp : κ → Plane → ℝ := fun j p => besselK0 (a * ‖p - y j‖) with hKp
  set Φ : Plane → ℝ := fun p => ∑ j, ∑ j', s j * s j' * (Kp j p * Kp j' p) with hΦ
  have hΦi : Integrable Φ := integrable_finsetSum _ fun j _ => integrable_finsetSum _
    fun j' _ => (integrable_besselK0_mul ha (y j) (y j')).const_mul _
  have hpt : ∀ p, ‖extField k y v p‖ ^ 2 ≤ Φ p := by
    intro p
    have h0 := norm_extField_le k y v p
    have h1 : (∑ j, besselK0 (k.re * ‖p - y j‖) * ‖v j‖) ^ 2 = Φ p := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [hKp, hs_def]
      ring
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hint : Integrable (fun p => ‖extField k y v p‖ ^ 2) :=
    hΦi.mono' ((measurable_extField k y v).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt p)
  refine ⟨hint, ?_⟩
  have hΦint : ∫ p, Φ p = ∑ j, ∑ j', s j * s j' * (π * besselPInt (a * ‖y j - y j'‖) / a ^ 2) := by
    simp only [hΦ]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _
      fun j' _ => (integrable_besselK0_mul ha (y j) (y j')).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => (integrable_besselK0_mul ha (y j) (y j')).const_mul _]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_const_mul, integral_besselK0_mul ha]
  set w : κ → κ → ℝ := fun j j' => Real.exp (-(a / 2 * dist (y j) (y j'))) with hw
  have hrow : ∀ j, ∑ j', w j' j ≤ 200 * (2 / csep + 4) ^ 2 / a ^ 2 := by
    intro j
    have h := sum_exp_neg_dist_le Finset.univ y (y j) hcsep (by positivity : 0 < a / 2)
      (fun i _ i' _ hii' => by rw [dist_eq_norm]; exact hsep i i' hii')
    refine h.trans ?_
    have e1 : 1 / (a / 2 * csep) + 1 = (2 / csep + a) / a := by field_simp
    rw [e1, div_pow, ← mul_div_assoc]
    gcongr
  have hcol : ∀ j, ∑ j', w j j' ≤ 200 * (2 / csep + 4) ^ 2 / a ^ 2 := by
    intro j
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j' _ => ?_)) (hrow j)
    simp only [hw, dist_comm]
  have hterm : ∀ j j', s j * s j' * (π * besselPInt (a * ‖y j - y j'‖) / a ^ 2) ≤
      5 * π / a ^ 2 * ((s j ^ 2 + s j' ^ 2) / 2 * w j j') := by
    intro j j'
    have hP := besselPInt_le_exp_half (by positivity : 0 ≤ a * ‖y j - y j'‖)
    have hss : s j * s j' ≤ (s j ^ 2 + s j' ^ 2) / 2 := by nlinarith [sq_nonneg (s j - s j')]
    have hsj : 0 ≤ s j * s j' := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hw' : Real.exp (-(a * ‖y j - y j'‖ / 2)) = w j j' := by
      simp only [hw, dist_eq_norm]
      ring_nf
    calc s j * s j' * (π * besselPInt (a * ‖y j - y j'‖) / a ^ 2)
        ≤ s j * s j' * (π * (5 * Real.exp (-(a * ‖y j - y j'‖ / 2))) / a ^ 2) := by gcongr
      _ = 5 * π / a ^ 2 * (s j * s j' * w j j') := by rw [hw']; ring
      _ ≤ 5 * π / a ^ 2 * ((s j ^ 2 + s j' ^ 2) / 2 * w j j') := by gcongr
  have hsum : ∑ j, ∑ j', (s j ^ 2 + s j' ^ 2) / 2 * w j j' ≤
      200 * (2 / csep + 4) ^ 2 / a ^ 2 * ∑ j, s j ^ 2 := by
    have e : ∑ j, ∑ j', (s j ^ 2 + s j' ^ 2) / 2 * w j j' =
        (∑ j, s j ^ 2 * ∑ j', w j j' + ∑ j', s j' ^ 2 * ∑ j, w j j') / 2 := by
      have hc : ∑ j', s j' ^ 2 * ∑ j, w j j' = ∑ j, ∑ j', s j' ^ 2 * w j j' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hc]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j' _ => ?_
      ring
    rw [e]
    have h1 : ∑ j, s j ^ 2 * ∑ j', w j j' ≤ ∑ j, s j ^ 2 * (200 * (2 / csep + 4) ^ 2 / a ^ 2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    have h2 : ∑ j', s j' ^ 2 * ∑ j, w j j' ≤ ∑ j', s j' ^ 2 * (200 * (2 / csep + 4) ^ 2 / a ^ 2) :=
      Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left (hrow j') (sq_nonneg _)
    rw [← Finset.sum_mul] at h1 h2
    linarith
  calc ∫ p, ‖extField k y v p‖ ^ 2 ≤ ∫ p, Φ p :=
        integral_mono hint hΦi hpt
    _ = ∑ j, ∑ j', s j * s j' * (π * besselPInt (a * ‖y j - y j'‖) / a ^ 2) := hΦint
    _ ≤ ∑ j, ∑ j', 5 * π / a ^ 2 * ((s j ^ 2 + s j' ^ 2) / 2 * w j j') :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => hterm j j'
    _ = 5 * π / a ^ 2 * ∑ j, ∑ j', (s j ^ 2 + s j' ^ 2) / 2 * w j j' := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ 5 * π / a ^ 2 * (200 * (2 / csep + 4) ^ 2 / a ^ 2 * ∑ j, s j ^ 2) := by gcongr
    _ = 1000 * π * (2 / csep + 4) ^ 2 / a ^ 4 * ∑ j, ‖v j‖ ^ 2 := by
        simp only [hs_def]
        field_simp
        ring

end LTSmallExp.Local.Modes
