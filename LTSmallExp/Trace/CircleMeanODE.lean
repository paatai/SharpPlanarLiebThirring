import LTSmallExp.Trace.Bessel

/-!
# Uniqueness for the radial equation `r m'' + m' = k² r m`

If `m` is twice differentiable on `[0, R)` and `r m'' + m' = k² r m` on `(0, R)`, then
`m(r) = I₀(kr) m(0)` for `0 ≤ r < R`. With `ι(r) = I₀(kr)`, which solves the same equation
(`(r ι')' = k (kr I₁(kr))' = k² r ι`), the Wronskian `W = m (r ι') - (r m') ι` has `W' = 0` on
`(0, R)` and `W(0) = 0`, so `W = 0`; then `(m/ι)' = -W/(r ι²) = 0` and `m/ι` is constant.
-/

noncomputable section

namespace LTSmallExp.Trace.CircleMean

open Real Set

theorem hasDerivAt_besselI0_mul (k r : ℝ) :
    HasDerivAt (fun r => besselI0 (k * r)) (besselI1 (k * r) * k) r :=
  (hasDerivAt_besselI0 (k * r)).comp r (by simpa using (hasDerivAt_id' r).const_mul k)

theorem hasDerivAt_mul_besselI1_mul (k r : ℝ) :
    HasDerivAt (fun r => k * r * besselI1 (k * r)) (k * r * besselI0 (k * r) * k) r :=
  (hasDerivAt_mul_besselI1 (k * r)).comp r (by simpa using (hasDerivAt_id' r).const_mul k)

/-- A function on `[0, R)` vanishing at `0` whose derivative vanishes on `(0, R)` is zero on
`[0, R)`. -/
theorem eq_zero_of_hasDerivAt_of_eq_zero {W W' : ℝ → ℝ} {R : ℝ}
    (hW : ∀ r ∈ Ico 0 R, HasDerivAt W (W' r) r) (hW' : ∀ r ∈ Ioo 0 R, W' r = 0) (hW0 : W 0 = 0) :
    ∀ r ∈ Ico 0 R, W r = 0 := by
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, hW0]
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope W W' h
    (fun x hx => (hW x ⟨hx.1, hx.2.trans_lt hr.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => hW x ⟨hx.1.le, hx.2.trans hr.2⟩)
  rw [hW' c ⟨hc.1, hc.2.trans hr.2⟩, eq_comm, div_eq_zero_iff, hW0, sub_zero, sub_zero] at hc'
  exact hc'.resolve_right h.ne'

/-- Uniqueness for `r m'' + m' = k² r m`: a solution which is twice differentiable on `[0, R)`
is `I₀(kr) m(0)`. -/
theorem eq_besselI0_mul_of_radial_ode {m m₁ m₂ : ℝ → ℝ} {k R ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hm : ∀ r ∈ Ico 0 R, HasDerivAt m (m₁ r) r)
    (hm₁ : ∀ r ∈ Ico 0 R, HasDerivAt m₁ (m₂ r) r)
    (hode : ∀ r ∈ Ioo 0 R, r * m₂ r + m₁ r = k ^ 2 * r * m r) :
    m ρ = besselI0 (k * ρ) * m 0 := by
  have hW : ∀ r ∈ Ico 0 R, HasDerivAt
      (fun r => m r * (k * r * besselI1 (k * r)) - r * m₁ r * besselI0 (k * r))
      (besselI0 (k * r) * (k ^ 2 * r * m r - m₁ r - r * m₂ r)) r := by
    intro r hr
    have h := ((hm r hr).mul (hasDerivAt_mul_besselI1_mul k r)).sub
      (((hasDerivAt_id' r).mul (hm₁ r hr)).mul (hasDerivAt_besselI0_mul k r))
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  have hW0 := eq_zero_of_hasDerivAt_of_eq_zero hW
    (fun r hr => by rw [show k ^ 2 * r * m r - m₁ r - r * m₂ r = 0 by linarith [hode r hr],
      mul_zero])
    (by simp)
  have hQ : ∀ r ∈ Ico 0 R, HasDerivAt (fun r => m r / besselI0 (k * r))
      ((m₁ r * besselI0 (k * r) - m r * (besselI1 (k * r) * k)) / besselI0 (k * r) ^ 2) r :=
    fun r hr => (hm r hr).div (hasDerivAt_besselI0_mul k r) (besselI0_pos _).ne'
  have hQ' : ∀ r ∈ Ioo 0 R,
      (m₁ r * besselI0 (k * r) - m r * (besselI1 (k * r) * k)) / besselI0 (k * r) ^ 2 = 0 := by
    intro r hr
    have hw := hW0 r ⟨hr.1.le, hr.2⟩
    have h : r * (m₁ r * besselI0 (k * r) - m r * (besselI1 (k * r) * k)) = 0 := by
      linear_combination (-1 : ℝ) * hw
    rw [(mul_eq_zero.1 h).resolve_left hr.1.ne', zero_div]
  have hQ0 := eq_zero_of_hasDerivAt_of_eq_zero (W := fun r => m r / besselI0 (k * r) - m 0)
    (fun r hr => (hQ r hr).sub_const (m 0)) hQ' (by simp [besselI0_zero]) ρ ⟨hρ, hρR⟩
  rw [sub_eq_zero, div_eq_iff (besselI0_pos _).ne'] at hQ0
  rw [hQ0, mul_comm]

end LTSmallExp.Trace.CircleMean
