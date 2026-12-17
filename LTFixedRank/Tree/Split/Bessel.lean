import LTFixedRank.Bessel.Bounds

/-!
# The Bessel ratio paying the slow shifts

Paper, Section 6.3: "Uniformly for `y ≥ e^{cL}`, `K(y)/K(y/2) ≤ C e^{-y/2}` by the Bessel bounds.
Monotonicity therefore bounds `K(w D_{is}/e)²` by `o(1) K(b_{s,G'} D_{is})²`."
-/

open Real

namespace LTFixedRank

/-- `K(y) ≤ 36 e² e^{-y/2} K(y/2)` for `y ≥ 2`. -/
theorem besselK0_le_exp_mul_half {y : ℝ} (hy : 2 ≤ y) :
    besselK0 y ≤ 36 * exp 2 * exp (-(y / 2)) * besselK0 (y / 2) := by
  have hy0 : 0 < y := by linarith
  have hy2 : 0 < y / 2 := by linarith
  have hup := besselK0_le_exp_ell hy0
  have hlo := exp_ell_le_besselK0 hy2
  rw [ell_of_one_le (by linarith)] at hup
  rw [ell_of_one_le (by linarith)] at hlo
  have hs1 : 0 < √(1 + y / 2) := sqrt_pos.2 (by linarith)
  have hs2 : √(1 + y / 2) ≤ √(1 + y) := sqrt_le_sqrt (by linarith)
  have he : exp (-y) = exp (-(y / 2)) * exp (-(y / 2)) := by rw [← exp_add]; ring_nf
  have h2 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  have hE : 0 < exp (-(y / 2)) := exp_pos _
  calc besselK0 y ≤ 12 * (exp (-y) * 1 / √(1 + y)) := hup
    _ ≤ 12 * (exp (-y) / √(1 + y / 2)) := by
        rw [mul_one]
        gcongr
    _ = 36 * exp 2 * exp (-(y / 2)) * (exp (-2) / 3 * (exp (-(y / 2)) * 1 / √(1 + y / 2))) := by
        rw [he]
        field_simp
        linear_combination (-36 : ℝ) * h2
    _ ≤ 36 * exp 2 * exp (-(y / 2)) * besselK0 (y / 2) := by gcongr

/-- `K(y)² ≤ (36 e²)² e^{-y} K(z)²` for `y ≥ 2` and `0 < z ≤ y / 2`. -/
theorem besselK0_sq_le_of_le_half {y z : ℝ} (hy : 2 ≤ y) (hz : 0 < z) (hzy : z ≤ y / 2) :
    besselK0 y ^ 2 ≤ (36 * exp 2) ^ 2 * exp (-y) * besselK0 z ^ 2 := by
  have h1 := besselK0_le_exp_mul_half hy
  have hmono : besselK0 (y / 2) ≤ besselK0 z :=
    besselK0_antitoneOn hz (show (0 : ℝ) < y / 2 by linarith) hzy
  have hK0 : 0 ≤ besselK0 y := (besselK0_pos (by linarith)).le
  have hK2 : 0 ≤ besselK0 (y / 2) := (besselK0_pos (by linarith)).le
  have h2 : besselK0 y ≤ 36 * exp 2 * exp (-(y / 2)) * besselK0 z :=
    h1.trans (by gcongr)
  have he : exp (-y) = exp (-(y / 2)) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  rw [he]
  calc besselK0 y ^ 2 ≤ (36 * exp 2 * exp (-(y / 2)) * besselK0 z) ^ 2 := by gcongr
    _ = (36 * exp 2) ^ 2 * exp (-(y / 2)) ^ 2 * besselK0 z ^ 2 := by ring

end LTFixedRank
