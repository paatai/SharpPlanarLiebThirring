import LTFixedRank.Bessel.Bounds
import LTFixedRank.Asymp.Ultra

/-!
# From exponentially small gains to separation `X ≥ c/γ`

Paper, Section 6.5, last paragraph. The top budget `(tinybudget)` and the total `(total)` bound
every marked gain `J(z) = K(z)²` of a pair by `C (1 + B) e^{-b/γ} / h²`, `h = e^{-B}`. The
large-argument lower bound `K(z) ≥ e^{-2} e^{-2z} / 3` then gives `z ≥ c/γ` as soon as
`γ B → 0`.
-/

open Real Filter Topology

noncomputable section

namespace LTFixedRank

/-- `K₀(z)² ≤ K (1 + B) e^{-b/γ} e^{2B}` forces
`4 γ z ≥ b - γ (2B + log(1 + B) + log K + 4 + log 9)`. -/
theorem le_of_besselK0_sq_le {z γ B K b : ℝ} (hz : 0 < z) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hK : 0 < K) (h : besselK0 z ^ 2 ≤ K * (1 + B) * exp (-(b / γ)) * exp (2 * B)) :
    b - γ * (2 * B + log (1 + B) + log K + 4 + log 9) ≤ 4 * γ * z := by
  have h1 := exp_neg_two_mul_le_besselK0 hz
  have h0 : 0 < exp (-2) / 3 * exp (-(2 * z)) := by positivity
  have h2 : (exp (-2) / 3 * exp (-(2 * z))) ^ 2 ≤ K * (1 + B) * exp (-(b / γ)) * exp (2 * B) :=
    (pow_le_pow_left₀ h0.le h1 2).trans h
  have eL : (exp (-2) / 3 * exp (-(2 * z))) ^ 2 = exp (-4 - 4 * z) / 9 := by
    have : exp (-4 - 4 * z) = (exp (-2) * exp (-(2 * z))) ^ 2 := by
      rw [← exp_add, sq, ← exp_add]; ring_nf
    rw [this]; ring
  have eR : K * (1 + B) * exp (-(b / γ)) * exp (2 * B) =
      exp (log K + log (1 + B) + -(b / γ) + 2 * B) := by
    rw [exp_add, exp_add, exp_add, exp_log hK, exp_log (by linarith)]
  rw [eL, eR, div_le_iff₀ (by norm_num : (0 : ℝ) < 9)] at h2
  have e9 : exp (log K + log (1 + B) + -(b / γ) + 2 * B) * 9 =
      exp (log K + log (1 + B) + -(b / γ) + 2 * B + log 9) := by
    rw [exp_add _ (log 9), exp_log (by norm_num)]
  rw [e9, exp_le_exp] at h2
  have hb : γ * (b / γ) = b := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ.le]

/-- Asymptotic form: if `γ → 0`, `γ B → 0` and every gain of a family is at most
`K (1 + B) e^{-b/γ} e^{2B}`, then every argument is eventually at least `b / (8 γ)`. -/
theorem eventually_le_of_besselK0_sq_le {ι : Type*} {γ B : ℕ → ℝ} {S : ℕ → Set ι}
    {z : ℕ → ι → ℝ} {K b : ℝ} (hK : 0 < K) (hb : 0 < b) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) (hB : IsO1 fun n => γ n * B n)
    (hB0 : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ B n)
    (h : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ S n, 0 < z n x ∧
      besselK0 (z n x) ^ 2 ≤ K * (1 + B n) * exp (-(b / γ n)) * exp (2 * B n)) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ S n, b / (8 * γ n) ≤ z n x := by
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = |log K + 4 + log 9| + 1 := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by
    have := abs_nonneg (log K + 4 + log 9); rw [hc₀]; linarith
  have h4c : 0 < 4 * c₀ := by linarith
  have e1 := (isO1_iff.1 hB) (b / 12) (by positivity)
  have e2 : ∀ᶠ n in (𝔘 : Filter ℕ), γ n < b / (4 * c₀) :=
    hγ0 (Iio_mem_nhds (div_pos hb h4c))
  filter_upwards [h, e1, e2, hB0] with n hn h1 h2 h3 x hx
  obtain ⟨hz, hzK⟩ := hn x hx
  have key := le_of_besselK0_sq_le hz (hγ n) h3 hK hzK
  have hlog : log (1 + B n) ≤ B n := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + B n); linarith
  have hγB : γ n * B n < b / 12 := (abs_lt.1 h1).2
  have hc : γ n * (log K + 4 + log 9) ≤ b / 4 := by
    have : log K + 4 + log 9 ≤ c₀ := by rw [hc₀]; linarith [le_abs_self (log K + 4 + log 9)]
    have h4 : γ n * c₀ < b / 4 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    nlinarith [hγ n]
  have hl : γ n * log (1 + B n) ≤ γ n * B n := mul_le_mul_of_nonneg_left hlog (hγ n).le
  rw [div_le_iff₀ (by linarith [hγ n])]
  nlinarith

end LTFixedRank
