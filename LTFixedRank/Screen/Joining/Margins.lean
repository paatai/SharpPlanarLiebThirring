import LTFixedRank.Bessel.Bounds
import LTFixedRank.Asymp.Ultra

/-!
# Consequences of the margins

* `le_four_exp_of_le_besselK0`: `c ≤ K(a)`, `c ≥ log 2` give `a ≤ 4 e^{-c}` (radii shrink as the
  depths grow, through `B_i ≥ δ τ_i`);
* `le_mul_exp_of_le_sub`: `c ≤ K(a) - K(d)`, `c ≥ 0` give `a ≤ d e^{-c}` (radius against
  separation, through `B_i - K_ij ≥ δ τ_i`);
* `eventually_depth`: for depths `τ_i → ∞` along `𝔘`, eventually every `τ_i` is large and
  `τ_i e^{-δ τ_i}`, `e^{-δ τ_i}` are small.
-/

open Real Filter Topology

noncomputable section

namespace LTFixedRank

theorem le_four_exp_of_le_besselK0 {a c : ℝ} (ha : 0 < a) (hc : Real.log 2 ≤ c)
    (h : c ≤ besselK0 a) : a ≤ 4 * exp (-c) := by
  have h1 := besselK0_le_log ha
  have h2 : exp c ≤ 1 + 2 / a := by
    rw [← exp_log (show 0 < 1 + 2 / a by positivity)]
    exact exp_le_exp.2 (h.trans h1)
  have h3 : 2 ≤ exp c := by
    calc (2 : ℝ) = exp (Real.log 2) := (exp_log (by norm_num)).symm
      _ ≤ exp c := exp_le_exp.2 hc
  have h4 : exp c / 2 ≤ 2 / a := by linarith
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos c)]
  rw [div_le_div_iff₀ (by norm_num) ha] at h4
  linarith

theorem le_mul_exp_of_le_sub {a d c : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ c)
    (h : c ≤ besselK0 a - besselK0 d) : a ≤ d * exp (-c) := by
  have had : a ≤ d := by
    by_contra hlt
    push Not at hlt
    have := besselK0_strictAntiOn hd ha hlt
    linarith
  have h1 := abs_besselK0_sub_le ha hd
  have h2 : besselK0 a - besselK0 d ≤ Real.log d - Real.log a := by
    have e : |Real.log a - Real.log d| = Real.log d - Real.log a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log ha had))]
    linarith [le_abs_self (besselK0 a - besselK0 d)]
  have h3 : c ≤ Real.log (d / a) := by rw [Real.log_div hd.ne' ha.ne']; linarith
  have h4 : exp c ≤ d / a := by
    rw [← exp_log (div_pos hd ha)]; exact exp_le_exp.2 h3
  rw [le_div_iff₀ ha] at h4
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos c)]
  linarith

lemma tendsto_mul_exp_neg_mul {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => t * exp (-(δ * t))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hδ)
  have h2 := h.const_mul δ⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

/-- Large depths along `𝔘`. -/
theorem eventually_depth {m : ℕ} {τ : ℕ → Fin m → ℝ}
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop) {δ : ℝ} (hδ : 0 < δ)
    {L σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 1 ≤ τ n i ∧ L ≤ δ * τ n i ∧
      τ n i * exp (-(δ * τ n i)) ≤ σ ∧ exp (-(δ * τ n i)) ≤ σ := by
  rw [eventually_all]
  intro i
  have h1 : ∀ᶠ n in (𝔘 : Filter ℕ), 1 ≤ τ n i := (hτ i).eventually_ge_atTop 1
  have h2 : ∀ᶠ n in (𝔘 : Filter ℕ), L / δ ≤ τ n i := (hτ i).eventually_ge_atTop _
  have h3 : ∀ᶠ n in (𝔘 : Filter ℕ), τ n i * exp (-(δ * τ n i)) ≤ σ :=
    ((tendsto_mul_exp_neg_mul hδ).comp (hτ i)).eventually (ge_mem_nhds hσ)
  have h4 : ∀ᶠ n in (𝔘 : Filter ℕ), exp (-(δ * τ n i)) ≤ σ := by
    have : Tendsto (fun t => exp (-(δ * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    exact (this.comp (hτ i)).eventually (ge_mem_nhds hσ)
  filter_upwards [h1, h2, h3, h4] with n a b c d
  refine ⟨a, ?_, c, d⟩
  rw [div_le_iff₀ hδ] at b; linarith

end LTFixedRank
