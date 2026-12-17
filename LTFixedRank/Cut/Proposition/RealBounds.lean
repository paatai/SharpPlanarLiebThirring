import LTFixedRank.Cut.Proposition.Asymp

/-!
# Real-variable bounds for Proposition `cut`

The explicit bounds of `Shells.lean` and `Bounds.lean`, evaluated at `ρ = 2e^{θT}`,
`δ = εγ/c₁`, `α = (C₁+C₂)(γ/c₁) e^{-2γT}`, `β = C₂ γ/c₁`, are put in the two-regime form
`γ · ε₁ φ(x)` and `γ · (ε₂ + ψ(x))` with `x = γT`, `φ` increasing and `ψ → 0` at infinity.
-/

open Filter Topology

namespace LTFixedRank.Cut

variable {γ T θ ε c₁ K : ℝ}

lemma rpow_inv_mul_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 0 ≤ K) :
    (K * γ) ^ (1 / (1 + γ)) ≤ K ^ (1 / (1 + γ)) * (Real.exp 1 * γ) := by
  rw [Real.mul_rpow hK hγ.le]
  exact mul_le_mul_of_nonneg_left (rpow_inv_one_add_le hγ hγ1) (by positivity)

lemma exp_rpow' (y t : ℝ) : Real.exp y ^ t = Real.exp (y * t) := (Real.exp_mul y t).symm

lemma two_exp_rpow_le (hγ : 0 < γ) :
    (2 * Real.exp (θ * T)) ^ (2 * γ / (1 + γ)) ≤ 4 * Real.exp (2 * θ * (γ * T) / (1 + γ)) := by
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, exp_rpow']
  have h1 : (2 : ℝ) ^ (2 * γ / (1 + γ)) ≤ 2 ^ (2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have : θ * T * (2 * γ / (1 + γ)) = 2 * θ * (γ * T) / (1 + γ) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (h1.trans h2.le) (Real.exp_pos _).le

/-- Crude (zadd) bound, regime of bounded `γT`. -/
lemma zadd_crude_real (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hT : 0 ≤ T)
    (hε : 0 ≤ ε) (hc₁ : 0 < c₁) :
    (1 + γ * Real.log (2 + 2 * Real.exp (θ * T))) ^ 2 *
        ((ε * γ / c₁) ^ (1 / (1 + γ)) * (4 * (2 * Real.exp (θ * T)) ^ 2) ^ (γ / (1 + γ))) ≤
      γ * ((16 * Real.exp 1 * (ε / c₁) ^ (1 / (1 + γ))) *
        ((3 + γ * T) ^ 2 * Real.exp (2 * (γ * T)))) := by
  have hE := Real.one_le_exp (mul_nonneg hθ hT)
  have hlog : 0 ≤ Real.log (2 + 2 * Real.exp (θ * T)) := Real.log_nonneg (by linarith)
  have h1 : 1 + γ * Real.log (2 + 2 * Real.exp (θ * T)) ≤ 3 + γ * T := by
    have h4 : 2 + 2 * Real.exp (θ * T) ≤ 4 * Real.exp (θ * T) := by linarith
    have hl : Real.log (2 + 2 * Real.exp (θ * T)) ≤ Real.log 4 + θ * T := by
      calc Real.log (2 + 2 * Real.exp (θ * T)) ≤ Real.log (4 * Real.exp (θ * T)) :=
            Real.log_le_log (by linarith) h4
        _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hl4 : Real.log 4 ≤ 2 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have : θ * T ≤ T := by nlinarith
    have : γ * Real.log (2 + 2 * Real.exp (θ * T)) ≤ γ * (2 + T) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ.le
    nlinarith
  have h1' : 0 ≤ 1 + γ * Real.log (2 + 2 * Real.exp (θ * T)) := by positivity
  have h2 : (ε * γ / c₁) ^ (1 / (1 + γ)) ≤ (ε / c₁) ^ (1 / (1 + γ)) * (Real.exp 1 * γ) := by
    rw [show ε * γ / c₁ = ε / c₁ * γ by ring]
    exact rpow_inv_mul_le hγ hγ1 (by positivity)
  have h3 : (4 * (2 * Real.exp (θ * T)) ^ 2) ^ (γ / (1 + γ)) ≤ 16 * Real.exp (2 * (γ * T)) := by
    rw [show 4 * (2 * Real.exp (θ * T)) ^ 2 = 16 * Real.exp (θ * T) ^ 2 by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_nat_mul, exp_rpow']
    have hg : γ / (1 + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h16 : (16 : ℝ) ^ (γ / (1 + γ)) ≤ 16 := Real.rpow_le_self_of_one_le (by norm_num) hg
    have he : Real.exp ((2 : ℕ) * (θ * T) * (γ / (1 + γ))) ≤ Real.exp (2 * (γ * T)) := by
      apply Real.exp_le_exp.2
      push_cast
      have : θ * T * (γ / (1 + γ)) ≤ γ * T := by
        calc θ * T * (γ / (1 + γ)) ≤ 1 * T * γ := by
              gcongr
              exact div_le_self hγ.le (by linarith)
          _ = γ * T := by ring
      linarith
    exact mul_le_mul h16 he (Real.exp_pos _).le (by norm_num)
  have hA : 0 ≤ (ε / c₁) ^ (1 / (1 + γ)) := by positivity
  calc (1 + γ * Real.log (2 + 2 * Real.exp (θ * T))) ^ 2 *
        ((ε * γ / c₁) ^ (1 / (1 + γ)) * (4 * (2 * Real.exp (θ * T)) ^ 2) ^ (γ / (1 + γ)))
      ≤ (3 + γ * T) ^ 2 * (((ε / c₁) ^ (1 / (1 + γ)) * (Real.exp 1 * γ)) *
          (16 * Real.exp (2 * (γ * T)))) := by
        gcongr
    _ = _ := by ring

/-- Shell (zadd) bound, regime of large `γT`. -/
lemma zadd_shell_real (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hT : 0 ≤ T)
    (hε : 0 ≤ ε) (hc₁ : 0 < c₁) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    64 * Real.exp 2 * (ε * γ / c₁) ^ (1 / (1 + γ)) +
        (γ * Real.log (2 * Real.exp (θ * T)) + 1) * (γ * Real.log (2 * Real.exp (θ * T)) + 4) ^ 2 *
          (4 * Real.exp (2 * (γ * Real.log (2 * Real.exp (θ * T)) + 1) / (1 + γ))) *
          ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / (1 + γ)) +
        200 * Real.exp 6 * (C₂ * (γ / c₁)) ^ (1 / (1 + γ)) *
          Real.exp (-(Real.exp (1 / γ) / 16)) ≤
      γ * ((64 * Real.exp 3 * (ε / c₁) ^ (1 / (1 + γ)) +
          200 * Real.exp 7 * max 1 (C₂ / c₁) * Real.exp (-(Real.exp (1 / γ) / 16))) +
        4 * Real.exp 5 * max 1 ((C₁ + C₂) / c₁) *
          ((5 + γ * T) ^ 3 * Real.exp (-((1 - θ) * (γ * T))))) := by
  set p := 1 + γ
  set x := γ * T
  have hx : 0 ≤ x := mul_nonneg hγ.le hT
  have hp1 : 1 ≤ p := by simp only [p]; linarith
  have hp2 : p ≤ 2 := by simp only [p]; linarith
  have hp0 : 0 < p := by linarith
  -- first term
  have t1 : 64 * Real.exp 2 * (ε * γ / c₁) ^ (1 / p) ≤
      γ * (64 * Real.exp 3 * (ε / c₁) ^ (1 / p)) := by
    have := rpow_inv_mul_le hγ hγ1 (show 0 ≤ ε / c₁ by positivity)
    rw [show ε * γ / c₁ = ε / c₁ * γ by ring]
    have he : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he]
    have : 0 ≤ Real.exp 2 := (Real.exp_pos _).le
    nlinarith
  -- tail term
  have t3 : 200 * Real.exp 6 * (C₂ * (γ / c₁)) ^ (1 / p) * Real.exp (-(Real.exp (1 / γ) / 16)) ≤
      γ * (200 * Real.exp 7 * max 1 (C₂ / c₁) * Real.exp (-(Real.exp (1 / γ) / 16))) := by
    have h := rpow_inv_mul_le hγ hγ1 (show 0 ≤ C₂ / c₁ by positivity)
    have hK := rpow_inv_le_max_one (show 0 ≤ C₂ / c₁ by positivity) hp1
    rw [show C₂ * (γ / c₁) = C₂ / c₁ * γ by ring]
    have he : Real.exp 7 = Real.exp 6 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hb : (C₂ / c₁ * γ) ^ (1 / p) ≤ max 1 (C₂ / c₁) * (Real.exp 1 * γ) :=
      h.trans (mul_le_mul_of_nonneg_right hK (by positivity))
    have hE := Real.exp_pos (-(Real.exp (1 / γ) / 16))
    rw [he]
    calc 200 * Real.exp 6 * (C₂ / c₁ * γ) ^ (1 / p) * Real.exp (-(Real.exp (1 / γ) / 16))
        ≤ 200 * Real.exp 6 * (max 1 (C₂ / c₁) * (Real.exp 1 * γ)) *
            Real.exp (-(Real.exp (1 / γ) / 16)) := by gcongr
      _ = _ := by ring
  -- middle term
  set N := γ * Real.log (2 * Real.exp (θ * T))
  have hN : N = γ * Real.log 2 + θ * x := by
    simp only [N, x]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hNx : N ≤ 1 + x := by
    rw [hN]
    have : γ * Real.log 2 ≤ 1 := by nlinarith
    have : θ * x ≤ x := by nlinarith
    linarith
  have m1 : (N + 1) * (N + 4) ^ 2 ≤ (5 + x) ^ 3 := by
    have h1 : N + 1 ≤ 5 + x := by linarith
    have h2 : N + 4 ≤ 5 + x := by linarith
    have : (N + 4) ^ 2 ≤ (5 + x) ^ 2 := by nlinarith
    calc (N + 1) * (N + 4) ^ 2 ≤ (5 + x) * (5 + x) ^ 2 := by gcongr
      _ = (5 + x) ^ 3 := by ring
  have m2 : Real.exp (2 * (N + 1) / p) ≤ Real.exp 4 * Real.exp (2 * θ * x / p) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hN]
    have h1 : 2 * (γ * Real.log 2 + θ * x + 1) / p = 2 * (γ * Real.log 2 + 1) / p +
        2 * θ * x / p := by ring
    rw [h1]
    have : 2 * (γ * Real.log 2 + 1) / p ≤ 4 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  have m3 : ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / p) ≤
      max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) * Real.exp (-(2 * x) / p) := by
    rw [show (C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T) =
      ((C₁ + C₂) / c₁ * γ) * Real.exp (-(2 * γ) * T) by ring,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, exp_rpow']
    have h := rpow_inv_mul_le hγ hγ1 (show 0 ≤ (C₁ + C₂) / c₁ by positivity)
    have hK := rpow_inv_le_max_one (show 0 ≤ (C₁ + C₂) / c₁ by positivity) hp1
    have hb : ((C₁ + C₂) / c₁ * γ) ^ (1 / p) ≤ max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) :=
      h.trans (mul_le_mul_of_nonneg_right hK (by positivity))
    have : -(2 * γ) * T * (1 / p) = -(2 * x) / p := by simp only [x]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have m4 : Real.exp (2 * θ * x / p) * Real.exp (-(2 * x) / p) ≤ Real.exp (-((1 - θ) * x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 2 * θ * x / p + -(2 * x) / p = -(2 * ((1 - θ) * x)) / p := by ring
    rw [this, neg_div, neg_le_neg_iff, le_div_iff₀ hp0]
    have : 0 ≤ (1 - θ) * x := mul_nonneg (by linarith) hx
    nlinarith
  have t2 : (N + 1) * (N + 4) ^ 2 * (4 * Real.exp (2 * (N + 1) / p)) *
      ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / p) ≤
      γ * (4 * Real.exp 5 * max 1 ((C₁ + C₂) / c₁) * ((5 + x) ^ 3 * Real.exp (-((1 - θ) * x)))) := by
    have hM : 0 ≤ max 1 ((C₁ + C₂) / c₁) := le_trans zero_le_one (le_max_left _ _)
    have he5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    calc (N + 1) * (N + 4) ^ 2 * (4 * Real.exp (2 * (N + 1) / p)) *
          ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / p)
        ≤ (5 + x) ^ 3 * (4 * (Real.exp 4 * Real.exp (2 * θ * x / p))) *
            (max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) * Real.exp (-(2 * x) / p)) := by
          gcongr
      _ = γ * (4 * (Real.exp 4 * Real.exp 1) * max 1 ((C₁ + C₂) / c₁) * ((5 + x) ^ 3 *
            (Real.exp (2 * θ * x / p) * Real.exp (-(2 * x) / p)))) := by ring
      _ ≤ γ * (4 * (Real.exp 4 * Real.exp 1) * max 1 ((C₁ + C₂) / c₁) * ((5 + x) ^ 3 *
            Real.exp (-((1 - θ) * x)))) := by gcongr
      _ = _ := by rw [he5]
  have := add_le_add (add_le_add t1 t2) t3
  calc _ ≤ _ := this
    _ = _ := by ring

/-- (wf) bound from (smalladd), regime of bounded `γT`. -/
lemma wf_small_real (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ1 : θ ≤ 1) (hT : 0 ≤ T)
    (hε : 0 ≤ ε) (hc₁ : 0 < c₁) :
    T * (2 * Real.exp (θ * T)) ^ (2 * γ / (1 + γ)) * (ε * γ / c₁) ^ (1 / (1 + γ)) ≤
      (4 * Real.exp 1 * (ε / c₁) ^ (1 / (1 + γ))) * ((γ * T) * Real.exp (2 * (γ * T))) := by
  have h1 := two_exp_rpow_le (θ := θ) (T := T) hγ
  have h2 : (ε * γ / c₁) ^ (1 / (1 + γ)) ≤ (ε / c₁) ^ (1 / (1 + γ)) * (Real.exp 1 * γ) := by
    rw [show ε * γ / c₁ = ε / c₁ * γ by ring]
    exact rpow_inv_mul_le hγ hγ1 (by positivity)
  have h3 : Real.exp (2 * θ * (γ * T) / (1 + γ)) ≤ Real.exp (2 * (γ * T)) := by
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ γ * T := mul_nonneg hγ.le hT
    nlinarith
  calc T * (2 * Real.exp (θ * T)) ^ (2 * γ / (1 + γ)) * (ε * γ / c₁) ^ (1 / (1 + γ))
      ≤ T * (4 * Real.exp (2 * (γ * T))) * ((ε / c₁) ^ (1 / (1 + γ)) * (Real.exp 1 * γ)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

/-- (wf) bound from (farprice), regime of large `γT`. -/
lemma wf_far_real (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ1 : θ < 1) (hT : 0 ≤ T)
    (hc₁ : 0 < c₁) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    T * (2 * Real.exp (θ * T)) ^ (2 * γ / (1 + γ)) *
        ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / (1 + γ)) ≤
      4 * Real.exp 1 * max 1 ((C₁ + C₂) / c₁) * ((γ * T) * Real.exp (-((1 - θ) * (γ * T)))) := by
  set x := γ * T
  have hx : 0 ≤ x := mul_nonneg hγ.le hT
  have hp0 : 0 < 1 + γ := by linarith
  have h1 := two_exp_rpow_le (θ := θ) (T := T) hγ
  have m3 : ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / (1 + γ)) ≤
      max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) * Real.exp (-(2 * x) / (1 + γ)) := by
    rw [show (C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T) =
      ((C₁ + C₂) / c₁ * γ) * Real.exp (-(2 * γ) * T) by ring,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, exp_rpow']
    have h := rpow_inv_mul_le hγ hγ1 (show 0 ≤ (C₁ + C₂) / c₁ by positivity)
    have hK := rpow_inv_le_max_one (show 0 ≤ (C₁ + C₂) / c₁ by positivity)
      (show 1 ≤ 1 + γ by linarith)
    have hb : ((C₁ + C₂) / c₁ * γ) ^ (1 / (1 + γ)) ≤
        max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) :=
      h.trans (mul_le_mul_of_nonneg_right hK (by positivity))
    have : -(2 * γ) * T * (1 / (1 + γ)) = -(2 * x) / (1 + γ) := by simp only [x]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have m4 : Real.exp (2 * θ * x / (1 + γ)) * Real.exp (-(2 * x) / (1 + γ)) ≤
      Real.exp (-((1 - θ) * x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 2 * θ * x / (1 + γ) + -(2 * x) / (1 + γ) = -(2 * ((1 - θ) * x)) / (1 + γ) := by ring
    rw [this, neg_div, neg_le_neg_iff, le_div_iff₀ hp0]
    have : 0 ≤ (1 - θ) * x := mul_nonneg (by linarith) hx
    nlinarith
  have hM : 0 ≤ max 1 ((C₁ + C₂) / c₁) := le_trans zero_le_one (le_max_left _ _)
  calc T * (2 * Real.exp (θ * T)) ^ (2 * γ / (1 + γ)) *
        ((C₁ + C₂) * (γ / c₁) * Real.exp (-(2 * γ) * T)) ^ (1 / (1 + γ))
      ≤ T * (4 * Real.exp (2 * θ * x / (1 + γ))) *
          (max 1 ((C₁ + C₂) / c₁) * (Real.exp 1 * γ) * Real.exp (-(2 * x) / (1 + γ))) := by
        gcongr
    _ = 4 * Real.exp 1 * max 1 ((C₁ + C₂) / c₁) * ((γ * T) *
          (Real.exp (2 * θ * x / (1 + γ)) * Real.exp (-(2 * x) / (1 + γ)))) := by
        simp only [x]; ring
    _ ≤ _ := by gcongr

end LTFixedRank.Cut
