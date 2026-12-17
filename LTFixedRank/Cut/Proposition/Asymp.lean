import Mathlib

/-!
# Asymptotic helpers for the cut proposition

Statements are along an arbitrary filter `l` (later instantiated with the hyperfilter).

* `tendsto_zero_of_le_min`: the paper splits "`γ T_i` bounded" from "`γ T_i → ∞`". Along any
  filter it suffices that `F ≤ min(ε φ(x), ε' + ψ(x))` with `ε, ε' → 0`, `φ` monotone and
  `ψ → 0` at infinity, so no case split (and no subsequence) is needed.
* Eventual size conditions as `γ → 0⁺` with `γ T ≥ c > 0`.
* Elementary bounds on `p`-th roots, `p = 1 + γ ∈ [1, 2]`.
-/

open Filter Topology

namespace LTFixedRank.Cut

/-- Two-regime squeeze. -/
theorem tendsto_zero_of_le_min {ι : Type*} {l : Filter ι} {F ε ε' x : ι → ℝ} {φ ψ : ℝ → ℝ}
    (hF0 : ∀ᶠ n in l, 0 ≤ F n) (hε0 : ∀ᶠ n in l, 0 ≤ ε n)
    (hε : Tendsto ε l (𝓝 0)) (hε' : Tendsto ε' l (𝓝 0))
    (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (hψ : Tendsto ψ atTop (𝓝 0))
    (hx0 : ∀ᶠ n in l, 0 ≤ x n)
    (h1 : ∀ᶠ n in l, F n ≤ ε n * φ (x n)) (h2 : ∀ᶠ n in l, F n ≤ ε' n + ψ (x n)) :
    Tendsto F l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_nhds.1 hψ (η / 2) (by linarith)).exists_forall_of_atTop
  set X := max X₀ 0
  have hX : ∀ b, X ≤ b → dist (ψ b) 0 < η / 2 := fun b hb => hX₀ b ((le_max_left _ _).trans hb)
  have hφX : 0 ≤ |φ X| := abs_nonneg _
  have e1 : ∀ᶠ n in l, ε n * |φ X| < η := by
    have : Tendsto (fun n => ε n * |φ X|) l (𝓝 0) := by simpa using hε.mul_const |φ X|
    exact (this.eventually (gt_mem_nhds hη))
  have e2 : ∀ᶠ n in l, ε' n < η / 2 := hε'.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hF0, hε0, e1, e2, h1, h2, hx0] with n hF0 hε0 e1 e2 h1 h2 hx0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF0]
  rcases le_or_gt (x n) X with hx | hx
  · calc F n ≤ ε n * φ (x n) := h1
      _ ≤ ε n * |φ X| :=
        mul_le_mul_of_nonneg_left ((hφ _ _ hx0 hx).trans (le_abs_self _)) hε0
      _ < η := e1
  · have := hX (x n) hx.le
    rw [Real.dist_eq, sub_zero] at this
    have := (le_abs_self (ψ (x n))).trans_lt this
    linarith

/-- `u^k ≤ b e^{a u}` eventually as `u → ∞` (`a, b > 0`). -/
lemma eventually_pow_le_exp {ι : Type*} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l atTop)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n in l, u n ^ k ≤ b * Real.exp (a * u n) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (hu.const_mul_atTop ha)
  have hev := h.eventually (gt_mem_nhds (show (0 : ℝ) < a ^ k * b by positivity))
  filter_upwards [hev, hu.eventually_ge_atTop 0] with n hn hu0
  simp only [Function.comp] at hn
  rw [mul_pow, mul_assoc] at hn
  have he := Real.exp_pos (a * u n)
  have : u n ^ k * Real.exp (-(a * u n)) < b := by
    have := (mul_lt_mul_iff_of_pos_left (pow_pos ha k)).1 hn
    exact this
  rw [Real.exp_neg] at this
  have := (mul_inv_lt_iff₀ he).1 this
  linarith

/-- `x^{1/p} ≤ max 1 x` for `x ≥ 0`, `p ≥ 1`. -/
lemma rpow_inv_le_max_one {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : x ^ (1 / p) ≤ max 1 x := by
  have h1 : 0 ≤ 1 / p := by positivity
  have h2 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h h1).trans (le_max_left _ _)
  · exact (Real.rpow_le_self_of_one_le h.le h2).trans (le_max_right _ _)

/-- `γ^{1/(1+γ)} ≤ e γ` for `0 < γ ≤ 1`. -/
lemma rpow_inv_one_add_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (1 / (1 + γ)) ≤ Real.exp 1 * γ := by
  have e : γ ^ (1 / (1 + γ)) = γ * γ ^ (-(γ / (1 + γ))) := by
    have : 1 / (1 + γ) = 1 + -(γ / (1 + γ)) := by
      have : 0 < 1 + γ := by linarith
      field_simp; ring
    rw [this, Real.rpow_add hγ, Real.rpow_one]
  rw [e, mul_comm (Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ?_ hγ.le
  rw [Real.rpow_def_of_pos hγ]
  apply Real.exp_le_exp.2
  have hl : Real.log γ ≤ 0 := Real.log_nonpos hγ.le hγ1
  have hl' : -Real.log γ ≤ γ⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.2 hγ)
  have hfrac : γ / (1 + γ) ≤ γ := div_le_self hγ.le (by linarith)
  have : Real.log γ * -(γ / (1 + γ)) = (γ / (1 + γ)) * (-Real.log γ) := by ring
  rw [this]
  calc γ / (1 + γ) * -Real.log γ ≤ γ * -Real.log γ :=
        mul_le_mul_of_nonneg_right hfrac (by linarith)
    _ ≤ γ * (γ⁻¹ - 1) := mul_le_mul_of_nonneg_left hl' hγ.le
    _ ≤ 1 := by rw [mul_sub, mul_inv_cancel₀ hγ.ne']; linarith

/-- If `ε → 0`, `ε ≥ 0` and `p n ∈ [1, 2]`, then `ε^{1/p} → 0`. -/
lemma tendsto_rpow_inv_zero {ι : Type*} {l : Filter ι} {ε p : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hε0 : ∀ᶠ n in l, 0 ≤ ε n) (hp1 : ∀ᶠ n in l, 1 ≤ p n) (hp2 : ∀ᶠ n in l, p n ≤ 2) :
    Tendsto (fun n => ε n ^ (1 / p n)) l (𝓝 0) := by
  have hs : Tendsto (fun n => ε n ^ (1 / (2 : ℝ))) l (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp hε
    simpa [Function.comp_def, Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)] using this
  have hle1 : ∀ᶠ n in l, ε n ≤ 1 := hε.eventually (ge_mem_nhds (by norm_num))
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [hε0] with n h; positivity
  · filter_upwards [hε0, hp1, hp2, hle1] with n h0 h1 h2 h3
    exact Real.rpow_le_rpow_of_exponent_ge' h0 h3 (by norm_num)
      (one_div_le_one_div_of_le (by linarith) h2)

/-- `(b + x)^k e^{-a x} → 0` as `x → ∞`, for `a > 0`. -/
lemma tendsto_poly_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => (b + x) ^ k * Real.exp (-(a * x))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_atTop_add_const_left atTop b tendsto_id).const_mul_atTop ha)
  have h' : Tendsto (fun x => (a * (b + x)) ^ k * Real.exp (-(a * (b + x))) / a ^ k *
      Real.exp (a * b)) atTop (𝓝 0) := by
    simpa using (h.div_const (a ^ k)).mul_const (Real.exp (a * b))
  refine h'.congr fun x => ?_
  have hak : a ^ k ≠ 0 := pow_ne_zero _ ha.ne'
  rw [mul_pow, mul_comm (a ^ k), mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hak]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

end LTFixedRank.Cut
