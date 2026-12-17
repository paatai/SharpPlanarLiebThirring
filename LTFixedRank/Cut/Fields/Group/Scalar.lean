import LTFixedRank.Basic.Exponents
import Mathlib

/-!
# The scalar constant in the mass decay (i)

`(p L/γ) (J t_a/L)^{1/p} (32π)^{1/Q} (Qκ)^{-2/Q} ≤ 6 K J (32π) / (c γ)` when `L ≤ K/γ`,
`t_a = k_a^{2γ}`, and either `κ ≥ k_a` or `(κ/k_a)^{2γ} ≥ c` (`mass_constant_le`).
-/

open Real

noncomputable section

namespace LTFixedRank

lemma rpow_neg_self_le_three {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : γ ^ (-(γ * s)) ≤ 3 := by
  rw [rpow_def_of_pos hγ]
  have hlog : -Real.log γ ≤ 1 / γ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hγ)
    rw [Real.log_inv] at this
    rw [one_div]; linarith
  have hlog0 : 0 ≤ -Real.log γ := by
    have := Real.log_nonpos hγ.le hγ1; linarith
  have h : Real.log γ * -(γ * s) ≤ 1 := by
    have : Real.log γ * -(γ * s) = (-Real.log γ) * γ * s := by ring
    rw [this]
    calc (-Real.log γ) * γ * s ≤ (1 / γ) * γ * s := by gcongr
      _ = s := by field_simp
      _ ≤ 1 := hs1
  calc Real.exp (Real.log γ * -(γ * s)) ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

theorem mass_constant_le {γ L K J ka κ c : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hL : 0 < L)
    (hLK : L ≤ K / γ) (hK : 1 ≤ K) (hJ : 1 ≤ J) (hka : 0 < ka) (hκ : 0 < κ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hcomp : ka ≤ κ ∨ c ≤ (κ / ka) ^ (2 * γ)) :
    Exps.p γ * L / γ * ((J * ka ^ (2 * γ) / L) ^ (1 / Exps.p γ) *
        ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)))) ≤
      6 * K * J * (32 * π) / c / γ := by
  set p := Exps.p γ with hpdef
  set s := 1 / p with hsdef
  have hp : p = 1 + γ := rfl
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp2 : p ≤ 2 := by rw [hp]; linarith
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hp0, hp]; linarith
  have hQ : 1 / Exps.Q γ = γ * s := by
    rw [hsdef, Exps.Q, hp]; field_simp
  have h1s : 1 - s = γ * s := by
    rw [hsdef, hp]; field_simp; ring
  have hQ1 : 1 ≤ Exps.Q γ := (Exps.one_lt_Q hγ).le
  have hγs0 : 0 ≤ γ * s := by positivity
  have hγs1 : γ * s ≤ 1 := by nlinarith
  -- factor by factor
  have e1 : (J * ka ^ (2 * γ) / L) ^ s = J ^ s * (ka ^ (2 * γ)) ^ s * (L ^ s)⁻¹ := by
    rw [div_rpow (by positivity) hL.le, mul_rpow (by positivity) (by positivity)]
    field_simp
  have hQκ : (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)) ≤ κ ^ (-(2 * (γ * s))) := by
    rw [show 2 / Exps.Q γ = 2 * (γ * s) by rw [← hQ]; ring, mul_rpow (by positivity) hκ.le]
    have : Exps.Q γ ^ (-(2 * (γ * s))) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hQ1 (by nlinarith)
    calc Exps.Q γ ^ (-(2 * (γ * s))) * κ ^ (-(2 * (γ * s)))
        ≤ 1 * κ ^ (-(2 * (γ * s))) := by gcongr
      _ = _ := one_mul _
  have hratio : (ka ^ (2 * γ)) ^ s * κ ^ (-(2 * (γ * s))) ≤ 1 / c := by
    have e : (ka ^ (2 * γ)) ^ s * κ ^ (-(2 * (γ * s))) = ((ka / κ) ^ (2 * γ)) ^ s := by
      rw [div_rpow hka.le hκ.le, div_rpow (by positivity) (by positivity), ← rpow_mul hκ.le,
        rpow_neg hκ.le, div_eq_mul_inv]
      congr 1; ring_nf
    rw [e]
    rcases hcomp with h | h
    · have : (ka / κ) ^ (2 * γ) ≤ 1 :=
        rpow_le_one (by positivity) ((div_le_one hκ).2 h) (by positivity)
      calc ((ka / κ) ^ (2 * γ)) ^ s ≤ 1 := rpow_le_one (by positivity) this hs0.le
        _ ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
    · have hinv : (ka / κ) ^ (2 * γ) ≤ 1 / c := by
        rw [show ka / κ = (κ / ka)⁻¹ by field_simp, inv_rpow (by positivity),
          one_div]
        exact inv_anti₀ hc h
      have h1c : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
      calc ((ka / κ) ^ (2 * γ)) ^ s ≤ (1 / c) ^ s := rpow_le_rpow (by positivity) hinv hs0.le
        _ ≤ (1 / c) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h1c hs1
        _ = 1 / c := rpow_one _
  have hLs : L / (L ^ s) ≤ 3 * K := by
    have e : L / L ^ s = L ^ (γ * s) := by
      rw [← h1s, rpow_sub hL, rpow_one]
    rw [e]
    calc L ^ (γ * s) ≤ (K / γ) ^ (γ * s) := rpow_le_rpow hL.le hLK hγs0
      _ = K ^ (γ * s) * γ ^ (-(γ * s)) := by
          rw [div_rpow (by linarith) hγ.le, rpow_neg hγ.le, div_eq_mul_inv]
      _ ≤ K * 3 := by
          gcongr
          · calc K ^ (γ * s) ≤ K ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hK hγs1
              _ = K := rpow_one K
          · exact rpow_neg_self_le_three hγ hγ1 hs0.le hs1
      _ = 3 * K := by ring
  have hJs : J ^ s ≤ J := by
    calc J ^ s ≤ J ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hJ hs1
      _ = J := rpow_one J
  have h32 : (32 * π) ^ (1 / Exps.Q γ) ≤ 32 * π := by
    rw [hQ]
    calc (32 * π) ^ (γ * s) ≤ (32 * π) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by nlinarith [pi_gt_three]) hγs1
      _ = 32 * π := rpow_one _
  rw [e1]
  have hA : 0 ≤ (ka ^ (2 * γ)) ^ s := by positivity
  have hB : 0 ≤ κ ^ (-(2 * (γ * s))) := by positivity
  have hpi : 0 ≤ (32 * π) ^ (1 / Exps.Q γ) := by positivity
  have hQκ0 : 0 ≤ (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)) := by
    have := Exps.Q_pos hγ; positivity
  calc p * L / γ * (J ^ s * (ka ^ (2 * γ)) ^ s * (L ^ s)⁻¹ *
        ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ))))
      = p / γ * (L / L ^ s) * J ^ s * (32 * π) ^ (1 / Exps.Q γ) *
          ((ka ^ (2 * γ)) ^ s * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ))) := by
        field_simp
    _ ≤ 2 / γ * (3 * K) * J * (32 * π) * ((ka ^ (2 * γ)) ^ s * κ ^ (-(2 * (γ * s)))) := by
        gcongr
    _ ≤ 2 / γ * (3 * K) * J * (32 * π) * (1 / c) := by gcongr
    _ = 6 * K * J * (32 * π) / c / γ := by field_simp; ring

theorem mass_constant_le_ratio {γ L K J ka κ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hL : 0 < L)
    (hLK : L ≤ K / γ) (hK : 1 ≤ K) (hJ : 1 ≤ J) (hka : 0 < ka) (hκ : 0 < κ) :
    Exps.p γ * L / γ * ((J * ka ^ (2 * γ) / L) ^ (1 / Exps.p γ) *
        ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)))) ≤
      6 * K * J * (32 * π) / γ * ((ka / κ) ^ (2 * γ)) ^ (1 / Exps.p γ) := by
  set p := Exps.p γ with hpdef
  set s := 1 / p with hsdef
  have hp : p = 1 + γ := rfl
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp2 : p ≤ 2 := by rw [hp]; linarith
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hp0, hp]; linarith
  have hQ : 1 / Exps.Q γ = γ * s := by
    rw [hsdef, Exps.Q, hp]; field_simp
  have h1s : 1 - s = γ * s := by
    rw [hsdef, hp]; field_simp; ring
  have hQ1 : 1 ≤ Exps.Q γ := (Exps.one_lt_Q hγ).le
  have hγs0 : 0 ≤ γ * s := by positivity
  have hγs1 : γ * s ≤ 1 := by nlinarith
  -- factor by factor
  have e1 : (J * ka ^ (2 * γ) / L) ^ s = J ^ s * (ka ^ (2 * γ)) ^ s * (L ^ s)⁻¹ := by
    rw [div_rpow (by positivity) hL.le, mul_rpow (by positivity) (by positivity)]
    field_simp
  have hQκ : (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)) ≤ κ ^ (-(2 * (γ * s))) := by
    rw [show 2 / Exps.Q γ = 2 * (γ * s) by rw [← hQ]; ring, mul_rpow (by positivity) hκ.le]
    have : Exps.Q γ ^ (-(2 * (γ * s))) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hQ1 (by nlinarith)
    calc Exps.Q γ ^ (-(2 * (γ * s))) * κ ^ (-(2 * (γ * s)))
        ≤ 1 * κ ^ (-(2 * (γ * s))) := by gcongr
      _ = _ := one_mul _
  have hratio : (ka ^ (2 * γ)) ^ s * κ ^ (-(2 * (γ * s))) = ((ka / κ) ^ (2 * γ)) ^ s := by
    rw [div_rpow hka.le hκ.le, div_rpow (by positivity) (by positivity), ← rpow_mul hκ.le,
      rpow_neg hκ.le, div_eq_mul_inv]
    congr 1; ring_nf

  have hLs : L / (L ^ s) ≤ 3 * K := by
    have e : L / L ^ s = L ^ (γ * s) := by
      rw [← h1s, rpow_sub hL, rpow_one]
    rw [e]
    calc L ^ (γ * s) ≤ (K / γ) ^ (γ * s) := rpow_le_rpow hL.le hLK hγs0
      _ = K ^ (γ * s) * γ ^ (-(γ * s)) := by
          rw [div_rpow (by linarith) hγ.le, rpow_neg hγ.le, div_eq_mul_inv]
      _ ≤ K * 3 := by
          gcongr
          · calc K ^ (γ * s) ≤ K ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hK hγs1
              _ = K := rpow_one K
          · exact rpow_neg_self_le_three hγ hγ1 hs0.le hs1
      _ = 3 * K := by ring
  have hJs : J ^ s ≤ J := by
    calc J ^ s ≤ J ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hJ hs1
      _ = J := rpow_one J
  have h32 : (32 * π) ^ (1 / Exps.Q γ) ≤ 32 * π := by
    rw [hQ]
    calc (32 * π) ^ (γ * s) ≤ (32 * π) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by nlinarith [pi_gt_three]) hγs1
      _ = 32 * π := rpow_one _
  rw [e1]
  have hA : 0 ≤ (ka ^ (2 * γ)) ^ s := by positivity
  have hB : 0 ≤ κ ^ (-(2 * (γ * s))) := by positivity
  have hpi : 0 ≤ (32 * π) ^ (1 / Exps.Q γ) := by positivity
  have hQκ0 : 0 ≤ (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)) := by
    have := Exps.Q_pos hγ; positivity
  calc p * L / γ * (J ^ s * (ka ^ (2 * γ)) ^ s * (L ^ s)⁻¹ *
        ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ))))
      = p / γ * (L / L ^ s) * J ^ s * (32 * π) ^ (1 / Exps.Q γ) *
          ((ka ^ (2 * γ)) ^ s * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ))) := by
        field_simp
    _ ≤ 2 / γ * (3 * K) * J * (32 * π) * ((ka ^ (2 * γ)) ^ s * κ ^ (-(2 * (γ * s)))) := by
        gcongr
    _ = 2 / γ * (3 * K) * J * (32 * π) * ((ka / κ) ^ (2 * γ)) ^ s := by rw [hratio]
    _ = 6 * K * J * (32 * π) / γ * ((ka / κ) ^ (2 * γ)) ^ (1 / Exps.p γ) := by ring

end LTFixedRank
