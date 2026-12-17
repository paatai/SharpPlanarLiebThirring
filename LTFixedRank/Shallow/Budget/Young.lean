import LTFixedRank.Basic.Exponents

/-!
# The pointwise cut of the disjoint test (Section 5.3)

For `V, Y ≥ 0` put `z = Y / V^γ`, `F = 1 - p z + γ z^Q` and `X = V (1 - min(1, F)^{1/p})` if
`V > 0`, `X = 0` otherwise. Young's inequality for numbers, `p z ≤ 1 + γ z^Q`, gives `F ≥ 0`, and

* `0 ≤ X ≤ V`,
* `X ≤ p V^{1-γ} Y`,
* `p V Y ≤ V^p - (V - X)^p + γ Y^Q`.
-/

noncomputable section

namespace LTFixedRank

namespace Budget

open Real

variable {γ : ℝ}

/-- `F = 1 - p z + γ z^Q`. -/
def budgetF (γ z : ℝ) : ℝ := 1 - Exps.p γ * z + γ * z ^ Exps.Q γ

/-- The cut `X = V (1 - min(1, F(Y / V^γ))^{1/p})` (`0` where `V ≤ 0`). -/
def cut (γ V Y : ℝ) : ℝ :=
  if 0 < V then V * (1 - min 1 (budgetF γ (Y / V ^ γ)) ^ (1 / Exps.p γ)) else 0

/-- Young's inequality for numbers: `p z ≤ 1 + γ z^Q`. -/
theorem young (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z) : Exps.p γ * z ≤ 1 + γ * z ^ Exps.Q γ := by
  have h := Real.young_inequality_of_nonneg zero_le_one hz (Exps.holderConjugate hγ)
  rw [one_rpow, one_mul] at h
  have hp := Exps.p_pos hγ
  have hQ := Exps.Q_pos hγ
  have hpQ : Exps.p γ / Exps.Q γ = γ := by
    rw [div_eq_iff hQ.ne', mul_comm, ← Exps.gamma_mul_Q hγ, mul_comm]
  calc Exps.p γ * z ≤ Exps.p γ * (1 / Exps.p γ + z ^ Exps.Q γ / Exps.Q γ) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = 1 + Exps.p γ / Exps.Q γ * z ^ Exps.Q γ := by field_simp
    _ = 1 + γ * z ^ Exps.Q γ := by rw [hpQ]

theorem budgetF_nonneg (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ budgetF γ z := by
  unfold budgetF; linarith [young hγ hz]

/-- The identity `V^p (p z - γ z^Q) = p V Y - γ Y^Q` for `z = Y / V^γ`. -/
theorem rpow_mul_sub (hγ : 0 < γ) {V Y : ℝ} (hV : 0 < V) (hY : 0 ≤ Y) :
    V ^ Exps.p γ * (Exps.p γ * (Y / V ^ γ) - γ * (Y / V ^ γ) ^ Exps.Q γ) =
      Exps.p γ * V * Y - γ * Y ^ Exps.Q γ := by
  have hVγ : 0 < V ^ γ := rpow_pos_of_pos hV γ
  have hVp : 0 < V ^ Exps.p γ := rpow_pos_of_pos hV _
  have h1 : V ^ Exps.p γ / V ^ γ = V := by
    rw [← rpow_sub hV]
    simp [Exps.p]
  have h2 : (Y / V ^ γ) ^ Exps.Q γ = Y ^ Exps.Q γ / V ^ Exps.p γ := by
    rw [div_rpow hY hVγ.le, ← rpow_mul hV.le, Exps.gamma_mul_Q hγ]
  rw [h2]
  have : V ^ Exps.p γ * (Exps.p γ * (Y / V ^ γ)) = Exps.p γ * (V ^ Exps.p γ / V ^ γ) * Y := by
    field_simp
  rw [mul_sub, this, h1]
  field_simp

theorem cut_nonneg (hγ : 0 < γ) {V Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ cut γ V Y := by
  unfold cut
  split_ifs with hV
  · have hF := budgetF_nonneg hγ (div_nonneg hY (rpow_pos_of_pos hV γ).le)
    have hm0 : 0 ≤ min 1 (budgetF γ (Y / V ^ γ)) := le_min zero_le_one hF
    have : min 1 (budgetF γ (Y / V ^ γ)) ^ (1 / Exps.p γ) ≤ 1 :=
      rpow_le_one hm0 (min_le_left _ _) (by have := Exps.p_pos hγ; positivity)
    exact mul_nonneg hV.le (by linarith)
  · exact le_rfl

theorem cut_le (hγ : 0 < γ) {V Y : ℝ} (hV : 0 ≤ V) (hY : 0 ≤ Y) : cut γ V Y ≤ V := by
  unfold cut
  split_ifs with hV'
  · have hF := budgetF_nonneg hγ (div_nonneg hY (rpow_pos_of_pos hV' γ).le)
    have hm0 : 0 ≤ min 1 (budgetF γ (Y / V ^ γ)) := le_min zero_le_one hF
    have : 0 ≤ min 1 (budgetF γ (Y / V ^ γ)) ^ (1 / Exps.p γ) := rpow_nonneg hm0 _
    nlinarith
  · exact hV

/-- `min(1, F) ≤ min(1, F)^{1/p}`. -/
theorem min_le_rpow (hγ : 0 < γ) {F : ℝ} (hF : 0 ≤ F) :
    min 1 F ≤ min 1 F ^ (1 / Exps.p γ) := by
  have hm0 : 0 ≤ min 1 F := le_min zero_le_one hF
  rcases hm0.eq_or_lt with h | h
  · rw [← h, zero_rpow (by have := Exps.p_pos hγ; positivity)]
  · have hp := Exps.one_lt_p hγ
    calc min 1 F = min 1 F ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ min 1 F ^ (1 / Exps.p γ) :=
        rpow_le_rpow_of_exponent_ge h (min_le_left _ _)
          (by rw [div_le_one (by linarith)]; linarith)

theorem cut_le_mul (hγ : 0 < γ) {V Y : ℝ} (hV : 0 ≤ V) (hY : 0 ≤ Y) :
    cut γ V Y ≤ Exps.p γ * V ^ (1 - γ) * Y := by
  unfold cut
  split_ifs with hV'
  · have hVγ : 0 < V ^ γ := rpow_pos_of_pos hV' γ
    have hz : 0 ≤ Y / V ^ γ := div_nonneg hY hVγ.le
    have hF := budgetF_nonneg hγ hz
    have hmr := min_le_rpow hγ hF
    have h1m : 1 - min 1 (budgetF γ (Y / V ^ γ)) ≤ Exps.p γ * (Y / V ^ γ) := by
      rcases le_total 1 (budgetF γ (Y / V ^ γ)) with h | h
      · rw [min_eq_left h]; have := Exps.p_pos hγ; simp only [sub_self]; positivity
      · rw [min_eq_right h]; unfold budgetF
        have : 0 ≤ γ * (Y / V ^ γ) ^ Exps.Q γ := mul_nonneg hγ.le (rpow_nonneg hz _)
        linarith
    have hV1 : V * (Y / V ^ γ) = V ^ (1 - γ) * Y := by
      rw [rpow_sub hV', rpow_one]; field_simp
    calc V * (1 - min 1 (budgetF γ (Y / V ^ γ)) ^ (1 / Exps.p γ))
        ≤ V * (Exps.p γ * (Y / V ^ γ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hV
      _ = Exps.p γ * V ^ (1 - γ) * Y := by rw [mul_left_comm, hV1, mul_assoc]
  · have := Exps.p_pos hγ
    have : 0 ≤ V ^ (1 - γ) := rpow_nonneg hV _
    positivity

theorem mul_le_sub_rpow (hγ : 0 < γ) {V Y : ℝ} (hV : 0 ≤ V) (hY : 0 ≤ Y) :
    Exps.p γ * V * Y ≤ V ^ Exps.p γ - (V - cut γ V Y) ^ Exps.p γ + γ * Y ^ Exps.Q γ := by
  have hp := Exps.p_pos hγ
  rcases hV.eq_or_lt with h | hV'
  · subst h
    simp only [cut, lt_irrefl, ite_false, mul_zero, zero_mul, sub_self, zero_add]
    exact mul_nonneg hγ.le (rpow_nonneg hY _)
  have hVγ : 0 < V ^ γ := rpow_pos_of_pos hV' γ
  have hz : 0 ≤ Y / V ^ γ := div_nonneg hY hVγ.le
  have hF := budgetF_nonneg hγ hz
  set m := min 1 (budgetF γ (Y / V ^ γ)) with hm
  have hm0 : 0 ≤ m := le_min zero_le_one hF
  have hsub : V - cut γ V Y = V * m ^ (1 / Exps.p γ) := by
    simp only [cut, hV', ite_true]; ring
  have hpow : (V - cut γ V Y) ^ Exps.p γ = V ^ Exps.p γ * m := by
    rw [hsub, mul_rpow hV (rpow_nonneg hm0 _), ← rpow_mul hm0, one_div_mul_cancel hp.ne',
      rpow_one]
  have key := rpow_mul_sub hγ hV' hY
  have hVp : 0 < V ^ Exps.p γ := rpow_pos_of_pos hV' _
  have h1m : Exps.p γ * (Y / V ^ γ) - γ * (Y / V ^ γ) ^ Exps.Q γ ≤ 1 - m := by
    rcases le_total 1 (budgetF γ (Y / V ^ γ)) with h | h
    · have : m = 1 := min_eq_left h
      rw [this]; unfold budgetF at h; linarith
    · have : m = budgetF γ (Y / V ^ γ) := min_eq_right h
      rw [this]; unfold budgetF; linarith
  rw [hpow]
  have := mul_le_mul_of_nonneg_left h1m hVp.le
  nlinarith

theorem measurable_cut {α : Type*} [MeasurableSpace α] {V Y : α → ℝ} (hV : Measurable V)
    (hY : Measurable Y) : Measurable fun x => cut γ (V x) (Y x) := by
  unfold cut budgetF
  have hz : Measurable fun x => Y x / V x ^ γ := hY.div (hV.pow_const _)
  refine Measurable.ite (measurableSet_lt measurable_const hV) ?_ measurable_const
  have hF : Measurable fun x => min 1 (1 - Exps.p γ * (Y x / V x ^ γ) +
      γ * (Y x / V x ^ γ) ^ Exps.Q γ) :=
    have hzQ : Measurable fun x => (Y x / V x ^ γ) ^ Exps.Q γ := hz.pow_const _
    measurable_const.min (((hz.const_mul _).const_sub _).add (hzQ.const_mul _))
  have hFp : Measurable fun x => min 1 (1 - Exps.p γ * (Y x / V x ^ γ) +
      γ * (Y x / V x ^ γ) ^ Exps.Q γ) ^ (1 / Exps.p γ) := hF.pow_const _
  exact hV.mul (hFp.const_sub _)

end Budget

end LTFixedRank
