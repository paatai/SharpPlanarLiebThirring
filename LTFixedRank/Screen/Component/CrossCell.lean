import LTFixedRank.Screen.Component.Exterior

/-!
# The neutral part of the field of one cell (paper, Section 3.1, upper half of `(depth)`)

`cross_cell_bound_proof`: `‖Q₀ B_W(k) √W_i‖² ≤ C m_i`, where `Q₀` projects onto the neutral space
`(span_j √W_j)ᗮ`. The field `B_W(k) √W_i = √W · (G_k * W_i)` is compared on each cell `j` with the
constant `a_j = ∫ W_i(y) G*_j(y) dy`, `G*_j(y) = (2π)⁻¹ K₀((k/ν_j)(1 + ν_j |y - X_j|))`. In the
native coordinates of cell `j` the logarithmic difference bound gives
`|K₀(k|x-y|) - K₀((k/ν_j)(1 + ν_j|y - X_j|))| ≤ log(2 + ν_j|x - X_j|) + log₊(1/(ν_j|x - y|))`;
the first term is controlled by the native log moment of cell `j`, the second by Hölder with the
bounded native price and the `L^Q` norm of `log₊²`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank
namespace CrossCell

/-- The logarithmic difference bound in native coordinates. -/
theorem abs_besselK0_sub_native {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) {x y c : Plane}
    (hxy : x ≠ y) :
    |besselK0 (κ * ‖x - y‖) - besselK0 (κ / ν * (1 + ν * ‖y - c‖))| ≤
      Real.log (2 + ν * ‖x - c‖) + max 0 (Real.log (ν * ‖x - y‖)⁻¹) := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set t := ν * ‖x - y‖
  set z := ν * ‖y - c‖
  set ξ := ν * ‖x - c‖
  have ht : 0 < t := mul_pos hν hd
  have hz : 0 ≤ z := by positivity
  have hξ : 0 ≤ ξ := by positivity
  have htri : t ≤ ξ + z := by
    have := norm_sub_le_norm_sub_add_norm_sub x c y
    rw [norm_sub_rev c y] at this
    simp only [t, ξ, z]; nlinarith
  have htri2 : z ≤ ξ + t := by
    have := norm_sub_le_norm_sub_add_norm_sub y x c
    rw [norm_sub_rev y x] at this
    simp only [t, ξ, z]; nlinarith
  have e1 : κ * ‖x - y‖ = κ / ν * t := by simp only [t]; field_simp
  rw [e1]
  have hb : 0 < κ / ν * (1 + z) := by positivity
  refine (abs_besselK0_sub_le (by positivity) hb).trans ?_
  have l1 : Real.log (κ / ν * t) = Real.log (κ / ν) + Real.log t :=
    Real.log_mul (by positivity) ht.ne'
  have l2 : Real.log (κ / ν * (1 + z)) = Real.log (κ / ν) + Real.log (1 + z) :=
    Real.log_mul (by positivity) (by positivity)
  rw [l1, l2]
  have hlog2 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  rw [abs_le]
  constructor
  · -- `log((1+z)/t) ≤ log(2+ξ) + log₊(1/t)`
    by_cases ht1 : 1 ≤ t
    · have : Real.log (1 + z) ≤ Real.log (2 + ξ) + Real.log t := by
        rw [← Real.log_mul (by linarith) ht.ne']
        exact Real.log_le_log (by linarith) (by nlinarith)
      have := le_max_left 0 (Real.log t⁻¹)
      linarith
    · push Not at ht1
      have : Real.log (1 + z) ≤ Real.log (2 + ξ) := Real.log_le_log (by linarith) (by linarith)
      have h2 : -Real.log t ≤ max 0 (Real.log t⁻¹) := by
        rw [Real.log_inv]; exact le_max_right _ _
      linarith
  · -- `log(t/(1+z)) ≤ log(2+ξ)`
    have : Real.log t ≤ Real.log (2 + ξ) + Real.log (1 + z) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log ht (by nlinarith)
    have := le_max_left 0 (Real.log t⁻¹)
    linarith

/-- `γ^{1/p} ≤ e γ` for `0 < γ ≤ 1`. -/
theorem rpow_inv_p_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (1 / Exps.p γ) ≤ Real.exp 1 * γ := by
  have hp : Exps.p γ = 1 + γ := rfl
  have e1 : γ ^ (1 / Exps.p γ) = γ * γ ^ (1 / Exps.p γ - 1) := by
    rw [← Real.rpow_one_add' hγ.le (by
      rw [hp]; have : (0 : ℝ) < 1 / (1 + γ) := by positivity
      exact ne_of_gt (by linarith))]
    congr 1; ring
  rw [e1, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hγ.le
  rw [Real.rpow_def_of_pos hγ]
  refine Real.exp_le_exp.2 ?_
  have hlog : Real.log γ ≤ 0 := Real.log_nonpos hγ.le hγ1
  have hlow : 1 - γ⁻¹ ≤ Real.log γ := Real.one_sub_inv_le_log_of_pos hγ
  have he : 1 / Exps.p γ - 1 = -(γ / (1 + γ)) := by rw [hp]; field_simp; ring
  rw [he]
  have h1 : γ / (1 + γ) ≤ γ := div_le_self hγ.le (by linarith)
  have h2 : 0 ≤ γ / (1 + γ) := by positivity
  have h3 : γ * (-Real.log γ) ≤ 1 := by
    have : -Real.log γ ≤ γ⁻¹ - 1 := by linarith
    calc γ * (-Real.log γ) ≤ γ * (γ⁻¹ - 1) := mul_le_mul_of_nonneg_left this hγ.le
      _ = 1 - γ := by field_simp
      _ ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ -Real.log γ)]

/-- The real part of the Hölder bound. -/
theorem holder_real {γ ν B a b C₂ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hν : 0 < ν) (hB : 1 ≤ B)
    (hC₂ : 0 < C₂) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ B * ν ^ (2 * γ) * γ) (hb : b ≤ ν ^ (-2 : ℝ) * (C₂ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) :
    a ^ (1 / Exps.p γ) * b ^ (1 / Exps.Q γ) ≤ 16 * Real.exp 1 * B * C₂ ^ 2 / γ := by
  have hp : Exps.p γ = 1 + γ := rfl
  have hQ : Exps.Q γ = (1 + γ) / γ := rfl
  have hp0 : 0 < 1 / Exps.p γ := by rw [hp]; positivity
  have hQ0 : 0 < Exps.Q γ := by rw [hQ]; positivity
  have hQ0' : 0 < 1 / Exps.Q γ := by positivity
  have h1 : a ^ (1 / Exps.p γ) ≤ (B * γ) ^ (1 / Exps.p γ) * ν ^ (2 * γ / Exps.p γ) := by
    calc a ^ (1 / Exps.p γ) ≤ (B * ν ^ (2 * γ) * γ) ^ (1 / Exps.p γ) :=
          Real.rpow_le_rpow ha0 ha hp0.le
      _ = (B * γ) ^ (1 / Exps.p γ) * (ν ^ (2 * γ)) ^ (1 / Exps.p γ) := by
          rw [show B * ν ^ (2 * γ) * γ = (B * γ) * ν ^ (2 * γ) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
      _ = _ := by rw [← Real.rpow_mul hν.le]; congr 2; ring
  have h2 : b ^ (1 / Exps.Q γ) ≤ ν ^ (-2 / Exps.Q γ) * (C₂ * (2 * Exps.Q γ)) ^ (2 : ℝ) := by
    calc b ^ (1 / Exps.Q γ)
        ≤ (ν ^ (-2 : ℝ) * (C₂ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) :=
          Real.rpow_le_rpow hb0 hb hQ0'.le
      _ = (ν ^ (-2 : ℝ)) ^ (1 / Exps.Q γ) *
          ((C₂ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = _ := by
          rw [← Real.rpow_mul hν.le, ← Real.rpow_mul (by positivity)]
          congr 2
          · ring
          · field_simp
  have hcancel : ν ^ (2 * γ / Exps.p γ) * ν ^ (-2 / Exps.Q γ) = 1 := by
    rw [← Real.rpow_add hν]
    have : 2 * γ / Exps.p γ + -2 / Exps.Q γ = 0 := by rw [hp, hQ]; field_simp; ring
    rw [this, Real.rpow_zero]
  have hBγ : (B * γ) ^ (1 / Exps.p γ) ≤ B * (Real.exp 1 * γ) := by
    rw [Real.mul_rpow (by linarith) hγ.le]
    refine mul_le_mul ?_ (rpow_inv_p_le hγ hγ1) (by positivity) (by linarith)
    calc B ^ (1 / Exps.p γ) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB (by rw [hp, div_le_one (by linarith)]; linarith)
      _ = B := Real.rpow_one B
  have hQ2 : (C₂ * (2 * Exps.Q γ)) ^ (2 : ℝ) ≤ 16 * C₂ ^ 2 / γ ^ 2 := by
    rw [Real.rpow_two]
    have : Exps.Q γ ≤ 2 / γ := by rw [hQ]; exact div_le_div_of_nonneg_right (by linarith) hγ.le
    have h0 : 0 ≤ C₂ * (2 * Exps.Q γ) := by positivity
    calc (C₂ * (2 * Exps.Q γ)) ^ 2 ≤ (C₂ * (2 * (2 / γ))) ^ 2 := by gcongr
      _ = 16 * C₂ ^ 2 / γ ^ 2 := by field_simp; ring
  calc a ^ (1 / Exps.p γ) * b ^ (1 / Exps.Q γ)
      ≤ ((B * γ) ^ (1 / Exps.p γ) * ν ^ (2 * γ / Exps.p γ)) *
          (ν ^ (-2 / Exps.Q γ) * (C₂ * (2 * Exps.Q γ)) ^ (2 : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (B * γ) ^ (1 / Exps.p γ) * (C₂ * (2 * Exps.Q γ)) ^ (2 : ℝ) *
          (ν ^ (2 * γ / Exps.p γ) * ν ^ (-2 / Exps.Q γ)) := by ring
    _ = (B * γ) ^ (1 / Exps.p γ) * (C₂ * (2 * Exps.Q γ)) ^ (2 : ℝ) := by rw [hcancel, mul_one]
    _ ≤ B * (Real.exp 1 * γ) * (16 * C₂ ^ 2 / γ ^ 2) :=
        mul_le_mul hBγ hQ2 (by positivity) (by positivity)
    _ = _ := by field_simp

/-- The constant of `integral_logPlus_rpow_le`. -/
def logConst : ℝ := integral_logPlus_rpow_le.choose

theorem logConst_pos : 0 < logConst := integral_logPlus_rpow_le.choose_spec.1

/-- Hölder with the bounded native price: `∫ V(x) log₊²(1/(ν|x-y|)) dx ≤ C/γ` uniformly in `y`. -/
theorem lintegral_mul_logPlus_sq_le {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    {γ ν B : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hν : 0 < ν) (hB : 1 ≤ B)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ)))
    (hp : ∫ x, V x ^ Exps.p γ ≤ B * ν ^ (2 * γ) * γ) (y : Plane) :
    ∫⁻ x, ENNReal.ofReal (V x * max 0 (Real.log (ν * ‖x - y‖)⁻¹) ^ 2) ≤
      ENNReal.ofReal (16 * Real.exp 1 * B * logConst ^ 2 / γ) := by
  have hpd : Exps.p γ = 1 + γ := rfl
  obtain ⟨-, hlog⟩ := integral_logPlus_rpow_le.choose_spec
  set C₂ := logConst
  set f : Plane → ℝ := fun x => max 0 (Real.log (ν * ‖x - y‖)⁻¹) ^ 2
  have hf0 : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
  have hfm : Measurable f :=
    ((measurable_const.max ((measurable_const.mul (measurable_id.sub measurable_const).norm).inv.log)).pow_const 2)
  have hQ : 0 < Exps.Q γ := by unfold Exps.Q; positivity
  have hp0 : 0 < Exps.p γ := by rw [hpd]; linarith
  -- Hölder
  have hsplit : ∀ x, ENNReal.ofReal (V x * f x) = ENNReal.ofReal (V x) * ENNReal.ofReal (f x) :=
    fun x => ENNReal.ofReal_mul (hV0 x)
  show ∫⁻ x, ENNReal.ofReal (V x * f x) ≤ _
  simp_rw [hsplit]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ)
    (ENNReal.measurable_ofReal.comp hVm).aemeasurable (ENNReal.measurable_ofReal.comp hfm).aemeasurable
  simp only [Pi.mul_apply, Function.comp_apply] at hH
  refine hH.trans ?_
  -- the `Lᵖ` factor
  have hVint : Integrable fun x => V x ^ Exps.p γ := by
    have := hVp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_of_nonneg (hV0 x), ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ),
      hpd]
  have hA : ∫⁻ x, ENNReal.ofReal (V x) ^ Exps.p γ = ENNReal.ofReal (∫ x, V x ^ Exps.p γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hVint (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (hV0 x) _)]
    exact lintegral_congr fun x => (ENNReal.ofReal_rpow_of_nonneg (hV0 x) hp0.le)
  -- the `L^Q` factor
  set g : Plane → ℝ := fun u => max 0 (Real.log ‖u‖⁻¹) ^ (2 * Exps.Q γ)
  obtain ⟨hgint, hgle⟩ := hlog (2 * Exps.Q γ) (by
    have : 1 < Exps.Q γ := Exps.one_lt_Q hγ
    linarith)
  have hfQ : ∀ x, f x ^ Exps.Q γ = g (ν • (x - y)) := by
    intro x
    simp only [f, g, norm_smul, Real.norm_of_nonneg hν.le]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_left _ _)]
    norm_num
  have hgν : Integrable fun x => g (ν • (x - y)) :=
    ((hgint.comp_smul (μ := (volume : Measure Plane)) hν.ne')).comp_sub_right y
  have hint_g : ∫ x, g (ν • (x - y)) = (ν ^ 2)⁻¹ * ∫ u, g u := by
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure Plane)) (fun x => g (ν • x)) y
    rw [h1]
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure Plane)) g ν
    rw [h2, FreeKernel.finrank_plane, smul_eq_mul, abs_of_pos (by positivity)]
  have hB' : ∫⁻ x, ENNReal.ofReal (f x) ^ Exps.Q γ =
      ENNReal.ofReal (∫ x, g (ν • (x - y))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgν (Filter.Eventually.of_forall fun x => by
      simp only [g]; exact Real.rpow_nonneg (le_max_left _ _) _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) hQ.le, hfQ]
  rw [hA, hB', ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hV0 x) _)
    (by positivity), ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by
      simp only [g]; exact Real.rpow_nonneg (le_max_left _ _) _) (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hV0 x) _) _)]
  refine ENNReal.ofReal_le_ofReal (holder_real hγ hγ1 hν hB logConst_pos
    (integral_nonneg fun x => Real.rpow_nonneg (hV0 x) _)
    (integral_nonneg fun x => by simp only [g]; exact Real.rpow_nonneg (le_max_left _ _) _) hp ?_)
  rw [hint_g, Real.rpow_neg hν.le, Real.rpow_two]
  exact mul_le_mul_of_nonneg_left hgle (by positivity)

theorem sq_add_le_four (A B : ℝ≥0∞) : (A + B) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2) := by
  have h : A + B ≤ 2 * max A B := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max A B ^ 2 ≤ A ^ 2 + B ^ 2 := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]; exact le_add_self
    · rw [max_eq_left hab]; exact le_self_add
  calc (A + B) ^ 2 ≤ (2 * max A B) ^ 2 := pow_le_pow_left₀ bot_le h 2
    _ = 4 * max A B ^ 2 := by ring
    _ ≤ 4 * (A ^ 2 + B ^ 2) := mul_le_mul' le_rfl h2

theorem ae_ne_plane (x : Plane) : ∀ᵐ y : Plane, y ≠ x := by
  have h0 : (volume : Measure Plane) ({x} : Set Plane) = 0 := measure_singleton x
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  exact fun h => hy (Set.mem_singleton_iff.2 h)

/-- The comparison kernel `G*(y) = (2π)⁻¹ K₀((κ/ν)(1 + ν|y - c|))`. -/
def Gstar (κ ν : ℝ) (c y : Plane) : ℝ := (2 * Real.pi)⁻¹ * besselK0 (κ / ν * (1 + ν * ‖y - c‖))

theorem measurable_besselK0_norm (κ : ℝ) (x : Plane) :
    Measurable fun y : Plane => besselK0 (κ * ‖x - y‖) :=
  measurable_besselK0.comp (measurable_const.mul (measurable_const.sub measurable_id).norm)

/-- One pair of cells: `∫ W_j (Φ_i - a)² ≤ 4 (2π)⁻² (m² C_L + m² C_H)` with `Φ_i = G_κ * W_i`. -/
theorem pair_bound {Wi Wj : Plane → ℝ} (hWi0 : ∀ x, 0 ≤ Wi x) (hWim : Measurable Wi)
    (hWi1 : Integrable Wi) (hWj0 : ∀ x, 0 ≤ Wj x) (hWjm : Measurable Wj)
    {κ ν CL CH : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (c : Plane)
    (hlogm : ∫⁻ x, ENNReal.ofReal (Wj x * Real.log (2 + ν * ‖x - c‖) ^ 2) ≤ ENNReal.ofReal CL)
    (hH : ∀ y, ∫⁻ x, ENNReal.ofReal (Wj x * max 0 (Real.log (ν * ‖x - y‖)⁻¹) ^ 2) ≤
      ENNReal.ofReal CH) :
    ∫⁻ x, ENNReal.ofReal (Wj x * ((∫ y, freeKernel κ (x - y) * Wi y) -
        ∫ y, Wi y * Gstar κ ν c y) ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * 4 *
        (ENNReal.ofReal (∫ y, Wi y) ^ 2 * ENNReal.ofReal CL +
          ENNReal.ofReal (∫ y, Wi y) * ENNReal.ofReal (∫ y, Wi y) * ENNReal.ofReal CH) := by
  set m := ∫ y, Wi y
  have hm0 : 0 ≤ m := integral_nonneg hWi0
  have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  set L₁ : Plane → ℝ := fun x => Real.log (2 + ν * ‖x - c‖)
  set L₂ : Plane → Plane → ℝ := fun x y => max 0 (Real.log (ν * ‖x - y‖)⁻¹)
  have hL₁0 : ∀ x, 0 ≤ L₁ x := fun x => Real.log_nonneg (by have := norm_nonneg (x - c); nlinarith)
  have hL₂0 : ∀ x y, 0 ≤ L₂ x y := fun x y => le_max_left _ _
  have hL₁m : Measurable L₁ :=
    (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const).norm)).log
  have hL₂m : Measurable fun p : Plane × Plane => L₂ p.1 p.2 :=
    measurable_const.max ((measurable_const.mul (measurable_fst.sub measurable_snd).norm).inv.log)
  have hGsm : Measurable (Gstar κ ν c) :=
    measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const).norm))))
  have hGsb : ∀ y, |Gstar κ ν c y| ≤ (2 * Real.pi)⁻¹ * besselK0 (κ / ν) := by
    intro y
    have hpos : 0 < κ / ν := div_pos hκ hν
    rw [Gstar, abs_of_nonneg (mul_nonneg hc (besselK0_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have : κ / ν ≤ κ / ν * (1 + ν * ‖y - c‖) := le_mul_of_one_le_right hpos.le (by
      have := norm_nonneg (y - c); nlinarith)
    exact besselK0_antitoneOn hpos (lt_of_lt_of_le hpos this) this
  have hWGs : Integrable fun y => Wi y * Gstar κ ν c y :=
    hWi1.mul_bdd hGsm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hGsb y)
  -- step 1: `|Φ(x) - a| ≤ ∫ W_i |G - G*|`
  have hstep1 : ∀ x, ENNReal.ofReal |(∫ y, freeKernel κ (x - y) * Wi y) -
      ∫ y, Wi y * Gstar κ ν c y| ≤
      ∫⁻ y, ENNReal.ofReal (Wi y * |freeKernel κ (x - y) - Gstar κ ν c y|) := by
    intro x
    have hGm : Measurable fun y => freeKernel κ (x - y) :=
      measurable_const.mul (measurable_besselK0_norm κ x)
    have hdm : Measurable fun y => Wi y * |freeKernel κ (x - y) - Gstar κ ν c y| :=
      hWim.mul (hGm.sub hGsm).abs
    by_cases hI : Integrable fun y => freeKernel κ (x - y) * Wi y
    · have hdiff : Integrable fun y => Wi y * (freeKernel κ (x - y) - Gstar κ ν c y) :=
        (hI.sub hWGs).congr (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
      rw [← integral_sub hI hWGs]
      have e : (fun y => freeKernel κ (x - y) * Wi y - Wi y * Gstar κ ν c y) =
          fun y => Wi y * (freeKernel κ (x - y) - Gstar κ ν c y) := by funext y; ring
      rw [e, ← ofReal_integral_eq_lintegral_ofReal (hdiff.abs.congr
        (Filter.Eventually.of_forall fun y => by simp [abs_mul, abs_of_nonneg (hWi0 y)]))
        (Filter.Eventually.of_forall fun y => mul_nonneg (hWi0 y) (abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ((abs_integral_le_integral_abs).trans_eq ?_)
      congr 1; funext y; rw [abs_mul, abs_of_nonneg (hWi0 y)]
    · have htop : ∫⁻ y, ENNReal.ofReal (Wi y * |freeKernel κ (x - y) - Gstar κ ν c y|) = ⊤ := by
        by_contra hne
        apply hI
        have hdiff : Integrable fun y => Wi y * (freeKernel κ (x - y) - Gstar κ ν c y) := by
          refine ⟨(hWim.mul (hGm.sub hGsm)).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) (lt_top_iff_ne_top.2 hne)
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hWi0 y)]
        exact (hdiff.add hWGs).congr (Filter.Eventually.of_forall fun y => by
          simp only [Pi.add_apply]; ring)
      rw [htop]; exact le_top
  -- step 2: `∫ W_i |G - G*| ≤ (2π)⁻¹ (m L₁(x) + J(x))`
  set J : Plane → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (Wi y * L₂ x y)
  have hstep2 : ∀ x, ∫⁻ y, ENNReal.ofReal (Wi y * |freeKernel κ (x - y) - Gstar κ ν c y|) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal (m * L₁ x) + J x) := by
    intro x
    have hpt : ∀ᵐ y, ENNReal.ofReal (Wi y * |freeKernel κ (x - y) - Gstar κ ν c y|) ≤
        ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal (Wi y * L₁ x) +
          ENNReal.ofReal (Wi y * L₂ x y)) := by
      filter_upwards [ae_ne_plane x] with y hy
      have hb := abs_besselK0_sub_native (c := c) hκ hν (Ne.symm hy)
      have : |freeKernel κ (x - y) - Gstar κ ν c y| ≤ (2 * Real.pi)⁻¹ * (L₁ x + L₂ x y) := by
        rw [freeKernel, Gstar, ← mul_sub, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hb hc
      rw [← ENNReal.ofReal_add (mul_nonneg (hWi0 y) (hL₁0 x)) (mul_nonneg (hWi0 y) (hL₂0 x y)),
        ← ENNReal.ofReal_mul hc]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Wi y * |freeKernel κ (x - y) - Gstar κ ν c y|
          ≤ Wi y * ((2 * Real.pi)⁻¹ * (L₁ x + L₂ x y)) := mul_le_mul_of_nonneg_left this (hWi0 y)
        _ = _ := by ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    have hm1 : Measurable fun y => ENNReal.ofReal (Wi y * L₁ x) :=
      ENNReal.measurable_ofReal.comp (hWim.mul_const _)
    rw [lintegral_add_left hm1]
    refine add_le_add (le_of_eq ?_) le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal (hWi1.mul_const _)
      (Filter.Eventually.of_forall fun y => mul_nonneg (hWi0 y) (hL₁0 x)), integral_mul_const]
  -- step 3: Cauchy–Schwarz for `J`
  set K : Plane → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (Wi y * L₂ x y ^ 2)
  have hmE : ∫⁻ y, ENNReal.ofReal (Wi y) = ENNReal.ofReal m :=
    (ofReal_integral_eq_lintegral_ofReal hWi1 (Filter.Eventually.of_forall hWi0)).symm
  have hstep3 : ∀ x, J x ^ 2 ≤ ENNReal.ofReal m * K x := by
    intro x
    have hsplit : ∀ y, ENNReal.ofReal (Wi y * L₂ x y) =
        ENNReal.ofReal (Real.sqrt (Wi y)) * ENNReal.ofReal (Real.sqrt (Wi y) * L₂ x y) := by
      intro y
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (hWi0 y)]
    have hma : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (Wi y))) volume :=
      (ENNReal.measurable_ofReal.comp hWim.sqrt).aemeasurable
    have hL₂x : Measurable fun y => L₂ x y := by
      show Measurable fun y => max 0 (Real.log (ν * ‖x - y‖)⁻¹)
      exact measurable_const.max ((measurable_const.mul
        (measurable_const.sub measurable_id).norm).inv.log)
    have hmb : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (Wi y) * L₂ x y)) volume :=
      (ENNReal.measurable_ofReal.comp (hWim.sqrt.mul hL₂x)).aemeasurable
    have hCS := lintegral_mul_le_two hma hmb
    have e1 : ∀ y, ENNReal.ofReal (Real.sqrt (Wi y)) ^ 2 = ENNReal.ofReal (Wi y) := fun y => by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hWi0 y)]
    have e2 : ∀ y, ENNReal.ofReal (Real.sqrt (Wi y) * L₂ x y) ^ 2 =
        ENNReal.ofReal (Wi y * L₂ x y ^ 2) := fun y => by
      rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hL₂0 x y)), mul_pow,
        Real.sq_sqrt (hWi0 y)]
    simp_rw [e1, e2] at hCS
    simp only [J]
    simp_rw [hsplit]
    calc (∫⁻ y, ENNReal.ofReal (Real.sqrt (Wi y)) * ENNReal.ofReal (Real.sqrt (Wi y) * L₂ x y)) ^ 2
        ≤ ((∫⁻ y, ENNReal.ofReal (Wi y)) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ENNReal.ofReal (Wi y * L₂ x y ^ 2)) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ bot_le hCS 2
      _ = (∫⁻ y, ENNReal.ofReal (Wi y)) * K x := by rw [mul_pow, sq_rpow_half, sq_rpow_half]
      _ = _ := by rw [hmE]
  -- step 4: pointwise bound
  have hstep4 : ∀ x, ENNReal.ofReal (Wj x * ((∫ y, freeKernel κ (x - y) * Wi y) -
      ∫ y, Wi y * Gstar κ ν c y) ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * 4 * (ENNReal.ofReal m ^ 2 *
        ENNReal.ofReal (Wj x * L₁ x ^ 2) + ENNReal.ofReal m * (ENNReal.ofReal (Wj x) * K x)) := by
    intro x
    set D := (∫ y, freeKernel κ (x - y) * Wi y) - ∫ y, Wi y * Gstar κ ν c y
    have h1 : ENNReal.ofReal |D| ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
        (ENNReal.ofReal (m * L₁ x) + J x) := (hstep1 x).trans (hstep2 x)
    have h2 : ENNReal.ofReal (D ^ 2) ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * 4 *
        (ENNReal.ofReal (m * L₁ x) ^ 2 + ENNReal.ofReal m * K x) := by
      have hD : ENNReal.ofReal (D ^ 2) = ENNReal.ofReal |D| ^ 2 := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hD]
      calc ENNReal.ofReal |D| ^ 2
          ≤ (ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal (m * L₁ x) + J x)) ^ 2 :=
            pow_le_pow_left₀ bot_le h1 2
        _ = ENNReal.ofReal (2 * Real.pi)⁻¹ ^ 2 * (ENNReal.ofReal (m * L₁ x) + J x) ^ 2 := by
            rw [mul_pow]
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ ^ 2 * (4 * (ENNReal.ofReal (m * L₁ x) ^ 2 + J x ^ 2)) :=
            mul_le_mul' le_rfl (sq_add_le_four _ _)
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ ^ 2 *
            (4 * (ENNReal.ofReal (m * L₁ x) ^ 2 + ENNReal.ofReal m * K x)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (hstep3 x)))
        _ = _ := by
            rw [show ENNReal.ofReal (2 * Real.pi)⁻¹ ^ 2 = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) from
              (ENNReal.ofReal_pow hc 2).symm]
            ring
    rw [ENNReal.ofReal_mul (hWj0 x)]
    calc ENNReal.ofReal (Wj x) * ENNReal.ofReal (D ^ 2)
        ≤ ENNReal.ofReal (Wj x) * (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * 4 *
          (ENNReal.ofReal (m * L₁ x) ^ 2 + ENNReal.ofReal m * K x)) := mul_le_mul' le_rfl h2
      _ = _ := by
          have e1 : ENNReal.ofReal (m * L₁ x) ^ 2 = ENNReal.ofReal m ^ 2 * ENNReal.ofReal (L₁ x ^ 2) := by
            rw [ENNReal.ofReal_mul hm0, mul_pow, ENNReal.ofReal_pow (hL₁0 x)]
          have e2 : ENNReal.ofReal (Wj x * L₁ x ^ 2) = ENNReal.ofReal (Wj x) * ENNReal.ofReal (L₁ x ^ 2) :=
            ENNReal.ofReal_mul (hWj0 x)
          rw [e1, e2]
          ring
  -- step 5: integrate
  have hKm : Measurable fun x => ENNReal.ofReal (Wj x) * K x :=
    (ENNReal.measurable_ofReal.comp hWjm).mul
      (ENNReal.measurable_ofReal.comp ((hWim.comp measurable_snd).mul
        (hL₂m.pow_const 2))).lintegral_prod_right'
  have hswap : ∫⁻ x, ENNReal.ofReal (Wj x) * K x ≤ ENNReal.ofReal m * ENNReal.ofReal CH := by
    have e : ∀ x, ENNReal.ofReal (Wj x) * K x =
        ∫⁻ y, ENNReal.ofReal (Wj x) * ENNReal.ofReal (Wi y * L₂ x y ^ 2) := fun x =>
      (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hWim.mul
        ((hL₂m.comp (measurable_const.prodMk measurable_id)).pow_const 2)))).symm
    simp_rw [e]
    rw [lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp hWjm).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp ((hWim.comp measurable_snd).mul
        (hL₂m.pow_const 2)))).aemeasurable]
    calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Wj x) * ENNReal.ofReal (Wi y * L₂ x y ^ 2)
        = ∫⁻ y, ENNReal.ofReal (Wi y) *
            ∫⁻ x, ENNReal.ofReal (Wj x * max 0 (Real.log (ν * ‖x - y‖)⁻¹) ^ 2) := by
          refine lintegral_congr fun y => ?_
          have hmy : Measurable fun x => ENNReal.ofReal (Wj x * max 0 (Real.log (ν * ‖x - y‖)⁻¹) ^ 2) :=
            ENNReal.measurable_ofReal.comp (hWjm.mul
              ((hL₂m.comp (measurable_id.prodMk measurable_const)).pow_const 2))
          rw [← lintegral_const_mul _ hmy]
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (hWj0 x), ← ENNReal.ofReal_mul (hWi0 y)]
          congr 1; ring
      _ ≤ ∫⁻ y, ENNReal.ofReal (Wi y) * ENNReal.ofReal CH :=
          lintegral_mono fun y => mul_le_mul' le_rfl (hH y)
      _ = _ := by
          have hmi : Measurable fun y => ENNReal.ofReal (Wi y) := ENNReal.measurable_ofReal.comp hWim
          rw [lintegral_mul_const _ hmi, hmE]
  refine (lintegral_mono hstep4).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top)]
  refine mul_le_mul' le_rfl ?_
  have hm2 : Measurable fun x => ENNReal.ofReal (Wj x * L₁ x ^ 2) :=
    ENNReal.measurable_ofReal.comp (hWjm.mul (hL₁m.pow_const 2))
  rw [lintegral_add_left (hm2.const_mul _), lintegral_const_mul _ hm2, lintegral_const_mul _ hKm]
  exact add_le_add (mul_le_mul' le_rfl hlogm) (by rw [mul_assoc]; exact mul_le_mul' le_rfl hswap)

theorem toL2Fun_eq' {f : Plane → ℝ} (hf : MemLp f 2 volume) : toL2Fun f = hf.toLp f := by
  simp [toL2Fun, hf]

theorem coeFn_toL2Fun' {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (toL2Fun f : Plane → ℝ) =ᵐ[volume] f := by
  rw [toL2Fun_eq' hf]; exact hf.coeFn_toLp

theorem memLp_sqrt' {V : Plane → ℝ} (hV : Integrable V) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) :
    MemLp (fun x => Real.sqrt (V x)) 2 volume := by
  refine (memLp_two_iff_integrable_sq hVm.sqrt.aestronglyMeasurable).2 ?_
  exact hV.congr (Filter.Eventually.of_forall fun z => by simp [Real.sq_sqrt (hV0 z)])

theorem toL2Fun_smul' (c : ℝ) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    toL2Fun (fun x => c * f x) = c • toL2Fun f := by
  rw [toL2Fun_eq' hf, toL2Fun_eq' (hf.const_mul c)]
  exact MemLp.toLp_const_smul c hf

theorem toL2Fun_sum' {ι : Type*} (s : Finset ι) {f : ι → Plane → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    toL2Fun (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, toL2Fun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [toL2Fun_eq' (MemLp.zero' : MemLp (fun _ : Plane => (0 : ℝ)) 2 volume)]
    exact MemLp.toLp_zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : MemLp (fun x => ∑ i ∈ s, f i x) 2 volume :=
      memLp_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum : MemLp (fun x => f a x + ∑ i ∈ s, f i x) 2 volume := hfa.add hs
    rw [toL2Fun_eq' hsum, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi), toL2Fun_eq' hfa,
      toL2Fun_eq' hs]
    exact MemLp.toLp_add hfa hs

end CrossCell

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

open CrossCell in
/-- **The cross-cell bound** `‖Q₀ B_W(k) √W_i‖² ≤ C m_i`. -/
theorem cross_cell_bound_proof (H : ComponentHyp γ W k S S' h₀) :
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ‖(chargeSpace (H.cell n))ᗮ.starProjection
          (bsMul (W n) (k n) (sqrtL2 (H.cell n i)))‖ ^ 2 ≤ C * mass (H.cell n i) Set.univ := by
  obtain ⟨CL0, hCL0⟩ := H.cell_logmoment
  obtain ⟨CP, hCP⟩ := H.cell_price
  obtain ⟨c₀, Cm, hc₀, hmass⟩ := H.cell_mass
  obtain ⟨c₁, C₁, hc₁, -, hL1⟩ := L1_bounds
  set B := max 1 (max CP 0 / c₁)
  have hB : 1 ≤ B := le_max_left _ _
  set CL := max CL0 0
  set Cm' := max Cm 0
  set c4 : ℝ := (2 * Real.pi)⁻¹ ^ 2 * 4
  set Cpair := c4 * Cm' * (CL + 16 * Real.exp 1 * B * logConst ^ 2)
  refine ⟨h₀ * Cpair, ?_⟩
  filter_upwards [H.γ_lim.eventually (gt_mem_nhds one_pos)] with n hγ1 i
  have hγ := H.γ_pos n
  have hγ1' : γ n ≤ 1 := hγ1.le
  have hk := H.k_pos n
  set Wc := H.cell n
  have hc0 : ∀ j x, 0 ≤ Wc j x := fun j => (H.cell_admissible n j).2.1
  have hcm : ∀ j, Measurable (Wc j) := fun j => (H.cell_admissible n j).1
  have hc1 : ∀ j, Integrable (Wc j) := H.cell_integrable n
  set m := ∫ y, Wc i y
  have hm0 : 0 ≤ m := integral_nonneg (hc0 i)
  have hmass_eq : mass (Wc i) Set.univ = m := by simp [mass, m]
  have hmle : m ≤ Cm' * γ n := by
    have := (hmass n i).2; rw [hmass_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le)
  have hν : ∀ j, 0 < H.native n j := fun j => lt_of_lt_of_le one_pos (H.native_ge n j)
  -- the comparison constants `a_j`
  set a : Fin h₀ → ℝ := fun j => ∫ y, Wc i y * Gstar (k n) (H.native n j) (H.centre n j) y
  set Φ : Plane → ℝ := fun x => ∫ y, freeKernel (k n) (x - y) * Wc i y
  -- the per-cell bound
  have hpair : ∀ j, ∫⁻ x, ENNReal.ofReal (Wc j x * (Φ x - a j) ^ 2) ≤
      ENNReal.ofReal (Cpair * m) := by
    intro j
    set ν := H.native n j
    have hlogm : ∫⁻ x, ENNReal.ofReal (Wc j x * Real.log (2 + ν * ‖x - H.centre n j‖) ^ 2) ≤
        ENNReal.ofReal (CL / γ n) := by
      have h := hCL0 n j
      rw [ENNReal.ofReal_div_of_pos hγ, ENNReal.le_div_iff_mul_le (Or.inl (by simp [hγ]))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hp : ∫ x, Wc j x ^ Exps.p (γ n) ≤ B * ν ^ (2 * γ n) * γ n := by
      have h := hCP n j
      have hL := (hL1 (γ n) hγ hγ1').1
      have hL0 : 0 < L1 (γ n) := lt_of_lt_of_le (div_pos hc₁ hγ) hL
      have hI : 0 ≤ ∫ x, Wc j x ^ Exps.p (γ n) :=
        integral_nonneg fun x => Real.rpow_nonneg (hc0 j x) _
      simp only [price, potInt, Measure.restrict_univ] at h
      have hνp : 0 < ν ^ (-(2 * γ n)) := Real.rpow_pos_of_pos (hν j) _
      have hνe : ν ^ (2 * γ n) * ν ^ (-(2 * γ n)) = 1 := by
        rw [← Real.rpow_add (hν j)]; simp
      have h2 : L1 (γ n) * ∫ x, Wc j x ^ Exps.p (γ n) ≤ max CP 0 * ν ^ (2 * γ n) := by
        have h3 : ν ^ (-(2 * γ n)) * (L1 (γ n) * ∫ x, Wc j x ^ Exps.p (γ n)) ≤
            max CP 0 * (ν ^ (-(2 * γ n)) * ν ^ (2 * γ n)) := by
          rw [mul_comm (ν ^ (-(2 * γ n))) (ν ^ (2 * γ n)), hνe, mul_one]
          calc _ ≤ CP := h
            _ ≤ max CP 0 := le_max_left _ _
        have h4 := le_of_mul_le_mul_left (a := ν ^ (-(2 * γ n))) (by linarith) hνp
        nlinarith [Real.rpow_pos_of_pos (hν j) (2 * γ n)]
      have hc1γ : c₁ / γ n * ∫ x, Wc j x ^ Exps.p (γ n) ≤ max CP 0 * ν ^ (2 * γ n) :=
        (mul_le_mul_of_nonneg_right hL hI).trans h2
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at hc1γ
      have hνpos := Real.rpow_pos_of_pos (hν j) (2 * γ n)
      have : ∫ x, Wc j x ^ Exps.p (γ n) ≤ max CP 0 / c₁ * ν ^ (2 * γ n) * γ n := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hνpos.le) hγ.le)
    have hH := lintegral_mul_logPlus_sq_le (hc0 j) (hcm j) hγ hγ1' (hν j) hB
      (H.cell_admissible n j).2.2.1 hp
    have h := pair_bound (hc0 i) (hcm i) (hc1 i) (hc0 j) (hcm j) hk (hν j) (H.centre n j) hlogm hH
    refine h.trans ?_
    rw [← ENNReal.ofReal_pow hm0, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_mul (mul_nonneg hm0 hm0),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCLn : 0 ≤ CL := le_max_right _ _
    have hBl : 0 ≤ 16 * Real.exp 1 * B * logConst ^ 2 := by positivity
    have e1 : m ^ 2 * (CL / γ n) ≤ m * (Cm' * CL) := by
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0
      rw [mul_div_assoc', div_le_iff₀ hγ]
      nlinarith
    have e2 : m * m * (16 * Real.exp 1 * B * logConst ^ 2 / γ n) ≤
        m * (Cm' * (16 * Real.exp 1 * B * logConst ^ 2)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0
      rw [mul_div_assoc', div_le_iff₀ hγ]
      nlinarith
    simp only [Cpair, c4]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ 2)]
  -- the Hilbert-space part
  have hW := H.admissible n
  set A := bsMul (W n) (k n)
  set C := chargeSpace Wc
  set wi := sqrtL2 (Wc i)
  -- `√W √W_j = W_j`, and `√W = √W_j` on the support of `W_j`
  have hcell : ∀ x j, Wc j x ≠ 0 → ∀ l, l ≠ j → Wc l x = 0 := by
    intro x j hj l hlj
    by_contra hl
    exact Set.disjoint_left.1 (H.cells_disjoint n hlj) hl hj
  have hWsum : ∀ x, W n x = ∑ j, Wc j x := fun x => by rw [H.sum_cells n, Finset.sum_apply]
  have hsq : ∀ x j, Wc j x ≠ 0 → Real.sqrt (W n x) = Real.sqrt (Wc j x) := by
    intro x j hj
    rw [hWsum x, Finset.sum_eq_single j (fun l _ hl => hcell x j hj l hl) (by simp)]
  have hsqmul : ∀ y, Real.sqrt (W n y) * Real.sqrt (Wc i y) = Wc i y := by
    intro y
    by_cases hy : Wc i y = 0
    · simp [hy]
    · rw [hsq y i hy, Real.mul_self_sqrt (hc0 i y)]
  -- the field `A √W_i = √W Φ`
  have hkb := isBoundedKernel_bs_of_admissible hγ hW hk
  have hwiae : (wi : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (Wc i y) :=
    coeFn_toL2Fun' (memLp_sqrt' (hc1 i) (hcm i) (hc0 i))
  have hgae : (A wi : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (W n x) * Φ x := by
    have h1 := kernelOp_ae_eq hkb wi
    have h2 := kernelApply_congr (μ := volume)
      (k := fun x y => Real.sqrt (W n x) * freeKernel (k n) (x - y) * Real.sqrt (W n y)) hwiae
    filter_upwards [h1] with x hx
    change (kernelOp volume (bsKernel (W n) (k n)) wi : Plane → ℝ) x = _
    rw [show bsKernel (W n) (k n) = fun x y => Real.sqrt (W n x) * freeKernel (k n) (x - y) *
      Real.sqrt (W n y) from rfl, hx, h2]
    simp only [kernelApply, Φ]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [mul_assoc, mul_assoc, hsqmul y]
  -- the charge `c = Σ_j a_j √W_j`
  have hmemj : ∀ j, MemLp (fun x => Real.sqrt (Wc j x)) 2 volume := fun j =>
    memLp_sqrt' (hc1 j) (hcm j) (hc0 j)
  set cf : Plane → ℝ := fun x => ∑ j, a j * Real.sqrt (Wc j x)
  set c := toL2Fun cf
  have hcC : c ∈ C := by
    have : c = ∑ j, a j • sqrtL2 (Wc j) := by
      simp only [c, cf]
      rw [toL2Fun_sum' _ fun j _ => (hmemj j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toL2Fun_smul' _ (hmemj j)]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcae : (c : Plane → ℝ) =ᵐ[volume] cf :=
    coeFn_toL2Fun' (memLp_finsetSum _ fun j _ => (hmemj j).const_mul _)
  -- `‖Q₀ g‖ ≤ ‖g - c‖`
  have hproj : ‖Cᗮ.starProjection (A wi)‖ ≤ ‖A wi - c‖ := by
    have hP0 : Cᗮ.starProjection c = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hcC
    have : Cᗮ.starProjection (A wi) = Cᗮ.starProjection (A wi - c) := by
      rw [map_sub, hP0, sub_zero]
    rw [this]
    exact (Cᗮ.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) Cᗮ.starProjection_norm_le)
  -- `‖g - c‖² = ∫ Σ_j W_j (Φ - a_j)²`
  set F : Plane → ℝ := fun x => Real.sqrt (W n x) * Φ x - cf x
  have hFae : ((A wi - c : L2) : Plane → ℝ) =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_sub (A wi) c, hgae, hcae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hFsq : ∀ x, F x ^ 2 = ∑ j, Wc j x * (Φ x - a j) ^ 2 := by
    intro x
    by_cases hall : ∀ j, Wc j x = 0
    · have hW0 : W n x = 0 := by rw [hWsum x]; simp [hall]
      simp [F, cf, hall, hW0]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hsum : cf x = a j * Real.sqrt (Wc j x) := by
        simp only [cf]
        rw [Finset.sum_eq_single j (fun l _ hl => by rw [hcell x j hj l hl, Real.sqrt_zero,
          mul_zero]) (by simp)]
      simp only [F]
      rw [hsum, hsq x j hj, Finset.sum_eq_single j (fun l _ hl => by rw [hcell x j hj l hl,
        zero_mul]) (by simp)]
      rw [show Real.sqrt (Wc j x) * Φ x - a j * Real.sqrt (Wc j x) =
        Real.sqrt (Wc j x) * (Φ x - a j) by ring, mul_pow, Real.sq_sqrt (hc0 j x)]
  have hnorm : ‖A wi - c‖ ^ 2 = ∫ x, F x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hΦm : Measurable Φ := by
    have hf : Measurable fun p : Plane × Plane => freeKernel (k n) (p.1 - p.2) * Wc i p.2 :=
      (measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
        (measurable_fst.sub measurable_snd).norm))).mul ((hcm i).comp measurable_snd)
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hterm_m : ∀ j, Measurable fun x => ENNReal.ofReal (Wc j x * (Φ x - a j) ^ 2) := fun j =>
    ENNReal.measurable_ofReal.comp ((hcm j).mul ((hΦm.sub_const _).pow_const 2))
  have hint : ∫ x, F x ^ 2 ≤ h₀ * Cpair * m := by
    have hFm : AEStronglyMeasurable (fun x => F x ^ 2) volume := by
      have : (fun x => F x ^ 2) = fun x => ∑ j, Wc j x * (Φ x - a j) ^ 2 := funext hFsq
      rw [this]
      exact (Finset.measurable_sum _ fun j _ => (hcm j).mul ((hΦm.sub_const _).pow_const 2)).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _) hFm]
    have hl : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ≤ ENNReal.ofReal (h₀ * Cpair * m) := by
      simp_rw [hFsq]
      have e : ∀ x, ENNReal.ofReal (∑ j, Wc j x * (Φ x - a j) ^ 2) =
          ∑ j, ENNReal.ofReal (Wc j x * (Φ x - a j) ^ 2) := fun x =>
        ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hc0 j x) (sq_nonneg _)
      simp_rw [e]
      rw [lintegral_finsetSum _ fun j _ => hterm_m j]
      calc ∑ j, ∫⁻ x, ENNReal.ofReal (Wc j x * (Φ x - a j) ^ 2)
          ≤ ∑ _j : Fin h₀, ENNReal.ofReal (Cpair * m) := Finset.sum_le_sum fun j _ => hpair j
        _ = ENNReal.ofReal (h₀ * Cpair * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            ring_nf
    have hCp : 0 ≤ h₀ * Cpair * m := by
      have : 0 ≤ Cpair := by simp only [Cpair, c4]; positivity
      positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hCp)
  rw [hmass_eq]
  calc ‖Cᗮ.starProjection (A wi)‖ ^ 2 ≤ ‖A wi - c‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hproj 2
    _ = ∫ x, F x ^ 2 := hnorm
    _ ≤ h₀ * Cpair * m := hint

end LTFixedRank
