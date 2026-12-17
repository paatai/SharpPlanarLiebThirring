import LTSmallExp.Comparison.Reduction.Nonfast
import LTSmallExp.Comparison.TraceExp.ElimOnesideBasic
import LTFixedRank.Cut.Fields.Holder

/-!
# Reduction to the active sites: the inner weights by unit squares (paper, Section 9, line 1469)

The estimate behind `inner_point`. If `‖Y‖_{L^q(Q)} ≤ ε` on every lattice unit square `Q`, then
    `∫ |Y| (L e^{-a|y - z|/4} + M 1_{a|y - z| ≤ s}) ≤ ε (32π e^{a/2} L/a² + π(s/a + 3)² M)`:
by Hölder on each square the contribution of `Q` is at most `ε ‖F‖_{L^{q'}(Q)}`. A square has
diameter at most two, so on `Q` the function `e^{-a|y - z|/4}` is at most `e^{a/2}` times its mean
over `Q`, and the sum over the squares is at most `e^{a/2} ∫ e^{-a|y - z|/4} = 32π e^{a/2}/a²`.
The ball `a|y - z| ≤ s` meets at most `π(s/a + 3)²` squares.

The weight `I_i` of `Config.innerWeight` is of this form in band units (`y ↦ κ_n y`), with
`Y = D_m^{band}` (`Config.innerMidBand`), `a = p_i/κ_n`, `z = κ_n x_i` and `s = γ^{10}`
(`ofReal_innerWeight_le`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace InnerPoint

theorem integrable_exp_neg_norm_sub {b : ℝ} (hb : 0 < b) (z : Plane) :
    Integrable fun y : Plane => Real.exp (-(b * ‖y - z‖)) := by
  refine ⟨(by fun_prop : Continuous fun y : Plane => Real.exp (-(b * ‖y - z‖))).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le),
    LTFixedRank.lintegral_exp_neg_norm hb z]
  exact ENNReal.ofReal_lt_top

/-- On a lattice unit square `Q`, `e^{-a|x - z|/4} ≤ e^{a/2} ∫_Q e^{-a|y - z|/4}`. -/
theorem exp_le_setIntegral {a : ℝ} (ha : 0 < a) (z : Plane) {n : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ unitSquare n) :
    Real.exp (-(a * dist x z / 4)) ≤
      Real.exp (a / 2) * ∫ y in unitSquare n, Real.exp (-(a / 4 * ‖y - z‖)) := by
  have hint := (integrable_exp_neg_norm_sub (b := a / 4) (by positivity) z).integrableOn
    (s := unitSquare n)
  have h1 : ∀ y ∈ unitSquare n, Real.exp (-(a / 2)) * Real.exp (-(a * dist x z / 4)) ≤
      Real.exp (-(a / 4 * ‖y - z‖)) := by
    intro y hy
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 := Oneside.dist_le_two_of_mem_unitSquare hy hx
    have h3 := dist_triangle y x z
    rw [dist_eq_norm y z] at h3
    nlinarith
  have hQ : volume (unitSquare n) = 1 := Oneside.volume_unitSquare n
  have h2 := setIntegral_mono_on (integrableOn_const (by rw [hQ]; exact ENNReal.one_ne_top)) hint
    (Oneside.measurableSet_unitSquare n) h1
  rw [setIntegral_const, measureReal_def, hQ, ENNReal.toReal_one, one_smul] at h2
  have h3 : Real.exp (-(a * dist x z / 4)) =
      Real.exp (a / 2) * (Real.exp (-(a / 2)) * Real.exp (-(a * dist x z / 4))) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

theorem eLpNorm_unitSquare_le_of_le {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    {n : Fin 2 → ℤ} {C : ℝ} (hC : ∀ x ∈ unitSquare n, ‖f x‖ ≤ C) (q : ℝ≥0∞) :
    eLpNorm f q (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal C := by
  have hb := eLpNorm_le_of_ae_bound (p := q) hf.restrict
    ((ae_restrict_iff' (Oneside.measurableSet_unitSquare n)).2 (Eventually.of_forall hC))
  rwa [Measure.restrict_apply_univ, Oneside.volume_unitSquare, ENNReal.one_rpow, one_mul] at hb

/-- `Σ_Q ‖L e^{-a|· - z|/4}‖_{L^q(Q)} ≤ 32π e^{a/2} L/a²`. -/
theorem tsum_eLpNorm_exp_le {a : ℝ} (ha : 0 < a) (z : Plane) {L : ℝ} (hL : 0 ≤ L)
    (q : ℝ≥0∞) :
    ∑' n : Fin 2 → ℤ, eLpNorm (fun x => L * Real.exp (-(a * dist x z / 4))) q
        (volume.restrict (unitSquare n)) ≤
      ENNReal.ofReal (L * Real.exp (a / 2) * (32 * Real.pi / a ^ 2)) := by
  have hint := integrable_exp_neg_norm_sub (b := a / 4) (by positivity) z
  have hm : AEStronglyMeasurable (fun x : Plane => L * Real.exp (-(a * dist x z / 4))) volume :=
    (by fun_prop : Continuous fun x : Plane => L * Real.exp (-(a * dist x z / 4))).aestronglyMeasurable
  have hsq : ∀ n : Fin 2 → ℤ, eLpNorm (fun x => L * Real.exp (-(a * dist x z / 4))) q
      (volume.restrict (unitSquare n)) ≤
      ENNReal.ofReal (L * Real.exp (a / 2)) *
        ∫⁻ y in unitSquare n, ENNReal.ofReal (Real.exp (-(a / 4 * ‖y - z‖))) := by
    intro n
    refine (eLpNorm_unitSquare_le_of_le hm (C := L * Real.exp (a / 2) *
      ∫ y in unitSquare n, Real.exp (-(a / 4 * ‖y - z‖))) (fun x hx => ?_) q).trans (le_of_eq ?_)
    · rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_le_setIntegral ha z hx) hL
    · rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  calc ∑' n : Fin 2 → ℤ, eLpNorm (fun x => L * Real.exp (-(a * dist x z / 4))) q
        (volume.restrict (unitSquare n))
      ≤ ∑' n : Fin 2 → ℤ, ENNReal.ofReal (L * Real.exp (a / 2)) *
          ∫⁻ y in unitSquare n, ENNReal.ofReal (Real.exp (-(a / 4 * ‖y - z‖))) :=
        tsum_le_tsum hsq
    _ = ENNReal.ofReal (L * Real.exp (a / 2)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(a / 4 * ‖y - z‖))) := by
        rw [ENNReal.tsum_mul_left, ← Oneside.lintegral_eq_tsum_unitSquare]
    _ = ENNReal.ofReal (L * Real.exp (a / 2) * (32 * Real.pi / a ^ 2)) := by
        rw [LTFixedRank.lintegral_exp_neg_norm (by positivity) z,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

open Classical in
/-- `Σ_Q ‖M 1_{a|· - z| ≤ s}‖_{L^q(Q)} ≤ π(s/a + 3)² M`. -/
theorem tsum_eLpNorm_indicator_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (z : Plane) {M : ℝ}
    (hM : 0 ≤ M) (q : ℝ≥0∞) :
    ∑' n : Fin 2 → ℤ, eLpNorm
        (fun x => M * Set.indicator {x | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x) q
        (volume.restrict (unitSquare n)) ≤
      ENNReal.ofReal (M * ((s / a + 3) ^ 2 * Real.pi)) := by
  have hmeas : MeasurableSet {x : Plane | a * dist x z ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  have hm : AEStronglyMeasurable
      (fun x => M * Set.indicator {x : Plane | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x) volume :=
    ((measurable_const.indicator hmeas).const_mul M).aestronglyMeasurable
  have hsq : ∀ n : Fin 2 → ℤ, eLpNorm
      (fun x => M * Set.indicator {x | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x) q
      (volume.restrict (unitSquare n)) ≤
      ENNReal.ofReal M * (if (unitSquare n ∩ ball z (s / a + 1)).Nonempty then 1 else 0) := by
    intro n
    split_ifs with hne
    · rw [mul_one]
      refine eLpNorm_unitSquare_le_of_le hm (fun x _ => ?_) q
      rw [Real.norm_of_nonneg (mul_nonneg hM (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
      by_cases hx : x ∈ {x : Plane | a * dist x z ≤ s}
      · rw [Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, mul_zero]; exact hM
    · rw [mul_zero, nonpos_iff_eq_zero]
      refine eLpNorm_eq_zero_of_ae_zero ?_
      rw [EventuallyEq, ae_restrict_iff' (Oneside.measurableSet_unitSquare n)]
      refine Eventually.of_forall fun x hx => ?_
      have hx' : x ∉ {x : Plane | a * dist x z ≤ s} := by
        intro hx'
        refine hne ⟨x, hx, ?_⟩
        rw [mem_ball]
        have : dist x z ≤ s / a := by
          rw [le_div_iff₀ ha, mul_comm]; exact hx'
        linarith
      simp [Set.indicator_of_notMem hx']
  calc ∑' n : Fin 2 → ℤ, eLpNorm
        (fun x => M * Set.indicator {x | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x) q
        (volume.restrict (unitSquare n))
      ≤ ∑' n : Fin 2 → ℤ, ENNReal.ofReal M *
          (if (unitSquare n ∩ ball z (s / a + 1)).Nonempty then 1 else 0) :=
        tsum_le_tsum hsq
    _ = ENNReal.ofReal M *
          ∑' n : Fin 2 → ℤ, (if (unitSquare n ∩ ball z (s / a + 1)).Nonempty then 1 else 0) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((s / a + 1 + 2) ^ 2 * Real.pi) := by
        gcongr
        exact Oneside.tsum_unitSquare_meet_le z (by positivity)
    _ = ENNReal.ofReal (M * ((s / a + 3) ^ 2 * Real.pi)) := by
        rw [← ENNReal.ofReal_mul hM]
        congr 2
        ring

/-- The lattice estimate: if `‖Y‖_{L^q(Q)} ≤ ε` on every unit square `Q`, then
`∫ |Y| (L e^{-a|y - z|/4} + M 1_{a|y - z| ≤ s}) ≤ ε (32π e^{a/2} L/a² + π(s/a + 3)² M)`. -/
theorem lintegral_mul_le {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε) {Y : Plane → ℝ}
    (hY : AEStronglyMeasurable Y volume)
    (hYQ : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    {a s L M : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hL : 0 ≤ L) (hM : 0 ≤ M) (z : Plane) :
    ∫⁻ x, ‖Y x * (L * Real.exp (-(a * dist x z / 4)) +
        M * Set.indicator {x | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x)‖ₑ ≤
      ENNReal.ofReal (ε * (L * Real.exp (a / 2) * (32 * Real.pi / a ^ 2) +
        M * ((s / a + 3) ^ 2 * Real.pi))) := by
  set F₁ : Plane → ℝ := fun x => L * Real.exp (-(a * dist x z / 4)) with hF₁
  set F₂ : Plane → ℝ := fun x => M * Set.indicator {x | a * dist x z ≤ s} (fun _ => (1 : ℝ)) x
    with hF₂
  have hq' := Real.HolderConjugate.conjExponent hq
  have hF₁m : AEStronglyMeasurable F₁ volume :=
    (by fun_prop : Continuous fun x : Plane => L * Real.exp (-(a * dist x z / 4))).aestronglyMeasurable
  have hF₂m : AEStronglyMeasurable F₂ volume :=
    ((measurable_const.indicator (measurableSet_le (by fun_prop) measurable_const)).const_mul
      M).aestronglyMeasurable
  have hp1 : 1 ≤ ENNReal.ofReal (Real.conjExponent q) :=
    ENNReal.one_le_ofReal.2 hq'.symm.lt.le
  have h1 := lintegral_mul_le_tsum_unitSquare hq' hY (hF₁m.add hF₂m)
  calc ∫⁻ x, ‖Y x * (F₁ x + F₂ x)‖ₑ
      ≤ ∑' n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) *
          eLpNorm (F₁ + F₂) (ENNReal.ofReal (Real.conjExponent q))
            (volume.restrict (unitSquare n)) := h1
    _ ≤ ∑' n, ENNReal.ofReal ε *
          (eLpNorm F₁ (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict (unitSquare n)) +
            eLpNorm F₂ (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict (unitSquare n))) :=
        tsum_le_tsum fun n => mul_le_mul' (hYQ n) (eLpNorm_add_le hp1)
    _ = ENNReal.ofReal ε *
          (∑' n, eLpNorm F₁ (ENNReal.ofReal (Real.conjExponent q))
              (volume.restrict (unitSquare n)) +
            ∑' n, eLpNorm F₂ (ENNReal.ofReal (Real.conjExponent q))
              (volume.restrict (unitSquare n))) := by
        rw [ENNReal.tsum_mul_left, tsum_add]
    _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (L * Real.exp (a / 2) * (32 * Real.pi / a ^ 2)) +
          ENNReal.ofReal (M * ((s / a + 3) ^ 2 * Real.pi))) := by
        gcongr
        · exact tsum_eLpNorm_exp_le ha z hL _
        · exact tsum_eLpNorm_indicator_le ha hs z hM _
    _ = ENNReal.ofReal (ε * (L * Real.exp (a / 2) * (32 * Real.pi / a ^ 2) +
          M * ((s / a + 3) ^ 2 * Real.pi))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hε]

/-- The constants: for `0 < γ < 1/2`, `β ≥ 0` and `e^{-2} ≤ a ≤ 8`,
`log²(1/γ) e^{a/2} 32π/a² + (1 + β/γ)² π(γ^{10}/a + 3)² ≤ 32π e⁸ (1 + (1 + β)²) γ⁻²`. -/
theorem bracket_le {g β a : ℝ} (hg0 : 0 < g) (hg1 : g < 1 / 2) (hβ : 0 ≤ β) (ha8 : a ≤ 8)
    (hae : Real.exp (-2) ≤ a) :
    Real.log (1 / g) ^ 2 * Real.exp (a / 2) * (32 * Real.pi / a ^ 2) +
        (1 + β / g) ^ 2 * ((g ^ 10 / a + 3) ^ 2 * Real.pi) ≤
      32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2) * (g ^ 2)⁻¹ := by
  have ha : 0 < a := (Real.exp_pos _).trans_le hae
  have hpi := Real.pi_pos
  have he2 : Real.exp 2 ≤ 8 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h := Real.exp_one_lt_d9.le
    rw [e]
    exact (mul_le_mul h h (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have h1 : Real.exp (a / 2) ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith)
  have h2 : 32 * Real.pi / a ^ 2 ≤ 32 * Real.pi * Real.exp 4 := by
    have hsq : Real.exp (-2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hae 2
    have e : Real.exp 4 * Real.exp (-2) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have h4 : 1 ≤ Real.exp 4 * a ^ 2 :=
      calc (1 : ℝ) = Real.exp 4 * Real.exp (-2) ^ 2 := e.symm
        _ ≤ Real.exp 4 * a ^ 2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    rw [div_le_iff₀ (by positivity)]
    calc 32 * Real.pi = 32 * Real.pi * 1 := (mul_one _).symm
      _ ≤ 32 * Real.pi * (Real.exp 4 * a ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 32 * Real.pi * Real.exp 4 * a ^ 2 := by ring
  have h3 : g ^ 10 / a ≤ 1 := by
    rw [div_le_one ha]
    have hg10 : g ^ 10 ≤ (1 / 2) ^ 10 := pow_le_pow_left₀ hg0.le hg1.le 10
    have he : (1 / 2 : ℝ) ^ 10 ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      exact le_trans (by norm_num) (inv_anti₀ (Real.exp_pos 2) he2)
    linarith
  have hL : Real.log (1 / g) ^ 2 ≤ (g ^ 2)⁻¹ := by
    have h0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
    have h1 : Real.log (1 / g) ≤ 1 / g :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc Real.log (1 / g) ^ 2 ≤ (1 / g) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (g ^ 2)⁻¹ := by rw [one_div, inv_pow]
  have hM : (1 + β / g) ^ 2 ≤ (1 + β) ^ 2 * (g ^ 2)⁻¹ := by
    have e : 1 + β / g = (g + β) / g := by field_simp
    calc (1 + β / g) ^ 2 = (g + β) ^ 2 * (g ^ 2)⁻¹ := by rw [e, div_pow, div_eq_mul_inv]
      _ ≤ (1 + β) ^ 2 * (g ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (by positivity)
  have he8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have he81 : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have hb1 : Real.log (1 / g) ^ 2 * Real.exp (a / 2) * (32 * Real.pi / a ^ 2) ≤
      32 * Real.pi * Real.exp 8 * Real.log (1 / g) ^ 2 :=
    calc Real.log (1 / g) ^ 2 * Real.exp (a / 2) * (32 * Real.pi / a ^ 2) ≤
          Real.log (1 / g) ^ 2 * Real.exp 4 * (32 * Real.pi * Real.exp 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 (by positivity)
          (by positivity)
      _ = 32 * Real.pi * Real.exp 8 * Real.log (1 / g) ^ 2 := by rw [he8]; ring
  have hb2 : (1 + β / g) ^ 2 * ((g ^ 10 / a + 3) ^ 2 * Real.pi) ≤
      32 * Real.pi * Real.exp 8 * (1 + β / g) ^ 2 := by
    have hs : (g ^ 10 / a + 3) ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : g ^ 10 / a + 3 ≤ 4) 2).trans
        (by norm_num)
    have h16 : 16 * Real.pi ≤ 32 * Real.pi * Real.exp 8 :=
      calc 16 * Real.pi ≤ 32 * Real.pi * 1 := by linarith
        _ ≤ 32 * Real.pi * Real.exp 8 := mul_le_mul_of_nonneg_left he81 (by positivity)
    calc (1 + β / g) ^ 2 * ((g ^ 10 / a + 3) ^ 2 * Real.pi) ≤
          (1 + β / g) ^ 2 * (16 * Real.pi) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hpi.le) (sq_nonneg _)
      _ ≤ (1 + β / g) ^ 2 * (32 * Real.pi * Real.exp 8) :=
        mul_le_mul_of_nonneg_left h16 (sq_nonneg _)
      _ = 32 * Real.pi * Real.exp 8 * (1 + β / g) ^ 2 := by ring
  calc _ ≤ 32 * Real.pi * Real.exp 8 * Real.log (1 / g) ^ 2 +
        32 * Real.pi * Real.exp 8 * (1 + β / g) ^ 2 := add_le_add hb1 hb2
    _ ≤ 32 * Real.pi * Real.exp 8 * (g ^ 2)⁻¹ +
        32 * Real.pi * Real.exp 8 * ((1 + β) ^ 2 * (g ^ 2)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by positivity))
        (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = 32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2) * (g ^ 2)⁻¹ := by ring

/-- The weight `I_i` in band units: with `a = p_i/κ_n` and `z = κ_n x_i`,
`I_i ≤ ∫ |D_m^{band}| (log²(1/γ) e^{-a|x - z|/4} + (1 + β/γ)² 1_{a|x - z| ≤ γ^{10}})`. -/
theorem ofReal_innerWeight_le {ι : Type*} [Fintype ι] (cfg : Config ι) (g β : ℝ) (n : ℤ)
    (i : ι) :
    ENNReal.ofReal (cfg.innerWeight g β n i) ≤
      ∫⁻ x, ‖cfg.innerMidBand g n x *
        (Real.log (1 / g) ^ 2 *
            Real.exp (-(cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) / 4)) +
          (1 + β / g) ^ 2 * Set.indicator
            {x | cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) ≤ g ^ 10}
            (fun _ => (1 : ℝ)) x)‖ₑ := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set f : Plane → ℝ := fun y => Real.log (1 / g) ^ 2 *
      Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) + (1 + β / g) ^ 2 *
        Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y with hf
  have hf0 : ∀ y, 0 ≤ cfg.innerMid g n y * f y := fun y =>
    mul_nonneg (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y)
      (add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
  have hF : ∀ x, f ((bandMom g n)⁻¹ • x) = Real.log (1 / g) ^ 2 *
      Real.exp (-(cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) / 4)) +
        (1 + β / g) ^ 2 * Set.indicator
          {x | cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) ≤ g ^ 10}
          (fun _ => (1 : ℝ)) x := by
    intro x
    have e : cfg.pl g i * dist ((bandMom g n)⁻¹ • x) (cfg.x i) =
        cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) := by
      rw [← Oneside.dist_inv_smul hκ x (cfg.x i)]
      field_simp
    simp only [hf, Set.indicator, Set.mem_ofPred_eq, e]
  have e : ∀ x, ‖cfg.innerMidBand g n x *
      (Real.log (1 / g) ^ 2 *
          Real.exp (-(cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) / 4)) +
        (1 + β / g) ^ 2 * Set.indicator
          {x | cfg.pl g i / bandMom g n * dist x (bandMom g n • cfg.x i) ≤ g ^ 10}
          (fun _ => (1 : ℝ)) x)‖ₑ =
      ENNReal.ofReal ((bandMom g n)⁻¹ ^ 2) *
        ENNReal.ofReal (cfg.innerMid g n ((bandMom g n)⁻¹ • x) * f ((bandMom g n)⁻¹ • x)) := by
    intro x
    have hY : cfg.innerMidBand g n x =
        (bandMom g n)⁻¹ ^ 2 * cfg.innerMid g n ((bandMom g n)⁻¹ • x) := by
      show (bandMom g n)⁻¹ ^ 2 * cfg.innerMid g n (0 + (bandMom g n)⁻¹ • x) = _
      rw [zero_add]
    rw [← hF x, hY, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hf0 _))
  have hcv := Oneside.lintegral_comp_inv_smul_eq hκ
    (fun y => ENNReal.ofReal (cfg.innerMid g n y * f y))
  rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcv, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_pow, inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]
  exact Oneside.ofReal_integral_le hf0

end InnerPoint

end LTSmallExp.Comparison
