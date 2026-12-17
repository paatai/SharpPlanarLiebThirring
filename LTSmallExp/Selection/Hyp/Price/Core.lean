import LTSmallExp.Selection.Hyp.Price.Sites
import LTSmallExp.Selection.Asymp
import LTFixedRank.Cut.Fields.Holder

/-!
# Cores, inner pieces and tails of a good state

For the configuration of a good state (paper, lines 2000–2036), under the scale facts
`ScaleOK g β b` (which hold for small `g` when `0 < β` and `5β < b`):
* `|C_i - E_i|^p` is dominated by `4 (e^{-1/g} t_i²)^p` on `B(x_i, e^{-β/g}/t_i)`, by `4 f_i^p`
  and by `Σ f_l^p` over the older sites `l` with `t_l ≤ g^{-5} t_i` whose marked disk meets that
  ball (`Good.abs_C_sub_E_rpow_le`). Indeed on the core, if no older marked disk covers the point,
  `W ≤ R^{(k(i))} ≤ W + e^{-1/g} t_i²`; otherwise `E_i` vanishes and `W ≤ f_{l₀}` for the oldest
  covering label `l₀`, which is slow (`t_{l₀} ≤ g^{-5} t_i` by the definition of the core) and
  whose piece vanishes at the point. Hence, by dyadic packing,
  `𝒫(|C_i - E_i|) ≤ (16 L₁ e^{-1/g} + 8 ε_J + 144 g^{-11} ε_J) t_i^r`.
* `D_j^p ≤ Σ f_l^p` over the sites `l` with `t_l ≤ t_j` whose marked disk meets `B_j`
  (`Good.D_rpow_le`), so `𝒫(D_j) ≤ 324 g^{-11} ε_J t_j^r`.
* `0 ≤ σ_i ≤ H_i` (`tail_le_profile`), so `𝒫(σ_i) ≤ L₁ e^{-1/g} t_i^r`.
* Consequently `𝒫(|C_i - F_i|)` and `𝒫(|Y_i - F_i|)` are `≤ e^{-J/12} t_i^r` for small `g`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection.HypEst

open LTFixedRank.Exps (p r)
open Comparison (profile)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ} {s : List Gen}

/-! ### Scale facts -/

/-- The scale facts used for the estimates of this file. -/
structure ScaleOK (g β b : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1
  β_pos : 0 < β
  K_ge : 2 ≤ Scales.K g
  JK : 2 * Scales.K g ≤ a₀ * Scales.J g
  gβ : g ^ (-5 : ℝ) * Real.exp (-β / g) ≤ 1
  bβ : 2 * Real.exp (-b / g) < Real.exp (-(4 * β) / g)

namespace ScaleOK

variable (h : ScaleOK g β b)
include h

theorem K_pos : 0 < Scales.K g := by linarith [h.K_ge]

theorem one_le_K : 1 ≤ Scales.K g := by linarith [h.K_ge]

theorem two_le_J : 2 ≤ a₀ * Scales.J g := by linarith [h.K_ge, h.JK]

theorem J_pos : 0 < Scales.J g := Scales.J_pos h.g_pos

theorem exp_le_one : Real.exp (-β / g) ≤ 1 :=
  Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [h.β_pos]) h.g_pos.le)

theorem exp4_lt : Real.exp (-(4 * β) / g) < Real.exp (-β / g) :=
  Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith [h.β_pos]) h.g_pos)

theorem exp4_le3 : Real.exp (-(4 * β) / g) ≤ Real.exp (-(3 * β) / g) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [h.β_pos]) h.g_pos.le)

theorem exp_b_le : 2 * Real.exp (-b / g) ≤ 1 := h.bβ.le.trans (h.exp4_lt.le.trans h.exp_le_one)

theorem two_exp_lt : 2 * Real.exp (-b / g) < Real.exp (-β / g) := h.bβ.trans h.exp4_lt

theorem exp_lt_K : Real.exp (-b / g) < Scales.K g := by
  have := h.exp_b_le
  have := Real.exp_pos (-b / g)
  linarith [h.K_ge]

theorem one_le_p : 1 ≤ p g := by simp only [p]; linarith [h.g_pos]

theorem p_pos : 0 < p g := by linarith [h.one_le_p]

theorem p_le_two : p g ≤ 2 := by simp only [p]; linarith [h.g_le]

theorem two_rpow_p_le : (2 : ℝ) ^ p g ≤ 4 := by
  calc (2 : ℝ) ^ p g ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h.p_le_two
    _ = 4 := by norm_num

theorem four_rpow_p_le : (4 : ℝ) ^ p g ≤ 16 := by
  calc (4 : ℝ) ^ p g ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.p_le_two
    _ = 16 := by norm_num

/-- `g^{-1} ≤ g^{-11}`. -/
theorem inv_le_rpow : 1 / g ≤ g ^ (-11 : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge h.g_pos h.g_le (by norm_num)

end ScaleOK

theorem eventually_scaleOK (hβ : 0 < β) (hβb : 5 * β < b) :
    ∀ᶠ g in 𝓝[>] 0, ScaleOK g β b := by
  have hb4 : 0 < (b - 4 * β) / 2 := by linarith
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 ((b - 4 * β) / 2) from lt_min one_pos hb4),
    Scales.tendsto_K.eventually_ge_atTop 2,
    eventually_mul_rpow_neg_le (a := 39 / 1000) (a' := 50 / 1000) (C := 10000) (by norm_num),
    eventually_exp_neg_le (a := 1) (c := β) (C := 1) (N := 5) one_pos hβ one_pos]
    with g (hg : 0 < g) hg1 hK hKJ hexp
  have hg1' : g < 1 := hg1.2.trans_le (min_le_left _ _)
  have hgb : g < (b - 4 * β) / 2 := hg1.2.trans_le (min_le_right _ _)
  refine ⟨hg, hg1'.le, hβ, hK, ?_, ?_, ?_⟩
  · have e1 : Scales.K g = g ^ (-(39 / 1000 : ℝ)) := rfl
    have e2 : Scales.J g = g ^ (-(50 / 1000 : ℝ)) := rfl
    rw [e1, e2]
    unfold a₀
    linarith
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← neg_div, one_mul] at hexp
    calc g ^ (-5 : ℝ) * Real.exp (-β / g) ≤ g ^ (-5 : ℝ) * g ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hg.le _)
      _ = 1 := by rw [← Real.rpow_add hg]; norm_num
  · have h2 : 2 < Real.exp ((b - 4 * β) / g) := by
      have : 1 ≤ (b - 4 * β) / g := by rw [le_div_iff₀ hg]; linarith
      linarith [Real.add_one_lt_exp (show (b - 4 * β) / g ≠ 0 by positivity)]
    calc 2 * Real.exp (-b / g) < Real.exp ((b - 4 * β) / g) * Real.exp (-b / g) :=
          mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
      _ = Real.exp (-(4 * β) / g) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring

/-! ### Integrals of profiles -/

theorem integrable_exp_neg_dist {a : ℝ} (ha : 0 < a) (x : Plane) :
    Integrable fun y : Plane => Real.exp (-(a * dist y x)) := by
  have hm : AEStronglyMeasurable (fun y : Plane => Real.exp (-(a * dist y x))) volume :=
    (by fun_prop : Continuous fun y : Plane => Real.exp (-(a * dist y x))).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  simp_rw [dist_eq_norm]
  rw [LTFixedRank.lintegral_exp_neg_norm ha x]
  exact ENNReal.ofReal_lt_top

theorem integral_exp_neg_dist {a : ℝ} (ha : 0 < a) (x : Plane) :
    ∫ y : Plane, Real.exp (-(a * dist y x)) = 2 * Real.pi / a ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (Real.exp_pos _).le)
    (integrable_exp_neg_dist ha x).aestronglyMeasurable]
  simp_rw [dist_eq_norm]
  rw [LTFixedRank.lintegral_exp_neg_norm ha x, ENNReal.toReal_ofReal (by positivity)]

theorem profile_rpow_eq {t : ℝ} (x y : Plane) :
    profile g t x y ^ p g =
      (Real.exp (-(1 / g)) * t ^ 2) ^ p g * Real.exp (-(10 ^ 5 * p g * t * dist y x)) := by
  unfold profile
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

theorem integrable_profile_rpow (hg : 0 < g) {t : ℝ} (ht : 0 < t) (x : Plane) :
    Integrable fun y => profile g t x y ^ p g := by
  simp_rw [profile_rpow_eq (g := g) (t := t) x]
  exact (integrable_exp_neg_dist (a := 10 ^ 5 * p g * t)
    (by have := LTFixedRank.Exps.p_pos hg; positivity) x).const_mul _

/-- `(t²)^p = t² t^r`. -/
theorem sq_rpow_p {t : ℝ} (ht : 0 < t) : (t ^ 2) ^ p g = t ^ 2 * t ^ r g := by
  have e1 : (t ^ 2 : ℝ) = t ^ (2 : ℝ) := (Real.rpow_two t).symm
  conv_lhs => rw [e1, ← Real.rpow_mul ht.le, show (2 : ℝ) * p g = 2 + r g by simp only [p, r]; ring,
    Real.rpow_add ht, Real.rpow_two]

/-- `∫ H^p ≤ e^{-1/g} t^r` for the profile `H` of momentum `t`. -/
theorem integral_profile_rpow_le (hg : 0 < g) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∫ y, profile g t x y ^ p g ≤ Real.exp (-(1 / g)) * t ^ r g := by
  have hp1 : 1 ≤ p g := by simp only [p]; linarith
  have hp0 : 0 < p g := by linarith
  simp_rw [profile_rpow_eq (g := g) (t := t) x]
  rw [integral_const_mul, integral_exp_neg_dist (by positivity) x,
    Real.mul_rpow (Real.exp_pos _).le (by positivity), sq_rpow_p ht]
  have he : Real.exp (-(1 / g)) ^ p g ≤ Real.exp (-(1 / g)) := by
    calc Real.exp (-(1 / g)) ^ p g ≤ Real.exp (-(1 / g)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _)
            (Real.exp_le_one_iff.2 (by have : 0 < 1 / g := by positivity
                                       linarith)) hp1
      _ = Real.exp (-(1 / g)) := Real.rpow_one _
  have hc : 2 * Real.pi / (10 ^ 5 * p g) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_lt_four]
  have e : Real.exp (-(1 / g)) ^ p g * (t ^ 2 * t ^ r g) * (2 * Real.pi / (10 ^ 5 * p g * t) ^ 2) =
      Real.exp (-(1 / g)) ^ p g * t ^ r g * (2 * Real.pi / (10 ^ 5 * p g) ^ 2) := by
    field_simp
  rw [e]
  calc Real.exp (-(1 / g)) ^ p g * t ^ r g * (2 * Real.pi / (10 ^ 5 * p g) ^ 2) ≤
        Real.exp (-(1 / g)) * t ^ r g * 1 := by
        gcongr
    _ = Real.exp (-(1 / g)) * t ^ r g := mul_one _

/-! ### Potentials of the configuration -/

theorem C_eq (i : Site s) :
    (config g β V s).C g i = (core g β s i).indicator (trimmed g V s) := rfl

theorem D_eq (j : Site s) :
    (config g β V s).D g j = (inner g β s j).indicator (trimmed g V s) := rfl

theorem tail_eq (i : Site s) :
    (config g β V s).tail g i = (assign g s i).indicator fun y => V y - trimmed g V s y := rfl

theorem isPot_trimmed (hV : IsPot g V) : IsPot g (trimmed g V s) :=
  hV.of_le (measurable_trimmed hV.measurable s) (trimmed_nonneg s) (trimmed_le hV.nonneg s)

theorem isPot_C (hV : IsPot g V) (i : Site s) : IsPot g ((config g β V s).C g i) :=
  (isPot_trimmed hV).indicator (measurableSet_core g β s i)

theorem isPot_D (hV : IsPot g V) (j : Site s) : IsPot g ((config g β V s).D g j) :=
  (isPot_trimmed hV).indicator (measurableSet_inner g β s j)

theorem tail_nonneg (hV0 : ∀ y, 0 ≤ V y) (i : Site s) (y : Plane) :
    0 ≤ (config g β V s).tail g i y := by
  rw [tail_eq]
  exact Set.indicator_nonneg (fun y _ => sub_nonneg.2 (trimmed_le hV0 s y)) y

theorem isPot_tail (hV : IsPot g V) (i : Site s) : IsPot g ((config g β V s).tail g i) := by
  refine hV.of_le ?_ (tail_nonneg hV.nonneg i) fun y => ?_
  · rw [tail_eq]
    exact (hV.measurable.sub (measurable_trimmed hV.measurable s)).indicator
      (measurableSet_assign g s i)
  · rw [tail_eq]
    by_cases hy : y ∈ assign g s i
    · rw [Set.indicator_of_mem hy]
      linarith [trimmed_nonneg (g := g) (V := V) s y]
    · rw [Set.indicator_of_notMem hy]
      exact hV.nonneg y

theorem isPot_Y (hV : IsPot g V) (i : Site s) : IsPot g ((config g β V s).Y g i) :=
  (isPot_C hV i).add (isPot_tail hV i)

/-- `σ_i ≤ H_i`: on the assignment set of `i`, `V - W ≤ max_l H_l = H_i`. -/
theorem tail_le_profile (i : Site s) (y : Plane) :
    (config g β V s).tail g i y ≤ profile g i.t i.x y := by
  rw [tail_eq]
  by_cases hy : y ∈ assign g s i
  · rw [Set.indicator_of_mem hy]
    have hsup : (⨆ l : Site s, profile g l.t l.x y) ≤ profile g i.t i.x y := by
      have : Nonempty (Site s) := ⟨i⟩
      refine ciSup_le fun l => ?_
      rcases hy l with h | h
      · exact h.le
      · exact h.1.le
    have hW : V y - ⨆ l : Site s, profile g l.t l.x y ≤ trimmed g V s y := le_max_left _ _
    linarith
  · rw [Set.indicator_of_notMem hy]
    exact profile_nonneg _ _ _ _

/-- `𝒫(σ_i) ≤ L₁ e^{-1/g} t_i^r`. -/
theorem price_tail_le (hg : 0 < g) (hV : IsPot g V) {i : Site s} (hti : 0 < i.t) :
    price g ((config g β V s).tail g i) ≤ LTFixedRank.L1 g * Real.exp (-(1 / g)) * i.t ^ r g := by
  have hp0 := LTFixedRank.Exps.p_pos hg
  rw [price_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (integral_profile_rpow_le hg hti i.x))
    (L1_nonneg g)
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun y => Real.rpow_nonneg (tail_nonneg hV.nonneg i y) _)
    (integrable_profile_rpow hg hti i.x) (Eventually.of_forall fun y =>
      Real.rpow_le_rpow (tail_nonneg hV.nonneg i y) (tail_le_profile i y) hp0.le)

/-! ### Labels near a core and near a marked disk -/

open Classical in
/-- The older sites `l` with `t_l ≤ g^{-5} t_i` whose marked disk meets
`B(x_i, e^{-β/g}/t_i)`. -/
def olderSlow (g β : ℝ) (s : List Gen) (i : Site s) : Finset (Site s) :=
  Finset.univ.filter fun l => l.gen < i.gen ∧ l.t ≤ g ^ (-5 : ℝ) * i.t ∧
    dist l.x i.x < 2 * Scales.K g / l.t + Real.exp (-β / g) / i.t

open Classical in
/-- The sites `l` with `t_l ≤ t_j` whose marked disk meets `B_j`. -/
def slowerNear (g : ℝ) (s : List Gen) (j : Site s) : Finset (Site s) :=
  Finset.univ.filter fun l => l.t ≤ j.t ∧
    dist l.x j.x < 2 * Scales.K g / l.t + 2 * Scales.K g / j.t

theorem mem_olderSlow {i l : Site s} : l ∈ olderSlow g β s i ↔
    l.gen < i.gen ∧ l.t ≤ g ^ (-5 : ℝ) * i.t ∧
      dist l.x i.x < 2 * Scales.K g / l.t + Real.exp (-β / g) / i.t := by
  simp [olderSlow]

theorem mem_slowerNear {j l : Site s} : l ∈ slowerNear g s j ↔
    l.t ≤ j.t ∧ dist l.x j.x < 2 * Scales.K g / l.t + 2 * Scales.K g / j.t := by
  simp [slowerNear]

/-- The dominating function for `|C_i - E_i|^p`. -/
def coreDom (g β : ℝ) (V : Plane → ℝ) (s : List Gen) (i : Site s) (y : Plane) : ℝ :=
  4 * ((ball i.x (Real.exp (-β / g) / i.t)).indicator
      (fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) y + defect g V s i y ^ p g) +
    ∑ l ∈ olderSlow g β s i, defect g V s l y ^ p g

/-- The dominating function for `D_j^p`. -/
def innerDom (g : ℝ) (V : Plane → ℝ) (s : List Gen) (j : Site s) (y : Plane) : ℝ :=
  ∑ l ∈ slowerNear g s j, defect g V s l y ^ p g

theorem volume_real_ball (x : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball x ρ) = Real.pi * ρ ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- `|B(x, e^{-β/g}/t)| (e^{-1/g} t²)^p ≤ 4 e^{-1/g} t^r`. -/
theorem volume_ball_mul_le (hg : 0 < g) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) (x : Plane) :
    volume.real (ball x (Real.exp (-β / g) / t)) * (Real.exp (-(1 / g)) * t ^ 2) ^ p g ≤
      4 * Real.exp (-(1 / g)) * t ^ r g := by
  have hp1 : 1 ≤ p g := by simp only [p]; linarith
  rw [volume_real_ball x (by positivity), Real.mul_rpow (Real.exp_pos _).le (by positivity),
    sq_rpow_p ht]
  have he : Real.exp (-(1 / g)) ^ p g ≤ Real.exp (-(1 / g)) := by
    calc Real.exp (-(1 / g)) ^ p g ≤ Real.exp (-(1 / g)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _)
            (Real.exp_le_one_iff.2 (by have : 0 < 1 / g := by positivity
                                       linarith)) hp1
      _ = Real.exp (-(1 / g)) := Real.rpow_one _
  have hb : Real.exp (-β / g) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
  have e : Real.pi * (Real.exp (-β / g) / t) ^ 2 *
      (Real.exp (-(1 / g)) ^ p g * (t ^ 2 * t ^ r g)) =
        Real.pi * Real.exp (-β / g) ^ 2 * Real.exp (-(1 / g)) ^ p g * t ^ r g := by
    field_simp
  rw [e]
  have h1 : Real.exp (-β / g) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hb
  have h2 : Real.pi * Real.exp (-β / g) ^ 2 ≤ 4 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos, sq_nonneg (Real.exp (-β / g))]
  have h3 : 0 ≤ t ^ r g := Real.rpow_nonneg ht.le _
  calc Real.pi * Real.exp (-β / g) ^ 2 * Real.exp (-(1 / g)) ^ p g * t ^ r g ≤
        4 * Real.exp (-(1 / g)) * t ^ r g := by
        gcongr
    _ = 4 * Real.exp (-(1 / g)) * t ^ r g := rfl

namespace Good

variable (hs : Good g ν b c₀ C M V s) (hsc : ScaleOK g β b)
include hs hsc

/-! ### Dyadic packing near a core and near a marked disk -/

/-- `Σ_{l older, slow, near the core of i} t_l^r ≤ 72 g^{-11} t_i^r`. -/
theorem sum_olderSlow_le (i : Site s) :
    ∑ l ∈ olderSlow g β s i, l.t ^ r g ≤ 72 * g ^ (-11 : ℝ) * i.t ^ r g := by
  have hg := hsc.g_pos
  have hti := t_pos hs i
  have hK := hsc.K_pos
  have hg5 : 0 < g ^ (-5 : ℝ) := Real.rpow_pos_of_pos hg _
  have hS : ∀ l ∈ olderSlow g β s i, l.t ≤ g ^ (-5 : ℝ) * i.t ∧
      l.t * dist l.x i.x ≤ 2 * Scales.K g + 1 := by
    intro l hl
    obtain ⟨-, hlt, hd⟩ := mem_olderSlow.1 hl
    have htl := t_pos hs l
    refine ⟨hlt, ?_⟩
    have h1 : l.t * dist l.x i.x ≤ l.t * (2 * Scales.K g / l.t + Real.exp (-β / g) / i.t) :=
      mul_le_mul_of_nonneg_left hd.le htl.le
    have h2 : l.t * (2 * Scales.K g / l.t + Real.exp (-β / g) / i.t) =
        2 * Scales.K g + l.t * Real.exp (-β / g) / i.t := by
      field_simp
    have h3 : l.t * Real.exp (-β / g) / i.t ≤ 1 := by
      rw [div_le_one hti]
      calc l.t * Real.exp (-β / g) ≤ g ^ (-5 : ℝ) * i.t * Real.exp (-β / g) :=
            mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
        _ = (g ^ (-5 : ℝ) * Real.exp (-β / g)) * i.t := by ring
        _ ≤ 1 * i.t := mul_le_mul_of_nonneg_right hsc.gβ hti.le
        _ = i.t := one_mul _
    linarith
  have h := sum_rpow_le hs hg hsc.g_le hK hsc.JK (olderSlow g β s i) i.x
    (mul_pos hg5 hti) hS
  have hc : (2 * (2 * Scales.K g + 1) / Scales.K g + 1) ^ 2 ≤ 36 := by
    have e : 2 * (2 * Scales.K g + 1) / Scales.K g + 1 = 5 + 2 / Scales.K g := by
      field_simp; ring
    have h2K : 2 / Scales.K g ≤ 1 := by rw [div_le_one hK]; exact hsc.K_ge
    have h0 : 0 ≤ 2 / Scales.K g := by positivity
    rw [e]
    nlinarith
  have hr : (g ^ (-5 : ℝ) * i.t) ^ r g ≤ g ^ (-10 : ℝ) * i.t ^ r g := by
    rw [Real.mul_rpow hg5.le hti.le, ← Real.rpow_mul hg.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hti.le _)
    refine Real.rpow_le_rpow_of_exponent_ge hg hsc.g_le ?_
    simp only [r]
    nlinarith [hsc.g_le]
  have hg2 : 2 / g = 2 * g ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; ring
  have hg11 : g ^ (-10 : ℝ) * g ^ (-1 : ℝ) = g ^ (-11 : ℝ) := by
    rw [← Real.rpow_add hg]; norm_num
  have hpos1 : 0 ≤ (g ^ (-5 : ℝ) * i.t) ^ r g := Real.rpow_nonneg (by positivity) _
  have hpos2 : 0 ≤ g ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hg _).le
  refine h.trans ?_
  rw [hg2]
  calc (2 * (2 * Scales.K g + 1) / Scales.K g + 1) ^ 2 * (g ^ (-5 : ℝ) * i.t) ^ r g *
        (2 * g ^ (-1 : ℝ)) ≤ 36 * (g ^ (-10 : ℝ) * i.t ^ r g) * (2 * g ^ (-1 : ℝ)) := by
        gcongr
    _ = 72 * (g ^ (-10 : ℝ) * g ^ (-1 : ℝ)) * i.t ^ r g := by ring
    _ = 72 * g ^ (-11 : ℝ) * i.t ^ r g := by rw [hg11]

/-- `Σ_{l slower, near the disk of j} t_l^r ≤ 162 g^{-1} t_j^r`. -/
theorem sum_slowerNear_le (j : Site s) :
    ∑ l ∈ slowerNear g s j, l.t ^ r g ≤ 162 / g * j.t ^ r g := by
  have hg := hsc.g_pos
  have htj := t_pos hs j
  have hK := hsc.K_pos
  have hS : ∀ l ∈ slowerNear g s j, l.t ≤ j.t ∧ l.t * dist l.x j.x ≤ 4 * Scales.K g := by
    intro l hl
    obtain ⟨hlt, hd⟩ := mem_slowerNear.1 hl
    have htl := t_pos hs l
    refine ⟨hlt, ?_⟩
    have h1 : l.t * dist l.x j.x ≤ l.t * (2 * Scales.K g / l.t + 2 * Scales.K g / j.t) :=
      mul_le_mul_of_nonneg_left hd.le htl.le
    have h2 : l.t * (2 * Scales.K g / l.t + 2 * Scales.K g / j.t) =
        2 * Scales.K g + 2 * Scales.K g * (l.t / j.t) := by
      field_simp
    have h3 : l.t / j.t ≤ 1 := by rw [div_le_one htj]; exact hlt
    nlinarith
  have h := sum_rpow_le hs hg hsc.g_le hK hsc.JK (slowerNear g s j) j.x htj hS
  have e : (2 * (4 * Scales.K g) / Scales.K g + 1) ^ 2 = 81 := by
    field_simp; norm_num
  rw [e] at h
  calc ∑ l ∈ slowerNear g s j, l.t ^ r g ≤ 81 * j.t ^ r g * (2 / g) := h
    _ = 162 / g * j.t ^ r g := by ring

/-! ### The core -/

theorem defect_rpow_nonneg (l : Site s) (y : Plane) : 0 ≤ defect g V s l y ^ p g :=
  Real.rpow_nonneg (defect_nonneg hs hsc.exp_lt_K l y) _

theorem coreDom_nonneg (i : Site s) (y : Plane) : 0 ≤ coreDom g β V s i y := by
  unfold coreDom
  have h1 : 0 ≤ (ball i.x (Real.exp (-β / g) / i.t)).indicator
      (fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) y :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) y
  have h2 := defect_rpow_nonneg hs hsc i y
  have h3 : 0 ≤ ∑ l ∈ olderSlow g β s i, defect g V s l y ^ p g :=
    Finset.sum_nonneg fun l _ => defect_rpow_nonneg hs hsc l y
  positivity

/-- **The core differs little from the piece**: `|C_i - E_i|^p ≤ coreDom`. -/
theorem abs_C_sub_E_rpow_le (i : Site s) (y : Plane) :
    |(config g β V s).C g i y - i.E y| ^ p g ≤ coreDom g β V s i y := by
  have hg := hsc.g_pos
  have hp0 := hsc.p_pos
  have hbK := hsc.exp_lt_K
  have hti := t_pos hs i
  rw [C_eq]
  have hsum0 : 0 ≤ ∑ l ∈ olderSlow g β s i, defect g V s l y ^ p g :=
    Finset.sum_nonneg fun l _ => defect_rpow_nonneg hs hsc l y
  by_cases hyc : y ∈ core g β s i
  swap
  · have hE : i.E y = 0 := by
      by_contra h
      exact hyc (E_mem_core hs hsc.two_exp_lt hbK i h)
    rw [Set.indicator_of_notMem hyc, hE, sub_zero, abs_zero, Real.zero_rpow hp0.ne']
    exact coreDom_nonneg hs hsc i y
  rw [Set.indicator_of_mem hyc]
  have hyB : dist y i.x < Real.exp (-β / g) / i.t := mem_ball.1 hyc.1.1
  have hy1 : dist y i.x < 1 / i.t :=
    hyB.trans_le (div_le_div_of_nonneg_right hsc.exp_le_one hti.le)
  by_cases hold : ∀ l : Site s, l.gen < i.gen → y ∉ l.disk g
  · unfold coreDom
    rw [Set.indicator_of_mem (mem_ball.2 hyB)]
    set ε := Real.exp (-(1 / g)) * i.t ^ 2 with hε
    have hε0 : 0 ≤ ε := by positivity
    have h1 : trimmed g V s y ≤ resid g V (s.take i.gen) y := trimmed_le_resid_take hold
    have h2 : resid g V (s.take i.gen) y ≤ trimmed g V s y + ε :=
      resid_take_le_trimmed_add hε0 fun l hl =>
        profile_le_near hs hsc.two_le_J hsc.one_le_K hy1 l hl
    have hE1 := E_le_resid hs i y
    have hB3 : y ∈ ball i.x (3 * Scales.K g / i.t) := by
      rw [mem_ball]
      refine hy1.trans_le (div_le_div_of_nonneg_right ?_ hti.le)
      linarith [hsc.one_le_K]
    have hdef : defect g V s i y = resid g V (s.take i.gen) y - i.E y := by
      unfold defect
      rw [Set.indicator_of_mem hB3]
    have hd0 := defect_nonneg hs hbK i y
    have habs : |trimmed g V s y - i.E y| ≤ ε + defect g V s i y := by
      rw [abs_le]
      constructor <;> linarith
    calc |trimmed g V s y - i.E y| ^ p g ≤ (ε + defect g V s i y) ^ p g :=
          Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
      _ ≤ 2 ^ p g * (ε ^ p g + defect g V s i y ^ p g) := rpow_add_le_two hε0 hd0 hp0.le
      _ ≤ 4 * (ε ^ p g + defect g V s i y ^ p g) :=
          mul_le_mul_of_nonneg_right hsc.two_rpow_p_le
            (add_nonneg (Real.rpow_nonneg hε0 _) (Real.rpow_nonneg hd0 _))
      _ ≤ _ := le_add_of_nonneg_right hsum0
  · push Not at hold
    obtain ⟨l', hl'gen, hyl'⟩ := hold
    have hE : i.E y = 0 := hs.E_eq_zero_of_older i.1 i.2.1 l' hl'gen hyl'
    obtain ⟨l₀, hy₀, hgen₀, hold₀⟩ := exists_oldest hyl'
    have hlt₀ : l₀.gen < i.gen := lt_of_le_of_lt hgen₀ hl'gen
    have ht₀ := t_pos hs l₀
    have hl₀t : l₀.t ≤ g ^ (-5 : ℝ) * i.t := by
      by_contra h
      push Not at h
      exact hyc.2 (Set.mem_iUnion₂.2 ⟨l₀, ⟨hlt₀, h⟩, hy₀⟩)
    have hρ : Real.exp (-β / g) / i.t ≤ 1 / l₀.t := by
      rw [div_le_div_iff₀ hti ht₀]
      calc Real.exp (-β / g) * l₀.t ≤ Real.exp (-β / g) * (g ^ (-5 : ℝ) * i.t) :=
            mul_le_mul_of_nonneg_left hl₀t (Real.exp_pos _).le
        _ = (g ^ (-5 : ℝ) * Real.exp (-β / g)) * i.t := by ring
        _ ≤ 1 * i.t := mul_le_mul_of_nonneg_right hsc.gβ hti.le
    have hE₀ : l₀.E y = 0 := by
      by_contra hne
      have hd := E_support hs l₀ hne
      have hsep := hs.site_dist_older i l₀ hlt₀
      have htri := dist_triangle i.x y l₀.x
      rw [dist_comm i.x y] at htri
      have h2 : 2 * Real.exp (-b / g) / l₀.t ≤ 1 / l₀.t :=
        div_le_div_of_nonneg_right hsc.exp_b_le ht₀.le
      have h3 : 2 / l₀.t < 2 * Scales.K g / l₀.t :=
        div_lt_div_of_pos_right (by linarith [hsc.K_ge]) ht₀
      have h4 : 1 / l₀.t + 1 / l₀.t = 2 / l₀.t := by ring
      linarith
    have hW : trimmed g V s y ≤ defect g V s l₀ y :=
      trimmed_le_defect hs hsc.K_pos.le hy₀ hold₀ hE₀
    have hmem : l₀ ∈ olderSlow g β s i := by
      rw [mem_olderSlow]
      refine ⟨hlt₀, hl₀t, ?_⟩
      have htri := dist_triangle l₀.x y i.x
      rw [dist_comm l₀.x y] at htri
      have hy₀' : dist y l₀.x < 2 * Scales.K g / l₀.t := hy₀
      linarith
    rw [hE, sub_zero, abs_of_nonneg (trimmed_nonneg s y)]
    have hcd := coreDom_nonneg hs hsc i y
    unfold coreDom at hcd ⊢
    have h4 : 0 ≤ 4 * ((ball i.x (Real.exp (-β / g) / i.t)).indicator
        (fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) y + defect g V s i y ^ p g) := by
      have h1 : 0 ≤ (ball i.x (Real.exp (-β / g) / i.t)).indicator
          (fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) y :=
        Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) y
      have h2 := defect_rpow_nonneg hs hsc i y
      positivity
    calc trimmed g V s y ^ p g ≤ defect g V s l₀ y ^ p g :=
          Real.rpow_le_rpow (trimmed_nonneg s y) hW hp0.le
      _ ≤ ∑ l ∈ olderSlow g β s i, defect g V s l y ^ p g :=
          Finset.single_le_sum (f := fun l => defect g V s l y ^ p g)
            (fun l _ => defect_rpow_nonneg hs hsc l y) hmem
      _ ≤ _ := le_add_of_nonneg_left h4

theorem integrable_coreDom (hV : IsPot g V) (i : Site s) :
    Integrable (coreDom g β V s i) := by
  have hg := hsc.g_pos
  have hbK := hsc.exp_lt_K
  have hA : Integrable ((ball i.x (Real.exp (-β / g) / i.t)).indicator
      fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hB := integrable_defect_rpow hs hg hV hbK i
  have hS := integrable_finsetSum (olderSlow g β s i)
    fun l _ => integrable_defect_rpow hs hg hV hbK l
  exact ((hA.add hB).const_mul 4).add hS

/-- `L₁ ∫ coreDom ≤ (16 L₁ e^{-1/g} + 8 ε_J + 144 g^{-11} ε_J) t_i^r`. -/
theorem integral_coreDom_le (hV : IsPot g V) (i : Site s) :
    LTFixedRank.L1 g * ∫ y, coreDom g β V s i y ≤
      (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
        144 * g ^ (-11 : ℝ) * εJ g) * i.t ^ r g := by
  have hg := hsc.g_pos
  have hbK := hsc.exp_lt_K
  have hti := t_pos hs i
  have hL := L1_nonneg g
  have hA : Integrable ((ball i.x (Real.exp (-β / g) / i.t)).indicator
      fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hB := integrable_defect_rpow hs hg hV hbK i
  have hS : ∀ l ∈ olderSlow g β s i, Integrable fun y => defect g V s l y ^ p g :=
    fun l _ => integrable_defect_rpow hs hg hV hbK l
  have hAB : Integrable fun y => 4 * ((ball i.x (Real.exp (-β / g) / i.t)).indicator
      (fun _ => (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g) y + defect g V s i y ^ p g) :=
    (hA.add hB).const_mul 4
  have hSum : Integrable fun y => ∑ l ∈ olderSlow g β s i, defect g V s l y ^ p g :=
    integrable_finsetSum _ hS
  have e : ∫ y, coreDom g β V s i y =
      4 * (volume.real (ball i.x (Real.exp (-β / g) / i.t)) *
          (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g + ∫ y, defect g V s i y ^ p g) +
        ∑ l ∈ olderSlow g β s i, ∫ y, defect g V s l y ^ p g := by
    unfold coreDom
    rw [integral_add hAB hSum, integral_const_mul,
      integral_add hA hB, integral_finsetSum _ hS, integral_indicator_const _ measurableSet_ball,
      smul_eq_mul]
  rw [e]
  have h1 := volume_ball_mul_le hg hsc.β_pos.le hti i.x (β := β)
  have h2 := integral_defect_le hs hg hV hbK i
  have h3 : LTFixedRank.L1 g * ∑ l ∈ olderSlow g β s i, ∫ y, defect g V s l y ^ p g ≤
      2 * εJ g * ∑ l ∈ olderSlow g β s i, l.t ^ r g := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => integral_defect_le hs hg hV hbK l
  have h4 := sum_olderSlow_le hs hsc i
  have hεJ : 0 ≤ εJ g := (Real.exp_pos _).le
  have h5 : LTFixedRank.L1 g * (4 * (volume.real (ball i.x (Real.exp (-β / g) / i.t)) *
      (Real.exp (-(1 / g)) * i.t ^ 2) ^ p g)) ≤
        LTFixedRank.L1 g * (4 * (4 * Real.exp (-(1 / g)) * i.t ^ r g)) := by
    gcongr
  have h6 : 2 * εJ g * ∑ l ∈ olderSlow g β s i, l.t ^ r g ≤
      2 * εJ g * (72 * g ^ (-11 : ℝ) * i.t ^ r g) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

/-- **Price of the core minus the piece**. -/
theorem price_abs_C_sub_E_le (hV : IsPot g V) (i : Site s) :
    price g (fun y => |(config g β V s).C g i y - i.E y|) ≤
      (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
        144 * g ^ (-11 : ℝ) * εJ g) * i.t ^ r g := by
  rw [price_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (L1_nonneg g)) (integral_coreDom_le hs hsc hV i)
  exact integral_mono_of_nonneg (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
    (integrable_coreDom hs hsc hV i) (Eventually.of_forall fun y => abs_C_sub_E_rpow_le hs hsc i y)

/-! ### Inner pieces -/

theorem D_rpow_le (j : Site s) (y : Plane) :
    (config g β V s).D g j y ^ p g ≤ innerDom g V s j y := by
  have hp0 := hsc.p_pos
  rw [D_eq]
  unfold innerDom
  by_cases hy : y ∈ inner g β s j
  · rw [Set.indicator_of_mem hy]
    obtain ⟨hyj, hnc, hfast⟩ := hy
    obtain ⟨l₀, hy₀, -, hold₀⟩ := exists_oldest hyj
    have hE₀ : l₀.E y = 0 := by
      by_contra hne
      exact hnc l₀ (E_mem_core hs hsc.two_exp_lt hsc.exp_lt_K l₀ hne)
    have hW := trimmed_le_defect hs hsc.K_pos.le hy₀ hold₀ hE₀
    have hmem : l₀ ∈ slowerNear g s j := by
      rw [mem_slowerNear]
      refine ⟨?_, ?_⟩
      · rcases hfast l₀ hy₀ with h | h
        · exact h.le
        · exact h.1.le
      · have htri := dist_triangle l₀.x y j.x
        rw [dist_comm l₀.x y] at htri
        have h1 : dist y l₀.x < 2 * Scales.K g / l₀.t := hy₀
        have h2 : dist y j.x < 2 * Scales.K g / j.t := hyj
        linarith
    calc trimmed g V s y ^ p g ≤ defect g V s l₀ y ^ p g :=
          Real.rpow_le_rpow (trimmed_nonneg s y) hW hp0.le
      _ ≤ _ := Finset.single_le_sum (f := fun l => defect g V s l y ^ p g)
            (fun l _ => defect_rpow_nonneg hs hsc l y) hmem
  · rw [Set.indicator_of_notMem hy, Real.zero_rpow hp0.ne']
    exact Finset.sum_nonneg fun l _ => defect_rpow_nonneg hs hsc l y

/-- **Price of an inner piece**: `𝒫(D_j) ≤ 324 g^{-11} ε_J t_j^r`. -/
theorem price_D_le (hV : IsPot g V) (j : Site s) :
    price g ((config g β V s).D g j) ≤ 324 * g ^ (-11 : ℝ) * εJ g * j.t ^ r g := by
  have hg := hsc.g_pos
  have hbK := hsc.exp_lt_K
  have htj := t_pos hs j
  have hS : ∀ l ∈ slowerNear g s j, Integrable fun y => defect g V s l y ^ p g :=
    fun l _ => integrable_defect_rpow hs hg hV hbK l
  rw [price_eq]
  have h1 : ∫ y, (config g β V s).D g j y ^ p g ≤ ∫ y, innerDom g V s j y :=
    integral_mono_of_nonneg (Eventually.of_forall fun y =>
      Real.rpow_nonneg ((isPot_D hV j).nonneg y) _)
      (integrable_finsetSum _ hS) (Eventually.of_forall fun y => D_rpow_le hs hsc j y)
  have e : ∫ y, innerDom g V s j y = ∑ l ∈ slowerNear g s j, ∫ y, defect g V s l y ^ p g := by
    unfold innerDom
    exact integral_finsetSum _ hS
  have h2 : LTFixedRank.L1 g * ∑ l ∈ slowerNear g s j, ∫ y, defect g V s l y ^ p g ≤
      2 * εJ g * ∑ l ∈ slowerNear g s j, l.t ^ r g := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => integral_defect_le hs hg hV hbK l
  have h3 := sum_slowerNear_le hs hsc j
  have hεJ : 0 ≤ εJ g := (Real.exp_pos _).le
  have h4 : 162 / g * j.t ^ r g ≤ 162 * g ^ (-11 : ℝ) * j.t ^ r g := by
    have := hsc.inv_le_rpow
    have h0 : 0 ≤ j.t ^ r g := Real.rpow_nonneg htj.le _
    rw [div_eq_mul_one_div 162 g]
    gcongr
  calc LTFixedRank.L1 g * ∫ y, (config g β V s).D g j y ^ p g ≤
        LTFixedRank.L1 g * ∫ y, innerDom g V s j y :=
        mul_le_mul_of_nonneg_left h1 (L1_nonneg g)
    _ ≤ 2 * εJ g * ∑ l ∈ slowerNear g s j, l.t ^ r g := by rw [e]; exact h2
    _ ≤ 2 * εJ g * (162 * g ^ (-11 : ℝ) * j.t ^ r g) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = 324 * g ^ (-11 : ℝ) * εJ g * j.t ^ r g := by ring

/-! ### Cores and wells against the template -/

/-- `𝒫(|C_i - F_i|) ≤ 4 (𝒫(|C_i - E_i|) bound + ε_J t_i^r)`. -/
theorem price_abs_C_sub_F_le (hV : IsPot g V) (i : Site s) :
    price g (fun y => |(config g β V s).C g i y - i.F y|) ≤
      4 * (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
        144 * g ^ (-11 : ℝ) * εJ g + εJ g) * i.t ^ r g := by
  have hg := hsc.g_pos
  have hp0 := hsc.p_pos
  have hE := E_isPot hs hg hV i
  have hF := F_isPot hs hg i
  have hFi := integrable_rpow_p hg hF.nonneg hF.memLp
  have hEi := integrable_rpow_p hg hE.nonneg hE.memLp
  have hFE : Integrable fun y => |i.F y ^ p g - i.E y ^ p g| := (hFi.sub hEi).abs
  have hdom := integrable_coreDom hs hsc hV i
  have hpt : ∀ y, |(config g β V s).C g i y - i.F y| ^ p g ≤
      4 * (coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g|) := by
    intro y
    have hEF := E_le_F hs i y
    have hE0 := hE.nonneg y
    have h1 : |(config g β V s).C g i y - i.F y| ≤
        |(config g β V s).C g i y - i.E y| + (i.F y - i.E y) := by
      have := abs_sub_le ((config g β V s).C g i y) (i.E y) (i.F y)
      rwa [abs_of_nonpos (sub_nonpos.2 hEF), neg_sub] at this
    have h2 : (i.F y - i.E y) ^ p g ≤ |i.F y ^ p g - i.E y ^ p g| :=
      (sub_rpow_le hE0 hEF hsc.one_le_p).trans (le_abs_self _)
    calc |(config g β V s).C g i y - i.F y| ^ p g ≤
          (|(config g β V s).C g i y - i.E y| + (i.F y - i.E y)) ^ p g :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
      _ ≤ 2 ^ p g * (|(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g) :=
          rpow_add_le_two (abs_nonneg _) (sub_nonneg.2 hEF) hp0.le
      _ ≤ 4 * (coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g|) := by
          have h3 := abs_C_sub_E_rpow_le hs hsc i y
          have h4 : 0 ≤ |(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g :=
            add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (sub_nonneg.2 hEF) _)
          calc 2 ^ p g * (|(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g)
              ≤ 4 * (|(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g) :=
                mul_le_mul_of_nonneg_right hsc.two_rpow_p_le h4
            _ ≤ 4 * (coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g|) := by
                gcongr
  rw [price_eq]
  have hI : ∫ y, |(config g β V s).C g i y - i.F y| ^ p g ≤
      4 * ((∫ y, coreDom g β V s i y) + ∫ y, |i.F y ^ p g - i.E y ^ p g|) := by
    rw [← integral_add hdom hFE, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
      ((hdom.add hFE).const_mul 4) (Eventually.of_forall hpt)
  have hD : LTFixedRank.L1 g * ∫ y, |i.F y ^ p g - i.E y ^ p g| ≤ εJ g * i.t ^ r g :=
    (ok hs i).dist_F i.2.1
  have hC := integral_coreDom_le hs hsc hV i
  have hL := L1_nonneg g
  calc LTFixedRank.L1 g * ∫ y, |(config g β V s).C g i y - i.F y| ^ p g ≤
        LTFixedRank.L1 g * (4 * ((∫ y, coreDom g β V s i y) + ∫ y, |i.F y ^ p g - i.E y ^ p g|)) :=
        mul_le_mul_of_nonneg_left hI hL
    _ = 4 * ((LTFixedRank.L1 g * ∫ y, coreDom g β V s i y) +
          LTFixedRank.L1 g * ∫ y, |i.F y ^ p g - i.E y ^ p g|) := by ring
    _ ≤ 4 * ((16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
          144 * g ^ (-11 : ℝ) * εJ g) * i.t ^ r g + εJ g * i.t ^ r g) :=
        mul_le_mul_of_nonneg_left (add_le_add hC hD) (by norm_num)
    _ = _ := by ring

/-- `𝒫(|Y_i - F_i|) ≤ 16 (𝒫(|C_i - E_i|) bound + ε_J t_i^r + L₁ e^{-1/g} t_i^r)`. -/
theorem price_abs_Y_sub_F_le (hV : IsPot g V) (i : Site s) :
    price g (fun y => |(config g β V s).Y g i y - i.F y|) ≤
      16 * (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
        144 * g ^ (-11 : ℝ) * εJ g + εJ g + LTFixedRank.L1 g * Real.exp (-(1 / g))) *
          i.t ^ r g := by
  have hg := hsc.g_pos
  have hp0 := hsc.p_pos
  have hti := t_pos hs i
  have hE := E_isPot hs hg hV i
  have hF := F_isPot hs hg i
  have hFi := integrable_rpow_p hg hF.nonneg hF.memLp
  have hEi := integrable_rpow_p hg hE.nonneg hE.memLp
  have hFE : Integrable fun y => |i.F y ^ p g - i.E y ^ p g| := (hFi.sub hEi).abs
  have hdom := integrable_coreDom hs hsc hV i
  have hH := integrable_profile_rpow hg hti i.x
  have hpt : ∀ y, |(config g β V s).Y g i y - i.F y| ^ p g ≤
      16 * (coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g| + profile g i.t i.x y ^ p g) := by
    intro y
    have hEF := E_le_F hs i y
    have hE0 := hE.nonneg y
    have hσ0 := tail_nonneg (g := g) (β := β) hV.nonneg i y
    have hσ := tail_le_profile (g := g) (β := β) (V := V) i y
    have hY : (config g β V s).Y g i y =
        (config g β V s).C g i y + (config g β V s).tail g i y := rfl
    have h1 : |(config g β V s).Y g i y - i.F y| ≤
        |(config g β V s).C g i y - i.E y| + (i.F y - i.E y) +
          (config g β V s).tail g i y := by
      rw [hY, abs_le]
      constructor
      · have := neg_abs_le ((config g β V s).C g i y - i.E y)
        linarith
      · have := le_abs_self ((config g β V s).C g i y - i.E y)
        linarith
    have h2 : (i.F y - i.E y) ^ p g ≤ |i.F y ^ p g - i.E y ^ p g| :=
      (sub_rpow_le hE0 hEF hsc.one_le_p).trans (le_abs_self _)
    have h3 := abs_C_sub_E_rpow_le hs hsc i y
    have h4 : (config g β V s).tail g i y ^ p g ≤ profile g i.t i.x y ^ p g :=
      Real.rpow_le_rpow hσ0 hσ hp0.le
    have h5 : 0 ≤ |(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g +
        (config g β V s).tail g i y ^ p g :=
      add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (sub_nonneg.2 hEF) _)) (Real.rpow_nonneg hσ0 _)
    calc |(config g β V s).Y g i y - i.F y| ^ p g ≤
          (|(config g β V s).C g i y - i.E y| + (i.F y - i.E y) +
            (config g β V s).tail g i y) ^ p g :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
      _ ≤ 4 ^ p g * (|(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g +
            (config g β V s).tail g i y ^ p g) :=
          rpow_add₃_le (abs_nonneg _) (sub_nonneg.2 hEF) hσ0 hp0.le
      _ ≤ 16 * (|(config g β V s).C g i y - i.E y| ^ p g + (i.F y - i.E y) ^ p g +
            (config g β V s).tail g i y ^ p g) :=
          mul_le_mul_of_nonneg_right hsc.four_rpow_p_le h5
      _ ≤ 16 * (coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g| +
            profile g i.t i.x y ^ p g) := by
          gcongr
  rw [price_eq]
  have hI : ∫ y, |(config g β V s).Y g i y - i.F y| ^ p g ≤
      16 * ((∫ y, coreDom g β V s i y) + (∫ y, |i.F y ^ p g - i.E y ^ p g|) +
        ∫ y, profile g i.t i.x y ^ p g) := by
    have hdF : Integrable fun y => coreDom g β V s i y + |i.F y ^ p g - i.E y ^ p g| :=
      hdom.add hFE
    rw [← integral_add hdom hFE, ← integral_add hdF hH, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
      (((hdom.add hFE).add hH).const_mul 16) (Eventually.of_forall hpt)
  have hD : LTFixedRank.L1 g * ∫ y, |i.F y ^ p g - i.E y ^ p g| ≤ εJ g * i.t ^ r g :=
    (ok hs i).dist_F i.2.1
  have hC := integral_coreDom_le hs hsc hV i
  have hP := integral_profile_rpow_le hg hti i.x
  have hL := L1_nonneg g
  calc LTFixedRank.L1 g * ∫ y, |(config g β V s).Y g i y - i.F y| ^ p g ≤
        LTFixedRank.L1 g * (16 * ((∫ y, coreDom g β V s i y) +
          (∫ y, |i.F y ^ p g - i.E y ^ p g|) + ∫ y, profile g i.t i.x y ^ p g)) :=
        mul_le_mul_of_nonneg_left hI hL
    _ = 16 * ((LTFixedRank.L1 g * ∫ y, coreDom g β V s i y) +
          (LTFixedRank.L1 g * ∫ y, |i.F y ^ p g - i.E y ^ p g|) +
            LTFixedRank.L1 g * ∫ y, profile g i.t i.x y ^ p g) := by ring
    _ ≤ 16 * ((16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
          144 * g ^ (-11 : ℝ) * εJ g) * i.t ^ r g + εJ g * i.t ^ r g +
            LTFixedRank.L1 g * (Real.exp (-(1 / g)) * i.t ^ r g)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hC hD)
          (mul_le_mul_of_nonneg_left hP hL)) (by norm_num)
    _ = _ := by ring

end Good

end LTSmallExp.Selection.HypEst
