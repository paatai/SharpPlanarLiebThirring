import LTSmallExp.Disks.Unit
import LTSmallExp.Disks.RulePrice

/-!
# The unit estimate and the unit-disk mass (paper, lines 271–276)

* `unit_estimate`: for a fixed small radius `s₁`, `𝒞(Z 1_{B(y, s₁)}) ≤ 12` uniformly in the
  center, by the unit count, the local inequality with six lost directions, the price of the
  rule potential, the dyadic tail bound and absorption.
* `unit_disk_cost`, `unit_disk_mass`: `𝒞(Z 1_{B(y,1)}) ≤ C` by covering, and `∫_{B(y,1)} Z ≤ C g`
  by Hölder and `L₁ ≥ c/g`.
-/

open MeasureTheory Metric Real Filter
open scoped Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel L2 bsMul negCount L1)

theorem price_core_eq {γ : ℝ} (hγ : 0 < γ) (Z : Plane → ℝ) (y : Plane) (ρ : ℝ) :
    price γ (core Z y ρ) = L1 γ * ∫ x in ball y ρ, Z x ^ (1 + γ) := by
  rw [core, ← priceOn_eq_price_indicator hγ measurableSet_ball, priceOn_eq]
  rfl

theorem price_core_le {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane) (ρ : ℝ) :
    price γ (core Z y ρ) ≤ price γ Z :=
  price_mono hγ (core_nonneg hZ.nonneg y ρ) hZ.memLp hZ.nonneg (core_le hZ.nonneg y ρ)
    (isPot_core hZ y ρ).measurable.aestronglyMeasurable

theorem price_core_mono {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane)
    {ρ ρ' : ℝ} (h : ρ ≤ ρ') : price γ (core Z y ρ) ≤ price γ (core Z y ρ') := by
  refine price_mono hγ (core_nonneg hZ.nonneg y ρ) (isPot_core hZ y ρ').memLp
    (core_nonneg hZ.nonneg y ρ') (fun x => ?_) (isPot_core hZ y ρ).measurable.aestronglyMeasurable
  simp only [core]
  by_cases hx : x ∈ ball y ρ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (ball_subset_ball h hx)]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun z _ => hZ.nonneg z) x

/-- **The unit estimate** (paper, lines 266–275): for a fixed small radius `s₁`,
`𝒞(Z 1_{B(y, s₁)}) ≤ 12` uniformly in the center. -/
theorem unit_estimate : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 / 4 ∧ ∀ {g : ℝ}, 0 < g → g ≤ 1 →
    ∀ {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ},
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ 1 / 8 →
        ∀ y, (lam + ε) * price g (core Z y s₁) ≤ 12 := by
  obtain ⟨K₁, s₀, hK₁, hs₀, hs₀4, hcount⟩ := unit_count
  obtain ⟨Ct, hCt, htail⟩ := integral_tail_cube_le
  set M₁ : ℝ := 2 * π / besselK0 2 with hM₁def
  have hM₁0 : 0 ≤ M₁ := div_nonneg (by positivity) (LTFixedRank.besselK0_pos two_pos).le
  set T : ℝ := 1 + 288 * Ct * K₁ * M₁ + 2 * K₁ * M₁ with hT
  have hT0 : 0 < T := by positivity
  set s₁ : ℝ := min s₀ (Real.exp (-T)) with hs₁def
  have hs₁0 : 0 < s₁ := lt_min hs₀ (Real.exp_pos _)
  have hs₁s₀ : s₁ ≤ s₀ := min_le_left _ _
  have hℓT : T ≤ Real.log (1 / s₁) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log s₁ ≤ Real.log (Real.exp (-T)) := Real.log_le_log hs₁0 (min_le_right _ _)
      _ = -T := Real.log_exp _
  have hℓ0 : 0 < Real.log (1 / s₁) := hT0.trans_le hℓT
  refine ⟨s₁, hs₁0, hs₁s₀.trans hs₀4, fun {g} hg hg1 {n Cs lam ε Z} hZ hε => ?_⟩
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hε0 := hZ.eps_nonneg
  have hlam := hZ.one_sub_le
  obtain ⟨H, hHm, hH0, -, -, hHeq⟩ := exists_groundState hg hZ.admissible hZ.pole_eq
  have hM₁ : ∀ y, ∫ z in ball y 1, Z z ≤ M₁ := fun y => by
    have := integral_ball_le_of_pole hg hZ.admissible hZ.pole_eq y one_pos
    rwa [mul_one] at this
  have hκ : K₁ * M₁ ≤ Real.log (1 / s₁) / 2 := by
    have : 0 ≤ 288 * Ct * K₁ * M₁ := by positivity
    linarith
  have hL1 : 0 < L1 g := L1_pos hg hg1
  -- the supremum of the small-disk prices
  set P : ℝ := ⨆ y, price g (core Z y s₁) with hPdef
  have hbdd : BddAbove (Set.range fun y => price g (core Z y s₁)) :=
    ⟨price g Z, by rintro _ ⟨y, rfl⟩; exact price_core_le hg hZp y s₁⟩
  have hPle : ∀ y, price g (core Z y s₁) ≤ P := fun y => le_ciSup hbdd y
  have hP0 : 0 ≤ P := (price_nonneg (core_nonneg hZp.nonneg 0 s₁)).trans (hPle 0)
  -- the local estimate at every center
  have hloc : ∀ y₀, (lam - ε) * price g (core Z y₀ s₁) ≤ 6 + (lam + ε) * P / 4 := by
    intro y₀
    obtain ⟨a, hsa, has, hcnt⟩ := hcount (y₀ := y₀) hg hZp hHm hH0 hHeq hs₁0 hs₁s₀ hM₁0 hM₁ hκ
    have ha : 0 < a := hs₁0.trans_le hsa
    set E := ball y₀ a with hE
    have hEm : MeasurableSet E := measurableSet_ball
    set κ : ℝ := K₁ * M₁ / Real.log (1 / s₁) with hκdef
    have hκ0 : 0 ≤ κ := by positivity
    set θ : Plane → ℝ := Eᶜ.indicator fun y => κ * (a / dist y y₀) ^ 3 with hθ
    have hin : ∀ {y : Plane}, y ∈ E → y ∉ Eᶜ := fun hy h => h hy
    have hout : ∀ {y : Plane}, y ∉ E → y ∈ Eᶜ := fun hy => hy
    have hdistm : Measurable fun y : Plane => (a / dist y y₀) ^ 3 :=
      (measurable_const.div (measurable_id.dist measurable_const)).pow_const 3
    have hθm : Measurable θ := (measurable_const.mul hdistm).indicator hEm.compl
    have hw1 : ∀ y, y ∉ E → (a / dist y y₀) ^ 3 ≤ 1 := fun y hy => by
      have hd : a ≤ dist y y₀ := not_lt.1 hy
      exact pow_le_one₀ (div_nonneg ha.le dist_nonneg) ((div_le_one (ha.trans_le hd)).2 hd)
    have hθ0 : ∀ y, 0 ≤ θ y := fun y => Set.indicator_nonneg (fun z _ => by positivity) y
    have hκ1 : κ ≤ 1 / 2 := by
      rw [hκdef, div_le_iff₀ hℓ0]
      linarith
    have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => by
      by_cases hy : y ∈ E
      · rw [hθ, Set.indicator_of_notMem (hin hy)]; norm_num
      · rw [hθ, Set.indicator_of_mem (hout hy)]
        calc κ * (a / dist y y₀) ^ 3 ≤ 1 / 2 * 1 :=
              mul_le_mul hκ1 (hw1 y hy) (by positivity) (by norm_num)
          _ = 1 / 2 := by ring
    set Y : Plane → ℝ := Eᶜ.indicator Z with hY
    have hYp : IsPot g Y := hZp.indicator hEm.compl
    set Y' : Plane → ℝ := rulePot Y 0 θ with hY'
    have hY'p : IsPot g Y' := isPot_rulePot hYp isPot_zero hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
    have hXp : IsPot g (core Z y₀ a) := isPot_core hZp y₀ a
    have hZX : Z - core Z y₀ a = Y := by
      ext x
      simp only [Pi.sub_apply, core, hY]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (hin hx), sub_self]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (hout hx), sub_zero]
    have hlocal := hZ.price_le_of_capCount hg (by linarith) hXp hY'p (core_le hZp.nonneg y₀ a)
      (fun x => by
        have h1 := congrFun hZX x
        simp only [Pi.sub_apply] at h1
        rw [h1]
        exact le_rulePot_left hYp.nonneg (fun _ => le_rfl) hθ0
          (fun y => (hθ1 y).trans_lt (by norm_num)) x)
      (momentSum_coe_ne_top_of_isPot hg hY'p n) (m := 6) (fun k hk hk1 => by
        have h := hcnt k hk hk1.le
        simp only [capCount]
        calc min (n : ℕ∞) (negCount Z k) ≤ min (n : ℕ∞) (negCount Y' k + 6) :=
              min_le_min_left _ h
          _ ≤ min (n : ℕ∞) (negCount Y' k) + 6 := by
              rcases le_total (n : ℕ∞) (negCount Y' k) with hn | hn
              · rw [min_eq_left hn]
                exact min_le_left _ _ |>.trans le_self_add
              · rw [min_eq_right hn]
                exact min_le_right _ _)
    rw [hZX, Nat.cast_ofNat] at hlocal
    -- the price increase of the rule
    have hrule := price_rulePot_sub_le hg hg1 hYp isPot_zero hθm hθ0 hθ1
    have hint_eq : ∀ x, 8 * θ x * Y x ^ (1 + g) + 4 * (0 : Plane → ℝ) x * Y x ^ g +
        2 * (0 : Plane → ℝ) x ^ (1 + g) =
          8 * κ * Eᶜ.indicator (fun y => Z y ^ (1 + g) * (a / dist y y₀) ^ 3) x := fun x => by
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero,
        Real.zero_rpow (by linarith : (1 + g) ≠ 0)]
      by_cases hx : x ∈ E
      · simp [hθ, hY, Set.indicator_of_notMem (hin hx)]
      · simp only [hθ, hY, Set.indicator_of_mem (hout hx)]
        ring
    simp_rw [hint_eq] at hrule
    rw [integral_const_mul, integral_indicator hEm.compl] at hrule
    -- the dyadic tail of `Z^p`
    have hZpi := integrable_rpow_p hg hZp.nonneg hZp.memLp
    simp only [LTFixedRank.Exps.p] at hZpi
    obtain ⟨-, htl⟩ := htail (h := fun z => Z z ^ (1 + g)) (a := a) (s := s₁) (M := P / L1 g) y₀
      (hZp.measurable.pow_const _) (fun z => rpow_nonneg (hZp.nonneg z) _)
      hZpi.locallyIntegrable ha hs₁0 (fun y => by
        rw [le_div_iff₀ hL1, mul_comm, ← price_core_eq hg]
        exact hPle y)
    have h9 : (a / s₁ + 1) ^ 2 ≤ 9 := by
      have : a / s₁ ≤ 2 := by rw [div_le_iff₀ hs₁0]; linarith
      nlinarith [div_nonneg ha.le hs₁0.le]
    have htl' : ∫ y in Eᶜ, Z y ^ (1 + g) * (a / dist y y₀) ^ 3 ≤ 9 * Ct * (P / L1 g) := by
      refine htl.trans ?_
      have : 0 ≤ P / L1 g := div_nonneg hP0 hL1.le
      calc Ct * (a / s₁ + 1) ^ 2 * (P / L1 g) ≤ Ct * 9 * (P / L1 g) := by gcongr
        _ = 9 * Ct * (P / L1 g) := by ring
    have hinc : price g Y' - price g Y ≤ 72 * Ct * κ * P := by
      refine hrule.trans ?_
      calc L1 g * (8 * κ * ∫ y in Eᶜ, Z y ^ (1 + g) * (a / dist y y₀) ^ 3)
          ≤ L1 g * (8 * κ * (9 * Ct * (P / L1 g))) := by gcongr
        _ = 72 * Ct * κ * P := by field_simp; ring
    have hsmall : 72 * Ct * κ ≤ 1 / 4 := by
      rw [hκdef, mul_div_assoc', div_le_iff₀ hℓ0]
      have : 0 ≤ 2 * K₁ * M₁ := by positivity
      nlinarith
    have hlampos : 0 ≤ lam + ε := by linarith
    have hmono := price_core_mono hg hZp y₀ hsa
    have hlm : 0 ≤ lam - ε := by linarith
    calc (lam - ε) * price g (core Z y₀ s₁) ≤ (lam - ε) * price g (core Z y₀ a) :=
          mul_le_mul_of_nonneg_left hmono hlm
      _ ≤ 6 + (lam + ε) * price g Y' - (lam + ε) * price g Y := hlocal
      _ = 6 + (lam + ε) * (price g Y' - price g Y) := by ring
      _ ≤ 6 + (lam + ε) * (72 * Ct * κ * P) := by gcongr
      _ ≤ 6 + (lam + ε) * P / 4 := by
          have : 72 * Ct * κ * P ≤ P / 4 := by nlinarith
          nlinarith
  -- absorption
  have hlm : 0 < lam - ε := by linarith
  have hPbound : (lam - ε) * P ≤ 6 + (lam + ε) * P / 4 := by
    have : P ≤ (6 + (lam + ε) * P / 4) / (lam - ε) := ciSup_le fun y => by
      rw [le_div_iff₀ hlm, mul_comm]
      exact hloc y
    rwa [le_div_iff₀ hlm, mul_comm] at this
  have h34 : 3 / 4 * (lam + ε) ≤ lam - ε := by linarith
  have hfinal : (lam + ε) * P ≤ 12 := by nlinarith
  intro y
  have hlampos : 0 ≤ lam + ε := by linarith
  calc (lam + ε) * price g (core Z y s₁) ≤ (lam + ε) * P :=
        mul_le_mul_of_nonneg_left (hPle y) hlampos
    _ ≤ 12 := hfinal

theorem rpow_neg_self_le {g : ℝ} (hg : 0 < g) : g ^ (-g) ≤ 3 := by
  rw [Real.rpow_def_of_pos hg]
  have h := Real.one_sub_inv_le_log_of_pos hg
  have hlog : Real.log g * (-g) ≤ 1 := by
    have e : g * (1 - g⁻¹) = g - 1 := by field_simp
    nlinarith
  calc Real.exp (Real.log g * (-g)) ≤ Real.exp 1 := Real.exp_le_exp.2 hlog
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

theorem le_add_rpow_neg {z g : ℝ} (hz : 0 ≤ z) (hg : 0 < g) : z ≤ g + g ^ (-g) * z ^ (1 + g) := by
  rcases le_or_gt z g with h | h
  · have : 0 ≤ g ^ (-g) * z ^ (1 + g) := mul_nonneg (rpow_nonneg hg.le _) (rpow_nonneg hz _)
    linarith
  · have hzpos : 0 < z := hg.trans h
    have hgg0 : 0 < g ^ g := rpow_pos_of_pos hg g
    have hgg : g ^ g ≤ z ^ g := rpow_le_rpow hg.le h.le hg.le
    have : z ≤ g ^ (-g) * z ^ (1 + g) := by
      rw [rpow_add hzpos, rpow_one, rpow_neg hg.le, inv_mul_eq_div, le_div_iff₀ hgg0]
      nlinarith
    linarith

theorem volume_real_ball_one (y : Plane) : (volume (ball y 1)).toReal = π := by
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- **Unit disks** (paper, lines 268 and 276): `𝒞(Z 1_{B(y,1)}) ≤ C` and `∫_{B(y,1)} Z ≤ C g`. -/
theorem unit_disk : ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ}, 0 < g → g ≤ 1 →
    ∀ {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ},
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ 1 / 8 →
        (∀ y, (lam + ε) * price g (core Z y 1) ≤ C) ∧ ∀ y, ∫ z in ball y 1, Z z ≤ C * g := by
  obtain ⟨s₁, hs₁, -, hunit⟩ := unit_estimate
  obtain ⟨Cc, hCc, hcov⟩ := integral_ball_le_of_cover
  obtain ⟨cL, hcL, hL⟩ := LTFixedRank.L1_lower
  set Cu := 12 * Cc * (1 / s₁ + 1) ^ 2 with hCu
  have hCu0 : 0 < Cu := by positivity
  refine ⟨max Cu (π + 3 * Cu / cL), lt_max_of_lt_left hCu0,
    fun {g} hg hg1 {n Cs lam ε Z} hZ hε => ?_⟩
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hlam : 1 ≤ lam + ε := by linarith [hZ.one_sub_le, hZ.eps_nonneg]
  have hL1 : 0 < L1 g := L1_pos hg hg1
  have hZpi := integrable_rpow_p hg hZp.nonneg hZp.memLp
  simp only [LTFixedRank.Exps.p] at hZpi
  have hsmall : ∀ y, ∫ z in ball y s₁, Z z ^ (1 + g) ≤ 12 / ((lam + ε) * L1 g) := fun y => by
    have := hunit hg hg1 hZ hε y
    rw [price_core_eq hg] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hunitp : ∀ y, ∫ z in ball y 1, Z z ^ (1 + g) ≤
      Cc * (1 / s₁ + 1) ^ 2 * (12 / ((lam + ε) * L1 g)) := fun y =>
    hcov (fun z => rpow_nonneg (hZp.nonneg z) _) hZpi.locallyIntegrable hs₁ zero_le_one hsmall y
  have hcost : ∀ y, (lam + ε) * price g (core Z y 1) ≤ Cu := fun y => by
    rw [price_core_eq hg]
    calc (lam + ε) * (L1 g * ∫ z in ball y 1, Z z ^ (1 + g))
        ≤ (lam + ε) * (L1 g * (Cc * (1 / s₁ + 1) ^ 2 * (12 / ((lam + ε) * L1 g)))) := by
          gcongr
          exact hunitp y
      _ = Cu := by rw [hCu]; field_simp
  refine ⟨fun y => (hcost y).trans (le_max_left _ _), fun y => ?_⟩
  have hLg : cL / g ≤ L1 g := hL g hg hg1
  have hp_le : ∫ z in ball y 1, Z z ^ (1 + g) ≤ Cu * g / cL := by
    have h1 := hcost y
    rw [price_core_eq hg] at h1
    have hI0 : 0 ≤ ∫ z in ball y 1, Z z ^ (1 + g) :=
      setIntegral_nonneg measurableSet_ball fun z _ => rpow_nonneg (hZp.nonneg z) _
    have h2 : L1 g * ∫ z in ball y 1, Z z ^ (1 + g) ≤ Cu := by nlinarith
    have h3 : cL / g * ∫ z in ball y 1, Z z ^ (1 + g) ≤ Cu :=
      (mul_le_mul_of_nonneg_right hLg hI0).trans h2
    rw [le_div_iff₀ hcL]
    rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h3
    linarith
  have hZB : IntegrableOn Z (ball y 1) :=
    ((hZp.locallyIntegrable hg).integrableOn_isCompact (isCompact_closedBall y 1)).mono_set
      ball_subset_closedBall
  have hfin : volume (ball y 1) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫ z in ball y 1, Z z ≤ ∫ z in ball y 1, (g + g ^ (-g) * Z z ^ (1 + g)) := by
        refine setIntegral_mono_on hZB ?_ measurableSet_ball fun z _ =>
          le_add_rpow_neg (hZp.nonneg z) hg
        exact (integrableOn_const hfin).add (hZpi.integrableOn.const_mul _)
    _ = g * π + g ^ (-g) * ∫ z in ball y 1, Z z ^ (1 + g) := by
        rw [integral_add (integrableOn_const hfin) (hZpi.integrableOn.const_mul _),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
          volume_real_ball_one, mul_comm]
    _ ≤ g * π + 3 * (Cu * g / cL) := by
        gcongr
        · exact setIntegral_nonneg measurableSet_ball fun z _ => rpow_nonneg (hZp.nonneg z) _
        · exact rpow_neg_self_le hg
    _ = (π + 3 * Cu / cL) * g := by ring
    _ ≤ max Cu (π + 3 * Cu / cL) * g := by gcongr; exact le_max_right _ _

end LTSmallExp.Disks
