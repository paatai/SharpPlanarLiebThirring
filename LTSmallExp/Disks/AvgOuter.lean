import LTSmallExp.Disks.Disk
import LTSmallExp.Disks.UnitEstimate
import LTSmallExp.Disks.Averaging
import LTSmallExp.Disks.WellSet
import LTFixedRank.Selection.Cells.CoreBounds
import LTFixedRank.Scalar.UpperBound
import LTFixedRank.Scalar.LowerBound

/-!
# The outer field near a well (paper, lines 371–374)

For `y ∈ K = wellSet g Z` let `X = Z 1_{B(y,g⁴)}` and `Y = Z 1_{B(y,g)}`. By (BS) the price of `X`
is at least `(1 - α)^p`, so by (disk) the annulus `Y - X` carries price `O(α)`:

* `price_sub_le_of_norm_bsMul`: if `X ≤ Y`, `‖B_X(1)‖ ≥ 1 - α` and `𝒫(Y) ≤ 1 + C (g + g²)`,
  then `𝒫(Y - X) ≤ (2C + 2) α`;
* `integral_freeKernel_mul_le_normG1`: `G₁W ≤ ‖G₁‖_Q ‖W‖_p` (Hölder);
* `far_field_le`: if unit disks carry mass `≤ C' g`, then `G₁(Z - Y)(w) ≤ C C' (3g + g log(1/g))`
  for `|w - y| < g⁴`;
* `outer_field_le`: `G₁(Z - X)(w) ≤ C α` for `y ∈ K` and `|w - y| < g⁴`.
-/

open MeasureTheory Metric Set Real Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel bsMul L1 normG1)

/-- `overlap ρ x z = 0` for `|x - z| ≥ 2ρ`. -/
theorem overlap_eq_zero {ρ : ℝ} {x z : Plane} (h : 2 * ρ ≤ dist x z) : overlap ρ x z = 0 := by
  unfold overlap
  have he : ball x ρ ∩ ball z ρ = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_ball, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro h1
    have h2 := dist_triangle x u z
    rw [dist_comm] at h1
    linarith
  rw [he, measure_empty, ENNReal.toReal_zero, zero_div]

/-- `(g²)^{1/p - 1} ≤ 2` for `p = 1 + g` and `g log(1/g) ≤ 1/4`. -/
theorem sq_rpow_le_two {g : ℝ} (hg : 0 < g) (hgL : g * log (1 / g) ≤ 1 / 4) :
    (g ^ 2) ^ (1 / (1 + g) - 1) ≤ 2 := by
  rw [Real.rpow_def_of_pos (by positivity)]
  have hlog : log (g ^ 2) = -2 * log (1 / g) := by
    rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have he : 1 / (1 + g) - 1 = -(g / (1 + g)) := by field_simp; ring
  rw [hlog, he]
  have h1 : -2 * log (1 / g) * -(g / (1 + g)) ≤ 1 / 2 := by
    have hgg : 0 < g / (1 + g) := by positivity
    rcases le_or_gt 0 (log (1 / g)) with hL0 | hL0
    · have h3 : g / (1 + g) ≤ g := div_le_self hg.le (by linarith)
      calc -2 * log (1 / g) * -(g / (1 + g)) = 2 * log (1 / g) * (g / (1 + g)) := by ring
        _ ≤ 2 * log (1 / g) * g := by gcongr
        _ ≤ 1 / 2 := by linarith
    · have : -2 * log (1 / g) * -(g / (1 + g)) = 2 * (log (1 / g) * (g / (1 + g))) := by ring
      rw [this]
      have : log (1 / g) * (g / (1 + g)) < 0 := mul_neg_of_neg_of_pos hL0 hgg
      linarith
  calc Real.exp (-2 * log (1 / g) * -(g / (1 + g))) ≤ Real.exp (log 2) := by
        apply Real.exp_le_exp.2
        have := Real.log_two_gt_d9
        linarith
    _ = 2 := Real.exp_log (by norm_num)

/-- Hölder: `G₁ W(w) ≤ ‖G₁‖_Q ‖W‖_p` for a potential `W`. -/
theorem integral_freeKernel_mul_le_normG1 {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hW : IsPot γ W)
    (w : Plane) :
    ∫ u, freeKernel 1 (w - u) * W u ≤
      normG1 (LTFixedRank.Exps.Q γ) *
        (∫ u, W u ^ LTFixedRank.Exps.p γ) ^ (1 / LTFixedRank.Exps.p γ) := by
  have hQ1 : 1 ≤ LTFixedRank.Exps.Q γ := by
    rw [LTFixedRank.Exps.Q, le_div_iff₀ hγ]; linarith
  have hm : Measurable fun u => freeKernel 1 (w - u) :=
    (LTFixedRank.measurable_freeKernel 1).comp (measurable_const.sub measurable_id)
  have hi : Integrable fun u => freeKernel 1 (w - u) ^ LTFixedRank.Exps.Q γ :=
    (LTFixedRank.integrable_freeKernel_rpow one_pos hQ1).comp_sub_left w
  have h := LTFixedRank.Cells.holder_real hγ hm (fun u => LTFixedRank.freeKernel_nonneg 1 _) hi
    hW.measurable hW.nonneg (integrable_rpow_p hγ hW.nonneg hW.memLp)
  have e : ∫ u, freeKernel 1 (w - u) ^ LTFixedRank.Exps.Q γ =
      ∫ u, freeKernel 1 u ^ LTFixedRank.Exps.Q γ :=
    integral_sub_left_eq_self (fun u => freeKernel 1 u ^ LTFixedRank.Exps.Q γ) volume w
  rw [e] at h
  exact h

/-- The field at `w` of a potential `Y` vanishing on `B(y, 4ρ)`, for `|w - y| ≤ 2ρ`, is at most
`C M (1 + log(1/ρ))` when `Y` has mass at most `M` on unit disks. -/
theorem integral_freeKernel_mul_far_le : ∃ C : ℝ, 0 < C ∧ ∀ {γ M ρ : ℝ} {Y : Plane → ℝ}
    (y w : Plane), 0 < γ → IsPot γ Y → 0 < ρ → ρ ≤ 1 / 2 → (∀ y', ∫ z in ball y' 1, Y z ≤ M) →
    (∀ z ∈ ball y (4 * ρ), Y z = 0) → dist w y ≤ 2 * ρ →
      ∫ u, freeKernel 1 (w - u) * Y u ≤ C * M * (1 + log (1 / ρ)) := by
  obtain ⟨C, hC, h⟩ := integral_freeKernel_one_sub_overlap_le
  refine ⟨C, hC, fun {γ M ρ Y} y w hγ hY hρ hρ1 hM hY0 hwy => ?_⟩
  refine le_of_eq_of_le ?_ (h hγ hY hρ hρ1 hM w)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ ball y (4 * ρ)
  · simp only [hY0 u hu, mul_zero]
  · have hu' : 4 * ρ ≤ dist u y := by rw [mem_ball] at hu; linarith
    have h2 : 2 * ρ ≤ dist w u := by
      have := dist_triangle u w y
      rw [dist_comm u w] at this
      linarith
    simp only [overlap_eq_zero h2, sub_zero, mul_one]

/-- For `0 < g ≤ 1/256`: `log(1/g) ≥ 4` and `g log(1/g)² ≤ 1`. -/
theorem log_one_div_facts {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 256) :
    4 ≤ log (1 / g) ∧ g * log (1 / g) ^ 2 ≤ 1 := by
  constructor
  · have h1 : log 256 ≤ log (1 / g) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hg]; linarith)
    have h2 : log 256 = 8 * log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  · have hL := log_one_div_le hg
    have hL0 : 0 ≤ log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)
    obtain ⟨u, hu⟩ : ∃ u, u = g ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hg _
    have hu4 : u ^ 4 = g := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    have hneg : g ^ (-(1 / 4 : ℝ)) = u⁻¹ := by rw [Real.rpow_neg hg.le, hu]
    rw [hneg] at hL
    have hu14 : u ≤ 1 / 4 := by
      have : u ^ 4 ≤ (1 / 4) ^ 4 := by rw [hu4]; norm_num; linarith
      exact (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num)).1 this
    have h1 : log (1 / g) ^ 2 ≤ (4 * u⁻¹) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    calc g * log (1 / g) ^ 2 ≤ u ^ 4 * (4 * u⁻¹) ^ 2 := by rw [hu4]; gcongr
      _ = 16 * u ^ 2 := by field_simp; ring
      _ ≤ 1 := by nlinarith

/-- `I^{1/p} ≤ 2a` for `p = 1 + g`, `0 ≤ I ≤ a`, `g² ≤ a` and `0 < g ≤ 1/256`. -/
theorem rpow_one_div_le_two_mul {g I a : ℝ} (hg : 0 < g) (hg256 : g ≤ 1 / 256) (hI0 : 0 ≤ I)
    (hIa : I ≤ a) (hga : g ^ 2 ≤ a) : I ^ (1 / (1 + g)) ≤ 2 * a := by
  obtain ⟨hL4, hgL2⟩ := log_one_div_facts hg hg256
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hga
  have hgL : g * log (1 / g) ≤ 1 / 4 := by
    have : g * log (1 / g) * log (1 / g) ≤ 1 := by nlinarith
    nlinarith
  have hp0 : (0 : ℝ) < 1 + g := by linarith
  calc I ^ (1 / (1 + g)) ≤ a ^ (1 / (1 + g)) := Real.rpow_le_rpow hI0 hIa (by positivity)
    _ = a * a ^ (1 / (1 + g) - 1) := by
        have h1 : (1 : ℝ) + (1 / (1 + g) - 1) = 1 / (1 + g) := by ring
        rw [← Real.rpow_one_add' ha0.le (by rw [h1]; positivity), h1]
    _ ≤ a * (g ^ 2) ^ (1 / (1 + g) - 1) := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        apply Real.rpow_le_rpow_of_nonpos (by positivity) hga
        rw [sub_nonpos, div_le_one hp0]; linarith
    _ ≤ a * 2 := mul_le_mul_of_nonneg_left (sq_rpow_le_two hg hgL) ha0.le
    _ = 2 * a := by ring

/-- The price of the annulus: if `X ≤ Y` are potentials with `‖B_X(1)‖ ≥ 1 - α` and
`𝒫(Y) ≤ 1 + C(g + g²)`, where `g ≤ α ≤ 1` and `g ≤ 1`, then `𝒫(Y - X) ≤ (2C + 2) α`. -/
theorem price_sub_le_of_norm_bsMul {g α Cd : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgα : g ≤ α)
    (hα1 : α ≤ 1) (hCd : 0 ≤ Cd) {X Y : Plane → ℝ} (hXp : IsPot g X) (hYp : IsPot g Y)
    (hXY : ∀ u, X u ≤ Y u) (hμ : 1 - α ≤ ‖bsMul X 1‖) (hpY : price g Y ≤ 1 + Cd * (g + g ^ 2)) :
    price g (Y - X) ≤ (2 * Cd + 2) * α := by
  have hWp : IsPot g (Y - X) := hYp.sub_of_le hXp hXY
  have hp1 : 1 ≤ LTFixedRank.Exps.p g := by rw [LTFixedRank.Exps.p]; linarith
  have hp0 : 0 < LTFixedRank.Exps.p g := by linarith
  have hpX : 1 - (1 + g) * α ≤ price g X := by
    have h1 := norm_bsMul_le_price hg hXp.measurable hXp.nonneg hXp.memLp one_pos
    rw [Real.one_rpow, div_one] at h1
    have h2 : (1 - α) ^ LTFixedRank.Exps.p g ≤ price g X := by
      calc (1 - α) ^ LTFixedRank.Exps.p g ≤ ‖bsMul X 1‖ ^ LTFixedRank.Exps.p g :=
            Real.rpow_le_rpow (by linarith) hμ hp0.le
        _ ≤ (price g X ^ (1 / LTFixedRank.Exps.p g)) ^ LTFixedRank.Exps.p g :=
            Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
        _ = price g X := by
            rw [one_div, Real.rpow_inv_rpow (price_nonneg hXp.nonneg) hp0.ne']
    have h3 := one_add_mul_self_le_rpow_one_add (s := -α) (by linarith) hp1
    rw [← sub_eq_add_neg] at h3
    rw [LTFixedRank.Exps.p] at h2 h3
    linarith
  have hsum : price g X + price g (Y - X) ≤ price g Y := by
    have := price_add_le hg hXp hWp
    rwa [add_sub_cancel] at this
  have hg2 : g ^ 2 ≤ g := by nlinarith
  nlinarith

/-- `∫ W^p ≤ P g / c` when `𝒫(W) ≤ P` and `L₁ ≥ c/g`. -/
theorem integral_rpow_le_of_price_le {g P c : ℝ} (hg : 0 < g) (hc : 0 < c) {W : Plane → ℝ}
    (hW : IsPot g W) (hP : price g W ≤ P) (hL : c / g ≤ L1 g) :
    ∫ u, W u ^ LTFixedRank.Exps.p g ≤ P / c * g := by
  have hI0 : 0 ≤ ∫ u, W u ^ LTFixedRank.Exps.p g :=
    integral_nonneg fun u => Real.rpow_nonneg (hW.nonneg u) _
  have hpe := price_eq g W
  have h1 : c / g * ∫ u, W u ^ LTFixedRank.Exps.p g ≤ P :=
    (mul_le_mul_of_nonneg_right hL hI0).trans (hpe ▸ hP)
  rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- The field of the part of `Z` outside `B(y, g)` at points of `B(y, g⁴)`. -/
theorem far_field_le : ∃ C : ℝ, 0 < C ∧ ∀ {g Cu : ℝ} {Z : Plane → ℝ} {y w : Plane}, 0 < g →
    g ≤ 1 / 256 → IsPot g Z → (∀ y', ∫ z in ball y' 1, Z z ≤ Cu * g) → w ∈ ball y (g ^ 4) →
      ∫ u, freeKernel 1 (w - u) * (Z u - core Z y g u) ≤ C * Cu * (3 * g + g * log (1 / g)) := by
  obtain ⟨C₂, hC₂, hfar⟩ := integral_freeKernel_mul_far_le
  refine ⟨C₂, hC₂, fun {g Cu Z y w} hg0 hg256 hZp hmass hw => ?_⟩
  have hg1 : g ≤ 1 := by linarith
  have hZ0 := hZp.nonneg
  have hYp : IsPot g (core Z y g) := isPot_core hZp y g
  have hFp : IsPot g (Z - core Z y g) := hZp.sub_of_le hYp (core_le hZ0 y g)
  have hm : ∀ y', ∫ z in ball y' 1, (Z - core Z y g) z ≤ Cu * g := fun y' => by
    refine le_trans ?_ (hmass y')
    refine setIntegral_mono (integrableOn_ball_of_memLp (by linarith) hFp.memLp y' 1)
      (integrableOn_ball_of_memLp (by linarith) hZp.memLp y' 1) fun z => ?_
    have := hYp.nonneg z
    simp only [Pi.sub_apply]
    linarith
  have hv : ∀ z ∈ ball y (4 * (g / 4)), (Z - core Z y g) z = 0 := fun z hz => by
    rw [show 4 * (g / 4) = g by ring] at hz
    simp only [Pi.sub_apply, core_apply, Set.indicator_of_mem hz, sub_self]
  have hwy : dist w y ≤ 2 * (g / 4) := by
    have h1 := mem_ball.1 hw
    have h3 : g ^ 3 ≤ 1 / 2 := by
      have := pow_le_of_le_one hg0.le hg1 (show (3 : ℕ) ≠ 0 by norm_num)
      linarith
    have h4 : g ^ 4 = g * g ^ 3 := by ring
    nlinarith
  have hCu : 0 ≤ Cu * g := by
    have := hmass w
    have h0 : 0 ≤ ∫ z in ball w 1, Z z := setIntegral_nonneg measurableSet_ball fun z _ => hZ0 z
    linarith
  have h := hfar y w hg0 hFp (by positivity : (0 : ℝ) < g / 4) (by linarith) hm hv hwy
  have hlog : log (1 / (g / 4)) ≤ 2 + log (1 / g) := by
    rw [show 1 / (g / 4) = 4 * (1 / g) by field_simp, Real.log_mul (by norm_num)
      (by positivity)]
    have : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    linarith
  calc ∫ u, freeKernel 1 (w - u) * (Z u - core Z y g u)
      = ∫ u, freeKernel 1 (w - u) * (Z - core Z y g) u := rfl
    _ ≤ C₂ * (Cu * g) * (1 + log (1 / (g / 4))) := h
    _ ≤ C₂ * (Cu * g) * (3 + log (1 / g)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₂.le hCu)
    _ = C₂ * Cu * (3 * g + g * log (1 / g)) := by ring

/-- `G₁(Z - X) = G₁(Y - X) + G₁(Z - Y)` for potentials `X ≤ Y ≤ Z`. -/
theorem integral_freeKernel_split {g : ℝ} (hg : 0 < g) {Z X Y : Plane → ℝ} (hZp : IsPot g Z)
    (hXp : IsPot g X) (hYp : IsPot g Y) (hXY : ∀ u, X u ≤ Y u) (hYZ : ∀ u, Y u ≤ Z u)
    (w : Plane) :
    ∫ u, freeKernel 1 (w - u) * (Z u - X u) =
      (∫ u, freeKernel 1 (w - u) * (Y u - X u)) + ∫ u, freeKernel 1 (w - u) * (Z u - Y u) := by
  have hq : (1 : ℝ) < 1 + g := by linarith
  have h1 := integrable_freeKernel_mul_of_abs_le one_pos hq hZp.memLp
    (hYp.measurable.sub hXp.measurable).aestronglyMeasurable (t := fun u => Y u - X u)
    (fun u => by
      have := hXp.nonneg u
      have := hYZ u
      rw [abs_of_nonneg (sub_nonneg.2 (hXY u)), abs_of_nonneg (hZp.nonneg u)]
      linarith) w
  have h2 := integrable_freeKernel_mul_of_abs_le one_pos hq hZp.memLp
    (hZp.measurable.sub hYp.measurable).aestronglyMeasurable (t := fun u => Z u - Y u)
    (fun u => by
      have := hYp.nonneg u
      rw [abs_of_nonneg (sub_nonneg.2 (hYZ u)), abs_of_nonneg (hZp.nonneg u)]
      linarith) w
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  ring

/-- **The outer field near a well** (paper, lines 371–374): for `y ∈ K` and `|w - y| < g⁴`,
`G₁(Z - Z 1_{B(y,g⁴)})(w) ≤ C α`. -/
theorem outer_field_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ y ∈ wellSet g Z, ∀ w ∈ ball y (g ^ 4),
        ∫ u, freeKernel 1 (w - u) * (Z u - core Z y (g ^ 4) u) ≤ C * alpha g := by
  obtain ⟨Cd, cd, hCd, hcd, hdisk⟩ := disk
  obtain ⟨Cu, hCu, hunit⟩ := unit_disk
  obtain ⟨C₂, hC₂, hfar⟩ := far_field_le
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  obtain ⟨CN, hCN, hN⟩ := LTFixedRank.normG1_le
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = max ((2 * Cd + 2) / cL) 1 := ⟨_, rfl⟩
  have hCa1 : 1 ≤ Ca := hCa ▸ le_max_right _ _
  have hCa2 : (2 * Cd + 2) / cL ≤ Ca := hCa ▸ le_max_left _ _
  refine ⟨4 * CN * Ca + 4 * C₂ * Cu, by positivity, ?_⟩
  have hg₀ : (0 : ℝ) < min cd (1 / 256) := lt_min hcd (by norm_num)
  filter_upwards [hdisk, Ioo_mem_nhdsGT hg₀] with g hgd hg n Cs lam ε Z hZ hε y hy w hw
  obtain ⟨hg0, hgs⟩ := hg
  have hgcd : g ≤ cd := hgs.le.trans (min_le_left _ _)
  have hg256 : g ≤ 1 / 256 := hgs.le.trans (min_le_right _ _)
  have hg1 : g ≤ 1 := by linarith
  obtain ⟨-, hdisk2, -⟩ := hgd n Cs lam ε Z hZ hε
  have hε8 : ε ≤ 1 / 8 := hε.trans ((pow_le_of_le_one hg0.le hg1 (by norm_num)).trans
    (by linarith))
  obtain ⟨-, hmass⟩ := hunit hg0 hg1 hZ hε8
  obtain ⟨hL4, hgL2⟩ := log_one_div_facts hg0 hg256
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / g) := ⟨_, rfl⟩
  rw [← hL] at hL4 hgL2
  have hα : alpha g = 1 / L := by rw [alpha, hL]
  have hL0 : 0 < L := by linarith
  have hgLα : g * L ≤ alpha g := by
    rw [hα, le_div_iff₀ hL0]; nlinarith
  have hgα : g ≤ alpha g := by
    rw [hα, le_div_iff₀ hL0]; nlinarith
  have hα1 : alpha g ≤ 1 := by
    rw [hα, div_le_one hL0]; linarith
  have hα0 : 0 ≤ alpha g := by rw [hα]; positivity
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hZ0 := hZp.nonneg
  obtain ⟨X, hX⟩ : ∃ X, X = core Z y (g ^ 4) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = core Z y g := ⟨_, rfl⟩
  rw [← hX]
  have hXp : IsPot g X := hX ▸ isPot_core hZp y _
  have hYp : IsPot g Y := hY ▸ isPot_core hZp y _
  have hg4 : g ^ 4 ≤ g := pow_le_of_le_one hg0.le hg1 (by norm_num)
  have hXY : ∀ u, X u ≤ Y u := fun u => by
    rw [hX, hY]
    exact Set.indicator_le_indicator_of_subset (ball_subset_ball hg4) (fun _ => hZ0 _) u
  have hYZ : ∀ u, Y u ≤ Z u := fun u => hY ▸ core_le hZ0 y g u
  have hWp : IsPot g (Y - X) := hYp.sub_of_le hXp hXY
  have hFp : IsPot g (Z - Y) := hZp.sub_of_le hYp hYZ
  have hpW := price_sub_le_of_norm_bsMul hg0 hg1 hgα hα1 hCd.le hXp hYp hXY
    (by rw [hX]; exact hy) (hY ▸ hdisk2 y g hg0 hgcd)
  have hIle := integral_rpow_le_of_price_le hg0 hcL hWp hpW (hL1 g hg0 hg1)
  have hIle' : ∫ u, (Y - X) u ^ LTFixedRank.Exps.p g ≤ Ca * alpha g * g := by
    refine hIle.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa2 hα0) hg0.le
  have hga : g ^ 2 ≤ Ca * alpha g * g := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_trans hgα (le_mul_of_one_le_left hα0 hCa1)) hg0.le
  have hWnorm := rpow_one_div_le_two_mul hg0 hg256
    (integral_nonneg fun u => Real.rpow_nonneg (hWp.nonneg u) _) hIle' hga
  have hQ : normG1 (LTFixedRank.Exps.Q g) ≤ 2 * CN / g := by
    have hQ1 : 1 ≤ LTFixedRank.Exps.Q g := by
      rw [LTFixedRank.Exps.Q, le_div_iff₀ hg0]; linarith
    refine (hN _ hQ1).trans ?_
    rw [LTFixedRank.Exps.Q, mul_div_assoc', div_le_div_iff_of_pos_right hg0]
    nlinarith
  have hWfield : ∫ u, freeKernel 1 (w - u) * (Y - X) u ≤ 4 * CN * Ca * alpha g := by
    refine (integral_freeKernel_mul_le_normG1 hg0 hWp w).trans ?_
    rw [LTFixedRank.Exps.p] at hWnorm ⊢
    calc normG1 (LTFixedRank.Exps.Q g) * (∫ u, (Y - X) u ^ (1 + g)) ^ (1 / (1 + g))
        ≤ 2 * CN / g * (2 * (Ca * alpha g * g)) :=
          mul_le_mul hQ hWnorm (Real.rpow_nonneg
            (integral_nonneg fun u => Real.rpow_nonneg (hWp.nonneg u) _) _) (by positivity)
      _ = 4 * CN * Ca * alpha g := by field_simp; ring
  have hFfield : ∫ u, freeKernel 1 (w - u) * (Z u - Y u) ≤ 4 * C₂ * Cu * alpha g := by
    rw [hY]
    refine (hfar hg0 hg256 hZp hmass hw).trans ?_
    rw [← hL]
    calc C₂ * Cu * (3 * g + g * L) ≤ C₂ * Cu * (3 * alpha g + alpha g) := by gcongr
      _ = 4 * C₂ * Cu * alpha g := by ring
  rw [integral_freeKernel_split hg0 hZp hXp hYp hXY hYZ w]
  have e : ∫ u, freeKernel 1 (w - u) * (Y u - X u) = ∫ u, freeKernel 1 (w - u) * (Y - X) u := rfl
  rw [e]
  linarith

end LTSmallExp.Disks
