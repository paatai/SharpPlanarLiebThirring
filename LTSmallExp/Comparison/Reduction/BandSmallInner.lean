import LTSmallExp.Comparison.Reduction.BandSmallSites
import LTSmallExp.Comparison.Reduction.Nonfast
import LTSmallExp.Comparison.TraceExp.PairEntryKernel

/-!
# Section 9: the inner weights of an active site

The weights `I_i = ∫ D_m (log²(1/g) e^{−p_i|y−x_i|/4} + (1 + β/g)² 1_{p_i|y−x_i| ≤ g^{10}})`
of the active sites (line 1458) are `O(e^{−c'J}(log²(1/g) + (1 + β/g)²))`: in band units,
`‖D_m‖_{L¹(Q)} ≤ ‖D_m‖_{L^p(Q)} ≤ e^{−c'J}` on every lattice unit square `Q` (`innerMid_price`),
while the weight is at most `e^{2a}∫_Q e^{−a|·−x̂_i|}` (`a = p̂_i/4`) plus `(1 + β/g)²` on the
squares meeting the small ball, and both sum over the squares to a bounded quantity.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)
open LTFixedRank.Exps (p)

namespace BandSmall

/-- **The lattice Hölder bound**: if `‖D‖_{L^q(Q)} ≤ ε` on every unit square, `q ≥ 1`, then
`∫ D (A e^{−a|w−x|} + B 1_{|w−x| ≤ r}) ≤ ε (A e^{2a} 2π/a² + B π(r + 3)²)`. -/
theorem lintegral_mul_weight_le {D : Plane → ℝ} (hDm : Measurable D) (hD0 : ∀ w, 0 ≤ D w)
    {q ε : ℝ} (hq : 1 ≤ q)
    (hD : ∀ m, eLpNorm D (ENNReal.ofReal q) (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal ε)
    (x : Plane) {a r A B : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫⁻ w, ENNReal.ofReal (D w * (A * Real.exp (-(a * dist w x)) +
        B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w)) ≤
      ENNReal.ofReal ε * (ENNReal.ofReal (A * Real.exp (2 * a)) *
        ENNReal.ofReal (2 * Real.pi / a ^ 2) + ENNReal.ofReal B *
          ENNReal.ofReal ((r + 1 + 2) ^ 2 * Real.pi)) := by
  classical
  set E : Plane → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-(a * dist w x))) with hE
  have hEm : Measurable E :=
    (Real.measurable_exp.comp ((measurable_id.dist measurable_const).const_mul a).neg).ennreal_ofReal
  set M : (Fin 2 → ℤ) → ℝ≥0∞ := fun m =>
    ENNReal.ofReal (A * Real.exp (2 * a)) * (∫⁻ w' in unitSquare m, E w') +
      ENNReal.ofReal B * (if (unitSquare m ∩ ball x (r + 1)).Nonempty then 1 else 0) with hM
  -- the weight is at most `M m` on the square `m`
  have hle : ∀ m, ∀ w ∈ unitSquare m, ENNReal.ofReal (A * Real.exp (-(a * dist w x)) +
      B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w) ≤ M m := by
    intro m w hw
    have hI0 : 0 ≤ Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) w
    rw [ENNReal.ofReal_add (mul_nonneg hA (Real.exp_pos _).le) (mul_nonneg hB hI0)]
    refine add_le_add ?_ ?_
    · have h1 : ∀ w' ∈ unitSquare m, ENNReal.ofReal (A * Real.exp (-(a * dist w x))) ≤
          ENNReal.ofReal (A * Real.exp (2 * a)) * E w' := by
        intro w' hw'
        rw [hE, ← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le), mul_assoc,
          ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
        have := Oneside.dist_le_two_of_mem_unitSquare hw hw'
        have h3 := dist_triangle w' w x
        rw [dist_comm w' w] at h3
        nlinarith
      calc ENNReal.ofReal (A * Real.exp (-(a * dist w x)))
          = ∫⁻ _ in unitSquare m, ENNReal.ofReal (A * Real.exp (-(a * dist w x))) := by
            rw [setLIntegral_const, Oneside.volume_unitSquare, mul_one]
        _ ≤ ∫⁻ w' in unitSquare m, ENNReal.ofReal (A * Real.exp (2 * a)) * E w' :=
            setLIntegral_mono (measurable_const.mul hEm) h1
        _ = ENNReal.ofReal (A * Real.exp (2 * a)) * (∫⁻ w' in unitSquare m, E w') :=
            lintegral_const_mul _ hEm
    · by_cases hwr : w ∈ closedBall x r
      · have hne : (unitSquare m ∩ ball x (r + 1)).Nonempty := by
          refine ⟨w, hw, ?_⟩
          rw [mem_ball]; rw [mem_closedBall] at hwr; linarith
        rw [Set.indicator_of_mem hwr, ite_eq_left hne, mul_one, mul_one]
      · rw [Set.indicator_of_notMem hwr, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
  -- `∫_Q D ≤ ε` on every square
  have hQ : ∀ m, ∫⁻ w in unitSquare m, ENNReal.ofReal (D w) ≤ ENNReal.ofReal ε := by
    intro m
    have h1 : ∫⁻ w in unitSquare m, ENNReal.ofReal (D w) =
        eLpNorm D 1 (volume.restrict (unitSquare m)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hDm.aestronglyMeasurable]
      refine lintegral_congr fun w => ?_
      rw [Real.eNorm_of_nonneg (hD0 w)]
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1
      (μ := volume.restrict (unitSquare m)) hDm.aestronglyMeasurable
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Oneside.volume_unitSquare,
      ENNReal.one_rpow, mul_one] at h2
    rw [h1]
    exact h2.trans (hD m)
  -- sum over the squares
  have hsplit : ∀ m, ∫⁻ w in unitSquare m, ENNReal.ofReal (D w * (A * Real.exp (-(a * dist w x)) +
      B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w)) ≤ ENNReal.ofReal ε * M m := by
    intro m
    calc ∫⁻ w in unitSquare m, ENNReal.ofReal (D w * (A * Real.exp (-(a * dist w x)) +
          B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w))
        ≤ ∫⁻ w in unitSquare m, ENNReal.ofReal (D w) * M m := by
          refine setLIntegral_mono (hDm.ennreal_ofReal.mul_const _) fun w hw => ?_
          rw [ENNReal.ofReal_mul (hD0 w)]
          gcongr
          exact hle m w hw
      _ = (∫⁻ w in unitSquare m, ENNReal.ofReal (D w)) * M m :=
          lintegral_mul_const _ hDm.ennreal_ofReal
      _ ≤ ENNReal.ofReal ε * M m := by gcongr; exact hQ m
  have hsumE : ∑' m, ∫⁻ w' in unitSquare m, E w' = ENNReal.ofReal (2 * Real.pi / a ^ 2) := by
    rw [← lintegral_eq_tsum_unitSquare]
    obtain ⟨hi, hv⟩ := PairEntry.integral_exp_neg_norm_sub ha x
    rw [← hv, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine lintegral_congr fun w => ?_
    simp only [hE, dist_eq_norm]
  have hsumI := Oneside.tsum_unitSquare_meet_le x (by linarith : (0 : ℝ) ≤ r + 1)
  calc ∫⁻ w, ENNReal.ofReal (D w * (A * Real.exp (-(a * dist w x)) +
        B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w))
      = ∑' m, ∫⁻ w in unitSquare m, ENNReal.ofReal (D w * (A * Real.exp (-(a * dist w x)) +
        B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w)) :=
        lintegral_eq_tsum_unitSquare _
    _ ≤ ∑' m, ENNReal.ofReal ε * M m := tsum_le_tsum hsplit
    _ = ENNReal.ofReal ε * ∑' m, M m := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        rw [hM, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hsumE]
        gcongr

end BandSmall

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem measurable_innerMid (hb : cfg.Basic g) (n : ℤ) : Measurable (cfg.innerMid g n) := by
  unfold innerMid
  exact Finset.measurable_sum _ fun j _ => cfg.measurable_D g hb j

theorem innerMid_nonneg (n : ℤ) (y : Plane) : 0 ≤ cfg.innerMid g n y := by
  unfold innerMid
  exact Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y

/-- **The inner weight in band units**: `I_i ≤ ε(A e^{2a}2π/a² + Bπ(r + 3)²)` with
`A = log²(1/g)`, `B = (1 + β/g)²`, `a = p̂_i/4`, `r = g^{10}/p̂_i`, `p̂_i = p_i/κ`, when the
band-unit `D_m` has `L^q` norms at most `ε` on the unit squares. -/
theorem innerWeight_le_of_price (hb : cfg.Basic g) (β : ℝ) (n : ℤ) (i : ι)
    (hp : 0 < cfg.pl g i) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hD : ∀ m, eLpNorm (cfg.innerMidBand g n) (ENNReal.ofReal q)
      (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal ε) :
    cfg.innerWeight g β n i ≤ ε * (Real.log (1 / g) ^ 2 *
      Real.exp (2 * (cfg.pl g i / bandMom g n / 4)) *
        (2 * Real.pi / (cfg.pl g i / bandMom g n / 4) ^ 2) +
      (1 + β / g) ^ 2 * ((g ^ 10 / (cfg.pl g i / bandMom g n) + 1 + 2) ^ 2 * Real.pi)) := by
  set κ := bandMom g n with hκ_def
  have hκ : 0 < κ := Real.exp_pos _
  set ph := cfg.pl g i / κ with hph
  have hph0 : 0 < ph := div_pos hp hκ
  set A := Real.log (1 / g) ^ 2 with hA
  set B := (1 + β / g) ^ 2 with hB
  set a := ph / 4 with ha
  set r := g ^ 10 / ph with hr
  have ha0 : 0 < a := by positivity
  have hA0 : 0 ≤ A := sq_nonneg _
  have hB0 : 0 ≤ B := sq_nonneg _
  set x := κ • cfg.x i with hx
  set D := cfg.innerMidBand g n with hD_def
  have hDm : Measurable D := by
    rw [hD_def, innerMidBand]
    unfold rescale
    exact measurable_const.mul ((cfg.measurable_innerMid hb n).comp
      (measurable_const.add (measurable_const_smul _)))
  have hD0 : ∀ w, 0 ≤ D w := fun w => by
    rw [hD_def, innerMidBand]
    exact mul_nonneg (by positivity) (cfg.innerMid_nonneg n _)
  -- the weight in band units
  set φ : Plane → ℝ := fun w => A * Real.exp (-(a * dist w x)) +
    B * Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) w with hφ
  have hφ0 : ∀ w, 0 ≤ φ w := fun w =>
    add_nonneg (mul_nonneg hA0 (Real.exp_pos _).le)
      (mul_nonneg hB0 (Set.indicator_nonneg (fun _ _ => zero_le_one) w))
  have hdist : ∀ y, cfg.pl g i * dist y (cfg.x i) = ph * dist (κ • y) x := by
    intro y
    rw [hx, Config.dist_smul_band hκ, hph]
    field_simp
  have hpt : ∀ y, cfg.innerMid g n y *
      (Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
        (1 + β / g) ^ 2 *
          Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y) =
      κ ^ 2 * (D (κ • y) * φ (κ • y)) := by
    intro y
    have h1 : cfg.innerMid g n y = κ ^ 2 * D (κ • y) := by
      rw [hD_def, innerMidBand]
      unfold rescale
      rw [zero_add, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hκ.ne'), one_mul]
    have h2 : Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y =
        Set.indicator (closedBall x r) (fun _ => (1 : ℝ)) (κ • y) := by
      have e : (y ∈ {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}) ↔ (κ • y ∈ closedBall x r) := by
        rw [Set.mem_ofPred_eq, mem_closedBall, hdist, hr, le_div_iff₀ hph0, mul_comm]
      by_cases hy : κ • y ∈ closedBall x r
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (e.2 hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (e.1 h))]
    have h3 : Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) = Real.exp (-(a * dist (κ • y) x)) := by
      rw [hdist, ha]; ring_nf
    rw [h1, h2, h3, hφ]
    ring
  -- the band-unit integral
  have hlint : ∫⁻ y, ENNReal.ofReal (cfg.innerMid g n y *
      (Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
        (1 + β / g) ^ 2 *
          Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y)) =
      ∫⁻ w, ENNReal.ofReal (D w * φ w) := by
    simp_rw [hpt]
    simp_rw [ENNReal.ofReal_mul (pow_nonneg hκ.le 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Oneside.lintegral_comp_smul_eq hκ (fun w => ENNReal.ofReal (D w * φ w)), ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hκ.le 2), mul_inv_cancel₀ (pow_ne_zero 2 hκ.ne'),
      ENNReal.ofReal_one, one_mul]
  have hmain := BandSmall.lintegral_mul_weight_le hDm hD0 hq hD x (r := r) ha0 (by positivity) hA0 hB0
  set bound := ε * (A * Real.exp (2 * a) * (2 * Real.pi / a ^ 2) +
    B * ((r + 1 + 2) ^ 2 * Real.pi)) with hbound
  have hbound0 : 0 ≤ bound := by positivity
  have hmain' : ∫⁻ w, ENNReal.ofReal (D w * φ w) ≤ ENNReal.ofReal bound := by
    refine hmain.trans (le_of_eq ?_)
    rw [hbound, ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- back to the Bochner integral
  show cfg.innerWeight g β n i ≤ bound
  unfold innerWeight
  set F : Plane → ℝ := fun y => cfg.innerMid g n y *
      (Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
        (1 + β / g) ^ 2 *
          Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y)
    with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    simp only [hF]
    rw [hpt]
    exact mul_nonneg (pow_nonneg hκ.le 2) (mul_nonneg (hD0 _) (hφ0 _))
  by_cases hFi : Integrable F
  · have h1 := ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF0)
    rw [hlint] at h1
    have h2 : ENNReal.ofReal (∫ y, F y) ≤ ENNReal.ofReal bound := h1 ▸ hmain'
    exact (ENNReal.ofReal_le_ofReal_iff hbound0).1 h2
  · rw [integral_undef hFi]
    exact hbound0

end Config

end LTSmallExp.Comparison
