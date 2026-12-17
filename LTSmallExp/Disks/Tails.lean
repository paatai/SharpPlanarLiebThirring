import LTSmallExp.Disks.Averaging
import LTSmallExp.Disks.Count

/-!
# Dyadic tails (paper, lines 270–289)

Bounds for weighted integrals over the exterior of a disk `B(y₀, a)` by masses of small disks,
by summing over the dyadic annuli `2^j a ≤ |y - y₀| < 2^{j+1} a` and covering each annulus by
disks:

* `integral_tail_cube_le`: `∫_{|y - y₀| ≥ a} h (a/|y - y₀|)³ ≤ C (a/s + 1)² M` when every disk of
  radius `s` has `h`-mass at most `M`;
* `integral_annulus_inv_le`: `∫_{a ≤ |y - y₀| < d} h (a/|y - y₀|) ≤ C (a d + 1) M` when every unit
  disk has `h`-mass at most `M`.
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

theorem exists_dyadic {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    ∃ J : ℕ, 2 ^ J * a ≤ r ∧ r < 2 ^ (J + 1) * a := by
  have hex : ∃ j : ℕ, r < 2 ^ (j + 1) * a := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / a) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ ha] at hj
    calc r < 2 ^ j * a := hj
      _ ≤ 2 ^ (j + 1) * a := by
        gcongr
        · norm_num
        · omega
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    exact hr
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_lt, Nat.sub_add_cancel hpos] at hmin
    exact hmin

theorem nonneg_of_ball_le {h : Plane → ℝ} {s M : ℝ} (h0 : ∀ z, 0 ≤ h z)
    (hM : ∀ y, ∫ z in ball y s, h z ≤ M) : 0 ≤ M :=
  (setIntegral_nonneg measurableSet_ball fun z _ => h0 z).trans (hM 0)

theorem ofReal_setIntegral_ball {h : Plane → ℝ} (h0 : ∀ z, 0 ≤ h z) (hh : LocallyIntegrable h)
    (y : Plane) (R : ℝ) :
    ENNReal.ofReal (∫ z in ball y R, h z) = ∫⁻ z in ball y R, ENNReal.ofReal (h z) :=
  ofReal_integral_eq_lintegral_ofReal (hh.integrableOn_isCompact (isCompact_closedBall y R)
    |>.mono_set ball_subset_closedBall) (Filter.Eventually.of_forall fun z => h0 z)

/-- **Cubic dyadic tail.** -/
theorem integral_tail_cube_le : ∃ C : ℝ, 0 < C ∧ ∀ {h : Plane → ℝ} {a s M : ℝ} (y₀ : Plane),
    Measurable h → (∀ z, 0 ≤ h z) → LocallyIntegrable h → 0 < a → 0 < s →
    (∀ y, ∫ z in ball y s, h z ≤ M) →
    IntegrableOn (fun y => h y * (a / dist y y₀) ^ 3) (ball y₀ a)ᶜ ∧
    ∫ y in (ball y₀ a)ᶜ, h y * (a / dist y y₀) ^ 3 ≤ C * (a / s + 1) ^ 2 * M := by
  obtain ⟨C₁, hC₁, hcov⟩ := integral_ball_le_of_cover
  refine ⟨8 * C₁, by positivity, fun {h a s M} y₀ hm h0 hh ha hs hM => ?_⟩
  have hM0 : 0 ≤ M := nonneg_of_ball_le h0 hM
  set B : ℕ → Set Plane := fun j => ball y₀ (2 ^ (j + 1) * a) with hB
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((1 / 8 : ℝ) ^ j) with hc
  have hpt : ∀ y ∈ (ball y₀ a)ᶜ, ENNReal.ofReal (h y * (a / dist y y₀) ^ 3) ≤
      ∑' j, c j * (B j).indicator (fun z => ENNReal.ofReal (h z)) y := by
    intro y hy
    have hya : a ≤ dist y y₀ := by simpa [mem_ball] using hy
    obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic ha hya
    refine le_trans ?_ (le_tsum _ J)
    have hyB : y ∈ B J := by simpa [hB, mem_ball] using hJ2
    rw [Set.indicator_of_mem hyB, hc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : 0 < dist y y₀ := ha.trans_le hya
    have h1 : a / dist y y₀ ≤ (1 / 2) ^ J := by
      rw [div_le_iff₀ hd, one_div_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : (a / dist y y₀) ^ 3 ≤ (1 / 8 : ℝ) ^ J := by
      calc (a / dist y y₀) ^ 3 ≤ ((1 / 2) ^ J) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = (1 / 8 : ℝ) ^ J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (h0 y)
  have hball : ∀ j, ∫⁻ z in B j, ENNReal.ofReal (h z) ≤
      ENNReal.ofReal (C₁ * (2 ^ (j + 1) * a / s + 1) ^ 2 * M) := by
    intro j
    rw [← ofReal_setIntegral_ball h0 hh]
    exact ENNReal.ofReal_le_ofReal (hcov h0 hh hs (by positivity) hM y₀)
  have hterm : ∀ j, c j * ∫⁻ z in B j, ENNReal.ofReal (h z) ≤
      ENNReal.ofReal (4 * C₁ * (a / s + 1) ^ 2 * M) * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro j
    refine (mul_le_mul_of_nonneg_left (hball j) zero_le).trans ?_
    rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 2 ^ (j + 1) * a / s + 1 ≤ 2 ^ (j + 1) * (a / s + 1) := by
      rw [mul_add, mul_div_assoc, mul_one]
      have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      linarith
    have hq2 : (2 ^ (j + 1) * a / s + 1) ^ 2 ≤ 4 * 4 ^ j * (a / s + 1) ^ 2 := by
      calc (2 ^ (j + 1) * a / s + 1) ^ 2 ≤ (2 ^ (j + 1) * (a / s + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq 2
        _ = 4 * 4 ^ j * (a / s + 1) ^ 2 := by
          rw [mul_pow, ← pow_mul, pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
    have h8 : (1 / 8 : ℝ) ^ j * (4 * 4 ^ j) = 4 * (1 / 2) ^ j := by
      rw [show (1 / 8 : ℝ) = (1 / 2) * (1 / 4) by norm_num, mul_pow]
      have : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
      linear_combination (4 * (1 / 2 : ℝ) ^ j) * this
    calc (1 / 8 : ℝ) ^ j * (C₁ * (2 ^ (j + 1) * a / s + 1) ^ 2 * M)
        ≤ (1 / 8 : ℝ) ^ j * (C₁ * (4 * 4 ^ j * (a / s + 1) ^ 2) * M) := by gcongr
      _ = ((1 / 8 : ℝ) ^ j * (4 * 4 ^ j)) * (C₁ * (a / s + 1) ^ 2 * M) := by ring
      _ = 4 * C₁ * (a / s + 1) ^ 2 * M * (1 / 2) ^ j := by rw [h8]; ring
  have hgeom : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = 2 := by
    have : ∀ j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
      intro j
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp_rw [this, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hlint : ∫⁻ y in (ball y₀ a)ᶜ, ENNReal.ofReal (h y * (a / dist y y₀) ^ 3) ≤
      ENNReal.ofReal (8 * C₁ * (a / s + 1) ^ 2 * M) := by
    calc ∫⁻ y in (ball y₀ a)ᶜ, ENNReal.ofReal (h y * (a / dist y y₀) ^ 3)
        ≤ ∫⁻ y in (ball y₀ a)ᶜ, ∑' j, c j * (B j).indicator (fun z => ENNReal.ofReal (h z)) y :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ ≤ ∫⁻ y, ∑' j, c j * (B j).indicator (fun z => ENNReal.ofReal (h z)) y :=
          setLIntegral_le_lintegral _ _
      _ = ∑' j, c j * ∫⁻ z in B j, ENNReal.ofReal (h z) := by
          rw [lintegral_tsum fun j => ((hm.ennreal_ofReal.indicator
            measurableSet_ball).const_mul _).aemeasurable]
          congr 1
          ext j
          rw [lintegral_const_mul _ (hm.ennreal_ofReal.indicator measurableSet_ball),
            lintegral_indicator measurableSet_ball]
      _ ≤ ∑' j, ENNReal.ofReal (4 * C₁ * (a / s + 1) ^ 2 * M) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (8 * C₁ * (a / s + 1) ^ 2 * M) := by
          rw [ENNReal.tsum_mul_left, hgeom, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hfm : Measurable fun y => h y * (a / dist y y₀) ^ 3 :=
    hm.mul ((measurable_const.div (measurable_id.dist measurable_const)).pow_const 3)
  have hnn : ∀ y, 0 ≤ h y * (a / dist y y₀) ^ 3 := fun y =>
    mul_nonneg (h0 y) (pow_nonneg (div_nonneg ha.le dist_nonneg) 3)
  have hint : IntegrableOn (fun y => h y * (a / dist y y₀) ^ 3) (ball y₀ a)ᶜ :=
    ⟨hfm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  exact hlint

theorem integrableOn_ball_of_locallyIntegrable {h : Plane → ℝ} (hh : LocallyIntegrable h)
    (y : Plane) (R : ℝ) : IntegrableOn h (ball y R) :=
  (hh.integrableOn_isCompact (isCompact_closedBall y R)).mono_set ball_subset_closedBall

/-- **Truncated dyadic sum with the weight `a/|y - y₀|`.** -/
theorem integral_annulus_inv_le : ∃ C : ℝ, 0 < C ∧ ∀ {h : Plane → ℝ} {a d M : ℝ} (y₀ : Plane),
    Measurable h → (∀ z, 0 ≤ h z) → LocallyIntegrable h → 0 < a → a ≤ d →
    (∀ y, ∫ z in ball y 1, h z ≤ M) →
    IntegrableOn (fun y => h y * (a / dist y y₀)) (ball y₀ d \ ball y₀ a) ∧
    ∫ y in ball y₀ d \ ball y₀ a, h y * (a / dist y y₀) ≤ C * (a * d + 1) * M := by
  obtain ⟨C₁, hC₁, hcov⟩ := integral_ball_le_of_cover
  refine ⟨16 * C₁, by positivity, fun {h a d M} y₀ hm h0 hh ha had hM => ?_⟩
  have hM0 : 0 ≤ M := nonneg_of_ball_le h0 hM
  have hS : MeasurableSet (ball y₀ d \ ball y₀ a) := measurableSet_ball.diff measurableSet_ball
  have hwle : ∀ y ∈ ball y₀ d \ ball y₀ a, a / dist y y₀ ≤ 1 := by
    intro y hy
    have hya : a ≤ dist y y₀ := by simpa [mem_ball] using hy.2
    exact (div_le_one (ha.trans_le hya)).2 hya
  have hfm : Measurable fun y => h y * (a / dist y y₀) :=
    hm.mul (measurable_const.div (measurable_id.dist measurable_const))
  have hint : IntegrableOn (fun y => h y * (a / dist y y₀)) (ball y₀ d \ ball y₀ a) := by
    refine Integrable.mono' ((integrableOn_ball_of_locallyIntegrable hh y₀ d).mono_set
      Set.sdiff_subset) hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 y) (div_nonneg ha.le dist_nonneg))]
    exact mul_le_of_le_one_right (h0 y) (hwle y hy)
  refine ⟨hint, ?_⟩
  obtain ⟨J₀, hJ₁, hJ₂⟩ := exists_dyadic ha had
  set B : ℕ → Set Plane := fun j => ball y₀ (2 ^ (j + 1) * a) with hB
  set F : Plane → ℝ := fun y => ∑ j ∈ Finset.range (J₀ + 1), (1 / 2 : ℝ) ^ j * (B j).indicator h y
    with hF
  have hBint : ∀ j, Integrable fun y => (1 / 2 : ℝ) ^ j * (B j).indicator h y := fun j =>
    ((integrableOn_ball_of_locallyIntegrable hh y₀ _).integrable_indicator
      measurableSet_ball).const_mul _
  have hpt : ∀ y ∈ ball y₀ d \ ball y₀ a, h y * (a / dist y y₀) ≤ F y := by
    intro y hy
    have hya : a ≤ dist y y₀ := by simpa [mem_ball] using hy.2
    have hyd : dist y y₀ < d := by simpa [mem_ball] using hy.1
    obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic ha hya
    have hJ : J ∈ Finset.range (J₀ + 1) := by
      rw [Finset.mem_range]
      have : (2 : ℝ) ^ J < 2 ^ (J₀ + 1) := by
        have h1 : 2 ^ J * a < 2 ^ (J₀ + 1) * a := by linarith
        exact lt_of_mul_lt_mul_right h1 ha.le
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    have hyB : y ∈ B J := by simpa [hB, mem_ball] using hJ2
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ j * (B j).indicator h y)
      (fun j _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun z _ => h0 z) y)) hJ)
    simp only [Set.indicator_of_mem hyB]
    have hd : 0 < dist y y₀ := ha.trans_le hya
    have h1 : a / dist y y₀ ≤ (1 / 2) ^ J := by
      rw [div_le_iff₀ hd, one_div_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (h0 y)
  have hball : ∀ j, ∫ y, (B j).indicator h y ≤ C₁ * (2 ^ (j + 1) * a / 1 + 1) ^ 2 * M := by
    intro j
    rw [integral_indicator measurableSet_ball]
    exact hcov h0 hh one_pos (by positivity) hM y₀
  have hterm : ∀ j, (1 / 2 : ℝ) ^ j * ∫ y, (B j).indicator h y ≤
      C₁ * M * (8 * a ^ 2 * 2 ^ j + 2 * (1 / 2) ^ j) := by
    intro j
    refine (mul_le_mul_of_nonneg_left (hball j) (by positivity)).trans ?_
    rw [div_one]
    have hsq : (2 ^ (j + 1) * a + 1) ^ 2 ≤ 2 * ((2 ^ (j + 1) * a) ^ 2 + 1) := by
      nlinarith [sq_nonneg (2 ^ (j + 1) * a - 1)]
    have hpow : (1 / 2 : ℝ) ^ j * (2 ^ (j + 1) * a) ^ 2 = 4 * a ^ 2 * 2 ^ j := by
      have : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [mul_pow, ← pow_mul, show (j + 1) * 2 = j + (j + 2) by ring, pow_add]
      linear_combination (4 * a ^ 2 * 2 ^ j) * this
    calc (1 / 2 : ℝ) ^ j * (C₁ * (2 ^ (j + 1) * a + 1) ^ 2 * M)
        ≤ (1 / 2 : ℝ) ^ j * (C₁ * (2 * ((2 ^ (j + 1) * a) ^ 2 + 1)) * M) := by gcongr
      _ = C₁ * M * (2 * ((1 / 2 : ℝ) ^ j * (2 ^ (j + 1) * a) ^ 2) + 2 * (1 / 2) ^ j) := by ring
      _ = C₁ * M * (8 * a ^ 2 * 2 ^ j + 2 * (1 / 2) ^ j) := by rw [hpow]; ring
  have hgeom1 : ∑ j ∈ Finset.range (J₀ + 1), (2 : ℝ) ^ j ≤ 2 * 2 ^ J₀ := by
    have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (J₀ + 1)
    have hp := pow_pos (by norm_num : (0 : ℝ) < 2) J₀
    rw [this, pow_succ]
    norm_num
    linarith
  have hgeom2 : ∑ j ∈ Finset.range (J₀ + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (J₀ + 1)
    rw [this]
    have : 0 < (1 / 2 : ℝ) ^ (J₀ + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  calc ∫ y in ball y₀ d \ ball y₀ a, h y * (a / dist y y₀)
      ≤ ∫ y in ball y₀ d \ ball y₀ a, F y :=
        setIntegral_mono_on hint (integrable_finsetSum _ fun j _ => hBint j).integrableOn hS hpt
    _ ≤ ∫ y, F y := by
        refine setIntegral_le_integral (integrable_finsetSum _ fun j _ => hBint j)
          (Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun j _ =>
            mul_nonneg (by positivity) (Set.indicator_nonneg (fun z _ => h0 z) y))
    _ = ∑ j ∈ Finset.range (J₀ + 1), (1 / 2 : ℝ) ^ j * ∫ y, (B j).indicator h y := by
        rw [hF, integral_finsetSum _ fun j _ => hBint j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ j ∈ Finset.range (J₀ + 1), C₁ * M * (8 * a ^ 2 * 2 ^ j + 2 * (1 / 2) ^ j) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = C₁ * M * (8 * a ^ 2 * ∑ j ∈ Finset.range (J₀ + 1), (2 : ℝ) ^ j +
          2 * ∑ j ∈ Finset.range (J₀ + 1), (1 / 2 : ℝ) ^ j) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C₁ * M * (8 * a ^ 2 * (2 * 2 ^ J₀) + 2 * 2) := by gcongr
    _ ≤ 16 * C₁ * (a * d + 1) * M := by
        have h1 : a * 2 ^ J₀ ≤ d := by linarith
        have h2 : a ^ 2 * 2 ^ J₀ ≤ a * d := by
          calc a ^ 2 * 2 ^ J₀ = a * (a * 2 ^ J₀) := by ring
            _ ≤ a * d := mul_le_mul_of_nonneg_left h1 ha.le
        have hCM : 0 ≤ C₁ * M := mul_nonneg hC₁.le hM0
        nlinarith

end LTSmallExp.Disks
