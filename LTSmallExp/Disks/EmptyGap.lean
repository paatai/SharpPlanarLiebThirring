import LTSmallExp.Disks.AveragingMomentum
import LTSmallExp.Disks.Unit
import LTSmallExp.Foundations.SrcPotCont

/-!
# Lemma `empty`: the gaps of the inner part (paper, lines 333–369)

Let `X ≥ 0` be a potential and `k > 0`.

* `freeKernel_sub_le_log`, `abs_freeKernel_sub_sub_log_le`: for `0 < k ≤ k'`,
  `G_k - G_{k'} ≤ (2π)⁻¹ log(k'/k)`, and `|G_k(v) - G_{k'}(v) - (2π)⁻¹ log(k'/k)| ≤ 1` for
  `0 < k'|v| ≤ 5/2` (since `K₀(u) + log u ∈ [-1, log(u + 2)]`).
* `norm_bsMul_le_log` (gap at momenta `k ≤ 1`): if `‖B_{X 1_{B(y,ρ)}}(1)‖ ≤ S` for all `y`,
  `0 < ρ ≤ 1/2`, and the unit-disk masses of `X` are at most `M`, then
  `‖B_X(k)‖ ≤ S + (2π)⁻¹ log(1/k) ∫ X + C M (1 + log(1/ρ))`.
* `memLp_sqrt_pot_mul`: for a potential `V ∈ L^p`, `p = 1 + γ`, and `f ∈ L²`, `√V f ∈ L^r` with
  `r = 2p/(p + 1) > 1` (Hölder).
* `neutral_gap`: let `E = B(x, a)`, `X = Z 1_E`, `σ = √Z 1_E φ` with `∫ σ = 0`. If
  `‖B_X(k')‖ ≤ β` for `k' ∈ [k₀, 1]` and `2 a k₀ ≤ 5/2`, then for `0 < k < 1`
  `⟨σ, G_k σ⟩ ≤ (β + ∫ X) ∫ (1_E φ)²`. For `k < k₀` the constant `(2π)⁻¹ log(k₀/k)` of
  `G_k - G_{k₀}` on `E - E` drops out on neutral sources, and the remainder is at most
  `(∫ |σ|)² ≤ (∫ X) ∫ (1_E φ)²`.
-/

open MeasureTheory Metric Filter Topology Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul besselK0 freeKernel L2)

/-! ### Kernel bounds -/

/-- `G_k - G_{k'} ≤ (2π)⁻¹ log(k'/k)` for `0 < k ≤ k'`. -/
theorem freeKernel_sub_le_log {k k' : ℝ} (hk : 0 < k) (hkk' : k ≤ k') (v : Plane) :
    freeKernel k v - freeKernel k' v ≤ (2 * π)⁻¹ * Real.log (k' / k) := by
  have hk' : 0 < k' := hk.trans_le hkk'
  have hlog : 0 ≤ Real.log (k' / k) := Real.log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  rcases (norm_nonneg v).eq_or_lt with h0 | hv
  · simp only [freeKernel, ← h0, mul_zero, sub_self]
    positivity
  · have h := LTFixedRank.abs_besselK0_sub_le (mul_pos hk hv) (mul_pos hk' hv)
    rw [Real.log_mul hk.ne' hv.ne', Real.log_mul hk'.ne' hv.ne'] at h
    have e : Real.log k + Real.log ‖v‖ - (Real.log k' + Real.log ‖v‖) = -Real.log (k' / k) := by
      rw [Real.log_div hk'.ne' hk.ne']; ring
    rw [e, abs_neg, abs_of_nonneg hlog] at h
    unfold freeKernel
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)

/-- `|G_k(v) - G_{k'}(v) - (2π)⁻¹ log(k'/k)| ≤ 1` for `0 < k ≤ k'` and `0 < k'|v| ≤ 5/2`. -/
theorem abs_freeKernel_sub_sub_log_le {k k' : ℝ} (hk : 0 < k) (hkk' : k ≤ k') {v : Plane}
    (hv : v ≠ 0) (hv' : k' * ‖v‖ ≤ 5 / 2) :
    |freeKernel k v - freeKernel k' v - (2 * π)⁻¹ * Real.log (k' / k)| ≤ 1 := by
  have hk' : 0 < k' := hk.trans_le hkk'
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hlow : ∀ w : ℝ, 0 < w → -1 ≤ besselK0 w + Real.log w := fun w hw => by
    have := LTFixedRank.log_inv_sub_one_le_besselK0 hw
    rw [Real.log_inv] at this
    linarith
  have hup : ∀ w : ℝ, 0 < w → w ≤ 5 / 2 → besselK0 w + Real.log w ≤ 2 := fun w hw hw' => by
    have h1 := LTFixedRank.besselK0_le_log hw
    have h2 : Real.log (1 + 2 / w) + Real.log w = Real.log (w + 2) := by
      rw [← Real.log_mul (by positivity) hw.ne']
      congr 1
      field_simp
    have h3 : Real.log (w + 2) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he := Real.exp_one_gt_d9
      calc w + 2 ≤ 9 / 2 := by linarith
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    linarith
  have hu : 0 < k * ‖v‖ := mul_pos hk hvn
  have hu' : 0 < k' * ‖v‖ := mul_pos hk' hvn
  have huu' : k * ‖v‖ ≤ k' * ‖v‖ := mul_le_mul_of_nonneg_right hkk' hvn.le
  have e : freeKernel k v - freeKernel k' v - (2 * π)⁻¹ * Real.log (k' / k) =
      (2 * π)⁻¹ * ((besselK0 (k * ‖v‖) + Real.log (k * ‖v‖)) -
        (besselK0 (k' * ‖v‖) + Real.log (k' * ‖v‖))) := by
    have : Real.log (k' / k) = Real.log (k' * ‖v‖) - Real.log (k * ‖v‖) := by
      rw [Real.log_mul hk'.ne' hvn.ne', Real.log_mul hk.ne' hvn.ne',
        Real.log_div hk'.ne' hk.ne']
      ring
    simp only [freeKernel, this]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  have h1 := hlow _ hu
  have h2 := hup _ hu (huu'.trans hv')
  have h3 := hlow _ hu'
  have h4 := hup _ hu' hv'
  have hab : |(besselK0 (k * ‖v‖) + Real.log (k * ‖v‖)) -
      (besselK0 (k' * ‖v‖) + Real.log (k' * ‖v‖))| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  calc (2 * π)⁻¹ * |(besselK0 (k * ‖v‖) + Real.log (k * ‖v‖)) -
        (besselK0 (k' * ‖v‖) + Real.log (k' * ‖v‖))| ≤ (2 * π)⁻¹ * 3 := by gcongr
    _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith [Real.pi_gt_three]

/-! ### The gap at momenta `k ≤ 1` -/

/-- **Gap at momenta `k ≤ 1`**: if `‖B_{X 1_{B(y,ρ)}}(1)‖ ≤ S` for all `y`, `0 < ρ ≤ 1/2`, and the
unit-disk masses of an integrable potential `X` are at most `M`, then
`‖B_X(k)‖ ≤ S + (2π)⁻¹ log(1/k) ∫ X + C M (1 + log(1/ρ))` for `0 < k ≤ 1`. -/
theorem norm_bsMul_le_log : ∃ C : ℝ, 0 < C ∧ ∀ {γ k ρ S M : ℝ} {X : Plane → ℝ}, 0 < γ →
    IsPot γ X → Integrable X → 0 < k → k ≤ 1 → 0 < ρ → ρ ≤ 1 / 2 →
    (∀ y, ‖bsMul ((ball y ρ).indicator X) 1‖ ≤ S) → (∀ y, ∫ z in ball y 1, X z ≤ M) →
    ‖bsMul X k‖ ≤ S + (2 * π)⁻¹ * Real.log (1 / k) * (∫ z, X z) +
      C * M * (1 + Real.log (1 / ρ)) := by
  obtain ⟨C, hC, hrem⟩ := integral_freeKernel_one_sub_overlap_le
  refine ⟨C, hC, fun {γ k ρ S M X} hγ hX hXi hk hk1 hρ hρ2 hS hM => ?_⟩
  have h := norm_bsMul_le_sup_one_add hγ hX hk hk1 hρ hS
    (E := (2 * π)⁻¹ * Real.log (1 / k) * (∫ z, X z) + C * M * (1 + Real.log (1 / ρ)))
    (fun x => ?_)
  · linarith
  have hp : (1 : ℝ) < 1 + γ := by linarith
  have hKm : ∀ u : ℝ, Measurable fun z : Plane => freeKernel u (x - z) := fun u =>
    (LTFixedRank.measurable_freeKernel u).comp (measurable_const.sub measurable_id)
  have hIk : Integrable fun z => freeKernel k (x - z) * X z :=
    integrable_freeKernel_mul_of_abs_le hk hp hX.memLp hX.measurable.aestronglyMeasurable
      (fun _ => le_rfl) x
  have hI1 : Integrable fun z => freeKernel 1 (x - z) * X z :=
    integrable_freeKernel_mul_of_abs_le one_pos hp hX.memLp hX.measurable.aestronglyMeasurable
      (fun _ => le_rfl) x
  have hIw : Integrable fun z => freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z := by
    refine hI1.mono' (((hKm 1).mul (measurable_const.sub (measurable_overlap_left ρ x))).mul
      hX.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h0 := LTFixedRank.freeKernel_nonneg 1 (x - z)
    have hw0 := overlap_nonneg ρ x z
    have hw1 := overlap_le_one hρ x z
    have hX0 := hX.nonneg z
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ 1 - overlap ρ x z := by linarith
      positivity)]
    calc freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z
        ≤ freeKernel 1 (x - z) * 1 * X z := by gcongr; linarith
      _ = freeKernel 1 (x - z) * X z := by ring
  have hIs : Integrable fun z => freeKernel k (x - z) * X z - freeKernel 1 (x - z) * X z :=
    hIk.sub hI1
  have hsplit : (fun z => (freeKernel k (x - z) - freeKernel 1 (x - z) * overlap ρ x z) * X z) =
      fun z => (freeKernel k (x - z) * X z - freeKernel 1 (x - z) * X z) +
        freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z := by
    funext z; ring
  rw [hsplit, integral_add hIs hIw]
  have h1 : ∫ z, (freeKernel k (x - z) * X z - freeKernel 1 (x - z) * X z) ≤
      (2 * π)⁻¹ * Real.log (1 / k) * ∫ z, X z := by
    rw [← integral_const_mul]
    refine integral_mono hIs (hXi.const_mul _) fun z => ?_
    have := freeKernel_sub_le_log hk hk1 (x - z)
    have hX0 := hX.nonneg z
    dsimp only
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right this hX0
  have h2 := hrem hγ hX hρ hρ2 hM x
  linarith

/-! ### Products with square roots of potentials -/

theorem one_lt_pot_exponent {γ : ℝ} (hγ : 0 < γ) : 1 < 2 * (1 + γ) / (2 + γ) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Hölder**: for a potential `V ∈ L^{1+γ}` and `f ∈ L²`, `√V f ∈ L^r`, `r = 2p/(p+1)`. -/
theorem memLp_sqrt_pot_mul {γ : ℝ} (hγ : 0 < γ) {V f : Plane → ℝ} (hV : IsPot γ V)
    (hf : MemLp f 2 volume) :
    MemLp (fun y => √(V y) * f y) (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) volume := by
  have h1 : MemLp (fun y => √(V y)) (ENNReal.ofReal (2 * (1 + γ))) volume := by
    have := hV.memLp.norm_rpow_div (2⁻¹ : ℝ≥0∞)
    have e1 : ENNReal.ofReal (1 + γ) / 2⁻¹ = ENNReal.ofReal (2 * (1 + γ)) := by
      rw [div_eq_mul_inv, inv_inv, ENNReal.ofReal_mul (by norm_num), mul_comm]
      norm_num
    rw [e1] at this
    convert this using 2 with y
    rw [Real.norm_of_nonneg (hV.nonneg y), ENNReal.toReal_inv, Real.sqrt_eq_rpow]
    norm_num
  have hT : ENNReal.HolderTriple (ENNReal.ofReal (2 * (1 + γ))) 2
      (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by
      have : 0 < 2 + γ := by linarith
      positivity)]
    have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]
      norm_num
    rw [e2, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1
    field_simp
    ring
  exact h1.mul hf

/-! ### The neutral gap -/

theorem sqrt_core_mul (Z : Plane → ℝ) (x : Plane) (a : ℝ) (φ : Plane → ℝ) (y : Plane) :
    √(core Z x a y) * φ y = √(Z y) * (ball x a).indicator φ y := by
  by_cases hy : y ∈ ball x a
  · simp [core, Set.indicator_of_mem hy]
  · simp [core, Set.indicator_of_notMem hy]

theorem sqrt_core_mul_indicator (Z : Plane → ℝ) (x : Plane) (a : ℝ) (φ : Plane → ℝ)
    (y : Plane) :
    √(core Z x a y) * (ball x a).indicator φ y = √(Z y) * (ball x a).indicator φ y := by
  by_cases hy : y ∈ ball x a
  · simp [core, Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- The inner form at momentum `k` is at most `‖B_X(k)‖ ∫ (1_E φ)²`, `X = Z 1_E`, `E = B(x, a)`. -/
theorem inner_form_le_norm {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (x : Plane)
    (a : ℝ) {k : ℝ} (hk : 0 < k) (φ : L2) :
    ∫ y, √(Z y) * (ball x a).indicator φ y *
        srcPot k (fun z => √(Z z) * (ball x a).indicator φ z) y ≤
      ‖bsMul (core Z x a) k‖ * ∫ y, (ball x a).indicator φ y ^ 2 := by
  have hEm : MeasurableSet (ball x a) := measurableSet_ball
  have hX : IsPot γ (core Z x a) := isPot_core hZ x a
  set a' := restrictL2 (ball x a) hEm φ with ha'
  set σ : Plane → ℝ := fun z => √(Z z) * (ball x a).indicator φ z with hσ
  have hBa : (bsMul (core Z x a) k a' : Plane → ℝ) =ᵐ[volume]
      fun y => √(core Z x a y) * srcPot k σ y := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hX.memLp hX.measurable hX.nonneg hk a']
      with y hy
    rw [hy]
    congr 1
    refine srcPot_congr_ae ?_ y
    filter_upwards [coeFn_restrictL2 (ball x a) hEm φ] with z hz
    rw [hz, sqrt_core_mul_indicator]
  have e : ⟪bsMul (core Z x a) k a', a'⟫_ℝ =
      ∫ y, √(Z y) * (ball x a).indicator φ y * srcPot k σ y := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, coeFn_restrictL2 (ball x a) hEm φ] with y h1 h2
    rw [h1, h2, show √(core Z x a y) * srcPot k σ y * (ball x a).indicator φ y =
      srcPot k σ y * (√(core Z x a y) * (ball x a).indicator φ y) by ring,
      sqrt_core_mul_indicator]
    ring
  have hle : ⟪bsMul (core Z x a) k a', a'⟫_ℝ ≤ ‖bsMul (core Z x a) k‖ * ‖a'‖ ^ 2 := by
    calc ⟪bsMul (core Z x a) k a', a'⟫_ℝ ≤ ‖bsMul (core Z x a) k a'‖ * ‖a'‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖bsMul (core Z x a) k‖ * ‖a'‖ * ‖a'‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖bsMul (core Z x a) k‖ * ‖a'‖ ^ 2 := by ring
  rw [← e, ← norm_sq_restrictL2 (ball x a) hEm φ]
  exact hle

/-- **Neutral sources at small momenta**: for a source `σ ∈ L^r ∩ L¹`, `r > 1`, vanishing off
`B(x, a)` with `∫ σ = 0`, and `0 < k ≤ k₀` with `2 a k₀ ≤ 5/2`,
`⟨σ, G_k σ⟩ ≤ ⟨σ, G_{k₀} σ⟩ + (∫ |σ|)²`. -/
theorem integral_mul_srcPot_le {r : ℝ} (hr : 1 < r) {σ : Plane → ℝ}
    (hσ : MemLp σ (ENNReal.ofReal r) volume) (hσi : Integrable σ) {x : Plane} {a : ℝ}
    (hσ0 : ∀ z, z ∉ ball x a → σ z = 0) (hσint : ∫ z, σ z = 0) {k k₀ : ℝ} (hk : 0 < k)
    (hkk₀ : k ≤ k₀) (hk₀a : 2 * a * k₀ ≤ 5 / 2) :
    ∫ y, σ y * srcPot k σ y ≤ (∫ y, σ y * srcPot k₀ σ y) + (∫ y, |σ y|) ^ 2 := by
  have hk₀ : 0 < k₀ := hk.trans_le hkk₀
  set c := (2 * π)⁻¹ * Real.log (k₀ / k) with hc
  set A := ∫ y, |σ y| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y => abs_nonneg _
  have hint : ∀ (u : ℝ), 0 < u → ∀ y, Integrable fun z => freeKernel u (y - z) * σ z :=
    fun u hu y => integrable_freeKernel_mul_of_abs_le hu hr hσ hσ.aestronglyMeasurable
      (fun _ => le_rfl) y
  have hbdd : ∀ u : ℝ, 0 < u → Integrable fun y => σ y * srcPot u σ y := fun u hu => by
    obtain ⟨M, hM⟩ := srcPot_bounded hu hr hσ
    have := hσi.bdd_mul (c := M) (aestronglyMeasurable_srcPot u hσ.aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    ring
  -- the difference of the potentials on `B(x, a)`
  have hdiff : ∀ y ∈ ball x a, |srcPot k σ y - srcPot k₀ σ y| ≤ A := by
    intro y hy
    have e : srcPot k σ y - srcPot k₀ σ y =
        ∫ z, (freeKernel k (y - z) - freeKernel k₀ (y - z) - c) * σ z := by
      have h3 : ∫ z, c * σ z = 0 := by rw [integral_const_mul, hσint, mul_zero]
      have hfun : (fun z => (freeKernel k (y - z) - freeKernel k₀ (y - z) - c) * σ z) =
          fun z => (freeKernel k (y - z) * σ z - freeKernel k₀ (y - z) * σ z) - c * σ z := by
        funext z; ring
      have hs : Integrable fun z => freeKernel k (y - z) * σ z - freeKernel k₀ (y - z) * σ z :=
        (hint k hk y).sub (hint k₀ hk₀ y)
      rw [hfun, integral_sub hs (hσi.const_mul c),
        integral_sub (hint k hk y) (hint k₀ hk₀ y), h3, sub_zero]
      rfl
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hσi.abs ?_
    have hne : ∀ᵐ z ∂(volume : Measure Plane), z ∉ ({y} : Set Plane) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton y)
    filter_upwards [hne] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hzB : z ∈ ball x a
    · have hyz : y - z ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ rfl)
      have hd : ‖y - z‖ ≤ 2 * a := by
        rw [← dist_eq_norm]
        calc dist y z ≤ dist y x + dist z x := dist_triangle_right y z x
          _ ≤ a + a := add_le_add (mem_ball.1 hy).le (mem_ball.1 hzB).le
          _ = 2 * a := by ring
      have hv : k₀ * ‖y - z‖ ≤ 5 / 2 := by nlinarith
      have := abs_freeKernel_sub_sub_log_le hk hkk₀ hyz hv
      calc |freeKernel k (y - z) - freeKernel k₀ (y - z) - c| * |σ z| ≤ 1 * |σ z| := by
            gcongr
        _ = |σ z| := one_mul _
    · rw [hσ0 z hzB, abs_zero, mul_zero]
  have hs : Integrable fun y => σ y * srcPot k σ y - σ y * srcPot k₀ σ y :=
    (hbdd k hk).sub (hbdd k₀ hk₀)
  have hD : (∫ y, σ y * srcPot k σ y) - ∫ y, σ y * srcPot k₀ σ y ≤ A * A := by
    rw [← integral_sub (hbdd k hk) (hbdd k₀ hk₀)]
    calc ∫ y, (σ y * srcPot k σ y - σ y * srcPot k₀ σ y)
        ≤ ∫ y, |σ y| * A := by
          refine integral_mono hs (hσi.abs.mul_const A) fun y => ?_
          dsimp only
          rw [← mul_sub]
          by_cases hy : y ∈ ball x a
          · calc σ y * (srcPot k σ y - srcPot k₀ σ y)
                ≤ |σ y * (srcPot k σ y - srcPot k₀ σ y)| := le_abs_self _
              _ = |σ y| * |srcPot k σ y - srcPot k₀ σ y| := abs_mul _ _
              _ ≤ |σ y| * A := by gcongr; exact hdiff y hy
          · rw [hσ0 y hy, zero_mul, abs_zero, zero_mul]
      _ = A * A := by rw [integral_mul_const]
  nlinarith

/-- **The neutral gap** (paper, lines 352–356): let `E = B(x, a)`, `X = Z 1_E` integrable, and
`σ = √Z 1_E φ` with `∫ σ = 0`. If `‖B_X(k')‖ ≤ β` for `k' ∈ [k₀, 1]`, `0 < k₀ ≤ 1`, and
`2 a k₀ ≤ 5/2`, then `⟨σ, G_k σ⟩ ≤ (β + ∫ X) ∫ (1_E φ)²` for `0 < k < 1`. -/
theorem neutral_gap {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) {x : Plane}
    {a k₀ β : ℝ} (hk₀ : 0 < k₀) (hk₀1 : k₀ ≤ 1) (hk₀a : 2 * a * k₀ ≤ 5 / 2)
    (hXi : Integrable (core Z x a))
    (hβ : ∀ k', k₀ ≤ k' → k' ≤ 1 → ‖bsMul (core Z x a) k'‖ ≤ β) {k : ℝ} (hk : 0 < k)
    (hk1 : k < 1) (φ : L2) (hneu : ∫ y, √(Z y) * (ball x a).indicator φ y = 0) :
    ∫ y, √(Z y) * (ball x a).indicator φ y *
        srcPot k (fun z => √(Z z) * (ball x a).indicator φ z) y ≤
      (β + ∫ y, core Z x a y) * ∫ y, (ball x a).indicator φ y ^ 2 := by
  have hEm : MeasurableSet (ball x a) := measurableSet_ball
  set N := ∫ y, (ball x a).indicator φ y ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have hX : IsPot γ (core Z x a) := isPot_core hZ x a
  have hm0 : 0 ≤ ∫ y, core Z x a y := integral_nonneg hX.nonneg
  set σ : Plane → ℝ := fun z => √(Z z) * (ball x a).indicator φ z with hσ
  rcases le_or_gt k₀ k with hkk | hkk
  · calc ∫ y, √(Z y) * (ball x a).indicator φ y * srcPot k σ y
          ≤ ‖bsMul (core Z x a) k‖ * N := inner_form_le_norm hγ hZ x a hk φ
      _ ≤ β * N := mul_le_mul_of_nonneg_right (hβ k hkk hk1.le) hN0
      _ ≤ (β + ∫ y, core Z x a y) * N := by nlinarith
  · have hr := one_lt_pot_exponent hγ
    have hσeq : σ = fun z => √(core Z x a z) * φ z := by
      funext z
      simp only [hσ]
      rw [sqrt_core_mul]
    have hσL : MemLp σ (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) volume := by
      rw [hσeq]; exact memLp_sqrt_pot_mul hγ hX (Lp.memLp φ)
    -- `√X ∈ L²` and `1_E φ ∈ L²`
    have hsX : MemLp (fun z => √(core Z x a z)) 2 volume := by
      refine (memLp_two_iff_integrable_sq
        hX.measurable.sqrt.aestronglyMeasurable).2 (hXi.congr (Eventually.of_forall fun z => ?_))
      simp only
      rw [Real.sq_sqrt (hX.nonneg z)]
    have hφE := memLp_indicator_L2 (ball x a) hEm φ
    have habs : MemLp (fun z => |(ball x a).indicator φ z|) 2 volume := hφE.abs
    have hσabs : ∀ z, |σ z| = √(core Z x a z) * |(ball x a).indicator φ z| := fun z => by
      simp only [hσ]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hz : z ∈ ball x a
      · rw [show core Z x a z = Z z from Set.indicator_of_mem hz _]
      · rw [Set.indicator_of_notMem hz, abs_zero, mul_zero, mul_zero]
    have hσi : Integrable σ := by
      have := hsX.integrable_mul hφE
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.mul_apply, hσ]
      rw [sqrt_core_mul_indicator]
    have hσ0 : ∀ z, z ∉ ball x a → σ z = 0 := fun z hz => by
      simp only [hσ]
      rw [Set.indicator_of_notMem hz, mul_zero]
    have h1 := integral_mul_srcPot_le hr hσL hσi hσ0 hneu hk hkk.le hk₀a
    have h2 : ∫ y, σ y * srcPot k₀ σ y ≤ β * N :=
      (inner_form_le_norm hγ hZ x a hk₀ φ).trans
        (mul_le_mul_of_nonneg_right (hβ k₀ le_rfl hk₀1) hN0)
    have h3 : (∫ y, |σ y|) ^ 2 ≤ (∫ y, core Z x a y) * N := by
      have hCS := integral_mul_le_sqrt (fun z => Real.sqrt_nonneg (core Z x a z))
        (fun z => abs_nonneg ((ball x a).indicator φ z)) hsX habs
      have e1 : ∫ z, √(core Z x a z) ^ 2 = ∫ z, core Z x a z :=
        integral_congr_ae (Eventually.of_forall fun z => Real.sq_sqrt (hX.nonneg z))
      have e2 : ∫ z, |(ball x a).indicator φ z| ^ 2 = N :=
        integral_congr_ae (Eventually.of_forall fun z => sq_abs _)
      rw [e1, e2] at hCS
      have e3 : ∫ y, |σ y| = ∫ z, √(core Z x a z) * |(ball x a).indicator φ z| :=
        integral_congr_ae (Eventually.of_forall hσabs)
      have hA0 : 0 ≤ ∫ y, |σ y| := integral_nonneg fun y => abs_nonneg _
      rw [e3] at hA0 ⊢
      calc (∫ z, √(core Z x a z) * |(ball x a).indicator φ z|) ^ 2
          ≤ (√(∫ z, core Z x a z) * √N) ^ 2 := pow_le_pow_left₀ hA0 hCS 2
        _ = (∫ z, core Z x a z) * N := by
            rw [mul_pow, Real.sq_sqrt hm0, Real.sq_sqrt hN0]
    have e : ∫ y, √(Z y) * (ball x a).indicator φ y * srcPot k σ y =
        ∫ y, σ y * srcPot k σ y := rfl
    rw [e]
    nlinarith

end LTSmallExp.Disks
