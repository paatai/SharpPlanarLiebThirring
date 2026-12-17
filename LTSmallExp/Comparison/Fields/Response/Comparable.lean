import LTSmallExp.Comparison.Fields.Response.Dual
import LTFixedRank.Shallow.Blocks.Resolvent.CutoffH1
import LTFixedRank.Shallow.Blocks.Resolvent.ScalarGNH1

/-!
# The comparable sites of (gain): a localized form bound

Paper, Section 8, lines 1367–1371 (blueprint `docs/blueprint/comparison.md`, §4.5). For cores
`μ_j` at momenta `a_j ≤ 2κ`, supported within `1/(2κ)` of centers `x_j` which are pairwise at
distance `≥ 3/κ`, with `L^p` norm at most `M` in the units of `a_j` about `x_j`,

  `Σ_j ∫ μ_j v² ≤ K M L₁^{1/p} ‖v‖²_κ`  for `v ∈ H¹`,

with an absolute constant `K` (`sum_integral_mul_sq_le`).

* `integral_mul_sq_le_of_rescale`: the form bound `∫ μ w² ≤ ‖μ‖_p (L₁ a^{-r})^{1/p} ‖w‖²_a`
  (`LTFixedRank.formV_le_scalar_gn`, Hölder and `(scalar)` at momentum `a`), whose constant is
  `‖μ̃‖_p L₁^{1/p} ≤ M L₁^{1/p}` for the density `μ̃` in the units of `a`.
* `ballCutoff κ x`: a cutoff equal to `1` within `1/(2κ)` of `x`, vanishing outside
  `B̄(x, 1/κ)`, with `|∇χ| ≤ C κ`. Each term is the form bound applied to `χ_j v`, and the balls
  `B̄(x_j, 1/κ)` are disjoint.
-/

open MeasureTheory Metric Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 grad innerU formV FormBounded L1 rescale testFunctions potInt)
open LTFixedRank.Exps (p r)

/-! ### Ball cutoffs -/

/-- A bump equal to `1` on the closed unit ball about `0` and vanishing outside the ball of
radius `2`. -/
def ballBump : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The cutoff `χ(y) = b(2κ(y − x))` of the ball `B̄(x, 1/κ)`: `0 ≤ χ ≤ 1`, `χ = 1` within
`1/(2κ)` of `x`, and `χ = 0` beyond `1/κ`. -/
def ballCutoff (κ : ℝ) (x y : Plane) : ℝ := ballBump ((2 * κ) • (y - x))

variable {κ : ℝ}

theorem ballCutoff_nonneg (κ : ℝ) (x y : Plane) : 0 ≤ ballCutoff κ x y := ballBump.nonneg

theorem ballCutoff_le_one (κ : ℝ) (x y : Plane) : ballCutoff κ x y ≤ 1 := ballBump.le_one

theorem norm_two_mul_smul_sub (hκ : 0 < κ) (x y : Plane) :
    ‖(2 * κ) • (y - x)‖ = 2 * κ * dist y x := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]

theorem ballCutoff_eq_one (hκ : 0 < κ) {x y : Plane} (hy : dist y x ≤ 1 / (2 * κ)) :
    ballCutoff κ x y = 1 := by
  refine ballBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_two_mul_smul_sub hκ]
  rw [le_div_iff₀ (by positivity)] at hy
  show 2 * κ * dist y x ≤ 1
  linarith

theorem ballCutoff_eq_zero (hκ : 0 < κ) {x y : Plane} (hy : 1 / κ ≤ dist y x) :
    ballCutoff κ x y = 0 := by
  refine ballBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_two_mul_smul_sub hκ]
  rw [div_le_iff₀ hκ] at hy
  show 2 ≤ 2 * κ * dist y x
  linarith

theorem one_div_le_dist_of_notMem {x y : Plane} (hy : y ∉ closedBall x (1 / κ)) :
    1 / κ < dist y x :=
  not_le.1 fun h => hy (mem_closedBall.2 h)

theorem ballCutoff_eventuallyEq_zero (hκ : 0 < κ) {x y : Plane}
    (hy : y ∉ closedBall x (1 / κ)) : ballCutoff κ x =ᶠ[nhds y] 0 := by
  have hopen : IsOpen {z : Plane | 1 / κ < dist z x} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [hopen.mem_nhds (one_div_le_dist_of_notMem hy)] with z hz
  exact ballCutoff_eq_zero hκ (le_of_lt hz)

theorem gradient_ballCutoff_eq_zero (hκ : 0 < κ) {x y : Plane}
    (hy : y ∉ closedBall x (1 / κ)) : gradient (ballCutoff κ x) y = 0 := by
  rw [LTFixedRank.gradient_eq, (ballCutoff_eventuallyEq_zero hκ hy).fderiv_eq]
  simp

theorem ballCutoff_mem (hκ : 0 < κ) (x : Plane) : ballCutoff κ x ∈ testFunctions := by
  refine ⟨ballBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _), ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall x (1 / κ)) fun y hy => ?_
  exact ballCutoff_eq_zero hκ (one_div_le_dist_of_notMem hy).le

theorem exists_bound_fderiv_ballBump : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖fderiv ℝ ballBump z‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((ballBump.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (ballBump.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  exact ⟨B, (norm_nonneg _).trans (hB ⟨0, rfl⟩), fun z => hB ⟨z, rfl⟩⟩

theorem norm_gradient_ballCutoff_le (hκ : 0 < κ) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ ballBump z‖ ≤ B)
    (x y : Plane) : ‖gradient (ballCutoff κ x) y‖ ≤ 2 * κ * B := by
  have h1 : HasFDerivAt (fun y : Plane => (2 * κ) • (y - x))
      ((2 * κ) • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul (2 * κ)
  have hd : HasFDerivAt (ballCutoff κ x)
      ((fderiv ℝ ballBump ((2 * κ) • (y - x))).comp
        ((2 * κ) • ContinuousLinearMap.id ℝ Plane)) y :=
    ((ballBump.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt.comp y h1
  rw [LTFixedRank.norm_gradient, hd.fderiv, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

/-! ### Localization by a ball cutoff -/

/-- `‖g‖₂² = ∫ |g|²` for `g ∈ L²`. -/
theorem sq_norm_Lp_two_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume : Measure Plane)) : ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)

/-- `‖χ f‖₂² ≤ ∫_{B̄(x, 1/κ)} f²`. -/
theorem norm_toL2_mulH1_ballCutoff_sq_le (hκ : 0 < κ) (x : Plane) (f : H1) :
    ‖toL2 (LTFixedRank.CutoffH1.mulH1 (ballCutoff_mem hκ x) f)‖ ^ 2 ≤
      ∫ y in closedBall x (1 / κ), toL2 f y ^ 2 := by
  have e : ‖toL2 (LTFixedRank.CutoffH1.mulH1 (ballCutoff_mem hκ x) f)‖ ^ 2 =
      ∫ y, (ballCutoff κ x y * toL2 f y) ^ 2 := by
    rw [sq_norm_Lp_two_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LTFixedRank.CutoffH1.toL2_mulH1 (ballCutoff_mem hκ x) f] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  rw [e, ← integral_indicator measurableSet_closedBall]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    ((Lp.memLp (toL2 f)).integrable_sq.indicator measurableSet_closedBall)
    (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ closedBall x (1 / κ)
  · rw [Set.indicator_of_mem hy, mul_pow]
    have h0 := ballCutoff_nonneg κ x y
    have h1 := ballCutoff_le_one κ x y
    have : ballCutoff κ x y ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (toL2 f y)]
  · rw [Set.indicator_of_notMem hy, ballCutoff_eq_zero hκ (one_div_le_dist_of_notMem hy).le]
    simp

/-- `‖∇(χ f)‖₂² ≤ 2 ∫_{B̄(x, 1/κ)} |∇f|² + 2 B² ∫_{B̄(x, 1/κ)} f²` if `|∇χ| ≤ B`. -/
theorem norm_grad_mulH1_ballCutoff_sq_le (hκ : 0 < κ) {x : Plane} {B : ℝ}
    (hB : ∀ y, ‖gradient (ballCutoff κ x) y‖ ≤ B) (f : H1) :
    ‖grad (LTFixedRank.CutoffH1.mulH1 (ballCutoff_mem hκ x) f)‖ ^ 2 ≤
      2 * (∫ y in closedBall x (1 / κ), ‖grad f y‖ ^ 2) +
        2 * B ^ 2 * ∫ y in closedBall x (1 / κ), toL2 f y ^ 2 := by
  have hfi : Integrable (fun y => toL2 f y ^ 2) := (Lp.memLp (toL2 f)).integrable_sq
  have hgi : Integrable (fun y => ‖grad f y‖ ^ 2) := (Lp.memLp (grad f)).norm.integrable_sq
  have hsplit : ∫ y in closedBall x (1 / κ), (2 * ‖grad f y‖ ^ 2 + 2 * B ^ 2 * toL2 f y ^ 2) =
      2 * (∫ y in closedBall x (1 / κ), ‖grad f y‖ ^ 2) +
        2 * B ^ 2 * ∫ y in closedBall x (1 / κ), toL2 f y ^ 2 := by
    rw [integral_add (hgi.const_mul 2).integrableOn (hfi.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul]
  rw [← hsplit, sq_norm_Lp_two_eq_integral, ← integral_indicator measurableSet_closedBall]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    (((hgi.const_mul 2).add (hfi.const_mul _)).indicator measurableSet_closedBall) ?_
  filter_upwards [LTFixedRank.CutoffH1.grad_mulH1 (ballCutoff_mem hκ x) f] with y hy
  rw [hy]
  by_cases hyE : y ∈ closedBall x (1 / κ)
  · rw [Set.indicator_of_mem hyE]
    have habs : |ballCutoff κ x y| ≤ 1 := by
      rw [abs_of_nonneg (ballCutoff_nonneg κ x y)]
      exact ballCutoff_le_one κ x y
    have h1 : ‖ballCutoff κ x y • grad f y + toL2 f y • gradient (ballCutoff κ x) y‖ ≤
        ‖grad f y‖ + |toL2 f y| * B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) habs)
        (mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖grad f y‖ - |toL2 f y| * B), sq_abs (toL2 f y)]
  · rw [Set.indicator_of_notMem hyE,
      ballCutoff_eq_zero hκ (one_div_le_dist_of_notMem hyE).le,
      gradient_ballCutoff_eq_zero hκ hyE]
    simp

/-! ### The form bound of one core, in its own units -/

/-- `‖V‖_p = (∫ V^p)^{1/p}` for `0 ≤ V ∈ Lᵖ`. -/
theorem toReal_eLpNorm_eq_potInt {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hV0 : ∀ y, 0 ≤ V y) :
    (eLpNorm V (ENNReal.ofReal (p γ)) volume).toReal = potInt γ V Set.univ ^ (1 / p γ) := by
  have hp : 0 < p γ := LTFixedRank.Exps.p_pos hγ
  have hpne : ENNReal.ofReal (p γ) ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
    hVm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hZint : Integrable (fun y => V y ^ p γ) := by
    have := hVp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hV0 y), LTFixedRank.Exps.p,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)]
  have h1 : ∫⁻ y, ‖V y‖ₑ ^ p γ = ENNReal.ofReal (∫ y, V y ^ p γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZint
      (Eventually.of_forall fun y => Real.rpow_nonneg (hV0 y) _)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_of_nonneg (hV0 y), ENNReal.ofReal_rpow_of_nonneg (hV0 y) hp.le]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hV0 y) _)
    (by positivity), ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (hV0 y) _) _)]
  simp [potInt]

/-- A density with `L^p` norm at most `M` in the units of `a` about `x` is in `Lᵖ`, and the
constant `‖μ‖_p (L₁ a^{-r})^{1/p}` of the form bound at momentum `a` is at most `M L₁^{1/p}`. -/
theorem gnFormConst_le_of_rescale {γ a M : ℝ} (hγ : 0 < γ) (ha : 0 < a) (x : Plane)
    {μ : Plane → ℝ} (hμm : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμM : eLpNorm (rescale a x μ) (ENNReal.ofReal (p γ)) volume ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) :
    MemLp μ (ENNReal.ofReal (p γ)) volume ∧
      LTFixedRank.gnFormConst γ μ a⁻¹ ≤ M * L1 γ ^ (1 / p γ) := by
  have hm : Measurable (rescale a x μ) := measurable_rescale' x hμm
  have h0 : ∀ y, 0 ≤ rescale a x μ y := fun y => mul_nonneg (by positivity) (hμ0 _)
  have h1 : MemLp (rescale a x μ) (ENNReal.ofReal (1 + γ)) := by
    rw [memLp_iff]; exact hμM.trans_lt ENNReal.ofReal_lt_top
  have h2 : MemLp μ (ENNReal.ofReal (1 + γ)) := by
    have := LTFixedRank.Cells.memLp_rescale hγ (inv_pos.2 ha) (-(a • x)) hm h0 h1
    rwa [rescale_inv_rescale' ha.ne'] at this
  refine ⟨h2, ?_⟩
  have hL : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hI : 0 ≤ potInt γ (rescale a x μ) Set.univ := by
    unfold potInt; exact integral_nonneg fun y => Real.rpow_nonneg (h0 y) _
  have hJ : 0 ≤ potInt γ μ Set.univ := by
    unfold potInt; exact integral_nonneg fun y => Real.rpow_nonneg (hμ0 y) _
  have hres := LTFixedRank.Cells.potInt_rescale (γ := γ) ha x hμ0
  have hM' : potInt γ (rescale a x μ) Set.univ ^ (1 / p γ) ≤ M := by
    rw [← toReal_eLpNorm_eq_potInt hγ hm h1 h0]
    exact ENNReal.toReal_le_of_le_ofReal hM hμM
  unfold LTFixedRank.gnFormConst
  rw [toReal_eLpNorm_eq_potInt hγ hμm h2 hμ0, ← Real.mul_rpow hJ (by positivity)]
  have e : potInt γ μ Set.univ * (L1 γ * a⁻¹ ^ r γ) =
      potInt γ (rescale a x μ) Set.univ * L1 γ := by
    rw [hres, Real.inv_rpow ha.le, Real.rpow_neg ha.le]; ring
  rw [e, Real.mul_rpow hI hL]
  exact mul_le_mul_of_nonneg_right hM' (Real.rpow_nonneg hL _)

/-- The form bound of a density with `L^p` norm at most `M` in the units of `a` about `x`:
`∫ μ w² ≤ M L₁^{1/p} (‖∇w‖² + a²‖w‖²)`. -/
theorem integral_mul_sq_le_of_rescale {γ a M : ℝ} (hγ : 0 < γ) (ha : 0 < a) (x : Plane)
    {μ : Plane → ℝ} (hμm : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμM : eLpNorm (rescale a x μ) (ENNReal.ofReal (p γ)) volume ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) (w : H1) :
    ∫ y, μ y * toL2 w y ^ 2 ≤ M * L1 γ ^ (1 / p γ) * (‖grad w‖ ^ 2 + a ^ 2 * ‖toL2 w‖ ^ 2) := by
  obtain ⟨hp, hc⟩ := gnFormConst_le_of_rescale hγ ha x hμm hμ0 hμM hM
  have hFB : FormBounded μ := LTFixedRank.formBounded_of_memLp hγ hμm hp
  have h := LTFixedRank.formV_le_scalar_gn hγ hμm hp (inv_pos.2 ha) w
  rw [LTFixedRank.formV_apply hFB] at h
  have e1 : ∫ y, μ y * toL2 w y * toL2 w y = ∫ y, μ y * toL2 w y ^ 2 := by
    congr 1; funext y; ring
  have e2 : ‖toL2 w‖ ^ 2 / a⁻¹ ^ 2 = a ^ 2 * ‖toL2 w‖ ^ 2 := by
    rw [inv_pow, div_inv_eq_mul, mul_comm]
  rw [e1, e2] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-! ### Disjointly supported cores at comparable momenta -/

/-- **The comparable-site bound** (paper, lines 1367–1371): for cores `μ_j`, `j ∈ T`, at momenta
`0 < a_j ≤ 2κ`, supported within `1/(2κ)` of centers `x_j` pairwise at distance `≥ 3/κ`, with
`L^p` norm at most `M` in the units of `a_j` about `x_j`,
`Σ_j ∫ μ_j v² ≤ K M L₁^{1/p} ‖v‖²_κ` for `v ∈ H¹`, with an absolute constant `K`. -/
theorem sum_integral_mul_sq_le : ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ, 0 < γ → ∀ {ι : Type*} (T : Finset ι)
    (a : ι → ℝ) (x : ι → Plane) (μ : ι → Plane → ℝ) (κ M : ℝ), 0 < κ → 0 ≤ M →
    (∀ j ∈ T, 0 < a j ∧ a j ≤ 2 * κ) → (∀ j ∈ T, Measurable (μ j)) →
    (∀ j ∈ T, ∀ y, 0 ≤ μ j y) → (∀ j ∈ T, ∀ y, μ j y ≠ 0 → dist y (x j) ≤ 1 / (2 * κ)) →
    (∀ j ∈ T, eLpNorm (rescale (a j) (x j) (μ j)) (ENNReal.ofReal (p γ)) volume ≤
      ENNReal.ofReal M) →
    (∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → 3 / κ ≤ dist (x j) (x j')) →
    ∀ v : H1, ∑ j ∈ T, ∫ y, μ j y * toL2 v y ^ 2 ≤ K * M * L1 γ ^ (1 / p γ) * innerU κ v v := by
  obtain ⟨Bb, hBb0, hBb⟩ := exists_bound_fderiv_ballBump
  refine ⟨8 * Bb ^ 2 + 4, by positivity, fun γ hγ ι T a x μ κ M hκ hM ha hμm hμ0 hμs hμM hsep v =>
    ?_⟩
  have hL0 : 0 ≤ M * L1 γ ^ (1 / p γ) :=
    mul_nonneg hM (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  set B := 2 * κ * Bb with hB
  set c := 2 * B ^ 2 + 4 * κ ^ 2 with hc
  have hfi : Integrable (fun y => toL2 v y ^ 2) := (Lp.memLp (toL2 v)).integrable_sq
  have hgi : Integrable (fun y => ‖grad v y‖ ^ 2) := (Lp.memLp (grad v)).norm.integrable_sq
  set F : Plane → ℝ := fun y => 2 * ‖grad v y‖ ^ 2 + c * toL2 v y ^ 2 with hF
  have hFi : Integrable F := (hgi.const_mul 2).add (hfi.const_mul c)
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    simp only [hF]; positivity
  have hsite : ∀ j ∈ T, ∫ y, μ j y * toL2 v y ^ 2 ≤
      M * L1 γ ^ (1 / p γ) * ∫ y in closedBall (x j) (1 / κ), F y := by
    intro j hj
    set w := LTFixedRank.CutoffH1.mulH1 (ballCutoff_mem hκ (x j)) v
    have h1 : ∫ y, μ j y * toL2 v y ^ 2 = ∫ y, μ j y * toL2 w y ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [LTFixedRank.CutoffH1.toL2_mulH1 (ballCutoff_mem hκ (x j)) v] with y hy
      rw [hy]
      by_cases h0 : μ j y = 0
      · simp [h0]
      · rw [ballCutoff_eq_one hκ (hμs j hj y h0), one_mul]
    have h2 := integral_mul_sq_le_of_rescale hγ (ha j hj).1 (x j) (hμm j hj) (hμ0 j hj)
      (hμM j hj) hM w
    have h3 := norm_toL2_mulH1_ballCutoff_sq_le hκ (x j) v
    have h4 := norm_grad_mulH1_ballCutoff_sq_le hκ
      (fun y => norm_gradient_ballCutoff_le hκ hBb (x j) y) v
    have ha2 : a j ^ 2 ≤ 4 * κ ^ 2 := by nlinarith [(ha j hj).1, (ha j hj).2]
    have hEF : ∫ y in closedBall (x j) (1 / κ), F y =
        2 * (∫ y in closedBall (x j) (1 / κ), ‖grad v y‖ ^ 2) +
          c * ∫ y in closedBall (x j) (1 / κ), toL2 v y ^ 2 := by
      simp only [hF]
      rw [integral_add (hgi.const_mul 2).integrableOn (hfi.const_mul c).integrableOn,
        integral_const_mul, integral_const_mul]
    rw [h1, hEF]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have hI0 : 0 ≤ ∫ y in closedBall (x j) (1 / κ), toL2 v y ^ 2 :=
      setIntegral_nonneg measurableSet_closedBall fun y _ => sq_nonneg _
    have h5 : a j ^ 2 * ‖toL2 w‖ ^ 2 ≤ 4 * κ ^ 2 * ∫ y in closedBall (x j) (1 / κ), toL2 v y ^ 2 :=
      mul_le_mul ha2 h3 (sq_nonneg _) (by positivity)
    rw [hc]
    nlinarith
  have hdisj : Set.Pairwise (↑T) (Function.onFun Disjoint fun j => closedBall (x j) (1 / κ)) := by
    intro j hj j' hj' hne
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h3 := hsep j hj j' hj' hne
    have htri : dist (x j) (x j') ≤ dist y (x j) + dist y (x j') := dist_triangle_left _ _ _
    rw [mem_closedBall] at hy hy'
    have h23 : 2 / κ < 3 / κ := div_lt_div_of_pos_right (by norm_num) hκ
    have e : 1 / κ + 1 / κ = 2 / κ := by ring
    linarith
  have hsum : ∑ j ∈ T, ∫ y in closedBall (x j) (1 / κ), F y ≤ ∫ y, F y := by
    rw [← integral_biUnion_finset T (fun j _ => measurableSet_closedBall) hdisj
      (fun j _ => hFi.integrableOn)]
    exact setIntegral_le_integral hFi (Eventually.of_forall hF0)
  have hFint : ∫ y, F y = 2 * ‖grad v‖ ^ 2 + c * ‖toL2 v‖ ^ 2 := by
    simp only [hF]
    rw [integral_add (hgi.const_mul 2) (hfi.const_mul c), integral_const_mul, integral_const_mul,
      sq_norm_Lp_two_eq_integral (grad v), sq_norm_Lp_two_eq_integral (toL2 v)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hkey : 2 * ‖grad v‖ ^ 2 + c * ‖toL2 v‖ ^ 2 ≤
      (8 * Bb ^ 2 + 4) * (‖grad v‖ ^ 2 + κ ^ 2 * ‖toL2 v‖ ^ 2) := by
    have e : c = (8 * Bb ^ 2 + 4) * κ ^ 2 := by rw [hc, hB]; ring
    rw [e]
    nlinarith [sq_nonneg ‖grad v‖, sq_nonneg Bb]
  calc ∑ j ∈ T, ∫ y, μ j y * toL2 v y ^ 2
      ≤ ∑ j ∈ T, M * L1 γ ^ (1 / p γ) * ∫ y in closedBall (x j) (1 / κ), F y :=
        Finset.sum_le_sum hsite
    _ = M * L1 γ ^ (1 / p γ) * ∑ j ∈ T, ∫ y in closedBall (x j) (1 / κ), F y := by
        rw [Finset.mul_sum]
    _ ≤ M * L1 γ ^ (1 / p γ) * ∫ y, F y := mul_le_mul_of_nonneg_left hsum hL0
    _ ≤ M * L1 γ ^ (1 / p γ) * ((8 * Bb ^ 2 + 4) * (‖grad v‖ ^ 2 + κ ^ 2 * ‖toL2 v‖ ^ 2)) := by
        rw [hFint]; exact mul_le_mul_of_nonneg_left hkey hL0
    _ = (8 * Bb ^ 2 + 4) * M * L1 γ ^ (1 / p γ) * innerU κ v v := by
        rw [LTFixedRank.innerU_self]; ring

end LTSmallExp.Comparison
