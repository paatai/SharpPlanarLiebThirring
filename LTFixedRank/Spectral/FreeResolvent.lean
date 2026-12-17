import LTFixedRank.Analysis.FormDomain
import LTFixedRank.Spectral.BSKernel
import LTFixedRank.Bessel.FreeKernel.Resolvent

/-!
# The free resolvent on `H¹`

For `u > 0`, `G_u * f` is the `H¹` solution of the weak resolvent equation
`innerU u h g = ∫ f g` for `f = √Y φ`, `0 ≤ Y ∈ Lᵖ`, `φ ∈ L²`.

* `exists_H1_of_smooth`: a smooth function with `w, ∇w ∈ L²` is (the `L²` part of) an element of
  `H¹` with gradient `∇w` (cutoff approximation).
* `inner_grad_ofTest`: `⟪∇f, ∇χ⟫ = -∫ f Δχ` for `f ∈ H¹`, `χ` a test function.
* `exists_resolvent_test`: for a test function `ρ`, `G_u * ρ ∈ H¹` (smoothness of the convolution,
  `L²` bounds from Young) solves the weak equation.
* `exists_H1_freeKernel_conv`: the general statement for data `f` with `g ↦ ∫ f g` continuous on
  `H¹` and `∫_K ∫ G_u(x - y) |f(y)| < ∞` on compacts: Lax–Milgram gives `h`, and pairing with
  `G_u * ρ` plus the fundamental lemma of the calculus of variations identifies `toL2 h = G_u * f`.
* `exists_H1_freeKernel_conv_sqrt`: the case `f = √Y φ`, `0 ≤ Y ∈ Lᵖ`, `φ ∈ L²`
  (`bsFunctional` is the functional `g ↦ ∫ √Y φ g`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Laplacian Convolution

noncomputable section

namespace LTFixedRank

/-! ### Cutoffs -/

/-- A smooth cutoff, `1` on the unit disc and `0` outside the disc of radius `2`. -/
def cut₀ (x : Plane) : ℝ := Real.smoothTransition (4 - ‖x‖ ^ 2)

theorem contDiff_cut₀ : ContDiff ℝ (⊤ : ℕ∞) cut₀ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem cut₀_nonneg (x : Plane) : 0 ≤ cut₀ x := Real.smoothTransition.nonneg _

theorem cut₀_le_one (x : Plane) : cut₀ x ≤ 1 := Real.smoothTransition.le_one _

theorem cut₀_of_norm_le {x : Plane} (hx : ‖x‖ ≤ 1) : cut₀ x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

theorem cut₀_of_le_norm {x : Plane} (hx : 2 ≤ ‖x‖) : cut₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem hasCompactSupport_cut₀ : HasCompactSupport cut₀ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx ↦
    cut₀_of_le_norm (by simp at hx; linarith)

theorem exists_norm_fderiv_cut₀_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ cut₀ x‖ ≤ K := by
  obtain ⟨C, hC⟩ := (contDiff_cut₀.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hasCompactSupport_cut₀.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- `χ_n(x) = cut₀(x / n)`. -/
def cutN (n : ℕ) (x : Plane) : ℝ := cut₀ (((n : ℝ) + 1)⁻¹ • x)

theorem contDiff_cutN (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutN n) :=
  contDiff_cut₀.comp (contDiff_const_smul _)

theorem hasCompactSupport_cutN (n : ℕ) : HasCompactSupport (cutN n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * ((n : ℝ) + 1)))
    fun x hx ↦ cut₀_of_le_norm ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), inv_mul_eq_div, le_div_iff₀ hn]
  linarith

theorem eventually_cutN_eq_one (x : Plane) : ∀ᶠ n : ℕ in atTop, cutN n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine cut₀_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn'), inv_mul_eq_div, div_le_one hn']
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem norm_fderiv_cutN_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, ‖fderiv ℝ cut₀ x‖ ≤ K) (n : ℕ)
    (x : Plane) :
    ‖fderiv ℝ (cutN n) x‖ ≤ ((n : ℝ) + 1)⁻¹ * K := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : DifferentiableAt ℝ cut₀ (((n : ℝ) + 1)⁻¹ • x) :=
    (contDiff_cut₀.differentiable (by simp)) _
  have h : HasFDerivAt (cutN n)
      ((fderiv ℝ cut₀ (((n : ℝ) + 1)⁻¹ • x)).comp
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane)) x :=
    hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((n : ℝ) + 1)⁻¹))
  rw [h.fderiv]
  calc _ ≤ ‖fderiv ℝ cut₀ (((n : ℝ) + 1)⁻¹ • x)‖ *
        ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * ((n : ℝ) + 1)⁻¹ := by
        refine mul_le_mul (hK _) ?_ (norm_nonneg _) hK0
        refine (norm_smul_le (((n : ℝ) + 1)⁻¹) (ContinuousLinearMap.id ℝ Plane)).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    _ = _ := mul_comm _ _

/-! ### Smooth functions in `H¹` -/

theorem tendsto_eLpNorm_smul_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : MemLp F 2) {c : ℕ → Plane → ℝ} (hcm : ∀ n, Measurable (c n))
    (hc : ∀ n x, |c n x| ≤ 1) (hlim : ∀ x, ∀ᶠ n in atTop, c n x = 0) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ c n x • F x) 2 volume) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x ↦ c n x • F x) volume := fun n ↦
    (hcm n).aestronglyMeasurable.smul hF.aestronglyMeasurable
  simp_rw [fun n ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hm n)]
  have hFfin : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal ≠ ∞ := by
    have h := hF.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable] at h
    exact fun h' ↦ by rw [h', ENNReal.top_rpow_of_pos (by norm_num)] at h; exact lt_irrefl _ h
  have hlim' : Tendsto (fun n ↦ ∫⁻ x, ‖c n x • F x‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop
      (𝓝 (∫⁻ _ : Plane, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n ↦ (hm n).eNorm.pow_const _) (fun n ↦ Eventually.of_forall fun x ↦ ?_) hFfin
      (Eventually.of_forall fun x ↦ ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [eNorm_smul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.2 (hc n x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim x] with n hn
      simp [hn]
  rw [lintegral_zero] at hlim'
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hlim'
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this

theorem gradient_mul_eq {χ w : Plane → ℝ} {x : Plane} (hχ : DifferentiableAt ℝ χ x)
    (hw : DifferentiableAt ℝ w x) :
    gradient (fun y ↦ χ y * w y) x = χ x • gradient w x + w x • gradient χ x := by
  simp only [gradient_eq, fderiv_fun_mul hχ hw, map_add, map_smul]

/-- A smooth function `w` with `w, ∇w ∈ L²` lies in `H¹`: `w = toL2 h`, `∇w = grad h`. -/
theorem exists_H1_of_smooth {w : Plane → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hw2 : MemLp w 2)
    (hg2 : MemLp (gradient w) 2) :
    ∃ h : H1, toL2 h = hw2.toLp w ∧ grad h = hg2.toLp (gradient w) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_cut₀_le
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hcd : ∀ n, Differentiable ℝ (cutN n) := fun n ↦ (contDiff_cutN n).differentiable (by simp)
  have hmem : ∀ n, (fun x ↦ cutN n x * w x) ∈ testFunctions := fun n ↦
    ⟨(contDiff_cutN n).mul hw, (hasCompactSupport_cutN n).mul_right⟩
  set φ : ℕ → testFunctions := fun n ↦ ⟨_, hmem n⟩
  set T : L2Grad := WithLp.toLp 2 (hw2.toLp w, hg2.toLp (gradient w))
  have hcm : ∀ n, Measurable fun x ↦ cutN n x - 1 := fun n ↦
    (contDiff_cutN n).continuous.measurable.sub_const 1
  have hc1 : ∀ n x, |cutN n x - 1| ≤ 1 := fun n x ↦ by
    have h0 := cut₀_nonneg (((n : ℝ) + 1)⁻¹ • x)
    have h1 := cut₀_le_one (((n : ℝ) + 1)⁻¹ • x)
    simp only [cutN]
    rw [abs_le]; constructor <;> linarith
  have hc0 : ∀ x, ∀ᶠ n in atTop, cutN n x - 1 = 0 := fun x ↦ by
    filter_upwards [eventually_cutN_eq_one x] with n hn
    simp [hn]
  -- the `L²` component
  have h1 : Tendsto (fun n ↦ l2Map (φ n)) atTop (𝓝 (hw2.toLp w)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (fun n ↦ fun x ↦ cutN n x * w x)
      (fun n ↦ memLp_of_mem (hmem n) 2) w hw2).2 ?_
    have e : ∀ n, ((fun x ↦ cutN n x * w x) - w) = fun x ↦ (cutN n x - 1) • w x := fun n ↦ by
      funext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
    simp_rw [e]
    exact tendsto_eLpNorm_smul_of_bdd hw2 hcm hc1 hc0
  -- the gradient component
  have h2 : Tendsto (fun n ↦ gradMap (φ n)) atTop (𝓝 (hg2.toLp (gradient w))) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
      (fun n ↦ gradient fun x ↦ cutN n x * w x)
      (fun n ↦ memLp_gradient (hmem n) 2) (gradient w) hg2).2 ?_
    have e : ∀ n, (gradient (fun x ↦ cutN n x * w x) - gradient w) =
        (fun x ↦ (cutN n x - 1) • gradient w x) + fun x ↦ w x • gradient (cutN n) x :=
      fun n ↦ by
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, gradient_mul_eq (hcd n x) (hwd x), sub_smul,
          one_smul]
        abel
    simp_rw [e]
    have hA := tendsto_eLpNorm_smul_of_bdd hg2 hcm hc1 hc0
    have hB : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * K) * eLpNorm w 2 volume)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * K) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const K
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0)
        (Or.inr hw2.eLpNorm_ne_top : ENNReal.ofReal 0 ≠ 0 ∨ eLpNorm w 2 volume ≠ ∞)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hB)
      (fun n ↦ zero_le) (fun n ↦ ?_)
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    gcongr
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hw2.aestronglyMeasurable.smul
      ((continuous_gradient (f := cutN n)
        ⟨contDiff_cutN n, hasCompactSupport_cutN n⟩).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_) 2
    rw [Pi.smul_apply', norm_smul, norm_gradient, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_cutN_le hK0 hK n x) (norm_nonneg _)
  have hT : Tendsto (fun n ↦ graphMap (φ n)) atTop (𝓝 T) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
      (h1.prodMk_nhds h2)
  have hTmem : T ∈ H1Space := by
    rw [← SetLike.mem_coe, H1Space_eq_closure]
    exact mem_closure_of_tendsto hT (Eventually.of_forall fun n ↦ ⟨φ n, rfl⟩)
  exact ⟨⟨T, hTmem⟩, rfl, rfl⟩

/-! ### Integration by parts against test functions -/

theorem fderiv_apply_mem {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) :
    (fun x ↦ fderiv ℝ χ x v) ∈ testFunctions :=
  ⟨(hχ.1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const,
    hχ.2.fderiv_apply (𝕜 := ℝ) v⟩

theorem fderiv_fderiv_apply_eq {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v x : Plane) :
    fderiv ℝ (fun y ↦ fderiv ℝ χ y v) x v = fderiv ℝ (fderiv ℝ χ) x v v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    ((hχ.1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable (by simp)) x
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

theorem laplacian_eq_sum_fderiv {χ : Plane → ℝ} (x : Plane) :
    Δ χ x = ∑ i, fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- `⟪∇f, ∇χ⟫ = -∫ f Δχ` for `f ∈ H¹` and a test function `χ`. -/
theorem inner_grad_ofTest (f : H1) (χ : testFunctions) :
    ⟪grad f, grad (ofTest χ)⟫_ℝ = -∫ x, toL2 f x * Δ (χ : Plane → ℝ) x := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨c, hχ⟩ := χ
  simp only
  have hgrad : ∀ x, gradient c x = ∑ i, fderiv ℝ c x (b i) • b i := fun x ↦ by
    conv_lhs => rw [← b.sum_repr' (gradient c x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, gradient_eq, InnerProductSpace.toDual_symm_apply]
  have hgf : ∀ i, MemLp (fun x ↦ ⟪(grad f : Plane → Plane) x, b i⟫_ℝ) 2 volume := fun i ↦ by
    simpa [Function.comp_def, real_inner_comm] using
      ContinuousLinearMap.comp_memLp (innerSL ℝ (b i)) (grad f)
  have hint : ∀ i, Integrable fun x ↦ fderiv ℝ c x (b i) * ⟪(grad f : Plane → Plane) x, b i⟫_ℝ :=
    fun i ↦ (memLp_of_mem (fderiv_apply_mem hχ (b i)) 2).integrable_mul (hgf i)
  have hint2 : ∀ i, Integrable fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ c y (b i)) x (b i) * toL2 f x :=
    fun i ↦ (memLp_of_mem (fderiv_apply_mem (fderiv_apply_mem hχ (b i)) (b i)) 2).integrable_mul
      (Lp.memLp (toL2 f))
  have hibp : ∀ i, ∫ x, fderiv ℝ c x (b i) * ⟪(grad f : Plane → Plane) x, b i⟫_ℝ =
      -∫ x, fderiv ℝ (fun y ↦ fderiv ℝ c y (b i)) x (b i) * toL2 f x := fun i ↦ by
    have h := ibpFunctional_H1 (fderiv_apply_mem hχ (b i)) (b i) f
    rw [ibpFunctional_apply] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [inner_smul_left, real_inner_comm]
  rw [grad_ofTest, L2.inner_def]
  have h1 : (fun x ↦ ⟪(grad f : Plane → Plane) x,
      (MemLp.toLp (gradient c) (memLp_gradient hχ 2) : Plane → Plane) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ∑ i, fderiv ℝ c x (b i) * ⟪(grad f : Plane → Plane) x, b i⟫_ℝ := by
    filter_upwards [MemLp.coeFn_toLp (memLp_gradient hχ 2)] with x hx
    rw [hx, hgrad, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
  rw [integral_congr_ae h1, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint2 i, neg_inj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [laplacian_eq_sum_fderiv x, Finset.mul_sum, fderiv_fderiv_apply_eq hχ, mul_comm]
  rfl

theorem memLp_laplacian {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) : MemLp (Δ χ) 2 volume := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have e : Δ χ = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i) := by
    funext x; rw [laplacian_eq_sum_fderiv x]
    exact Finset.sum_congr rfl fun i _ ↦ (fderiv_fderiv_apply_eq hχ (b i) x).symm
  rw [e]
  exact memLp_finsetSum _ fun i _ ↦
    memLp_of_mem (fderiv_apply_mem (fderiv_apply_mem hχ (b i)) (b i)) 2

/-! ### The free resolvent of a test function -/

variable {u : ℝ}

theorem lintegral_enorm_freeKernel_ne_top (hu : 0 < u) : ∫⁻ x, ‖freeKernel u x‖ₑ ≠ ∞ :=
  (integrable_freeKernel hu).2.ne

/-- The convolution kernel `G_u(x - y)` is bounded on `L²` with bound `‖G_u‖₁`. -/
theorem kernelBound_freeKernel (hu : 0 < u) :
    KernelBound volume (fun x y ↦ freeKernel u (x - y)) (∫⁻ x, ‖freeKernel u x‖ₑ).toNNReal := by
  intro f g hf hg
  have h := lintegral_mul_sub_le (μ := (volume : Measure Plane)) hg
    (measurable_freeKernel u).eNorm hf (le_of_lt one_lt_two) le_rfl (le_of_lt one_lt_two)
    (by norm_num)
  have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ 2 := fun a ↦ by rw [← ENNReal.rpow_natCast]; norm_num
  simp only [h2, ENNReal.rpow_one, div_one] at h
  rw [ENNReal.coe_toNNReal (lintegral_enorm_freeKernel_ne_top hu)]
  calc _ = ∫⁻ x, ∫⁻ y, g x * ‖freeKernel u (x - y)‖ₑ * f y := rfl
    _ ≤ _ := h
    _ = _ := by ring

theorem isBoundedKernel_freeKernel (hu : 0 < u) :
    IsBoundedKernel volume (fun x y ↦ freeKernel u (x - y)) :=
  ⟨((measurable_freeKernel u).comp measurable_sub).aestronglyMeasurable, _,
    kernelBound_freeKernel hu⟩

theorem memLp_freeKernel_conv (hu : 0 < u) {ψ : Plane → ℝ} (hψ : MemLp ψ 2) :
    MemLp (fun x ↦ ∫ y, freeKernel u (x - y) * ψ y) 2 :=
  memLp_kernelApply (isBoundedKernel_freeKernel hu).aestronglyMeasurable
    (kernelBound_freeKernel hu) hψ

/-- For a test function `ρ`, `G_u * ρ ∈ H¹` solves the weak resolvent equation. -/
theorem exists_resolvent_test (hu : 0 < u) {ρ : Plane → ℝ} (hρ : ρ ∈ testFunctions) :
    ∃ k : H1, (toL2 k : Plane → ℝ) =ᵐ[volume] (fun x ↦ ∫ y, freeKernel u (x - y) * ρ y) ∧
      ∀ g : H1, innerU u k g = ∫ x, ρ x * toL2 g x := by
  set w : Plane → ℝ := fun x ↦ ∫ y, freeKernel u (x - y) * ρ y
  have hGi : LocallyIntegrable (freeKernel u) volume := (integrable_freeKernel hu).locallyIntegrable
  have hconv : w = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] freeKernel u := by
    funext x
    simp only [w, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := by
    rw [hconv]; exact hρ.2.contDiff_convolution_left _ hρ.1 hGi
  have hw2 : MemLp w 2 := memLp_freeKernel_conv hu (memLp_of_mem hρ 2)
  -- the gradient
  have hnρ : MemLp (fun t ↦ ‖fderiv ℝ ρ t‖) 2 volume :=
    ((hρ.1.continuous_fderiv (by simp)).norm).memLp_of_hasCompactSupport
      (hρ.2.fderiv (𝕜 := ℝ)).norm
  have hbound : ∀ x, ‖fderiv ℝ w x‖ ≤ ∫ y, freeKernel u (x - y) * ‖fderiv ℝ ρ y‖ := by
    intro x
    have hd := hρ.2.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ.1.of_le (by simp)) hGi x
    rw [hconv, hd.fderiv, convolution_def]
    have hint : Integrable fun t ↦ freeKernel u (x - t) * ‖fderiv ℝ ρ t‖ := by
      obtain ⟨C, hC⟩ := (hρ.1.continuous_fderiv (by simp)).norm.bounded_above_of_compact_support
        (hρ.2.fderiv (𝕜 := ℝ)).norm
      refine ((integrable_freeKernel hu).comp_sub_left x).mul_bdd ?_
        (Eventually.of_forall fun t ↦ (by simpa using hC t))
      exact (hρ.1.continuous_fderiv (by simp)).norm.aestronglyMeasurable
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun t ↦ ?_)
    have hG0 := freeKernel_nonneg u (x - t)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg hG0]
    calc |fderiv ℝ ρ t v| * freeKernel u (x - t) ≤ (‖fderiv ℝ ρ t‖ * ‖v‖) * freeKernel u (x - t) :=
          mul_le_mul_of_nonneg_right (by simpa using (fderiv ℝ ρ t).le_opNorm v) hG0
      _ = _ := by ring
  have hgw : MemLp (gradient w) 2 := by
    refine (memLp_freeKernel_conv hu hnρ).of_le ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        (hw.continuous_fderiv (by simp))).aestronglyMeasurable
    · rw [norm_gradient, Real.norm_eq_abs]
      exact (hbound x).trans (le_abs_self _)
  obtain ⟨k, hk1, -⟩ := exists_H1_of_smooth hw hw2 hgw
  have hkw : (toL2 k : Plane → ℝ) =ᵐ[volume] w := by rw [hk1]; exact MemLp.coeFn_toLp hw2
  refine ⟨k, hkw, ?_⟩
  have hρ2 := memLp_of_mem hρ 2
  set B : H1 →L[ℝ] ℝ := (innerSL ℝ (hρ2.toLp ρ)).comp toL2
  have hB : ∀ g, B g = ∫ x, ρ x * toL2 g x := fun g ↦ by
    simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hρ2] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have heq : ⇑(innerU u k) = ⇑B := by
    refine denseRange_ofTest.equalizer (innerU u k).continuous B.continuous (funext fun χ ↦ ?_)
    obtain ⟨c, hχ⟩ := χ
    simp only [Function.comp_apply]
    rw [innerU_apply, inner_grad_ofTest, hB, toL2_ofTest, L2.inner_def]
    have hΔ := memLp_laplacian hχ
    have e1 : ∫ x, toL2 k x * Δ c x = ∫ x, w x * Δ c x :=
      integral_congr_ae (by filter_upwards [hkw] with x hx; rw [hx])
    have e2 : ∫ x, ⟪(toL2 k : Plane → ℝ) x, (MemLp.toLp c (memLp_of_mem hχ 2) : Plane → ℝ) x⟫_ℝ =
        ∫ x, w x * c x :=
      integral_congr_ae (by
        filter_upwards [hkw, MemLp.coeFn_toLp (memLp_of_mem hχ 2)] with x hx hx'
        rw [hx, hx', RCLike.inner_apply, conj_trivial, mul_comm])
    have e3 : ∫ x, ρ x * (MemLp.toLp c (memLp_of_mem hχ 2) : Plane → ℝ) x = ∫ x, ρ x * c x :=
      integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp (memLp_of_mem hχ 2)] with x hx; rw [hx])
    have key := integral_freeKernel_conv_mul_resolvent hu
      (memLp_one_iff_integrable.1 (memLp_of_mem hρ 1)) hχ
    have i1 : Integrable fun x ↦ w x * Δ c x := hw2.integrable_mul hΔ
    have i2 : Integrable fun x ↦ w x * c x := hw2.integrable_mul (memLp_of_mem hχ 2)
    have hsplit : ∫ x, w x * (-(Δ c x) + u ^ 2 * c x) =
        -(∫ x, w x * Δ c x) + u ^ 2 * ∫ x, w x * c x := by
      rw [show (fun x ↦ w x * (-(Δ c x) + u ^ 2 * c x)) =
          fun x ↦ -(w x * Δ c x) + u ^ 2 * (w x * c x) from funext fun x ↦ by ring]
      have h := integral_add i1.neg (i2.const_mul (u ^ 2))
      simp only [Pi.neg_apply] at h
      rw [h, integral_neg, integral_const_mul]
    rw [e1, e2, e3, ← key, hsplit]
  intro g
  rw [← hB]
  exact congrFun heq g

/-! ### The free resolvent of general data -/

theorem isCoercive_innerU (hu : 0 < u) : IsCoercive (innerU u) := by
  refine ⟨min 1 (u ^ 2), lt_min one_pos (by positivity), fun f ↦ ?_⟩
  have := innerU_self_ge u f
  nlinarith [this]

/-- **Free resolvent.** Let `u > 0` and `f` measurable with `g ↦ ∫ f g` continuous on `H¹` and
`∫_K ∫ G_u(x - y) |f(y)| dy dx < ∞` for compact `K`. Then `G_u * f = toL2 h` for the `h ∈ H¹` with
`innerU u h g = ∫ f g` for all `g ∈ H¹`. -/
theorem exists_H1_freeKernel_conv (hu : 0 < u) {f : Plane → ℝ} (hfm : Measurable f)
    (ℓ : H1 →L[ℝ] ℝ) (hℓ : ∀ g, ℓ g = ∫ x, f x * toL2 g x)
    (hloc : ∀ K : Set Plane, IsCompact K →
      ∫⁻ x in K, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ ≠ ∞) :
    ∃ h : H1, (toL2 h : Plane → ℝ) =ᵐ[volume] (fun x ↦ ∫ y, freeKernel u (x - y) * f y) ∧
      ∀ g, innerU u h g = ∫ x, f x * toL2 g x := by
  set v : Plane → ℝ := fun x ↦ ∫ y, freeKernel u (x - y) * f y
  have hc := isCoercive_innerU hu
  set h : H1 := hc.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H1).symm ℓ)
  have hweak : ∀ g, innerU u h g = ∫ x, f x * toL2 g x := fun g ↦ by
    rw [← hℓ, ← IsCoercive.continuousLinearEquivOfBilin_apply hc]
    simp [h, InnerProductSpace.toDual_symm_apply]
  refine ⟨h, ?_, hweak⟩
  have hFm : Measurable fun z : Plane × Plane ↦ freeKernel u (z.1 - z.2) * f z.2 :=
    ((measurable_freeKernel u).comp measurable_sub).mul (hfm.comp measurable_snd)
  -- local integrability of `v`
  have hvloc : LocallyIntegrable v volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ⟨hFm.aestronglyMeasurable.integral_prod_right'.restrict, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hloc K hK).lt_top
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul]
  -- pairing with test functions
  have hpair : ∀ ρ : Plane → ℝ, ρ ∈ testFunctions →
      Integrable (fun x ↦ ρ x * v x) ∧ ∫ x, ρ x * toL2 h x = ∫ x, ρ x * v x := by
    intro ρ hρ
    obtain ⟨C, hC⟩ := hρ.1.continuous.bounded_above_of_compact_support hρ.2
    set K := tsupport ρ
    have hK : IsCompact K := hρ.2
    have hρK : ∀ x, ‖ρ x‖ₑ ≤ K.indicator (fun _ ↦ ENNReal.ofReal C) x := fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (by simpa using hC x)
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]; simp
    set F : Plane × Plane → ℝ := fun z ↦ ρ z.1 * (freeKernel u (z.1 - z.2) * f z.2)
    have hFm' : Measurable F := (hρ.1.continuous.measurable.comp measurable_fst).mul hFm
    have hFi : Integrable F (volume.prod volume) := by
      refine ⟨hFm'.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hFm'.eNorm.aemeasurable]
      calc ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ = ∫⁻ x, ‖ρ x‖ₑ * ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ := by
            refine lintegral_congr fun x ↦ ?_
            have hm : Measurable fun y ↦ ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ :=
              ((measurable_freeKernel u).comp (measurable_const.sub measurable_id)).eNorm.mul
                hfm.eNorm
            rw [← lintegral_const_mul _ hm]
            simp only [F, eNorm_mul]
        _ ≤ ∫⁻ x, K.indicator (fun _ ↦ ENNReal.ofReal C) x *
              ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ := by gcongr with x; exact hρK x
        _ = ∫⁻ x in K, ENNReal.ofReal C * ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ := by
            rw [← lintegral_indicator hK.measurableSet]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ K <;> simp [hx]
        _ = ENNReal.ofReal C * ∫⁻ x in K, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ := by
            have hm : Measurable fun x ↦ ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖f y‖ₑ := by
              have := hFm.eNorm.lintegral_prod_right' (ν := (volume : Measure Plane))
              simpa only [eNorm_mul] using this
            exact lintegral_const_mul _ hm
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc K hK).lt_top
    have hint : Integrable (fun x ↦ ρ x * v x) := by
      refine hFi.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [F, v, integral_const_mul]
    refine ⟨hint, ?_⟩
    obtain ⟨k, hk1, hk2⟩ := exists_resolvent_test hu hρ
    calc ∫ x, ρ x * toL2 h x = innerU u k h := (hk2 h).symm
      _ = innerU u h k := innerU_comm u k h
      _ = ∫ y, f y * toL2 k y := hweak k
      _ = ∫ y, f y * ∫ x, freeKernel u (y - x) * ρ x :=
          integral_congr_ae (by filter_upwards [hk1] with y hy; rw [hy])
      _ = ∫ y, ∫ x, F (x, y) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [F, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only
          rw [show y - x = -(x - y) by abel, freeKernel_neg]; ring
      _ = ∫ x, ∫ y, F (x, y) := (integral_integral_swap hFi).symm
      _ = ∫ x, ρ x * v x := by simp only [F, v, integral_const_mul]
  -- conclude by the fundamental lemma
  have hloc2 : LocallyIntegrable (fun x ↦ toL2 h x - v x) volume :=
    ((Lp.memLp (toL2 h)).locallyIntegrable (by norm_num)).sub hvloc
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc2 fun g hg hgs ↦ by
    have hgt : g ∈ testFunctions := ⟨hg, hgs⟩
    obtain ⟨hi, he⟩ := hpair g hgt
    simp only [smul_eq_mul, mul_sub]
    have h1 : Integrable fun x ↦ g x * toL2 h x :=
      (memLp_of_mem hgt 2).integrable_mul (Lp.memLp (toL2 h))
    rw [integral_sub h1 hi, he, sub_self]
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-! ### Data `f = √Y φ` -/

variable {γ : ℝ} {Y : Plane → ℝ}

theorem lintegral_sqrt_mul_le (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ : Plane → ℝ}, AEStronglyMeasurable φ volume → ∀ g : H1,
      ∫⁻ x, ‖Real.sqrt (Y x) * φ x * toL2 g x‖ₑ ≤
        eLpNorm φ 2 volume * ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨hFB1, C, hC⟩ := formBounded_of_memLp hγ hY hYp
  refine ⟨Real.sqrt (max C 0), Real.sqrt_nonneg _, fun {φ} hφ g ↦ ?_⟩
  have hsq : ∫⁻ x, ‖Real.sqrt (Y x) * toL2 g x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x, Y x * toL2 g x * toL2 g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hFB1 g g) (Eventually.of_forall fun x ↦ by
      simp only [Pi.zero_apply]; rw [mul_assoc]; exact mul_nonneg (hY0 x) (mul_self_nonneg _))]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
      Real.sq_sqrt (hY0 x)]
    ring_nf
  have hle : ∫ x, Y x * toL2 g x * toL2 g x ≤ max C 0 * ‖g‖ ^ 2 := by
    have := (le_abs_self _).trans (hC g g)
    nlinarith [le_max_left C 0, norm_nonneg g, sq_nonneg ‖g‖]
  have hm : AEMeasurable (fun x ↦ ‖Real.sqrt (Y x) * toL2 g x‖ₑ) volume :=
    (hY.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).eNorm
  calc ∫⁻ x, ‖Real.sqrt (Y x) * φ x * toL2 g x‖ₑ
      = ∫⁻ x, ‖φ x‖ₑ * ‖Real.sqrt (Y x) * toL2 g x‖ₑ := lintegral_congr fun x ↦ by
        simp only [eNorm_mul]; ring
    _ ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖Real.sqrt (Y x) * toL2 g x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_two hφ.eNorm hm
    _ ≤ eLpNorm φ 2 volume * ENNReal.ofReal (Real.sqrt (max C 0) * ‖g‖) := by
        rw [← eLpNorm_two_eq hφ, hsq]
        gcongr
        rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ by
          simp only [Pi.zero_apply]; rw [mul_assoc]; exact mul_nonneg (hY0 x) (mul_self_nonneg _))
          (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_mul (le_max_right _ _)]
        exact Real.sqrt_le_sqrt hle

theorem integrable_sqrt_mul_toL2 (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {φ : Plane → ℝ} (hφ : MemLp φ 2) (g : H1) :
    Integrable fun x ↦ Real.sqrt (Y x) * φ x * toL2 g x := by
  obtain ⟨C, -, hC⟩ := lintegral_sqrt_mul_le hγ hY hY0 hYp
  exact ⟨(hY.sqrt.aestronglyMeasurable.mul hφ.aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable _), (hC hφ.aestronglyMeasurable g).trans_lt
    (ENNReal.mul_lt_top hφ.eLpNorm_lt_top ENNReal.ofReal_lt_top)⟩

theorem exists_abs_integral_sqrt_mul_le (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {φ : Plane → ℝ} (hφ : MemLp φ 2) :
    ∃ M : ℝ, ∀ g : H1, ‖∫ x, Real.sqrt (Y x) * φ x * toL2 g x‖ ≤ M * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ := lintegral_sqrt_mul_le hγ hY hY0 hYp
  refine ⟨C * (eLpNorm φ 2 volume).toReal, fun g ↦ ?_⟩
  have hfin : eLpNorm φ 2 volume * ENNReal.ofReal (C * ‖g‖) ≠ ∞ :=
    ENNReal.mul_ne_top hφ.eLpNorm_ne_top ENNReal.ofReal_ne_top
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : AEStronglyMeasurable (fun x ↦ Real.sqrt (Y x) * φ x * toL2 g x) volume :=
    (hY.sqrt.aestronglyMeasurable.mul hφ.aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
  rw [integral_norm_eq_lintegral_eNorm hm]
  refine (ENNReal.toReal_mono hfin (hC hφ.aestronglyMeasurable g)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The linear functional `g ↦ ∫ √Y φ g` on `H¹`. -/
def bsFunctionalₗ (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {φ : Plane → ℝ} (hφ : MemLp φ 2) : H1 →ₗ[ℝ] ℝ where
  toFun g := ∫ x, Real.sqrt (Y x) * φ x * toL2 g x
  map_add' g g' := by
    rw [← integral_add (integrable_sqrt_mul_toL2 hγ hY hY0 hYp hφ g)
      (integrable_sqrt_mul_toL2 hγ hY hY0 hYp hφ g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (toL2 g) (toL2 g')] with x hx
    rw [map_add, hx, Pi.add_apply]; ring
  map_smul' c g := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (toL2 g)] with x hx
    rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

/-- The continuous functional `g ↦ ∫ √Y φ g` on `H¹`. -/
def bsFunctional (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {φ : Plane → ℝ} (hφ : MemLp φ 2) : H1 →L[ℝ] ℝ :=
  (bsFunctionalₗ hγ hY hY0 hYp hφ).mkContinuousOfExistsBound
    (exists_abs_integral_sqrt_mul_le hγ hY hY0 hYp hφ)

theorem bsFunctional_apply (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {φ : Plane → ℝ} (hφ : MemLp φ 2) (g : H1) :
    bsFunctional hγ hY hY0 hYp hφ g = ∫ x, Real.sqrt (Y x) * φ x * toL2 g x := rfl

theorem lintegral_compact_conv_sqrt_ne_top (hγ : 0 < γ) (hY : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u)
    {φ : Plane → ℝ} (hφm : Measurable φ) (hφ : MemLp φ 2) {K : Set Plane} (hK : IsCompact K) :
    ∫⁻ x in K, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖Real.sqrt (Y y) * φ y‖ₑ ≠ ∞ := by
  set aK : Plane → ℝ := K.indicator fun _ ↦ (1 : ℝ)
  set gK : Plane → ℝ≥0∞ := K.indicator fun _ ↦ (1 : ℝ≥0∞)
  have haK : Measurable aK := measurable_const.indicator hK.measurableSet
  have hgK : Measurable gK := measurable_const.indicator hK.measurableSet
  have h := lintegral_conv_kernel_le₂ hγ haK hY.sqrt (measurable_freeKernel u)
    (fun y ↦ ‖φ y‖ₑ) gK hφm.eNorm.aemeasurable hgK.aemeasurable
  have hp0 : 0 < 2 * Exps.p γ := by have := Exps.p_pos hγ; positivity
  have hKfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  have e : ∫⁻ x in K, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖Real.sqrt (Y y) * φ y‖ₑ =
      ∫⁻ x, ∫⁻ y, gK x * ‖aK x * freeKernel u (x - y) * Real.sqrt (Y y)‖ₑ * ‖φ y‖ₑ := by
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx, gK, aK]
      refine lintegral_congr fun y ↦ ?_
      simp only [eNorm_mul, one_mul]
      simp [mul_assoc]
    · simp [Set.indicator_of_notMem hx, gK, aK]
  rw [e]
  refine ne_top_of_le_ne_top ?_ h
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (normGQ_ne_top hγ hu) ?_) (norm2p_sqrt_ne_top hγ hY0 hYp)) ?_) ?_
  · refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_top_of_le_ne_top hKfin ?_)
    calc ∫⁻ x, ‖aK x‖ₑ ^ (2 * Exps.p γ) = ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
          lintegral_congr fun x ↦ by
            by_cases hx : x ∈ K <;> simp [aK, hx, ENNReal.zero_rpow_of_pos hp0]
      _ = volume K := by rw [lintegral_indicator_const hK.measurableSet, one_mul]
      _ ≤ _ := le_rfl
  · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top hKfin ?_)
    calc ∫⁻ x, gK x ^ 2 = ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
          lintegral_congr fun x ↦ by by_cases hx : x ∈ K <;> simp [gK, hx]
      _ = volume K := by rw [lintegral_indicator_const hK.measurableSet, one_mul]
      _ ≤ _ := le_rfl
  · have := hφ.eLpNorm_ne_top
    rwa [eLpNorm_two_eq hφ.aestronglyMeasurable] at this

/-- **Free resolvent for `f = √Y φ`.** For measurable `0 ≤ Y ∈ Lᵖ`, measurable `φ ∈ L²` and
`u > 0`, `G_u * (√Y φ)` is `toL2 h` for the `h ∈ H¹` with `innerU u h g = ∫ √Y φ g` for all
`g ∈ H¹`. -/
theorem exists_H1_freeKernel_conv_sqrt (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) {φ : Plane → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2) :
    ∃ h : H1, (toL2 h : Plane → ℝ) =ᵐ[volume]
        (fun x ↦ ∫ y, freeKernel u (x - y) * (Real.sqrt (Y y) * φ y)) ∧
      ∀ g, innerU u h g = ∫ x, Real.sqrt (Y x) * φ x * toL2 g x :=
  exists_H1_freeKernel_conv hu (hY.sqrt.mul hφm) (bsFunctional hγ hY hY0 hYp hφ)
    (bsFunctional_apply hγ hY hY0 hYp hφ)
    (fun _ hK ↦ lintegral_compact_conv_sqrt_ne_top hγ hY hY0 hYp hu hφm hφ hK)

end LTFixedRank
