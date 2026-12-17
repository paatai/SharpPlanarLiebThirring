import LTFixedRank.Optimizer.Existence.Basic

/-!
# Two-piece IMS localization on test functions

For smooth `χ`, `ζ` with `χ² + ζ² = 1` and `|∇χ|² + |∇ζ|² ≤ K`, and potentials with
`W = W₁ χ² + W₂ ζ²`:

* `kin_mul_add_kin_mul_le`: `∫|∇(χf)|² + ∫|∇(ζf)|² ≤ ∫|∇f|² + K ∫f²` (pointwise IMS identity, no
  integration by parts);
* `energy_ge_ims`: `q_W(f) ≥ q_{W₁}(χf) + q_{W₂}(ζf) - K ∫f²`;
* `energyBil`: the symmetric bilinear form of `q_V` on test functions for locally integrable `V`;
* `cutoffIn R`, `cutoffOut R`: `χ = cos θ(|x|/R)`, `ζ = sin θ(|x|/R)` with `χ = 0` for `|x| ≥ 2R`,
  `ζ = 0` for `|x| ≤ R` and `|∇χ|² + |∇ζ|² ≤ K₀ / R²`.
-/

open MeasureTheory InnerProductSpace
open scoped ENNReal Gradient

noncomputable section

namespace LTFixedRank

/-! ### Gradients of test functions -/

lemma norm_gradient_eq (f : Plane → ℝ) (x : Plane) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

lemma gradient_eq_symm (f : Plane → ℝ) (x : Plane) :
    ∇ f x = (toDual ℝ Plane).symm (fderiv ℝ f x) := rfl

lemma differentiable_of_smooth {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ f :=
  hf.differentiable (by simp)

lemma gradient_mul {f g : Plane → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Plane) : ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  rw [gradient_eq_symm, gradient_eq_symm, gradient_eq_symm, fderiv_fun_mul (hf x) (hg x), map_add,
    map_smul, map_smul]

lemma gradient_fun_add {f g : Plane → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Plane) : ∇ (fun y => f y + g y) x = ∇ f x + ∇ g x := by
  rw [gradient_eq_symm, gradient_eq_symm, gradient_eq_symm, fderiv_fun_add (hf x) (hg x), map_add]

lemma gradient_const_mul (c : ℝ) {f : Plane → ℝ} (hf : Differentiable ℝ f) (x : Plane) :
    ∇ (fun y => c * f y) x = c • ∇ f x := by
  rw [gradient_eq_symm, gradient_eq_symm, fderiv_const_mul (hf x), map_smul]

lemma continuous_gradient_of_smooth {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (∇ f) := by
  have : Continuous (fun x => fderiv ℝ f x) := hf.continuous_fderiv (by simp)
  exact (toDual ℝ Plane).symm.continuous.comp this

lemma gradient_eq_zero_of_notMem_tsupport {f : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport f) :
    ∇ f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 h))
  rw [gradient_eq_symm, this, map_zero]

lemma integrable_inner_gradient {f g : Plane → ℝ} (hf : f ∈ testFunctions)
    (hg : g ∈ testFunctions) : Integrable (fun x => inner ℝ (∇ f x) (∇ g x)) := by
  refine ((continuous_gradient_of_smooth hf.1).inner (continuous_gradient_of_smooth hg.1)).integrable_of_hasCompactSupport
    (hf.2.mono' fun x hx => ?_)
  by_contra h
  exact hx (by simp [gradient_eq_zero_of_notMem_tsupport h])

lemma integrable_pot {V f g : Plane → ℝ} (hV : LocallyIntegrable V) (hf : f ∈ testFunctions)
    (hg : g ∈ testFunctions) : Integrable (fun x => V x * (f x * g x)) := by
  have := hV.integrable_smul_right_of_hasCompactSupport (g := fun x => f x * g x)
    (hf.1.continuous.mul hg.1.continuous) (hf.2.mul_right)
  simpa using this

lemma kin_eq_integral_inner (f : Plane → ℝ) : kin f = ∫ x, inner ℝ (∇ f x) (∇ f x) := by
  unfold kin
  congr 1
  funext x
  rw [real_inner_self_eq_norm_sq, norm_gradient_eq]

/-! ### Multiplication by a smooth function -/

lemma mul_mem_testFunctions {χ f : Plane → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hf : f ∈ testFunctions) : (fun x => χ x * f x) ∈ testFunctions :=
  ⟨hχ.mul hf.1, hf.2.mul_left⟩

/-- Multiplication by a smooth function, as a linear map on test functions. -/
def mulTest (χ : Plane → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) : testFunctions →ₗ[ℝ] testFunctions where
  toFun f := ⟨fun x => χ x * f.1 x, mul_mem_testFunctions hχ f.2⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

@[simp] lemma mulTest_apply (χ : Plane → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (f : testFunctions) :
    ((mulTest χ hχ f : testFunctions) : Plane → ℝ) = fun x => χ x * f.1 x := rfl

/-! ### The bilinear energy form -/

/-- The bilinear form `(f, g) ↦ ∫ ∇f·∇g - ∫ V f g` on test functions, for locally integrable
`V`. -/
def energyBil (V : Plane → ℝ) (hV : LocallyIntegrable V) :
    LinearMap.BilinForm ℝ testFunctions :=
  LinearMap.mk₂ ℝ (fun f g => (∫ x, inner ℝ (∇ f.1 x) (∇ g.1 x)) - ∫ x, V x * (f.1 x * g.1 x))
    (fun f f' g => by
      have hf := differentiable_of_smooth f.2.1
      have hf' := differentiable_of_smooth f'.2.1
      simp only [Submodule.coe_add, Pi.add_apply]
      rw [show (f.1 + f'.1) = fun y => f.1 y + f'.1 y from rfl]
      simp only [gradient_fun_add hf hf', inner_add_left, add_mul, mul_add]
      rw [integral_add (integrable_inner_gradient f.2 g.2) (integrable_inner_gradient f'.2 g.2),
        integral_add (integrable_pot hV f.2 g.2) (integrable_pot hV f'.2 g.2)]
      ring)
    (fun c f g => by
      have hf := differentiable_of_smooth f.2.1
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (c • f.1) = fun y => c * f.1 y from rfl]
      simp only [gradient_const_mul c hf, real_inner_smul_left]
      rw [integral_const_mul, show (fun x => V x * (c * f.1 x * g.1 x)) =
        fun x => c * (V x * (f.1 x * g.1 x)) from funext fun x => by ring, integral_const_mul]
      ring)
    (fun f g g' => by
      have hg := differentiable_of_smooth g.2.1
      have hg' := differentiable_of_smooth g'.2.1
      simp only [Submodule.coe_add, Pi.add_apply]
      rw [show (g.1 + g'.1) = fun y => g.1 y + g'.1 y from rfl]
      simp only [gradient_fun_add hg hg', inner_add_right, mul_add]
      rw [integral_add (integrable_inner_gradient f.2 g.2) (integrable_inner_gradient f.2 g'.2),
        integral_add (integrable_pot hV f.2 g.2) (integrable_pot hV f.2 g'.2)]
      ring)
    (fun c f g => by
      have hg := differentiable_of_smooth g.2.1
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (c • g.1) = fun y => c * g.1 y from rfl]
      simp only [gradient_const_mul c hg, real_inner_smul_right]
      rw [integral_const_mul, show (fun x => V x * (f.1 x * (c * g.1 x))) =
        fun x => c * (V x * (f.1 x * g.1 x)) from funext fun x => by ring, integral_const_mul]
      ring)

lemma energyBil_apply (V : Plane → ℝ) (hV : LocallyIntegrable V) (f g : testFunctions) :
    energyBil V hV f g = (∫ x, inner ℝ (∇ f.1 x) (∇ g.1 x)) - ∫ x, V x * (f.1 x * g.1 x) := rfl

lemma energyBil_self (V : Plane → ℝ) (hV : LocallyIntegrable V) (f : testFunctions) :
    energyBil V hV f f = energy V f.1 := by
  rw [energyBil_apply, energy_eq, kin_eq_integral_inner]
  congr 2
  funext x
  ring

lemma energyBil_isSymm (V : Plane → ℝ) (hV : LocallyIntegrable V) :
    LinearMap.IsSymm (energyBil V hV) := by
  refine ⟨fun f g => ?_⟩
  simp only [RingHom.id_apply, energyBil_apply]
  congr 1
  · congr 1; funext x; exact real_inner_comm _ _
  · congr 1; funext x; ring

/-- `q_{V - E}(f) = q_V(f) + E ∫ f²` for test functions `f`. -/
lemma energy_sub_const {V f : Plane → ℝ} (hV : LocallyIntegrable V) (hf : f ∈ testFunctions)
    (E : ℝ) : energy (fun x => V x - E) f = energy V f + E * massSq f := by
  have h1 : Integrable (fun x => V x * f x ^ 2) := by
    simpa [sq] using integrable_pot hV hf hf
  have h2 : Integrable (fun x => E * f x ^ 2) :=
    ((integrable_pow hf 1).const_mul E)
  rw [energy_eq, energy_eq, massSq, show (fun x => (V x - E) * f x ^ 2) =
    fun x => V x * f x ^ 2 - E * f x ^ 2 from funext fun x => by ring, integral_sub h1 h2,
    integral_const_mul]
  ring

/-! ### The IMS identity -/

lemma inner_gradient_partition {χ ζ : Plane → ℝ} (hχ : Differentiable ℝ χ)
    (hζ : Differentiable ℝ ζ) (hsum : ∀ x, χ x ^ 2 + ζ x ^ 2 = 1) (x : Plane) :
    χ x • ∇ χ x + ζ x • ∇ ζ x = 0 := by
  have hc : (fun y => χ y * χ y + ζ y * ζ y) = fun _ => (1 : ℝ) := by
    funext y; rw [← hsum y]; ring
  have h := congrArg (fun F => ∇ F x) hc
  rw [gradient_fun_add (f := fun y => χ y * χ y) (g := fun y => ζ y * ζ y) (hχ.mul hχ) (hζ.mul hζ),
    gradient_mul hχ hχ, gradient_mul hζ hζ] at h
  have h0 : ∇ (fun _ : Plane => (1 : ℝ)) x = 0 := by
    rw [gradient_eq_symm, fderiv_const_apply, map_zero]
  rw [h0] at h
  have : (2 : ℝ) • (χ x • ∇ χ x + ζ x • ∇ ζ x) = 0 := by
    rw [← h, smul_add, two_smul, two_smul]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma ims_pointwise {u w t : ℝ} {a c d : Plane} (hsum : u ^ 2 + w ^ 2 = 1)
    (horth : u • c + w • d = 0) :
    ‖u • a + t • c‖ ^ 2 + ‖w • a + t • d‖ ^ 2 = ‖a‖ ^ 2 + t ^ 2 * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have hi : u * inner ℝ a c + w * inner ℝ a d = 0 := by
    have := congrArg (fun z => inner ℝ a z) horth
    simpa [inner_add_right, real_inner_smul_right] using this
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs]
  linear_combination ‖a‖ ^ 2 * hsum + 2 * t * hi

lemma norm_fderiv_mul_sq_add {χ ζ f : Plane → ℝ} (hχ : Differentiable ℝ χ)
    (hζ : Differentiable ℝ ζ) (hf : Differentiable ℝ f) (hsum : ∀ x, χ x ^ 2 + ζ x ^ 2 = 1)
    (x : Plane) :
    ‖fderiv ℝ (fun y => χ y * f y) x‖ ^ 2 + ‖fderiv ℝ (fun y => ζ y * f y) x‖ ^ 2 =
      ‖fderiv ℝ f x‖ ^ 2 + f x ^ 2 * (‖fderiv ℝ χ x‖ ^ 2 + ‖fderiv ℝ ζ x‖ ^ 2) := by
  simp only [← norm_gradient_eq]
  rw [gradient_mul hχ hf, gradient_mul hζ hf]
  exact ims_pointwise (hsum x) (inner_gradient_partition hχ hζ hsum x)

/-- Hypotheses on a two-piece partition of unity: smooth, `χ² + ζ² = 1`,
`|∇χ|² + |∇ζ|² ≤ K`. -/
structure IsPartition (χ ζ : Plane → ℝ) (K : ℝ) : Prop where
  smooth_in : ContDiff ℝ (⊤ : ℕ∞) χ
  smooth_out : ContDiff ℝ (⊤ : ℕ∞) ζ
  sum_sq : ∀ x, χ x ^ 2 + ζ x ^ 2 = 1
  grad_le : ∀ x, ‖fderiv ℝ χ x‖ ^ 2 + ‖fderiv ℝ ζ x‖ ^ 2 ≤ K

lemma integrable_norm_fderiv_sq_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
  have := integrable_inner_gradient hf hf
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_self_eq_norm_sq, norm_gradient_eq]

theorem kin_mul_add_kin_mul_le {χ ζ : Plane → ℝ} {K : ℝ} (hP : IsPartition χ ζ K)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    kin (fun x => χ x * f x) + kin (fun x => ζ x * f x) ≤ kin f + K * massSq f := by
  have hχ := differentiable_of_smooth hP.smooth_in
  have hζ := differentiable_of_smooth hP.smooth_out
  have hfd := differentiable_of_smooth hf.1
  unfold kin massSq
  rw [← integral_add (integrable_norm_fderiv_sq_of_mem (mul_mem_testFunctions hP.smooth_in hf))
    (integrable_norm_fderiv_sq_of_mem (mul_mem_testFunctions hP.smooth_out hf)),
    ← integral_const_mul, ← integral_add (integrable_norm_fderiv_sq_of_mem hf)
    ((integrable_pow hf 1).const_mul K)]
  refine integral_mono ((integrable_norm_fderiv_sq_of_mem (mul_mem_testFunctions hP.smooth_in hf)).add
    (integrable_norm_fderiv_sq_of_mem (mul_mem_testFunctions hP.smooth_out hf)))
    ((integrable_norm_fderiv_sq_of_mem hf).add ((integrable_pow hf 1).const_mul K)) fun x => ?_
  simp only
  rw [norm_fderiv_mul_sq_add hχ hζ hfd hP.sum_sq x]
  have := hP.grad_le x
  have : 0 ≤ f x ^ 2 := sq_nonneg _
  rw [show f x ^ (1 + 1) = f x ^ 2 by norm_num]
  nlinarith

theorem massSq_mul_add {χ ζ f : Plane → ℝ} (hsum : ∀ x, χ x ^ 2 + ζ x ^ 2 = 1)
    (hχ : Continuous χ) (hζ : Continuous ζ) (hf : f ∈ testFunctions) :
    massSq f = massSq (fun x => χ x * f x) + massSq (fun x => ζ x * f x) := by
  have hsq : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  unfold massSq
  rw [← integral_add]
  · congr 1; funext x
    have := hsum x
    linear_combination (-(f x ^ 2)) * this
  · have h1 : HasCompactSupport (fun x => χ x * f x) := hf.2.mul_left
    have h2 : HasCompactSupport (fun x => (χ x * f x) ^ 2) :=
      h1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have hc1 : Continuous (fun x => (χ x * f x) ^ 2) := (hχ.mul hf.1.continuous).pow 2
    exact hc1.integrable_of_hasCompactSupport h2
  · have h1 : HasCompactSupport (fun x => ζ x * f x) := hf.2.mul_left
    have h2 : HasCompactSupport (fun x => (ζ x * f x) ^ 2) :=
      h1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have hc1 : Continuous (fun x => (ζ x * f x) ^ 2) := (hζ.mul hf.1.continuous).pow 2
    exact hc1.integrable_of_hasCompactSupport h2

/-- **Two-piece IMS localization.** -/
theorem energy_ge_ims {χ ζ : Plane → ℝ} {K : ℝ} (hP : IsPartition χ ζ K)
    {W W₁ W₂ : Plane → ℝ} (hW₁ : LocallyIntegrable W₁) (hW₂ : LocallyIntegrable W₂)
    (hW : ∀ x, W x = W₁ x * χ x ^ 2 + W₂ x * ζ x ^ 2) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) :
    energy W₁ (fun x => χ x * f x) + energy W₂ (fun x => ζ x * f x) - K * massSq f ≤
      energy W f := by
  have hχf := mul_mem_testFunctions hP.smooth_in hf
  have hζf := mul_mem_testFunctions hP.smooth_out hf
  have hpot : ∫ x, W x * f x ^ 2 =
      (∫ x, W₁ x * (χ x * f x) ^ 2) + ∫ x, W₂ x * (ζ x * f x) ^ 2 := by
    rw [← integral_add (by simpa [sq] using integrable_pot hW₁ hχf hχf)
      (by simpa [sq] using integrable_pot hW₂ hζf hζf)]
    congr 1; funext x; rw [hW x]; ring
  have hk := kin_mul_add_kin_mul_le hP hf
  rw [energy_eq, energy_eq, energy_eq, hpot]
  linarith

/-! ### The radial cutoffs -/

/-- The angle `θ(x) = (π/2) · s(|x|² - 1)`, `s` the smooth transition: `0` for `|x| ≤ 1`,
`π/2` for `|x|² ≥ 2`. -/
def cutAngle (x : Plane) : ℝ := Real.pi / 2 * Real.smoothTransition (‖x‖ ^ 2 - 1)

/-- `χ₁ = cos θ`. -/
def cutIn₁ (x : Plane) : ℝ := Real.cos (cutAngle x)

/-- `ζ₁ = sin θ`. -/
def cutOut₁ (x : Plane) : ℝ := Real.sin (cutAngle x)

lemma contDiff_cutAngle : ContDiff ℝ (⊤ : ℕ∞) cutAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))

lemma contDiff_cutIn₁ : ContDiff ℝ (⊤ : ℕ∞) cutIn₁ := Real.contDiff_cos.comp contDiff_cutAngle

lemma contDiff_cutOut₁ : ContDiff ℝ (⊤ : ℕ∞) cutOut₁ := Real.contDiff_sin.comp contDiff_cutAngle

lemma cutAngle_of_norm_le {x : Plane} (hx : ‖x‖ ≤ 1) : cutAngle x = 0 := by
  rw [cutAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith [norm_nonneg x]

lemma cutAngle_of_le_norm {x : Plane} (hx : 2 ≤ ‖x‖) : cutAngle x = Real.pi / 2 := by
  rw [cutAngle, Real.smoothTransition.one_of_one_le, mul_one]
  nlinarith

lemma cutIn₁_of_le_norm {x : Plane} (hx : 2 ≤ ‖x‖) : cutIn₁ x = 0 := by
  rw [cutIn₁, cutAngle_of_le_norm hx, Real.cos_pi_div_two]

lemma cutOut₁_of_le_norm {x : Plane} (hx : 2 ≤ ‖x‖) : cutOut₁ x = 1 := by
  rw [cutOut₁, cutAngle_of_le_norm hx, Real.sin_pi_div_two]

lemma cutOut₁_of_norm_le {x : Plane} (hx : ‖x‖ ≤ 1) : cutOut₁ x = 0 := by
  rw [cutOut₁, cutAngle_of_norm_le hx, Real.sin_zero]

lemma hasCompactSupport_fderiv_cutIn₁ : HasCompactSupport (fderiv ℝ cutIn₁) := by
  refine HasCompactSupport.fderiv (𝕜 := ℝ) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact cutIn₁_of_le_norm hx.le

lemma hasCompactSupport_fderiv_cutOut₁ : HasCompactSupport (fderiv ℝ cutOut₁) := by
  have h : HasCompactSupport (fun x => cutOut₁ x - 1) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [cutOut₁_of_le_norm hx.le, sub_self]
  have e : fderiv ℝ (fun x => cutOut₁ x - 1) = fderiv ℝ cutOut₁ :=
    funext fun x => fderiv_sub_const 1
  rw [← e]
  exact h.fderiv (𝕜 := ℝ)

lemma exists_grad_cut₁_le : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ x, ‖fderiv ℝ cutIn₁ x‖ ^ 2 + ‖fderiv ℝ cutOut₁ x‖ ^ 2 ≤ K₀ := by
  have hc : Continuous fun x => ‖fderiv ℝ cutIn₁ x‖ ^ 2 + ‖fderiv ℝ cutOut₁ x‖ ^ 2 :=
    ((contDiff_cutIn₁.continuous_fderiv (by simp)).norm.pow 2).add
      ((contDiff_cutOut₁.continuous_fderiv (by simp)).norm.pow 2)
  have hs : HasCompactSupport fun x => ‖fderiv ℝ cutIn₁ x‖ ^ 2 + ‖fderiv ℝ cutOut₁ x‖ ^ 2 :=
    (hasCompactSupport_fderiv_cutIn₁.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).add
      (hasCompactSupport_fderiv_cutOut₁.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  obtain ⟨K₀, hK₀⟩ := hc.bddAbove_range_of_hasCompactSupport hs
  refine ⟨max K₀ 0, le_max_right _ _, fun x => le_max_of_le_left (hK₀ ⟨x, rfl⟩)⟩

/-- `χ_R(x) = χ₁(x/R)`. -/
def cutoffIn (R : ℝ) (x : Plane) : ℝ := cutIn₁ (R⁻¹ • x)

/-- `ζ_R(x) = ζ₁(x/R)`. -/
def cutoffOut (R : ℝ) (x : Plane) : ℝ := cutOut₁ (R⁻¹ • x)

lemma norm_fderiv_comp_smul {g : Plane → ℝ} (hg : Differentiable ℝ g) {R : ℝ} (hR : 0 < R)
    (x : Plane) : ‖fderiv ℝ (fun y => g (R⁻¹ • y)) x‖ = R⁻¹ * ‖fderiv ℝ g (R⁻¹ • x)‖ := by
  have h : HasFDerivAt (fun y => g (R⁻¹ • y))
      ((fderiv ℝ g (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Plane)) x :=
    (hg _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]

theorem isPartition_cutoff : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ R : ℝ, 0 < R →
    IsPartition (cutoffIn R) (cutoffOut R) (K₀ / R ^ 2) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_grad_cut₁_le
  refine ⟨K₀, hK₀, fun R hR => ⟨?_, ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact contDiff_cutIn₁.comp (contDiff_const_smul _)
  · exact contDiff_cutOut₁.comp (contDiff_const_smul _)
  · simp only [cutoffIn, cutoffOut, cutIn₁, cutOut₁]
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq _
  · change ‖fderiv ℝ (fun y => cutIn₁ (R⁻¹ • y)) x‖ ^ 2 +
      ‖fderiv ℝ (fun y => cutOut₁ (R⁻¹ • y)) x‖ ^ 2 ≤ K₀ / R ^ 2
    rw [norm_fderiv_comp_smul (differentiable_of_smooth contDiff_cutIn₁) hR,
      norm_fderiv_comp_smul (differentiable_of_smooth contDiff_cutOut₁) hR, mul_pow, mul_pow,
      ← mul_add, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hK _) (by positivity)

lemma norm_inv_smul {R : ℝ} (hR : 0 < R) (x : Plane) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]

lemma cutoffIn_of_le_norm {R : ℝ} (hR : 0 < R) {x : Plane} (hx : 2 * R ≤ ‖x‖) :
    cutoffIn R x = 0 := by
  refine cutIn₁_of_le_norm ?_
  rw [norm_inv_smul hR, le_div_iff₀ hR]
  linarith

lemma cutoffOut_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) :
    cutoffOut R x = 0 := by
  refine cutOut₁_of_norm_le ?_
  rw [norm_inv_smul hR, div_le_iff₀ hR]
  linarith

end LTFixedRank
