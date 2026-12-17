import LTSmallExp.Foundations.HeatKernel
import LTSmallExp.Variation.PosSpace
import LTSmallExp.Final.Reduction

/-!
# The total moment bound

Blueprint, Section 2.

For `0 < γ ≤ 1` and admissible `V`, `M_∞(V) ≤ (8/γ) ∫ V^{1+γ}`.

* `inner_bsMul_self`: `⟨B f, f⟩ = ∬ u(x) G_κ(x - y) u(y)` with `u = √V f`, where
  `B = √V (-Δ + κ²)⁻¹ √V` is the Birman–Schwinger operator.
* `sum_lintegral_sq_heatConv_le`: for an orthonormal family `f_j` and `u_j = √V f_j`, splitting
  `u_j = u_j 𝟙_{V ≤ λ} + u_j 𝟙_{V > λ}` gives
  `Σ_j ‖H_{τ/2} * u_j‖₂² ≤ 2 λ #s + 2 (4πτ)⁻¹ ∫_{V > λ} V`: the low part has
  `‖H_{τ/2} * (u_j 𝟙_{V ≤ λ})‖₂² ≤ ‖u_j 𝟙_{V ≤ λ}‖₂² ≤ λ`, and for the high part
  `(H_{τ/2} * (u_j 𝟙_{V > λ}))(z) = ⟨g_z, f_j⟩` with `g_z(y) = H_{τ/2}(z - y) √V(y) 𝟙_{V > λ}(y)`,
  so Bessel's inequality and `∫ H_{τ/2}² = (4πτ)⁻¹` bound the sum over `j`.
* `sum_ofReal_inner_bsMul_le`: with `λ(τ) = κ/(8√τ)` in the identity (2.2) and
  `2 ∫_0^∞ e^{-κ²τ} λ(τ) dτ = √π/4`,
  `Σ_j ⟨B f_j, f_j⟩ ≤ (√π/4) #s + (2π)⁻¹ ∫ V(x) E₁((κ²/(8V(x)))²) dx`, where
  `E₁(a) = ∫_a^∞ e^{-t}/t dt`; the substitution `t = κ²τ` turns `∫_{λ(τ) < V} e^{-κ²τ}/τ dτ`
  into `E₁((κ²/(8V))²)`.
* `negCount_le_expInt`: on a positive space of `B` every unit vector has `⟨B f, f⟩ > 1`, so its
  dimension `N` satisfies `N ≤ (√π/4) N + (2π)⁻¹ I`, hence `N ≤ I/π` since `√π ≤ 2`.
* `lintegral_expInt_rpow`: `∫_0^∞ E₁((k²/(8v))²) d(k^{2γ}) = (8v)^γ Γ(γ/2)` for `v > 0`.
* `momentSum_top_le_gamma`: by the layer-cake formula `M_∞(V) = ∫_0^∞ N(V, k) d(k^{2γ})` and
  truncation, `M_∞(V) ≤ (8^γ Γ(γ/2)/π) ∫ V^{1+γ}` for every `γ > 0`.
* `momentSum_top_le`: `Γ(γ/2) ≤ 2/γ` (convexity of `Γ` on `[1, 2]`), `8^γ ≤ 8` and `π ≥ 2`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (L2 bsMul freeKernel heatKernel)

/-! ### Elementary inequalities -/

theorem ofReal_add_sq_le (p q : ℝ) :
    ENNReal.ofReal ((p + q) ^ 2) ≤ 2 * ENNReal.ofReal (p ^ 2) + 2 * ENNReal.ofReal (q ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p - q)])

theorem sum_lintegral_le_lintegral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    ∑ j ∈ s, ∫⁻ a, g j a ∂μ ≤ ∫⁻ a, ∑ j ∈ s, g j a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    calc ∫⁻ a, g i a ∂μ + ∑ j ∈ s, ∫⁻ a, g j a ∂μ
        ≤ ∫⁻ a, g i a ∂μ + ∫⁻ a, ∑ j ∈ s, g j a ∂μ := by gcongr
      _ ≤ _ := le_lintegral_add _ _

/-! ### Functions in `L²` -/

section L2

variable {B : ℝ} {V : Plane → ℝ}

theorem lintegral_sq_eq_one {f : L2} (hf : ‖f‖ = 1) : ∫⁻ x, ENNReal.ofReal (f x ^ 2) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)]
  have h : ∫ x, f x ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Real.inner_apply, sq])
  rw [h, hf, one_pow, ENNReal.ofReal_one]

theorem measurable_sqrt_mul (hVm : Measurable V) (f : L2) : Measurable fun x => √(V x) * f x :=
  hVm.sqrt.mul (Lp.stronglyMeasurable f).measurable

theorem memLp_sqrt_mul (hVm : Measurable V) (hVB : ∀ x, V x ≤ B) (f : L2) :
    MemLp (fun x => √(V x) * f x) 2 := by
  refine ((Lp.memLp f).const_mul (√B)).of_le (measurable_sqrt_mul hVm f).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hVB x)) (norm_nonneg _)

/-- `⟨g, f⟩ = ∫ g f` for `g ∈ L²` given as a function. -/
theorem inner_toLp {g : Plane → ℝ} (hg : MemLp g 2) (f : L2) :
    ⟪(hg.toLp g : L2), f⟫ = ∫ y, g y * f y := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [Real.inner_apply, hy]

end L2

/-! ### The Birman–Schwinger quadratic form -/

section Trace

variable {γ κ B : ℝ} {V : Plane → ℝ}

/-- `⟨B f, f⟩ = ∬ u(x) G_κ(x - y) u(y)` with `u = √V f`. -/
theorem inner_bsMul_self (hγ : 0 < γ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hκ : 0 < κ) (f : L2) :
    ⟪bsMul V κ f, f⟫ =
      ∫ x, ∫ y, (√(V x) * f x) * freeKernel κ (x - y) * (√(V y) * f y) := by
  have hk : LTFixedRank.IsBoundedKernel volume (LTFixedRank.bsKernel V κ) :=
    LTFixedRank.isBoundedKernel_bs hγ hVm hV0 hVp hκ
  rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hk]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [LTFixedRank.bsKernel]
  ring

/-- Splitting at height `λ`: `Σ_j ‖H_{τ/2} * u_j‖₂² ≤ 2 λ #s + 2 (4πτ)⁻¹ ∫_{V > λ} V` for an
orthonormal family `f_j` and `u_j = √V f_j`. -/
theorem sum_lintegral_sq_heatConv_le (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVB : ∀ x, V x ≤ B) {ι : Type*} {f : ι → L2} (hf : Orthonormal ℝ f) (s : Finset ι)
    {τ : ℝ} (hτ : 0 < τ) (lam : ℝ) :
    ∑ j ∈ s, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (fun x => √(V x) * f j x) z ^ 2) ≤
      2 * ENNReal.ofReal lam * s.card +
        2 * ENNReal.ofReal ((4 * π * τ)⁻¹) *
          ∫⁻ y, ENNReal.ofReal ({y | lam < V y}.indicator V y) := by
  have hσ : 0 < τ / 2 := by positivity
  set S : Set Plane := {y | lam < V y} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const hVm
  set u : ι → Plane → ℝ := fun j x => √(V x) * f j x with hu
  have hum : ∀ j, Measurable (u j) := fun j => measurable_sqrt_mul hVm (f j)
  have hu2 : ∀ j, MemLp (u j) 2 := fun j => memLp_sqrt_mul hVm hVB (f j)
  have hlow : ∀ j, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (Sᶜ.indicator (u j)) z ^ 2) ≤
      ENNReal.ofReal lam := by
    intro j
    refine (lintegral_sq_heatConv_le hσ ((hum j).indicator hS.compl)).trans ?_
    calc ∫⁻ y, ENNReal.ofReal (Sᶜ.indicator (u j) y ^ 2)
        ≤ ∫⁻ y, ENNReal.ofReal lam * ENNReal.ofReal (f j y ^ 2) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy)]
            simp
          · have hy' : V y ≤ lam := not_lt.1 hy
            rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul ((hV0 y).trans hy')]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [hu]
            rw [mul_pow, Real.sq_sqrt (hV0 y)]
            exact mul_le_mul_of_nonneg_right hy' (sq_nonneg _)
      _ = ENNReal.ofReal lam := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_eq_one (hf.1 j),
            mul_one]
  have hhigh : ∀ z, ∑ j ∈ s, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (heatKernel (τ / 2) (z - y) ^ 2) * ENNReal.ofReal (S.indicator V y) := by
    intro z
    set g : Plane → ℝ := fun y => heatKernel (τ / 2) (z - y) * S.indicator (fun y => √(V y)) y
      with hg
    have hgm : Measurable g :=
      ((measurable_heatKernel _).comp (measurable_const.sub measurable_id)).mul
        (hVm.sqrt.indicator hS)
    have hg2 : MemLp g 2 := by
      refine ((memLp_heatKernel_sub hσ z).const_mul (√B)).of_le hgm.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      simp only [hg]
      rw [norm_mul, norm_mul, mul_comm (‖heatKernel (τ / 2) (z - y)‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hVB y)
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact Real.sqrt_nonneg _
    have hconv : ∀ j, heatConv (τ / 2) (S.indicator (u j)) z = ⟪(hg2.toLp g : L2), f j⟫ := by
      intro j
      rw [inner_toLp, heatConv]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hg, hu]
      rw [Set.indicator_mul_left S (fun y => √(V y)) (fun y => f j y)]
      ring
    have hnorm : ‖(hg2.toLp g : L2)‖ ^ 2 = ∫ y, g y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp]
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with y hy
      rw [hy, sq]
    have hbessel := hf.sum_inner_products_le (hg2.toLp g : L2) (s := s)
    rw [hnorm] at hbessel
    have hsum : ∑ j ∈ s, heatConv (τ / 2) (S.indicator (u j)) z ^ 2 ≤ ∫ y, g y ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hbessel
      rw [hconv j, Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hsum).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hg2.integrable_sq (ae_of_all _ fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [hg]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_pow, Real.sq_sqrt (hV0 y)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      ring
  have hsplit : ∀ j z, heatConv (τ / 2) (u j) z =
      heatConv (τ / 2) (Sᶜ.indicator (u j)) z + heatConv (τ / 2) (S.indicator (u j)) z := by
    intro j z
    rw [heatConv, heatConv, heatConv, ← integral_add
      (integrable_heatKernel_mul hσ ((hu2 j).indicator hS.compl.nullMeasurableSet) z)
      (integrable_heatKernel_mul hσ ((hu2 j).indicator hS.nullMeasurableSet) z)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← mul_add, Set.indicator_compl_add_self_apply]
  have hmeas : ∀ j (T : Set Plane), MeasurableSet T →
      Measurable fun z => ENNReal.ofReal (heatConv (τ / 2) (T.indicator (u j)) z ^ 2) :=
    fun j T hT => ((measurable_heatConv _ ((hum j).indicator hT)).pow_const 2).ennreal_ofReal
  have hj : ∀ j, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (u j) z ^ 2) ≤
      2 * ENNReal.ofReal lam +
        2 * ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2) := by
    intro j
    calc ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (u j) z ^ 2)
        ≤ ∫⁻ z, (2 * ENNReal.ofReal (heatConv (τ / 2) (Sᶜ.indicator (u j)) z ^ 2) +
            2 * ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2)) :=
          lintegral_mono fun z => by rw [hsplit j z]; exact ofReal_add_sq_le _ _
      _ = 2 * (∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (Sᶜ.indicator (u j)) z ^ 2)) +
            2 * ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2) := by
          rw [lintegral_add_left ((hmeas j _ hS.compl).const_mul 2),
            lintegral_const_mul _ (hmeas j _ hS.compl), lintegral_const_mul _ (hmeas j _ hS)]
      _ ≤ _ := by gcongr; exact hlow j
  have hhigh' : ∑ j ∈ s, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2) ≤
      ENNReal.ofReal ((4 * π * τ)⁻¹) * ∫⁻ y, ENNReal.ofReal (S.indicator V y) := by
    rw [← lintegral_finsetSum _ fun j _ => hmeas j _ hS]
    refine (lintegral_mono hhigh).trans (le_of_eq ?_)
    rw [lintegral_lintegral_heatKernel_sq_mul hσ (hVm.indicator hS).ennreal_ofReal]
    congr 2
    ring
  calc ∑ j ∈ s, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (fun x => √(V x) * f j x) z ^ 2)
      ≤ ∑ j ∈ s, (2 * ENNReal.ofReal lam +
          2 * ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2)) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 2 * ENNReal.ofReal lam * s.card +
          2 * ∑ j ∈ s, ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (S.indicator (u j)) z ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        ring
    _ ≤ _ := by
        rw [mul_assoc 2 (ENNReal.ofReal ((4 * π * τ)⁻¹))]
        gcongr

/-- `∫_0^∞ e^{-κ²τ} κ/(8√τ) dτ = √π/8`. -/
theorem lintegral_exp_mul_level (hκ : 0 < κ) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * ENNReal.ofReal (κ / (8 * √τ)) =
      ENNReal.ofReal (√π / 8) := by
  have heq : ∀ τ ∈ Ioi (0 : ℝ), exp (-(κ ^ 2 * τ)) * (κ / (8 * √τ)) =
      κ / 8 * (τ ^ ((1 / 2 : ℝ) - 1) * exp (-(κ ^ 2 * τ))) := by
    intro τ hτ
    have hs : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt hτ),
      ← Real.sqrt_eq_rpow]
    field_simp
  have hval : ∫ τ in Ioi (0 : ℝ), exp (-(κ ^ 2 * τ)) * (κ / (8 * √τ)) = √π / 8 := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, one_div, ← inv_pow,
      Real.sqrt_sq (inv_nonneg.2 hκ.le)]
    field_simp
  have hint : IntegrableOn (fun τ => exp (-(κ ^ 2 * τ)) * (κ / (8 * √τ))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hval
    have : 0 < √π / 8 := by positivity
    linarith
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ _ => by positivity))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [ENNReal.ofReal_mul (exp_pos _).le]

/-- The substitution `t = κ²τ`: `∫_a^∞ e^{-κ²τ}/τ dτ = ∫_{κ²a}^∞ e^{-t}/t dt`. -/
theorem lintegral_Ioi_exp_mul_div (hκ : 0 < κ) (a : ℝ) :
    ∫⁻ τ in Ioi a, ENNReal.ofReal (exp (-(κ ^ 2 * τ)) / τ) =
      ∫⁻ t in Ioi (κ ^ 2 * a), ENNReal.ofReal (exp (-t) / t) := by
  have hk2 : 0 < κ ^ 2 := by positivity
  rw [← Set.image_mul_left_Ioi hk2 a,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ => ((hasDerivAt_id' x).const_mul (κ ^ 2)).hasDerivWithinAt)
      (mul_right_injective₀ hk2.ne').injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [mul_one, abs_of_pos hk2, ← ENNReal.ofReal_mul hk2.le, mul_div_assoc',
    mul_div_mul_left _ _ hk2.ne']

/-- The high part after integration in `τ`, with `λ(τ) = κ/(8√τ)`:
`∫_0^∞ e^{-κ²τ} 2 (4πτ)⁻¹ ∫_{V > λ(τ)} V dτ = (2π)⁻¹ ∫ V(x) E₁((κ²/(8V(x)))²) dx`, since
`λ(τ) < v ⟺ τ > (κ/(8v))²` for `v > 0`. -/
theorem lintegral_exp_mul_high (hκ : 0 < κ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
        (2 * ENNReal.ofReal ((4 * π * τ)⁻¹) *
          ∫⁻ y, ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y)) =
      ENNReal.ofReal (1 / (2 * π)) * ∫⁻ x, ENNReal.ofReal (V x) *
        ∫⁻ t in Ioi ((κ ^ 2 / (8 * V x)) ^ 2), ENNReal.ofReal (exp (-t) / t) := by
  set c : ℝ → ℝ≥0∞ := fun τ =>
    ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * (2 * ENNReal.ofReal ((4 * π * τ)⁻¹)) with hc
  have hcm : Measurable c := by
    simp only [hc]
    fun_prop
  have hind : Measurable fun p : ℝ × Plane => {y | κ / (8 * √p.1) < V y}.indicator V p.2 := by
    have e : (fun p : ℝ × Plane => {y | κ / (8 * √p.1) < V y}.indicator V p.2) =
        fun p => if κ / (8 * √p.1) < V p.2 then V p.2 else 0 := by
      funext p
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [e]
    exact Measurable.ite (measurableSet_lt (by fun_prop) (hVm.comp measurable_snd))
      (hVm.comp measurable_snd) measurable_const
  have hy : ∀ y, ∫⁻ τ in Ioi (0 : ℝ),
      c τ * ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) =
      ENNReal.ofReal (1 / (2 * π)) * (ENNReal.ofReal (V y) *
        ∫⁻ t in Ioi ((κ ^ 2 / (8 * V y)) ^ 2), ENNReal.ofReal (exp (-t) / t)) := by
    intro y
    rcases (hV0 y).eq_or_lt with hv | hv
    · have h0 : ∀ τ : ℝ, {y' | κ / (8 * √τ) < V y'}.indicator V y = 0 := fun τ =>
        Set.indicator_apply_eq_zero.2 fun _ => hv.symm
      simp only [h0, ← hv, ENNReal.ofReal_zero, mul_zero, zero_mul, lintegral_zero]
    set v := V y with hvdef
    set a : ℝ := (κ / (8 * v)) ^ 2 with ha
    have ha0 : 0 ≤ a := sq_nonneg _
    have key : ∀ τ : ℝ, 0 < τ → (κ / (8 * √τ) < v ↔ a < τ) := by
      intro τ hτ
      have hs : 0 < √τ := Real.sqrt_pos.2 hτ
      rw [div_lt_iff₀ (by positivity), ha, ← Real.lt_sqrt (by positivity),
        div_lt_iff₀ (by positivity), show v * (8 * √τ) = √τ * (8 * v) by ring]
    have hpt : ∀ τ ∈ Ioi (0 : ℝ), c τ * ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) =
        (Ioi a).indicator (fun τ => ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal v *
          ENNReal.ofReal (exp (-(κ ^ 2 * τ)) / τ)) τ := by
      intro τ hτ
      have hτ' : 0 < τ := hτ
      by_cases h : a < τ
      · rw [Set.indicator_of_mem (show y ∈ {y | κ / (8 * √τ) < V y} from (key τ hτ').2 h),
          Set.indicator_of_mem (show τ ∈ Ioi a from h)]
        have e1 : (2 : ℝ≥0∞) * ENNReal.ofReal ((4 * π * τ)⁻¹) =
            ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal τ⁻¹ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
        have e2 : ENNReal.ofReal (exp (-(κ ^ 2 * τ)) / τ) =
            ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * ENNReal.ofReal τ⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (exp_pos _).le]
        simp only [hc]
        rw [e1, e2, ← hvdef]
        ring
      · rw [Set.indicator_of_notMem (show y ∉ {y | κ / (8 * √τ) < V y} from
            fun h' => h ((key τ hτ').1 h')),
          Set.indicator_of_notMem (show τ ∉ Ioi a from h)]
        simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.2 (Ioi_subset_Ioi ha0),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_Ioi_exp_mul_div hκ, mul_assoc]
    congr 3
    rw [ha]
    field_simp
  have hmy : ∀ τ, Measurable fun y => ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) :=
    fun τ => (hVm.indicator (measurableSet_lt measurable_const hVm)).ennreal_ofReal
  calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
          (2 * ENNReal.ofReal ((4 * π * τ)⁻¹) *
            ∫⁻ y, ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y))
      = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ y,
          c τ * ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) := by
        refine lintegral_congr fun τ => ?_
        rw [lintegral_const_mul _ (hmy τ), hc]
        ring
    _ = ∫⁻ y, ∫⁻ τ in Ioi (0 : ℝ),
          c τ * ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) :=
        lintegral_lintegral_swap ((hcm.comp measurable_fst).mul hind.ennreal_ofReal).aemeasurable
    _ = _ := by
        simp_rw [hy]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The trace bound: for an orthonormal family `f_j` in `L²`,
`Σ_j ⟨B f_j, f_j⟩ ≤ (√π/4) #s + (2π)⁻¹ ∫ V(x) E₁((κ²/(8V(x)))²) dx`. -/
theorem sum_ofReal_inner_bsMul_le (hγ : 0 < γ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hVB : ∀ x, V x ≤ B) (hκ : 0 < κ)
    {ι : Type*} {f : ι → L2} (hf : Orthonormal ℝ f) (s : Finset ι) :
    ∑ j ∈ s, ENNReal.ofReal ⟪bsMul V κ (f j), f j⟫ ≤ ENNReal.ofReal (√π / 4) * s.card +
      ENNReal.ofReal (1 / (2 * π)) * ∫⁻ x, ENNReal.ofReal (V x) *
        ∫⁻ t in Ioi ((κ ^ 2 / (8 * V x)) ^ 2), ENNReal.ofReal (exp (-t) / t) := by
  set F : ι → ℝ → ℝ≥0∞ := fun j τ =>
    ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) (fun x => √(V x) * f j x) z ^ 2) with hF
  set H : ℝ → ℝ≥0∞ := fun τ => 2 * ENNReal.ofReal ((4 * π * τ)⁻¹) *
    ∫⁻ y, ENNReal.ofReal ({y | κ / (8 * √τ) < V y}.indicator V y) with hH
  have h1 : ∀ j, ENNReal.ofReal ⟪bsMul V κ (f j), f j⟫ =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * F j τ := fun j => by
    rw [inner_bsMul_self hγ hVm hV0 hVp hκ, ofReal_integral_mul_freeKernel_mul hκ
      (measurable_sqrt_mul hVm (f j)) (memLp_sqrt_mul hVm hVB (f j))]
  have hm : Measurable fun τ : ℝ =>
      ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * ENNReal.ofReal (κ / (8 * √τ)) := by
    fun_prop
  calc ∑ j ∈ s, ENNReal.ofReal ⟪bsMul V κ (f j), f j⟫
      = ∑ j ∈ s, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * F j τ :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ ≤ ∫⁻ τ in Ioi (0 : ℝ), ∑ j ∈ s, ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * F j τ :=
        sum_lintegral_le_lintegral_sum _ _
    _ ≤ ∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
          ENNReal.ofReal (κ / (8 * √τ)) * (2 * s.card) +
          ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * H τ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
        rw [← Finset.mul_sum]
        calc ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * ∑ j ∈ s, F j τ
            ≤ ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
                (2 * ENNReal.ofReal (κ / (8 * √τ)) * s.card + H τ) := by
              gcongr
              exact sum_lintegral_sq_heatConv_le hVm hV0 hVB hf s hτ _
          _ = _ := by ring
    _ = (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
          ENNReal.ofReal (κ / (8 * √τ))) * (2 * s.card) +
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ))) * H τ := by
        rw [lintegral_add_left (hm.mul_const _), lintegral_mul_const _ hm]
    _ = _ := by
        have hc : ENNReal.ofReal (√π / 8) * 2 = ENNReal.ofReal (√π / 4) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [lintegral_exp_mul_level hκ, hH, lintegral_exp_mul_high hκ hVm hV0, ← mul_assoc, hc]

end Trace

/-! ### Counting bound -/

/-- The counting bound: for bounded admissible `V` and `κ > 0`,
`N(V, κ) ≤ π⁻¹ ∫ V(x) E₁((κ²/(8V(x)))²) dx` with `E₁(a) = ∫_a^∞ e^{-s}/s ds`. -/
theorem negCount_le_expInt {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (hb : IsBoundedCompact V) {κ : ℝ} (hκ : 0 < κ) :
    (LTFixedRank.negCount V κ : ℝ≥0∞) ≤ ENNReal.ofReal (1 / Real.pi) *
      ∫⁻ x, ENNReal.ofReal (V x) *
        ∫⁻ s in Set.Ioi ((κ ^ 2 / (8 * V x)) ^ 2), ENNReal.ofReal (Real.exp (-s) / s) := by
  obtain ⟨B, hB⟩ := hb.1
  set I : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (V x) *
    ∫⁻ s in Set.Ioi ((κ ^ 2 / (8 * V x)) ^ 2), ENNReal.ofReal (Real.exp (-s) / s) with hIdef
  refine negCount_le_of_posSpace hγ hV hκ fun E hE _ hpos => ?_
  set n := Module.finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  set f : Fin n → L2 := E.subtypeₗᵢ ∘ b with hfdef
  have hf : Orthonormal ℝ f := b.orthonormal.comp_linearIsometry E.subtypeₗᵢ
  have hone : ∀ j, (1 : ℝ≥0∞) ≤ ENNReal.ofReal ⟪bsMul V κ (f j), f j⟫ := by
    intro j
    have hmem : f j ∈ E := (b j).2
    have h := hpos (f j) hmem (hf.ne_zero j)
    rw [hf.1 j, one_pow] at h
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h.le
  have hsum := sum_ofReal_inner_bsMul_le hγ hV.1 hV.2.1 hV.2.2.1 hB hκ hf Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hn : (n : ℝ≥0∞) ≤ ENNReal.ofReal (√π / 4) * n + ENNReal.ofReal (1 / (2 * π)) * I := by
    calc (n : ℝ≥0∞) = ∑ _j : Fin n, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ j : Fin n, ENNReal.ofReal ⟪bsMul V κ (f j), f j⟫ :=
        Finset.sum_le_sum fun j _ => hone j
      _ ≤ _ := hsum
  by_cases hI : I = ⊤
  · rw [hI, ENNReal.mul_top (by simp [Real.pi_pos])]
    exact le_top
  · have hIr : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
    have hi0 : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    rw [hIr] at hn ⊢
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : 0 < π := Real.pi_pos
    have h2 : √π ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    have h3 : √π / 4 * (n : ℝ) ≤ 1 / 2 * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    have h4 : 1 / (2 * π) * I.toReal = 1 / 2 * (1 / π * I.toReal) := by
      field_simp
    linarith

/-! ### The layer-cake integral -/

section LayerCake

variable {γ : ℝ}

theorem antitone_setLIntegral_Ioi (g : ℝ → ℝ≥0∞) : Antitone fun a : ℝ => ∫⁻ t in Ioi a, g t :=
  fun _ _ hab => lintegral_mono_set (Ioi_subset_Ioi hab)

/-- `∫_0^∞ E₁((k²/(8v))²) d(k^{2γ}) = (8v)^γ Γ(γ/2)` for `v > 0`: by Tonelli,
`(k²/(8v))² < t ⟺ k < √(8v√t)` and `∫_0^∞ t^{γ/2 - 1} e^{-t} dt = Γ(γ/2)`. -/
theorem lintegral_expInt_rpow (hγ : 0 < γ) {v : ℝ} (hv : 0 < v) :
    ∫⁻ k in Ioi (0 : ℝ), (∫⁻ t in Ioi ((k ^ 2 / (8 * v)) ^ 2), ENNReal.ofReal (exp (-t) / t)) *
        ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) =
      ENNReal.ofReal ((8 * v) ^ γ * Real.Gamma (γ / 2)) := by
  set r := LTFixedRank.Exps.r γ with hr
  have hr0 : 0 < r := LTFixedRank.Exps.r_pos hγ
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (exp (-t) / t) with hg
  set w : ℝ → ℝ≥0∞ := fun k => ENNReal.ofReal (r * k ^ (r - 1)) with hw
  set a : ℝ → ℝ := fun k => (k ^ 2 / (8 * v)) ^ 2 with ha
  set m : ℝ → ℝ := fun t => √(8 * v * √t) with hm
  have hgm : Measurable g := by simp only [hg]; fun_prop
  have hwm : Measurable w := by simp only [hw]; fun_prop
  have ham : Measurable a := by simp only [ha]; fun_prop
  have key : ∀ k t : ℝ, 0 < k → (a k < t ↔ k < m t) := by
    intro k t hk
    simp only [ha, hm]
    rw [← Real.lt_sqrt (by positivity), div_lt_iff₀ (by positivity), Real.lt_sqrt hk.le,
      mul_comm (√t)]
  have hmr : ∀ t, 0 < t → m t ^ r = (8 * v) ^ γ * t ^ (γ / 2) := by
    intro t ht
    simp only [hm, hr, LTFixedRank.Exps.r]
    rw [Real.sqrt_eq_rpow (8 * v * √t), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 * γ) = γ by ring, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow t, ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * γ = γ / 2 by ring]
  have hind : Measurable fun p : ℝ × ℝ => (Ioi (a p.1)).indicator g p.2 := by
    have e : (fun p : ℝ × ℝ => (Ioi (a p.1)).indicator g p.2) =
        fun p => if a p.1 < p.2 then g p.2 else 0 := by
      funext p
      simp only [Set.indicator_apply, Set.mem_Ioi]
    rw [e]
    exact Measurable.ite (measurableSet_lt (ham.comp measurable_fst) measurable_snd)
      (hgm.comp measurable_snd) measurable_const
  have hinner : ∀ t, ∫⁻ k in Ioi (0 : ℝ), (Ioi (a k)).indicator g t * w k =
      (Ioi 0).indicator (fun t => ENNReal.ofReal ((8 * v) ^ γ) *
        ENNReal.ofReal (exp (-t) * t ^ (γ / 2 - 1))) t := by
    intro t
    have e1 : ∀ k ∈ Ioi (0 : ℝ),
        (Ioi (a k)).indicator g t * w k = g t * (Iio (m t)).indicator w k := by
      intro k hk
      by_cases h : a k < t
      · rw [Set.indicator_of_mem (show t ∈ Ioi (a k) from h),
          Set.indicator_of_mem (show k ∈ Iio (m t) from (key k t hk).1 h)]
      · rw [Set.indicator_of_notMem (show t ∉ Ioi (a k) from h),
          Set.indicator_of_notMem (show k ∉ Iio (m t) from fun h' => h ((key k t hk).2 h')),
          zero_mul, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e1,
      lintegral_const_mul _ (hwm.indicator measurableSet_Iio),
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio (m t) ∩ Ioi (0 : ℝ) = Ioo 0 (m t) by rw [Set.inter_comm, Set.Ioi_inter_Iio],
      lintegral_Ioo_rpow_density hr0 (Real.sqrt_nonneg _)]
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), hmr t ht]
      simp only [hg]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_sub_one ht.ne']
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      have h0 : √(8 * v * √t) = 0 := by
        rw [Real.sqrt_eq_zero'.2 (not_lt.1 ht), mul_zero, Real.sqrt_zero]
      rw [h0, Real.zero_rpow hr0.ne', ENNReal.ofReal_zero, mul_zero]
  calc ∫⁻ k in Ioi (0 : ℝ), (∫⁻ t in Ioi (a k), g t) * w k
      = ∫⁻ k in Ioi (0 : ℝ), ∫⁻ t, (Ioi (a k)).indicator g t * w k := by
        refine lintegral_congr fun k => ?_
        rw [← lintegral_indicator measurableSet_Ioi,
          lintegral_mul_const _ (hgm.indicator measurableSet_Ioi)]
    _ = ∫⁻ t, ∫⁻ k in Ioi (0 : ℝ), (Ioi (a k)).indicator g t * w k :=
        lintegral_lintegral_swap (hind.mul (hwm.comp measurable_fst)).aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((8 * v) ^ γ) *
          ENNReal.ofReal (exp (-t) * t ^ (γ / 2 - 1)) := by
        simp_rw [hinner]
        exact lintegral_indicator measurableSet_Ioi _
    _ = ENNReal.ofReal ((8 * v) ^ γ) * ENNReal.ofReal (Real.Gamma (γ / 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.Gamma_eq_integral (by positivity),
          ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent (by positivity))
            ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
              mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)))]
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- `M_∞(V) ≤ (8^γ Γ(γ/2)/π) ∫ V^{1+γ}` for bounded compactly supported admissible `V`. -/
theorem momentSum_top_le_gamma_of_bounded (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (hb : IsBoundedCompact V) :
    momentSum ⊤ γ V ≤ ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2) / π) * potentialNorm γ V := by
  set r := LTFixedRank.Exps.r γ with hr
  set Φ : ℝ → ℝ≥0∞ := fun a => ∫⁻ t in Ioi a, ENNReal.ofReal (exp (-t) / t) with hΦ
  have hΦm : Measurable Φ := (antitone_setLIntegral_Ioi _).measurable
  have hVm := hV.1
  have hjoint : Measurable fun p : ℝ × Plane => ENNReal.ofReal (V p.2) *
      Φ ((p.1 ^ 2 / (8 * V p.2)) ^ 2) * ENNReal.ofReal (r * p.1 ^ (r - 1)) := by
    have h1 : Measurable fun p : ℝ × Plane => (p.1 ^ 2 / (8 * V p.2)) ^ 2 := by fun_prop
    exact ((hVm.comp measurable_snd).ennreal_ofReal.mul (hΦm.comp h1)).mul (by fun_prop)
  have hx : ∀ x, ∫⁻ k in Ioi (0 : ℝ), ENNReal.ofReal (V x) * Φ ((k ^ 2 / (8 * V x)) ^ 2) *
      ENNReal.ofReal (r * k ^ (r - 1)) =
        ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2)) * ENNReal.ofReal (V x ^ (1 + γ)) := by
    intro x
    rcases (hV.2.1 x).eq_or_lt with hv | hv
    · rw [← hv, Real.zero_rpow (by linarith)]
      simp
    · simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [hΦ, hr]
      rw [lintegral_expInt_rpow hγ hv, ← ENNReal.ofReal_mul (hV.2.1 x),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) hv.le, Real.rpow_add hv, Real.rpow_one]
      ring
  calc momentSum ⊤ γ V
      = ∫⁻ k in Ioi 0, (capCount ⊤ V k : ℝ≥0∞) * ENNReal.ofReal (r * k ^ (r - 1)) :=
        momentSum_eq_lintegral_capCount hγ hV ⊤
    _ ≤ ∫⁻ k in Ioi (0 : ℝ), (ENNReal.ofReal (1 / π) *
          ∫⁻ x, ENNReal.ofReal (V x) * Φ ((k ^ 2 / (8 * V x)) ^ 2)) *
          ENNReal.ofReal (r * k ^ (r - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun k hk => ?_
        gcongr
        rw [capCount, min_eq_right le_top]
        exact negCount_le_expInt hγ hV hb hk
    _ = ENNReal.ofReal (1 / π) * ∫⁻ k in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (V x) *
          Φ ((k ^ 2 / (8 * V x)) ^ 2) * ENNReal.ofReal (r * k ^ (r - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun k => ?_
        rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (1 / π) * ∫⁻ x, ∫⁻ k in Ioi (0 : ℝ), ENNReal.ofReal (V x) *
          Φ ((k ^ 2 / (8 * V x)) ^ 2) * ENNReal.ofReal (r * k ^ (r - 1)) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ = ENNReal.ofReal (1 / π) * ∫⁻ x, ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2)) *
          ENNReal.ofReal (V x ^ (1 + γ)) := by
        simp_rw [hx]
    _ = ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2) / π) * potentialNorm γ V := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), potentialNorm]
        congr 2
        ring

/-- `M_∞(V) ≤ (8^γ Γ(γ/2)/π) ∫ V^{1+γ}` for every `γ > 0` and admissible `V`. -/
theorem momentSum_top_le_gamma (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) :
    momentSum ⊤ γ V ≤ ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2) / π) * potentialNorm γ V := by
  rw [momentSum_top]
  refine iSup_le fun N => ?_
  rw [momentSum_natCast]
  refine momentSum_le_of_trunc hγ hV N ?_
  filter_upwards [eventually_admissible_trunc hV] with n hn
  rw [← momentSum_natCast]
  calc momentSum N γ (trunc V n) ≤ momentSum ⊤ γ (trunc V n) := momentSum_mono γ _ le_top
    _ ≤ ENNReal.ofReal (8 ^ γ * Real.Gamma (γ / 2) / π) * potentialNorm γ (trunc V n) :=
        momentSum_top_le_gamma_of_bounded hγ hn (isBoundedCompact_trunc n.cast_nonneg)
    _ ≤ _ := by
        gcongr
        exact potentialNorm_trunc_le hγ hV.2.1 n.cast_nonneg

/-- `Γ(γ/2) ≤ 2/γ` for `0 < γ ≤ 2`, by convexity of `Γ` on `[1, 2]` and `Γ(1) = Γ(2) = 1`. -/
theorem Gamma_half_le (hγ : 0 < γ) (hγ2 : γ ≤ 2) : Real.Gamma (γ / 2) ≤ 2 / γ := by
  have h1 : Real.Gamma (γ / 2 + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (z := γ / 2 + 1)
      (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩
    rwa [Real.Gamma_one, Real.Gamma_two, max_self] at h
  rw [Real.Gamma_add_one (by positivity)] at h1
  rw [le_div_iff₀ hγ]
  calc Real.Gamma (γ / 2) * γ = 2 * (γ / 2 * Real.Gamma (γ / 2)) := by ring
    _ ≤ 2 * 1 := by gcongr
    _ = 2 := mul_one 2

/-- `8^γ Γ(γ/2)/π ≤ 16/(πγ) ≤ 8/γ` for `0 < γ ≤ 1`. -/
theorem eight_rpow_mul_Gamma_div_pi_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    8 ^ γ * Real.Gamma (γ / 2) / π ≤ 8 / γ := by
  have h8 : (8 : ℝ) ^ γ ≤ 8 := by
    calc (8 : ℝ) ^ γ ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
      _ = 8 := Real.rpow_one 8
  have hGγ : Real.Gamma (γ / 2) * γ ≤ 2 := (le_div_iff₀ hγ).1 (Gamma_half_le hγ (by linarith))
  rw [div_le_div_iff₀ Real.pi_pos hγ]
  calc 8 ^ γ * Real.Gamma (γ / 2) * γ = 8 ^ γ * (Real.Gamma (γ / 2) * γ) := by ring
    _ ≤ 8 * 2 := mul_le_mul h8 hGγ (by positivity) (by norm_num)
    _ ≤ 8 * π := by linarith [Real.pi_gt_three]

end LayerCake

/-! ### The total moment bound -/

/-- The total moment bound: `M_∞(V) ≤ (8/γ) ∫ V^{1+γ}` for `0 < γ ≤ 1` and admissible `V`. -/
theorem momentSum_top_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {V : Plane → ℝ}
    (hV : Admissible γ V) :
    momentSum ⊤ γ V ≤ ENNReal.ofReal (8 / γ * ∫ x, V x ^ (1 + γ)) := by
  have hint : Integrable fun x => V x ^ (1 + γ) := integrable_rpow_p hγ hV.2.1 hV.2.2.1
  have h0 : 0 ≤ ∫ x, V x ^ (1 + γ) := integral_nonneg fun x => Real.rpow_nonneg (hV.2.1 x) _
  have hP : potentialNorm γ V = ENNReal.ofReal (∫ x, V x ^ (1 + γ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Real.rpow_nonneg (hV.2.1 x) _)).symm
  have hC : 0 ≤ 8 ^ γ * Real.Gamma (γ / 2) / π :=
    div_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
      Real.pi_pos.le
  refine (momentSum_top_le_gamma hγ hV).trans ?_
  rw [hP, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (eight_rpow_mul_Gamma_div_pi_le hγ hγ1) h0)

end LTSmallExp
