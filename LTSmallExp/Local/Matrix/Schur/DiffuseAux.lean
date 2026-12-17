import LTSmallExp.Local.Matrix.Schur.Operator
import LTSmallExp.Disks.DiffNormKernel
import LTSmallExp.Disks.Disk
import LTSmallExp.Disks.WellPole
import LTSmallExp.Disks.WellPoleForms
import LTSmallExp.Disks.LocScales
import LTSmallExp.Local.Matrix.Deletion.Scales
import LTFixedRank.Bessel.Norms
import LTFixedRank.Selection.Cells.BsMul

/-!
# Kernel bounds for the diffuse blocks of `B_Z(k)` (paper, lines 627–632)

Let `D` be measurable, `R ≥ 0` with `R = Z` off `D`, and `κ = Re k > 0`. In the application `D` is
the union of the core disks and `R = Z - Σ_i C_i` is the diffuse remainder.

* `restrC_comp_kernelOpC_comp_restrC`: the compression `1_A T 1_B` of the operator with a
  dominated kernel `K` is the integral operator with kernel `1_A(x) K(x,y) 1_B(y)`.
* `norm_restrC_compl_bsC_restrC_compl_le`: `‖1_{Dᶜ} B_Z(k) 1_{Dᶜ}‖ ≤ ‖B_R(κ)‖`. The kernel of
  `B_Z(k)` is dominated by that of `B_Z(κ)` (`norm_bsKerC_le`), and `R = Z` on `Dᶜ`.
* `kernelBound_of_sq_le_mul`: a Cauchy–Schwarz test. If `|K(x,y)|² ≤ ρ₁(x,y) ρ₂(x,y)` with
  `∫ ρ₁(x,y) dy ≤ A` and `∫ ρ₂(x,y) dx ≤ B`, then `‖K‖ ≤ √(AB)`.
* `norm_restrC_compl_bsC_restrC_le`: `‖1_{Dᶜ} B_Z(k) 1_D‖ ≤ √(AB)`. Here
  `∫ e^{-κ|x-y|/2} (Z 1_D)(y) dy ≤ A` for every `x`, and
  `∫ R(x) (e^{κ|x-y|/4} G_κ(x - y))² dx ≤ B` for `y ∈ D`. Take
  `ρ₁(x,y) = e^{-κ|x-y|/2} (Z 1_D)(y)` and `ρ₂(x,y) = 1_D(y) R(x) (e^{κ|x-y|/4} G_κ(x - y))²`.
* `exists_norm_diffuseCoupling_le`: for core disks of radius `d`, suppose `M` bounds the `Z`-mass
  of unit disks, `R ≤ η` within `L + d` of every core, and `κL ≥ 1`. Then one may take
  `A = C (1/(2κ) + 1)² M` and `B = η C' κ^{-2} + 4 e^{-κL} A`. Indeed, beyond distance `L`,
  `(e^{κ|v|/4} G_κ(v))² ≤ 4 e^{-κL} e^{-κ|v|/2}`.
* `sqrt_coupling_le`: this bound is at most `e^{-1/(2g)}` when `κ ≥ e^{-30T}`, `κL ≥ 2/g`,
  `M = O(g)` and `η = e^{-2/g}`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul bsKernel besselK0 besselK0C freeKernel kernelOp IsBoundedKernel
  KernelBound)

namespace Schur

/-! ### Compressions of complex kernel operators -/

/-- The kernel `1_A(x) K(x,y) 1_B(y)`. -/
def restrKernel (A B : Set Plane) (K : Plane → Plane → ℂ) (x y : Plane) : ℂ :=
  (A ×ˢ B).indicator (Function.uncurry K) (x, y)

theorem restrKernel_of_mem {A B : Set Plane} (K : Plane → Plane → ℂ) {x y : Plane} (hx : x ∈ A)
    (hy : y ∈ B) : restrKernel A B K x y = K x y :=
  indicator_of_mem (Set.mk_mem_prod hx hy) _

theorem restrKernel_of_notMem {A B : Set Plane} (K : Plane → Plane → ℂ) {x y : Plane}
    (h : ¬(x ∈ A ∧ y ∈ B)) : restrKernel A B K x y = 0 :=
  indicator_of_notMem (by rwa [Set.mem_prod]) _

theorem norm_restrKernel_le (A B : Set Plane) (K : Plane → Plane → ℂ) (x y : Plane) :
    ‖restrKernel A B K x y‖ ≤ ‖K x y‖ := by
  by_cases h : x ∈ A ∧ y ∈ B
  · rw [restrKernel_of_mem K h.1 h.2]
  · rw [restrKernel_of_notMem K h, norm_zero]
    exact norm_nonneg _

theorem aestronglyMeasurable_restrKernel {A B : Set Plane} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {K : Plane → Plane → ℂ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)) :
    AEStronglyMeasurable (Function.uncurry (restrKernel A B K)) (volume.prod volume) :=
  hK.indicator (hA.prod hB)

theorem restrC_comp_kernelOpC_comp_restrC {A B : Set Plane} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {K : Plane → Plane → ℂ} {K' : Plane → Plane → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ K' x y) :
    restrC A hA ∘L kernelOpC volume K ∘L restrC B hB = kernelOpC volume (restrKernel A B K) := by
  symm
  refine kernelOpC_eq_of_ae_eq _ fun f => ?_
  filter_upwards [coeFn_restrC hA (kernelOpC volume K (restrC B hB f)),
    kernelOpC_ae_eq hK hK' hdom (restrC B hB f)] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, h2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrC hB f] with y hy
    rw [hy]
    by_cases hy' : y ∈ B
    · rw [indicator_of_mem hy', restrKernel_of_mem K hx hy']
    · rw [indicator_of_notMem hy', restrKernel_of_notMem K fun h => hy' h.2, mul_zero, zero_mul]
  · rw [indicator_of_notMem hx]
    simp only [restrKernel_of_notMem K fun h : x ∈ A ∧ _ => hx h.1, zero_mul, integral_zero]

/-! ### A Cauchy–Schwarz kernel test -/

/-- If `|k(x,y)|² ≤ ρ₁(x,y) ρ₂(x,y)`, `∫ ρ₁(x,y) dy ≤ A` for every `x` and `∫ ρ₂(x,y) dx ≤ B` for
every `y`, then `√(AB)` is a kernel bound for `k`. -/
theorem kernelBound_of_sq_le_mul {k : Plane → Plane → ℝ} {ρ₁ ρ₂ : Plane → Plane → ℝ≥0∞}
    (hρ₁ : Measurable (Function.uncurry ρ₁)) (hρ₂ : Measurable (Function.uncurry ρ₂))
    (hk : ∀ x y, ‖k x y‖ₑ ^ 2 ≤ ρ₁ x y * ρ₂ x y) {A B : ℝ≥0}
    (hA : ∀ x, ∫⁻ y, ρ₁ x y ≤ A) (hB : ∀ y, ∫⁻ x, ρ₂ x y ≤ B) :
    KernelBound volume k (NNReal.sqrt (A * B)) := by
  intro f g hf hg
  have hpt : ∀ x y, g x * ‖k x y‖ₑ * f y ≤
      (g x * ρ₁ x y ^ (1 / 2 : ℝ)) * (f y * ρ₂ x y ^ (1 / 2 : ℝ)) := by
    intro x y
    have h1 : ‖k x y‖ₑ ≤ ρ₁ x y ^ (1 / 2 : ℝ) * ρ₂ x y ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      calc ‖k x y‖ₑ = (‖k x y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ _ := ENNReal.rpow_le_rpow (hk x y) (by norm_num)
    calc g x * ‖k x y‖ₑ * f y ≤ g x * (ρ₁ x y ^ (1 / 2 : ℝ) * ρ₂ x y ^ (1 / 2 : ℝ)) * f y := by
          gcongr
      _ = _ := by ring
  have hF₁ : AEMeasurable (fun z : Plane × Plane => g z.1 * ρ₁ z.1 z.2 ^ (1 / 2 : ℝ))
      (volume.prod volume) := hg.comp_fst.mul (hρ₁.pow_const _).aemeasurable
  have hF₂ : AEMeasurable (fun z : Plane × Plane => f z.2 * ρ₂ z.1 z.2 ^ (1 / 2 : ℝ))
      (volume.prod volume) := hf.comp_snd.mul (hρ₂.pow_const _).aemeasurable
  have hI₁ : ∫⁻ z, (g z.1 * ρ₁ z.1 z.2 ^ (1 / 2 : ℝ)) ^ 2 ∂(volume.prod volume) ≤
      A * ∫⁻ x, g x ^ 2 := by
    rw [lintegral_prod _ (hF₁.pow_const 2)]
    calc ∫⁻ x, ∫⁻ y, (g x * ρ₁ x y ^ (1 / 2 : ℝ)) ^ 2 = ∫⁻ x, g x ^ 2 * ∫⁻ y, ρ₁ x y := by
          refine lintegral_congr fun x => ?_
          simp_rw [mul_pow, LTFixedRank.sq_rpow_half]
          exact lintegral_const_mul _ (hρ₁.comp measurable_prodMk_left)
      _ ≤ ∫⁻ x, g x ^ 2 * A := lintegral_mono fun x => by gcongr; exact hA x
      _ = A * ∫⁻ x, g x ^ 2 := by
          rw [lintegral_mul_const'' _ (hg.pow_const 2), mul_comm]
  have hI₂ : ∫⁻ z, (f z.2 * ρ₂ z.1 z.2 ^ (1 / 2 : ℝ)) ^ 2 ∂(volume.prod volume) ≤
      B * ∫⁻ y, f y ^ 2 := by
    rw [lintegral_prod_symm _ (hF₂.pow_const 2)]
    calc ∫⁻ y, ∫⁻ x, (f y * ρ₂ x y ^ (1 / 2 : ℝ)) ^ 2 = ∫⁻ y, f y ^ 2 * ∫⁻ x, ρ₂ x y := by
          refine lintegral_congr fun y => ?_
          simp_rw [mul_pow, LTFixedRank.sq_rpow_half]
          exact lintegral_const_mul _ (hρ₂.comp measurable_prodMk_right)
      _ ≤ ∫⁻ y, f y ^ 2 * B := lintegral_mono fun y => by gcongr; exact hB y
      _ = B * ∫⁻ y, f y ^ 2 := by
          rw [lintegral_mul_const'' _ (hf.pow_const 2), mul_comm]
  calc ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y
      ≤ ∫⁻ x, ∫⁻ y, (g x * ρ₁ x y ^ (1 / 2 : ℝ)) * (f y * ρ₂ x y ^ (1 / 2 : ℝ)) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ z, (g z.1 * ρ₁ z.1 z.2 ^ (1 / 2 : ℝ)) * (f z.2 * ρ₂ z.1 z.2 ^ (1 / 2 : ℝ))
          ∂(volume.prod volume) := (lintegral_prod _ (hF₁.mul hF₂)).symm
    _ ≤ (∫⁻ z, (g z.1 * ρ₁ z.1 z.2 ^ (1 / 2 : ℝ)) ^ 2 ∂(volume.prod volume)) ^ (1 / 2 : ℝ) *
          (∫⁻ z, (f z.2 * ρ₂ z.1 z.2 ^ (1 / 2 : ℝ)) ^ 2 ∂(volume.prod volume)) ^ (1 / 2 : ℝ) :=
        LTFixedRank.lintegral_mul_le_two hF₁ hF₂
    _ ≤ ((A : ℝ≥0∞) * ∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * ((B : ℝ≥0∞) * ∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), NNReal.sqrt_eq_rpow,
          ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring

/-! ### Smoothed masses and the weighted free kernel -/

/-- If every unit disk carries `X`-mass at most `M`, then with `I = ∫ e^{-|v|/4} dv`
`∫ e^{-k|x - z|/4} X(z) dz ≤ e^{1/4} (I/π) (1/k + 1)² M`. -/
theorem lintegral_exp_mul_le_of_unit_mass {k : ℝ} (hk : 0 < k) {X : Plane → ℝ}
    (hX : Measurable X) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (X z) ≤ ENNReal.ofReal M) (x : Plane) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * ENNReal.ofReal (X z) ≤
      ENNReal.ofReal (Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi *
        (1 / k + 1) ^ 2 * M) := by
  set I := ∫ v : Plane, Real.exp (-‖v‖ / 4) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  have hcov : ∀ y, ∫⁻ z in ball y (1 / k), ENNReal.ofReal (X z) ≤
      ENNReal.ofReal ((1 / k + 1) ^ 2) * ENNReal.ofReal M := fun y => by
    have := Disks.lintegral_ball_le_of_cover hX.ennreal_ofReal.aemeasurable one_pos
      (by positivity : (0 : ℝ) ≤ 1 / k) hM y
    simpa only [div_one] using this
  have hexp := Disks.lintegral_exp_mul_le_of_ball hk hX.ennreal_ofReal.aemeasurable hcov x
  have hIk : ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-(k * ‖v‖) / 4)) =
      ENNReal.ofReal ((k ^ 2)⁻¹ * I) := by
    rw [← Disks.integral_exp_neg_mul_norm_div_four hk, ofReal_integral_eq_lintegral_ofReal
      (Disks.integrable_exp_neg_mul_norm_div_four hk) (ae_of_all _ fun v => (Real.exp_pos _).le)]
  have hpos : (0 : ℝ) < Real.pi * (k ^ 2)⁻¹ := by positivity
  have hV : volume (ball (0 : Plane) (1 / k)) = ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) := by
    rw [Disks.volume_ball_eq, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hIk, hV] at hexp
  have hrhs : ENNReal.ofReal ((1 / k + 1) ^ 2) * ENNReal.ofReal M *
      (ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal ((k ^ 2)⁻¹ * I)) =
      ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) *
        ENNReal.ofReal (Real.exp (1 / 4) * I / Real.pi * (1 / k + 1) ^ 2 * M) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hrhs] at hexp
  have hVne : ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos
  exact (ENNReal.mul_le_mul_iff_right hVne ENNReal.ofReal_ne_top).1 hexp

/-- The weight `(e^{u|v|/4} G_u(v))²`. -/
def weightKernel (u : ℝ) (v : Plane) : ℝ := (Real.exp (u * ‖v‖ / 4) * freeKernel u v) ^ 2

theorem weightKernel_nonneg (u : ℝ) (v : Plane) : 0 ≤ weightKernel u v := sq_nonneg _

theorem measurable_weightKernel (u : ℝ) : Measurable (weightKernel u) :=
  ((Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_norm).div_const 4)).mul
      (LTFixedRank.measurable_freeKernel u)).pow_const 2

/-- `∫ (e^{u|v|/4} G_u(v))² dv ≤ C u^{-2}`. -/
theorem exists_integral_weightKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      Integrable (weightKernel u) ∧ ∫ v : Plane, weightKernel u v ≤ C * (u ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := LTFixedRank.integral_exp_mul_freeKernel_rpow_le
  refine ⟨((2 * Real.pi)⁻¹) ^ (2 : ℝ) * (C * 2) ^ (2 : ℝ), by positivity, fun u hu => ?_⟩
  obtain ⟨hint, hle⟩ := h 2 u (by norm_num) hu
  simp only [Real.rpow_two] at hint hle
  refine ⟨hint, hle.trans (le_of_eq ?_)⟩
  simp only [Real.rpow_two]
  ring

/-- `(e^{u|v|/4} G_u(v))² ≤ 4 e^{-3u|v|/2}` for `u|v| ≥ 1`. -/
theorem weightKernel_le {u : ℝ} {v : Plane} (h1 : 1 ≤ u * ‖v‖) :
    weightKernel u v ≤ 4 * Real.exp (-(3 * (u * ‖v‖) / 2)) := by
  set z := u * ‖v‖ with hz_def
  have hz : 0 < z := by linarith
  have hK := LTFixedRank.besselK0_le_exp_ell hz
  rw [LTFixedRank.ell_of_one_le h1] at hK
  have hs1 : 1 ≤ Real.sqrt (1 + z) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hK' : besselK0 z ≤ 12 * Real.exp (-z) := by
    calc besselK0 z ≤ 12 * (Real.exp (-z) * 1 / Real.sqrt (1 + z)) := hK
      _ ≤ 12 * (Real.exp (-z) * 1) := by
          gcongr
          exact div_le_self (by positivity) hs1
      _ = 12 * Real.exp (-z) := by ring
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hG : freeKernel u v ≤ 2 * Real.exp (-z) := by
    calc freeKernel u v = (2 * Real.pi)⁻¹ * besselK0 z := rfl
      _ ≤ 1 / 6 * (12 * Real.exp (-z)) :=
          mul_le_mul hpi hK' (LTFixedRank.besselK0_nonneg _) (by norm_num)
      _ = 2 * Real.exp (-z) := by ring
  have hG0 := LTFixedRank.freeKernel_nonneg u v
  calc weightKernel u v = (Real.exp (z / 4) * freeKernel u v) ^ 2 := rfl
    _ ≤ (Real.exp (z / 4) * (2 * Real.exp (-z))) ^ 2 := by gcongr
    _ = 4 * Real.exp (-(3 * z / 2)) := by
        rw [sq, show Real.exp (z / 4) * (2 * Real.exp (-z)) *
            (Real.exp (z / 4) * (2 * Real.exp (-z))) =
            4 * (Real.exp (z / 4) * Real.exp (z / 4) * Real.exp (-z) * Real.exp (-z)) by ring,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- For `|v| ≥ L` with `uL ≥ 1`: `(e^{u|v|/4} G_u(v))² ≤ 4 e^{-uL} e^{-(2u)|v|/4}`. -/
theorem weightKernel_le_of_le {u L : ℝ} (hu : 0 < u) (huL : 1 ≤ u * L) {v : Plane}
    (hv : L ≤ ‖v‖) :
    weightKernel u v ≤ 4 * Real.exp (-(u * L)) * Real.exp (-(2 * u * ‖v‖) / 4) := by
  have h1 : 1 ≤ u * ‖v‖ := huL.trans (mul_le_mul_of_nonneg_left hv hu.le)
  refine (weightKernel_le h1).trans (le_of_eq_of_le rfl ?_)
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hv hu.le]

/-! ### The diffuse block -/

/-- If `R` is a potential equal to `Z` off `D`, then `‖1_{Dᶜ} B_Z(k) 1_{Dᶜ}‖ ≤ ‖B_R(Re k)‖`. -/
theorem norm_restrC_compl_bsC_restrC_compl_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {D : Set Plane} (hD : MeasurableSet D) {R : Plane → ℝ} (hR : IsPot g R)
    (hRD : ∀ p, p ∉ D → R p = Z p) {k : ℂ} (hk : 0 < k.re) :
    ‖restrC Dᶜ hD.compl ∘L bsC Z k ∘L restrC Dᶜ hD.compl‖ ≤ ‖bsMul R k.re‖ := by
  have hKm : AEStronglyMeasurable (Function.uncurry (bsKerC Z k)) (volume.prod volume) :=
    (measurable_bsKerC hZ.measurable k).aestronglyMeasurable
  rw [bsC_eq_kernelOpC, restrC_comp_kernelOpC_comp_restrC hD.compl hD.compl hKm
    (isBoundedKernel_bsKernel hg hZ hk) (norm_bsKerC_le Z k)]
  refine norm_kernelOpC_le (aestronglyMeasurable_restrKernel hD.compl hD.compl hKm)
    (isBoundedKernel_bsKernel hg hR hk) fun p q => ?_
  by_cases h : p ∈ Dᶜ ∧ q ∈ Dᶜ
  · rw [restrKernel_of_mem _ h.1 h.2]
    refine (norm_bsKerC_le Z k p q).trans (le_of_eq ?_)
    simp only [bsKernel, hRD p h.1, hRD q h.2]
  · rw [restrKernel_of_notMem _ h, norm_zero]
    exact Disks.bsKernel_nonneg _ _ _ _

/-! ### The coupling of the diffuse part to the cores -/

/-- The kernel `√R(x) G_κ(x - y) √C(y)`. -/
def splitKernel (R C : Plane → ℝ) (κ : ℝ) (p q : Plane) : ℝ :=
  Real.sqrt (R p) * freeKernel κ (p - q) * Real.sqrt (C q)

theorem splitKernel_nonneg (R C : Plane → ℝ) (κ : ℝ) (p q : Plane) :
    0 ≤ splitKernel R C κ p q :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (LTFixedRank.freeKernel_nonneg _ _))
    (Real.sqrt_nonneg _)

theorem measurable_splitKernel {R C : Plane → ℝ} (hR : Measurable R) (hC : Measurable C)
    (κ : ℝ) : Measurable (Function.uncurry (splitKernel R C κ)) :=
  ((hR.comp measurable_fst).sqrt.mul
    ((LTFixedRank.measurable_freeKernel κ).comp measurable_sub)).mul (hC.comp measurable_snd).sqrt

/-- The Cauchy–Schwarz test for `√R(x) G_κ(x - y) √C(y)` with `C = 0` off `D`, split as
`ρ₁ = e^{-κ|x-y|/2} C(y)` and `ρ₂ = 1_D(y) R(x) (e^{κ|x-y|/4} G_κ(x - y))²`. -/
theorem kernelBound_splitKernel {R C : Plane → ℝ} (hR : Measurable R) (hR0 : ∀ p, 0 ≤ R p)
    (hC : Measurable C) (hC0 : ∀ q, 0 ≤ C q) {D : Set Plane} (hD : MeasurableSet D)
    (hCD : ∀ q, q ∉ D → C q = 0) {κ A B : ℝ}
    (hA : ∀ p, ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * κ * ‖p - q‖) / 4)) *
      ENNReal.ofReal (C q) ≤ ENNReal.ofReal A)
    (hB : ∀ q ∈ D, ∫⁻ p, ENNReal.ofReal (R p * weightKernel κ (p - q)) ≤ ENNReal.ofReal B) :
    KernelBound volume (splitKernel R C κ) (NNReal.sqrt (A.toNNReal * B.toNNReal)) := by
  refine kernelBound_of_sq_le_mul
    (ρ₁ := fun p q => ENNReal.ofReal (Real.exp (-(2 * κ * ‖p - q‖) / 4)) * ENNReal.ofReal (C q))
    (ρ₂ := fun p q => D.indicator 1 q * ENNReal.ofReal (R p * weightKernel κ (p - q)))
    ?_ ?_ ?_ hA ?_
  · exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_fst.sub measurable_snd).norm).neg.div_const 4)).ennreal_ofReal.mul
        (hC.comp measurable_snd).ennreal_ofReal
  · exact ((measurable_one.indicator hD).comp measurable_snd).mul
      ((hR.comp measurable_fst).mul ((measurable_weightKernel κ).comp measurable_sub)).ennreal_ofReal
  · intro p q
    by_cases hq : q ∈ D
    · have he : Real.exp (-(2 * κ * ‖p - q‖) / 4) * Real.exp (κ * ‖p - q‖ / 4) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
        ring
      rw [indicator_of_mem hq, Pi.one_apply, one_mul,
        Real.eNorm_of_nonneg (splitKernel_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_pow (splitKernel_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hC0 q))]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      simp only [splitKernel, weightKernel]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hR0 p), Real.sq_sqrt (hC0 q), mul_pow]
      calc R p * freeKernel κ (p - q) ^ 2 * C q
          = (Real.exp (-(2 * κ * ‖p - q‖) / 4) * Real.exp (κ * ‖p - q‖ / 4) ^ 2) *
              (C q * (R p * freeKernel κ (p - q) ^ 2)) := by rw [he]; ring
        _ = _ := by ring
    · rw [indicator_of_notMem hq, zero_mul, mul_zero]
      simp [splitKernel, hCD q hq]
  · intro q
    by_cases hq : q ∈ D
    · simp only [indicator_of_mem hq, Pi.one_apply, one_mul]
      exact hB q hq
    · simp only [indicator_of_notMem hq, zero_mul, lintegral_zero]
      exact zero_le

/-- If `R ≥ 0`, `R = Z` off `D`, and the two halves of the Cauchy–Schwarz test are bounded by
`A` and `B`, then `‖1_{Dᶜ} B_Z(k) 1_D‖ ≤ √(AB)`. -/
theorem norm_restrC_compl_bsC_restrC_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z)
    {D : Set Plane} (hD : MeasurableSet D) {R : Plane → ℝ} (hRm : Measurable R)
    (hR0 : ∀ p, 0 ≤ R p) (hRD : ∀ p, p ∉ D → R p = Z p) {k : ℂ} (hk : 0 < k.re) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ p, ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * k.re * ‖p - q‖) / 4)) *
      ENNReal.ofReal (D.indicator Z q) ≤ ENNReal.ofReal A)
    (hB : ∀ q ∈ D, ∫⁻ p, ENNReal.ofReal (R p * weightKernel k.re (p - q)) ≤ ENNReal.ofReal B) :
    ‖restrC Dᶜ hD.compl ∘L bsC Z k ∘L restrC D hD‖ ≤ Real.sqrt (A * B) := by
  have hCm : Measurable (D.indicator Z) := hZ.measurable.indicator hD
  have hKB := kernelBound_splitKernel hRm hR0 hCm
    (fun q => indicator_nonneg (fun q _ => hZ.nonneg q) q) hD
    (fun q hq => indicator_of_notMem hq Z) hA hB
  have hSm : AEStronglyMeasurable (Function.uncurry (splitKernel R (D.indicator Z) k.re))
      (volume.prod volume) := (measurable_splitKernel hRm hCm k.re).aestronglyMeasurable
  have hKm : AEStronglyMeasurable (Function.uncurry (bsKerC Z k)) (volume.prod volume) :=
    (measurable_bsKerC hZ.measurable k).aestronglyMeasurable
  rw [bsC_eq_kernelOpC, restrC_comp_kernelOpC_comp_restrC hD.compl hD hKm
    (isBoundedKernel_bsKernel hg hZ hk) (norm_bsKerC_le Z k)]
  refine (norm_kernelOpC_le (aestronglyMeasurable_restrKernel hD.compl hD hKm) ⟨hSm, _, hKB⟩
    fun p q => ?_).trans ?_
  · by_cases h : p ∈ Dᶜ ∧ q ∈ D
    · rw [restrKernel_of_mem _ h.1 h.2]
      refine (norm_bsKerC_le Z k p q).trans (le_of_eq ?_)
      simp only [bsKernel, splitKernel, hRD p h.1, indicator_of_mem h.2]
    · rw [restrKernel_of_notMem _ h, norm_zero]
      exact splitKernel_nonneg _ _ _ _ _
  · refine (LTFixedRank.norm_kernelOp_le hSm hKB).trans (le_of_eq ?_)
    rw [Real.coe_sqrt, NNReal.coe_mul, Real.coe_toNNReal _ hA0, Real.coe_toNNReal _ hB0]

/-- The second half of the test near a core. Let `y` lie within `d` of a centre `c`. If `R ≤ η`
a.e. within `L + d` of `c`, `R ≤ Z`, `κL ≥ 1` and unit disks carry `Z`-mass at most `M`, then
`∫ R(x) (e^{κ|x-y|/4} G_κ(x - y))² dx ≤ η C' κ^{-2} + 4 e^{-κL} C (1/(2κ) + 1)² M`. -/
theorem lintegral_mul_weightKernel_le {Z R : Plane → ℝ} (hZ : Measurable Z) (hZ0 : ∀ p, 0 ≤ Z p)
    (hRZ : ∀ p, R p ≤ Z p) {κ M η L d C₂ : ℝ} (hκ : 0 < κ) (hκL : 1 ≤ κ * L) (hM0 : 0 ≤ M)
    (hM : ∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (Z z) ≤ ENNReal.ofReal M) (hη : 0 ≤ η)
    (hC₂ : 0 ≤ C₂)
    (hW : Integrable (weightKernel κ) ∧ ∫ v : Plane, weightKernel κ v ≤ C₂ * (κ ^ 2)⁻¹)
    {c q : Plane} (hq : dist q c < d) (hsmall : ∀ᵐ p, dist p c < L + d → R p ≤ η) :
    ∫⁻ p, ENNReal.ofReal (R p * weightKernel κ (p - q)) ≤
      ENNReal.ofReal (η * C₂ * (κ ^ 2)⁻¹ + 4 * Real.exp (-(κ * L)) *
        (Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi *
          (1 / (2 * κ) + 1) ^ 2 * M)) := by
  have hI0 : 0 ≤ ∫ v : Plane, Real.exp (-‖v‖ / 4) := integral_nonneg fun v => (Real.exp_pos _).le
  have hpt : ∀ᵐ p, ENNReal.ofReal (R p * weightKernel κ (p - q)) ≤
      ENNReal.ofReal η * ENNReal.ofReal (weightKernel κ (p - q)) +
        ENNReal.ofReal (4 * Real.exp (-(κ * L))) *
          (ENNReal.ofReal (Real.exp (-(2 * κ * ‖q - p‖) / 4)) * ENNReal.ofReal (Z p)) := by
    filter_upwards [hsmall] with p hp
    by_cases hnear : dist p c < L + d
    · calc ENNReal.ofReal (R p * weightKernel κ (p - q))
          ≤ ENNReal.ofReal (η * weightKernel κ (p - q)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hp hnear) (weightKernel_nonneg _ _))
        _ = ENNReal.ofReal η * ENNReal.ofReal (weightKernel κ (p - q)) := ENNReal.ofReal_mul hη
        _ ≤ _ := le_self_add
    · have hfar : L ≤ ‖p - q‖ := by
        rw [← dist_eq_norm]
        have h1 := dist_triangle p q c
        rw [not_lt] at hnear
        linarith
      have hWle := weightKernel_le_of_le hκ hκL hfar
      calc ENNReal.ofReal (R p * weightKernel κ (p - q))
          ≤ ENNReal.ofReal (Z p * (4 * Real.exp (-(κ * L)) *
              Real.exp (-(2 * κ * ‖p - q‖) / 4))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul (hRZ p) hWle (weightKernel_nonneg _ _) (hZ0 p))
        _ = ENNReal.ofReal (4 * Real.exp (-(κ * L))) *
              (ENNReal.ofReal (Real.exp (-(2 * κ * ‖q - p‖) / 4)) * ENNReal.ofReal (Z p)) := by
            rw [norm_sub_rev, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ ≤ _ := le_add_self
  have hWm : Measurable fun p => ENNReal.ofReal η * ENNReal.ofReal (weightKernel κ (p - q)) :=
    ((measurable_weightKernel κ).comp (measurable_id.sub_const q)).ennreal_ofReal.const_mul _
  calc ∫⁻ p, ENNReal.ofReal (R p * weightKernel κ (p - q))
      ≤ ∫⁻ p, (ENNReal.ofReal η * ENNReal.ofReal (weightKernel κ (p - q)) +
          ENNReal.ofReal (4 * Real.exp (-(κ * L))) *
            (ENNReal.ofReal (Real.exp (-(2 * κ * ‖q - p‖) / 4)) * ENNReal.ofReal (Z p))) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal η * (∫⁻ p, ENNReal.ofReal (weightKernel κ (p - q))) +
          ENNReal.ofReal (4 * Real.exp (-(κ * L))) *
            ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * κ * ‖q - p‖) / 4)) * ENNReal.ofReal (Z p) := by
        rw [lintegral_add_left hWm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal η * ENNReal.ofReal (C₂ * (κ ^ 2)⁻¹) +
          ENNReal.ofReal (4 * Real.exp (-(κ * L))) *
            ENNReal.ofReal (Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi *
              (1 / (2 * κ) + 1) ^ 2 * M) := by
        gcongr
        · rw [lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (weightKernel κ v)) q,
            ← ofReal_integral_eq_lintegral_ofReal hW.1 (ae_of_all _ (weightKernel_nonneg κ))]
          exact ENNReal.ofReal_le_ofReal hW.2
        · exact lintegral_exp_mul_le_of_unit_mass (by positivity) hZ hM0 hM q
    _ = _ := by
        have h1 : 0 ≤ C₂ * (κ ^ 2)⁻¹ := mul_nonneg hC₂ (by positivity)
        have h2 : 0 ≤ Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi *
            (1 / (2 * κ) + 1) ^ 2 * M := mul_nonneg (by positivity) hM0
        have h4 : 0 ≤ 4 * Real.exp (-(κ * L)) := by positivity
        rw [← ENNReal.ofReal_mul hη, ← ENNReal.ofReal_mul h4,
          ← ENNReal.ofReal_add (mul_nonneg hη h1) (mul_nonneg h4 h2)]
        congr 1
        ring

/-! ### The core region and the strip -/

variable {m : ℕ}

theorem mem_coreRegion_iff {g b : ℝ} {x : Fin m → Plane} {p : Plane} :
    p ∈ coreRegion g b x ↔ ∃ i, p ∈ ball (x i) (Disks.coreRad b g) := by
  simp [coreRegion, Point.coreSet]

/-- Off the core disks the diffuse remainder is `Z`. -/
theorem diffuse_eq_of_notMem {g b : ℝ} (Z : Plane → ℝ) {x : Fin m → Plane} {p : Plane}
    (hp : p ∉ coreRegion g b x) : Disks.diffuse Z x (Disks.coreRad b g) p = Z p := by
  rw [Disks.diffuse_apply, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
  rw [Disks.core_apply]
  exact indicator_of_notMem (fun h => hp (mem_coreRegion_iff.2 ⟨i, h⟩)) Z

/-- `Re e^z > e^{-27T}/2` for `Re z > -27T` and `|Im z| < 1`. -/
theorem exp_neg_div_two_lt_re_exp {T : ℝ} {z : ℂ} (hz : -(27 * T) < z.re) (hzi : |z.im| < 1) :
    Real.exp (-(27 * T)) / 2 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  have hcos : 1 / 2 < Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have h2 : z.im ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z.im).2 hzi
    linarith
  have h := mul_lt_mul'' (Real.exp_lt_exp.2 hz) hcos (Real.exp_pos _).le (by norm_num)
  linarith

/-- **The coupling bound**: for disjoint core disks, `‖1_{Dᶜ} B_Z(k) 1_D‖ ≤ √(AB)` with
`A = C₁ (1/(2κ) + 1)² M` and `B = η C₂ κ^{-2} + 4 e^{-κL} A`, `κ = Re k`. Here `M` bounds the
`Z`-mass of unit disks, and `R ≤ η` a.e. within `L + d` of every centre. -/
theorem exists_norm_diffuseCoupling_le : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {g b : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane} {k : ℂ} {M η L : ℝ},
      0 < g → IsPot g Z → (∀ i j, i ≠ j → 2 * Disks.coreRad b g ≤ dist (x i) (x j)) →
      0 < k.re → 0 ≤ M → (∀ y, ∫ z in ball y 1, Z z ≤ M) → 0 ≤ η →
      (∀ i, ∀ᵐ p, dist p (x i) < L + Disks.coreRad b g →
        Disks.diffuse Z x (Disks.coreRad b g) p ≤ η) →
      1 ≤ k.re * L →
      ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L bsC Z k ∘L
          restrC (coreRegion g b x) (measurableSet_coreRegion g b x)‖ ≤
        Real.sqrt (C₁ * (1 / (2 * k.re) + 1) ^ 2 * M *
          (η * C₂ * (k.re ^ 2)⁻¹ +
            4 * Real.exp (-(k.re * L)) * (C₁ * (1 / (2 * k.re) + 1) ^ 2 * M))) := by
  obtain ⟨C₂, hC₂, hW⟩ := exists_integral_weightKernel_le
  have hI0 : 0 ≤ ∫ v : Plane, Real.exp (-‖v‖ / 4) := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi, C₂, by positivity,
    hC₂.le, ?_⟩
  intro g b Z m x k M η L hg hZ hdisj hk hM0 hM hη hsmall hkL
  have hMl : ∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (Z z) ≤ ENNReal.ofReal M := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_ball_of_memLp (by linarith) hZ.memLp y 1)
      (Eventually.of_forall fun z => hZ.nonneg z)]
    exact ENNReal.ofReal_le_ofReal (hM y)
  have hA0 : 0 ≤ Real.exp (1 / 4) * (∫ v : Plane, Real.exp (-‖v‖ / 4)) / Real.pi *
      (1 / (2 * k.re) + 1) ^ 2 * M := mul_nonneg (by positivity) hM0
  refine norm_restrC_compl_bsC_restrC_le hg hZ (measurableSet_coreRegion g b x)
    (Disks.isPot_diffuse hZ hdisj).measurable (Disks.diffuse_nonneg hZ.nonneg hdisj)
    (fun p hp => diffuse_eq_of_notMem Z hp) hk hA0 ?_ ?_ ?_
  · exact add_nonneg (mul_nonneg (mul_nonneg hη hC₂.le) (by positivity))
      (mul_nonneg (by positivity) hA0)
  · intro p
    refine (lintegral_mono fun q => ?_).trans
      (lintegral_exp_mul_le_of_unit_mass (by positivity : 0 < 2 * k.re) hZ.measurable hM0 hMl p)
    gcongr
    exact indicator_le_self' (fun q _ => hZ.nonneg q) q
  · intro q hq
    obtain ⟨i, hi⟩ := mem_coreRegion_iff.1 hq
    exact lintegral_mul_weightKernel_le hZ.measurable hZ.nonneg (Disks.diffuse_le hZ.nonneg x _)
      hk hkL hM0 hMl hη hC₂.le (hW k.re hk) (mem_ball.1 hi) (hsmall i)

/-- `e^{-30T} ≤ e^{-27T}/2` for `T ≥ 1`. -/
theorem exp_neg_thirty_le {T : ℝ} (hT : 1 ≤ T) : Real.exp (-30 * T) ≤ Real.exp (-(27 * T)) / 2 := by
  have h : 2 ≤ Real.exp (3 * T) := by linarith [Real.add_one_le_exp (3 * T)]
  have he : Real.exp (-30 * T) * Real.exp (3 * T) = Real.exp (-(27 * T)) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-30 * T)]

/-- The size of the coupling bound. With `κ ≥ e^{-30T}`, `κL ≥ 2/g`, `M = C_d g` and
`K e^{120T} e^{-1/g} ≤ 1` for `K = C₁ C_d (C₂ + 4 C₁ C_d)`, the bound `√(AB)` with
`A = C₁ (1/(2κ) + 1)² M` and `B = e^{-2/g} C₂ κ^{-2} + 4 e^{-κL} A` is at most `e^{-1/(2g)}`:
`A ≤ C₁ C_d e^{60T}` and `B ≤ e^{-2/g} e^{60T} (C₂ + 4 C₁ C_d)`. -/
theorem sqrt_coupling_le {C₁ C₂ Cd g T κ L : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCd : 0 ≤ Cd)
    (hg : 0 < g) (hg1 : g ≤ 1) (hT : 1 ≤ T) (hκ : Real.exp (-30 * T) ≤ κ) (hκL : 2 / g ≤ κ * L)
    (h120 : C₁ * Cd * (C₂ + 4 * (C₁ * Cd)) * Real.exp (120 * T) * Real.exp (-(1 / g)) ≤ 1) :
    Real.sqrt (C₁ * (1 / (2 * κ) + 1) ^ 2 * (Cd * g) *
      (Real.exp (-2 / g) * C₂ * (κ ^ 2)⁻¹ +
        4 * Real.exp (-(κ * L)) * (C₁ * (1 / (2 * κ) + 1) ^ 2 * (Cd * g)))) ≤
      Real.exp (-(1 / 2 / g)) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκ
  have hinvκ : 1 / κ ≤ Real.exp (30 * T) := by
    rw [div_le_iff₀ hκ0]
    calc (1 : ℝ) = Real.exp (30 * T) * Real.exp (-30 * T) := by
          rw [← Real.exp_add, show 30 * T + -30 * T = 0 by ring, Real.exp_zero]
      _ ≤ Real.exp (30 * T) * κ := mul_le_mul_of_nonneg_left hκ (Real.exp_pos _).le
  have hE2 : 2 ≤ Real.exp (30 * T) := by linarith [Real.add_one_le_exp (30 * T)]
  have hexp60 : Real.exp (30 * T) ^ 2 = Real.exp (60 * T) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hQ2 : (1 / (2 * κ) + 1) ^ 2 ≤ Real.exp (60 * T) := by
    have hQ : 1 / (2 * κ) + 1 ≤ Real.exp (30 * T) := by
      have : 1 / (2 * κ) = 1 / κ / 2 := by field_simp
      rw [this]; linarith
    exact (pow_le_pow_left₀ (add_nonneg (div_nonneg zero_le_one (by linarith)) zero_le_one) hQ
      2).trans hexp60.le
  have hκ2 : (κ ^ 2)⁻¹ ≤ Real.exp (60 * T) := by
    rw [← one_div, ← one_div_pow]
    exact (pow_le_pow_left₀ (div_nonneg zero_le_one hκ0.le) hinvκ 2).trans hexp60.le
  have hEL : Real.exp (-(κ * L)) ≤ Real.exp (-2 / g) := by
    apply Real.exp_le_exp.2; rw [neg_div]; linarith
  set A := C₁ * (1 / (2 * κ) + 1) ^ 2 * (Cd * g) with hA_def
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC₁ (sq_nonneg _)) (mul_nonneg hCd hg.le)
  have hA : A ≤ C₁ * Cd * Real.exp (60 * T) := by
    calc A ≤ C₁ * Real.exp (60 * T) * (Cd * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ2 hC₁) (mul_le_mul_of_nonneg_left hg1 hCd)
            (mul_nonneg hCd hg.le) (mul_nonneg hC₁ (Real.exp_pos _).le)
      _ = C₁ * Cd * Real.exp (60 * T) := by ring
  set B := Real.exp (-2 / g) * C₂ * (κ ^ 2)⁻¹ + 4 * Real.exp (-(κ * L)) * A with hB_def
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC₂)
    (inv_nonneg.2 (sq_nonneg _))) (mul_nonneg (by positivity) hA0)
  have hB : B ≤ Real.exp (-2 / g) * Real.exp (60 * T) * (C₂ + 4 * (C₁ * Cd)) := by
    calc B ≤ Real.exp (-2 / g) * C₂ * Real.exp (60 * T) +
          4 * Real.exp (-2 / g) * (C₁ * Cd * Real.exp (60 * T)) :=
          add_le_add (mul_le_mul_of_nonneg_left hκ2 (mul_nonneg (Real.exp_pos _).le hC₂))
            (mul_le_mul (mul_le_mul_of_nonneg_left hEL (by norm_num)) hA hA0 (by positivity))
      _ = _ := by ring
  have he2 : Real.exp (-2 / g) = Real.exp (-(1 / g)) * Real.exp (-(1 / g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he120 : Real.exp (60 * T) * Real.exp (60 * T) = Real.exp (120 * T) := by
    rw [← Real.exp_add]; ring_nf
  have hAB : A * B ≤ Real.exp (-(1 / g)) := by
    calc A * B ≤ (C₁ * Cd * Real.exp (60 * T)) *
          (Real.exp (-2 / g) * Real.exp (60 * T) * (C₂ + 4 * (C₁ * Cd))) :=
          mul_le_mul hA hB hB0 (mul_nonneg (mul_nonneg hC₁ hCd) (Real.exp_pos _).le)
      _ = (C₁ * Cd * (C₂ + 4 * (C₁ * Cd)) * Real.exp (120 * T) * Real.exp (-(1 / g))) *
          Real.exp (-(1 / g)) := by rw [he2, ← he120]; ring
      _ ≤ 1 * Real.exp (-(1 / g)) := mul_le_mul_of_nonneg_right h120 (Real.exp_pos _).le
      _ = Real.exp (-(1 / g)) := one_mul _
  calc Real.sqrt (A * B) ≤ Real.sqrt (Real.exp (-(1 / 2 / g)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [sq, ← Real.exp_add]
        convert hAB using 2
        ring
    _ = Real.exp (-(1 / 2 / g)) := Real.sqrt_sq (Real.exp_pos _).le

end Schur

end LTSmallExp.Local
