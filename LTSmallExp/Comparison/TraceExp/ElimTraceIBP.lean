import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 10: weak derivatives and integration by parts on `L²(ℝ²; ℂ)`

(paper, lines 1621–1632, 1647, 1661.) The calculus behind the Leibniz rule
`(−Δ + s)(ψu) = ψ(−Δ + s)u − 2∇ψ·∇u − (Δψ)u` for the free resolvent and `C²` cutoffs `ψ`
(`TraceExp/ElimTraceLeibniz.lean`). The Fourier transform is that of Mathlib,
`f̂(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`, so that `(∂_k f)^ = 2πiξ_k f̂`.

* *Partial derivatives.* `partialR ψ j = ∂_jψ` and `laplR ψ = Δψ` for `ψ : ℝ² → ℝ`, with
  `|∂_jψ| ≤ ‖Dψ‖`, `‖D(∂_kψ)‖ ≤ ‖D²ψ‖` and `|Δψ| ≤ 2‖D²ψ‖`.
* *Fourier side.* For `Re s > 0`, `G(s)`, `∂_kG(s)` and `∂_k∂_kG(s)` (`freeHessC`) are the
  multipliers `g_s = (4π²|ξ|² + s)⁻¹`, `2πiξ_k g_s` and `(2πiξ_k)² g_s`, and
  `Σ_k ∂_k∂_kG(s) = s G(s) − 1`.
* *Weak derivatives.* `HasWeakDeriv k Y Z` (`Z = ∂_kY`) means `Ẑ = 2πiξ_k Ŷ`; equivalently
  `⟪∂_kφ, Y⟫ = −⟪φ, Z⟫` for all Schwartz functions `φ` (`hasWeakDeriv_iff`). Weak derivatives are
  unique and linear, satisfy integration by parts `⟪∂_kA, A'⟫ = −⟪A, ∂_kA'⟫`
  (`HasWeakDeriv.inner_eq_neg`), and agree with the gradient on `H¹` (`hasWeakDeriv_H1`);
  `∂_kG(s)f` and `∂_k∂_kG(s)f` are the weak derivatives of `G(s)f` and `∂_kG(s)f`. Conversely,
  if `Y` has weak derivatives `Z_k` with weak derivatives `W_k` (`Y ∈ H²`), then
  `G(s)(sY − Σ_k W_k) = Y` and `∂_jG(s)(sY − Σ_k W_k) = Z_j`.
* *Leibniz rule.* For real `m ∈ C¹` with `m` and `∇m` bounded, `∂_k(mA) = m ∂_kA + ∂_km A`
  (`HasWeakDeriv.mul_ofReal`). For `C²` cutoffs `ψ` with bounded derivatives this gives
  `∂_k(ψ G(s)f) = ψ ∂_kG(s)f + ∂_kψ G(s)f` and
  `∂_k(ψ ∂_kG(s)f + ∂_kψ G(s)f) = ψ ∂_k∂_kG(s)f + 2∂_kψ ∂_kG(s)f + ∂_k∂_kψ G(s)f`
  (`hasWeakDeriv_mul_freeResC`, `hasWeakDeriv_mul_freeGradC`).
-/

open MeasureTheory FourierTransform SchwartzMap Set
open scoped InnerProductSpace ComplexConjugate Real LineDeriv

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-! ### Partial derivatives of real functions -/

/-- The partial derivative `∂_jψ(y) = Dψ(y) e_j`. -/
def partialR (ψ : Plane → ℝ) (j : Fin 2) (y : Plane) : ℝ :=
  fderiv ℝ ψ y (EuclideanSpace.single j 1)

/-- The Laplacian `Δψ = Σ_j ∂_j∂_jψ`. -/
def laplR (ψ : Plane → ℝ) (y : Plane) : ℝ :=
  ∑ j : Fin 2, partialR (partialR ψ j) j y

theorem norm_single_one (j : Fin 2) : ‖(EuclideanSpace.single j (1 : ℝ) : Plane)‖ = 1 := by
  simp

theorem abs_partialR_le (ψ : Plane → ℝ) (j : Fin 2) (y : Plane) :
    |partialR ψ j y| ≤ ‖fderiv ℝ ψ y‖ := by
  have := (fderiv ℝ ψ y).le_opNorm (EuclideanSpace.single j 1)
  rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
  exact this

theorem contDiff_partialR {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (j : Fin 2) :
    ContDiff ℝ 1 (partialR ψ j) :=
  (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem fderiv_partialR_apply {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (k : Fin 2) (y w : Plane) :
    fderiv ℝ (partialR ψ k) y w = iteratedFDeriv ℝ 2 ψ y ![w, EuclideanSpace.single k 1] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  rw [iteratedFDeriv_two_apply]
  have h : partialR ψ k = fun y => fderiv ℝ ψ y (EuclideanSpace.single k 1) := rfl
  rw [h, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem norm_fderiv_partialR_le {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (k : Fin 2) (y : Plane) :
    ‖fderiv ℝ (partialR ψ k) y‖ ≤ ‖iteratedFDeriv ℝ 2 ψ y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [fderiv_partialR_apply hψ k y w]
  refine ((iteratedFDeriv ℝ 2 ψ y).le_opNorm _).trans (le_of_eq ?_)
  simp [Fin.prod_univ_two]

theorem abs_partialR_partialR_le {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (j k : Fin 2)
    (y : Plane) : |partialR (partialR ψ k) j y| ≤ ‖iteratedFDeriv ℝ 2 ψ y‖ :=
  (abs_partialR_le _ j y).trans (norm_fderiv_partialR_le hψ k y)

theorem abs_laplR_le {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : Plane) :
    |laplR ψ y| ≤ 2 * ‖iteratedFDeriv ℝ 2 ψ y‖ := by
  unfold laplR
  rw [Fin.sum_univ_two]
  have h0 := abs_partialR_partialR_le hψ 0 0 y
  have h1 := abs_partialR_partialR_le hψ 1 1 y
  have := abs_add_le (partialR (partialR ψ 0) 0 y) (partialR (partialR ψ 1) 1 y)
  linarith

theorem continuous_partialR {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin 2) :
    Continuous (partialR ψ j) :=
  (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### Multipliers -/

theorem measurable_ofReal_comp {m : Plane → ℝ} (hm : Continuous m) :
    Measurable fun y => (m y : ℂ) :=
  (Complex.continuous_ofReal.comp hm).measurable

theorem norm_ofReal_comp_le {m : Plane → ℝ} {M : ℝ} (hmb : ∀ y, |m y| ≤ M) (y : Plane) :
    ‖(m y : ℂ)‖ ≤ M := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hmb y

theorem fourierC_fourierInvC (f : L2C) : fourierC (fourierInvC f) = f :=
  (Lp.fourierTransformₗᵢ Plane ℂ).apply_symm_apply f

theorem fourierC_injective : Function.Injective fourierC :=
  (Lp.fourierTransformₗᵢ Plane ℂ).injective

theorem inner_fourierC (f g : L2C) : ⟪fourierC f, fourierC g⟫_ℂ = ⟪f, g⟫_ℂ :=
  Lp.inner_fourier_eq f g

theorem fourierC_toLp (φ : 𝓢(Plane, ℂ)) : fourierC (φ.toLp 2 volume) = (𝓕 φ).toLp 2 :=
  SchwartzMap.toLp_fourier_eq φ

/-- `𝓕 (𝓕⁻¹ (m f̂)) = m f̂` for a bounded measurable multiplier. -/
theorem coeFn_fourierC_mult {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (f : L2C) :
    (fourierC (fourierInvC (mulL2C m (fourierC f))) : Plane → ℂ) =ᵐ[volume]
      fun ξ => m ξ * fourierC f ξ := by
  rw [fourierC_fourierInvC]
  exact coeFn_mulL2C hm hb _

/-- The denominator `4π²|ξ|² + s`. -/
def freeDenom (s : ℂ) (ξ : Plane) : ℂ := ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + s

theorem re_freeDenom (s : ℂ) (ξ : Plane) :
    (freeDenom s ξ).re = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + s.re := by
  rw [freeDenom, Complex.add_re, Complex.ofReal_re]

theorem re_le_norm_freeDenom (s : ℂ) (ξ : Plane) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + s.re ≤ ‖freeDenom s ξ‖ := by
  rw [← re_freeDenom]
  exact Complex.re_le_norm _

theorem freeDenom_ne_zero {s : ℂ} (hs : 0 < s.re) (ξ : Plane) : freeDenom s ξ ≠ 0 := by
  intro h
  have := re_freeDenom s ξ
  rw [h, Complex.zero_re] at this
  nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos, sq_nonneg Real.pi]

theorem freeSymbol_eq (s : ℂ) (ξ : Plane) : freeSymbol s ξ = (freeDenom s ξ)⁻¹ := rfl

theorem freeSymbol_mul_freeDenom {s : ℂ} (hs : 0 < s.re) (ξ : Plane) :
    freeSymbol s ξ * freeDenom s ξ = 1 :=
  inv_mul_cancel₀ (freeDenom_ne_zero hs ξ)

theorem continuous_freeDenom (s : ℂ) : Continuous (freeDenom s) := by
  unfold freeDenom
  fun_prop

theorem continuous_freeSymbol {s : ℂ} (hs : 0 < s.re) : Continuous (freeSymbol s) :=
  (continuous_freeDenom s).inv₀ (freeDenom_ne_zero hs)

theorem norm_freeSymbol_le {s : ℂ} (hs : 0 < s.re) (ξ : Plane) : ‖freeSymbol s ξ‖ ≤ 1 / s.re := by
  rw [freeSymbol_eq, norm_inv, one_div]
  refine inv_anti₀ hs ((le_add_of_nonneg_left (by positivity)).trans (re_le_norm_freeDenom s ξ))

/-- The symbol `2πiξ_k` of `∂_k`. -/
def derivSym (k : Fin 2) (ξ : Plane) : ℂ := 2 * π * Complex.I * (ξ k : ℂ)

theorem continuous_derivSym (k : Fin 2) : Continuous (derivSym k) := by
  unfold derivSym
  have : Continuous fun ξ : Plane => ξ k := (EuclideanSpace.proj k).continuous
  fun_prop

theorem norm_derivSym (k : Fin 2) (ξ : Plane) : ‖derivSym k ξ‖ = 2 * π * |ξ k| := by
  simp [derivSym, abs_of_pos Real.pi_pos]

theorem norm_derivSym_le (k : Fin 2) (ξ : Plane) : ‖derivSym k ξ‖ ≤ 2 * π * ‖ξ‖ := by
  rw [norm_derivSym]
  have : |ξ k| ≤ ‖ξ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k
  have := Real.pi_pos
  nlinarith

theorem sum_derivSym_sq (ξ : Plane) : ∑ k : Fin 2, derivSym k ξ ^ 2 =
    -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h := EuclideanSpace.norm_sq_eq ξ
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [derivSym, mul_pow, Complex.I_sq, h]
  push_cast
  simp only [Fin.sum_univ_two]
  ring

theorem freeGradC_symbol_eq (k : Fin 2) (s : ℂ) :
    (fun ξ : Plane => ((2 * Real.pi * ξ k : ℝ) : ℂ) * Complex.I * freeSymbol s ξ) =
      fun ξ => derivSym k ξ * freeSymbol s ξ := by
  ext ξ
  simp only [derivSym]
  push_cast
  ring

/-- `2πr / (4π²r² + a) ≤ 1 + 1/a`. -/
theorem deriv_bound_aux {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    2 * π * r ≤ (1 + 1 / a) * (4 * Real.pi ^ 2 * r ^ 2 + a) := by
  have hπ := Real.pi_pos
  set t := 2 * π * r with ht
  have ht0 : 0 ≤ t := by positivity
  have hsq : 4 * Real.pi ^ 2 * r ^ 2 = t ^ 2 := by rw [ht]; ring
  rw [hsq]
  have h1 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : (1 + 1 / a) * (t ^ 2 + a) = t ^ 2 + a + t ^ 2 / a + 1 := by
    field_simp
    ring
  rw [h2]
  have : 0 ≤ t ^ 2 / a := by positivity
  nlinarith

theorem norm_derivSym_mul_freeSymbol_le {s : ℂ} (hs : 0 < s.re) (k : Fin 2) (ξ : Plane) :
    ‖derivSym k ξ * freeSymbol s ξ‖ ≤ 1 + 1 / s.re := by
  rw [norm_mul, freeSymbol_eq, norm_inv]
  have hD := re_le_norm_freeDenom s ξ
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + s.re := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (hpos.trans_le hD)]
  calc ‖derivSym k ξ‖ ≤ 2 * π * ‖ξ‖ := norm_derivSym_le k ξ
    _ ≤ (1 + 1 / s.re) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + s.re) := deriv_bound_aux hs (norm_nonneg _)
    _ ≤ (1 + 1 / s.re) * ‖freeDenom s ξ‖ := by gcongr

theorem norm_derivSym_sq_mul_freeSymbol_le {s : ℂ} (hs : 0 < s.re) (k : Fin 2) (ξ : Plane) :
    ‖derivSym k ξ ^ 2 * freeSymbol s ξ‖ ≤ 1 := by
  rw [norm_mul, norm_pow, freeSymbol_eq, norm_inv]
  have hD := re_le_norm_freeDenom s ξ
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + s.re := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (hpos.trans_le hD), one_mul]
  have h1 := norm_derivSym_le k ξ
  have h2 : ‖derivSym k ξ‖ ^ 2 ≤ (2 * π * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

/-! ### The free resolvent and its derivatives as Fourier multipliers -/

variable {s : ℂ}

theorem measurable_freeSymbol (hs : 0 < s.re) : Measurable (freeSymbol s) :=
  (continuous_freeSymbol hs).measurable

theorem fourier_freeResC (hs : 0 < s.re) (f : L2C) :
    (fourierC (freeResC s f) : Plane → ℂ) =ᵐ[volume] fun ξ => freeSymbol s ξ * fourierC f ξ :=
  coeFn_fourierC_mult (measurable_freeSymbol hs) (norm_freeSymbol_le hs) f

theorem fourier_freeGradC (hs : 0 < s.re) (k : Fin 2) (f : L2C) :
    (fourierC (freeGradC k s f) : Plane → ℂ) =ᵐ[volume]
      fun ξ => derivSym k ξ * (freeSymbol s ξ * fourierC f ξ) := by
  have h := coeFn_fourierC_mult (m := fun ξ => derivSym k ξ * freeSymbol s ξ)
    ((continuous_derivSym k).mul (continuous_freeSymbol hs)).measurable
    (norm_derivSym_mul_freeSymbol_le hs k) f
  change (fourierC (fourierInvC (mulL2C _ (fourierC f))) : Plane → ℂ) =ᵐ[volume] _
  rw [freeGradC_symbol_eq]
  filter_upwards [h] with ξ hξ
  rw [hξ, mul_assoc]

/-- `∂_k ∂_k G(s)`, the Fourier multiplier `(2πiξ_k)² (4π²|ξ|² + s)⁻¹`. -/
def freeHessC (k : Fin 2) (s : ℂ) : L2C →L[ℂ] L2C :=
  fourierInvC ∘L mulL2C (fun ξ => derivSym k ξ ^ 2 * freeSymbol s ξ) ∘L fourierC

theorem fourier_freeHessC (hs : 0 < s.re) (k : Fin 2) (f : L2C) :
    (fourierC (freeHessC k s f) : Plane → ℂ) =ᵐ[volume]
      fun ξ => derivSym k ξ * (derivSym k ξ * (freeSymbol s ξ * fourierC f ξ)) := by
  have h := coeFn_fourierC_mult (m := fun ξ => derivSym k ξ ^ 2 * freeSymbol s ξ)
    (((continuous_derivSym k).pow 2).mul (continuous_freeSymbol hs)).measurable
    (norm_derivSym_sq_mul_freeSymbol_le hs k) f
  change (fourierC (fourierInvC (mulL2C _ (fourierC f))) : Plane → ℂ) =ᵐ[volume] _
  filter_upwards [h] with ξ hξ
  rw [hξ]
  ring

/-- `Σ_k ∂_k ∂_k G(s) = s G(s) − 1`, i.e. `Δ G(s) f = s G(s) f − f`. -/
theorem sum_freeHessC (hs : 0 < s.re) (f : L2C) :
    ∑ k : Fin 2, freeHessC k s f = s • freeResC s f - f := by
  apply fourierC_injective
  apply Lp.ext
  rw [map_sum, map_sub, map_smul, Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_add (fourierC (freeHessC 0 s f)) (fourierC (freeHessC 1 s f)),
    Lp.coeFn_sub (s • fourierC (freeResC s f)) (fourierC f),
    Lp.coeFn_smul s (fourierC (freeResC s f)), fourier_freeHessC hs 0 f,
    fourier_freeHessC hs 1 f, fourier_freeResC hs f] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, smul_eq_mul]
  have hsum := sum_derivSym_sq ξ
  rw [Fin.sum_univ_two] at hsum
  have hm := freeSymbol_mul_freeDenom hs ξ
  simp only [freeDenom] at hm
  linear_combination (fourierC f ξ) * freeSymbol s ξ * hsum - (fourierC f ξ) * hm

/-! ### Weak derivatives on the Fourier side -/

theorem inner_single_eq (ξ : Plane) (k : Fin 2) :
    inner ℝ ξ (EuclideanSpace.single k (1 : ℝ)) = ξ k := by
  rw [EuclideanSpace.inner_single_right]
  simp

theorem conj_derivSym (k : Fin 2) (ξ : Plane) : conj (derivSym k ξ) = -derivSym k ξ := by
  simp only [derivSym, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- `(∂_k φ)^ = 2πiξ_k φ̂` for a Schwartz function `φ`, in `L²`. -/
theorem fourier_toLp_lineDeriv (φ : 𝓢(Plane, ℂ)) (k : Fin 2) :
    (fourierC ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume) : Plane → ℂ) =ᵐ[volume]
      fun ξ => derivSym k ξ * (fourierC (φ.toLp 2 volume) : Plane → ℂ) ξ := by
  rw [fourierC_toLp, fourierC_toLp, fourier_lineDerivOp_eq]
  filter_upwards [((2 * π * Complex.I) • smulLeftCLM ℂ
      (fun ξ : Plane => inner ℝ ξ (EuclideanSpace.single k (1 : ℝ))) (𝓕 φ)).coeFn_toLp 2 volume,
    (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2
  have hT : Function.HasTemperateGrowth
      (fun ξ : Plane => inner ℝ ξ (EuclideanSpace.single k (1 : ℝ))) :=
    ((innerSL ℝ).flip (EuclideanSpace.single k (1 : ℝ))).hasTemperateGrowth
  rw [h1, h2, smul_apply, smulLeftCLM_apply_apply hT, inner_single_eq]
  simp only [derivSym, smul_eq_mul, Complex.real_smul]
  ring

/-- **Weak derivatives are Fourier derivatives.** If `⟪∂_k φ, Y⟫ = −⟪φ, Z⟫` for every Schwartz
function `φ`, then `Ẑ = 2πiξ_k Ŷ`. -/
private theorem fourier_eq_of_weak {Y Z : L2C} {k : Fin 2}
    (h : ∀ φ : 𝓢(Plane, ℂ),
      ⟪(∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume, Y⟫_ℂ = -⟪φ.toLp 2 volume, Z⟫_ℂ) :
    (fourierC Z : Plane → ℂ) =ᵐ[volume] fun ξ => derivSym k ξ * fourierC Y ξ := by
  have hloc : LocallyIntegrable
      (fun ξ => (fourierC Z : Plane → ℂ) ξ - derivSym k ξ * fourierC Y ξ) volume := by
    have h1 : LocallyIntegrable (fourierC Z : Plane → ℂ) volume :=
      (Lp.memLp _).locallyIntegrable (by norm_num)
    have h2 : LocallyIntegrable (fun ξ => derivSym k ξ • (fourierC Y : Plane → ℂ) ξ) volume :=
      ((Lp.memLp (fourierC Y)).locallyIntegrable (by norm_num)).continuous_smul
        (continuous_derivSym k)
    exact h1.sub h2
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [key] with ξ hξ
    exact sub_eq_zero.1 hξ
  intro g hg hgc
  set θ : 𝓢(Plane, ℂ) := (hgc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg) with hθdef
  have hθ : ∀ ξ, θ ξ = (g ξ : ℂ) := fun ξ => rfl
  set φ : 𝓢(Plane, ℂ) := 𝓕⁻ θ
  have hφ : 𝓕 φ = θ := fourier_fourierInv_eq θ
  have hA : fourierC (φ.toLp 2 volume) = θ.toLp 2 := by
    rw [fourierC_toLp, hφ]
  have hB := fourier_toLp_lineDeriv φ k
  rw [hA] at hB
  have hh : ⟪fourierC ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume), fourierC Y⟫_ℂ =
      -⟪fourierC (φ.toLp 2 volume), fourierC Z⟫_ℂ := by
    rw [inner_fourierC, inner_fourierC]
    exact h φ
  rw [L2.inner_def, L2.inner_def] at hh
  have i1 := L2.integrable_inner (𝕜 := ℂ)
    (fourierC ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume)) (fourierC Y)
  have i2 := L2.integrable_inner (𝕜 := ℂ) (fourierC (φ.toLp 2 volume)) (fourierC Z)
  have hsum := integral_add i1 i2
  rw [hh, neg_add_cancel] at hsum
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [hB, θ.coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, hA, h2, hθ, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_derivSym,
    Complex.conj_ofReal, Complex.real_smul]
  ring


/-! ### Weak derivatives -/

/-- `Z = ∂_kY` weakly: `Ẑ(ξ) = 2πiξ_k Ŷ(ξ)` for almost every `ξ`. -/
def HasWeakDeriv (k : Fin 2) (Y Z : L2C) : Prop :=
  (fourierC Z : Plane → ℂ) =ᵐ[volume] fun ξ => derivSym k ξ * fourierC Y ξ

/-- Weak derivatives are tested against Schwartz functions. -/
theorem hasWeakDeriv_iff {k : Fin 2} {Y Z : L2C} :
    HasWeakDeriv k Y Z ↔ ∀ φ : 𝓢(Plane, ℂ),
      ⟪(∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume, Y⟫_ℂ = -⟪φ.toLp 2 volume, Z⟫_ℂ := by
  refine ⟨fun h φ => ?_, fourier_eq_of_weak⟩
  have key : ⟪fourierC ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume), fourierC Y⟫_ℂ =
      -⟪fourierC (φ.toLp 2 volume), fourierC Z⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [fourier_toLp_lineDeriv φ k, h] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_derivSym]
    ring
  rw [inner_fourierC, inner_fourierC] at key
  exact key

theorem hasWeakDeriv_zero (k : Fin 2) : HasWeakDeriv k 0 0 := by
  unfold HasWeakDeriv
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ h
  rw [h, Pi.zero_apply, mul_zero]

namespace HasWeakDeriv

variable {k : Fin 2} {Y Z Y' Z' : L2C}

theorem unique (h : HasWeakDeriv k Y Z) (h' : HasWeakDeriv k Y Z') : Z = Z' := by
  apply fourierC_injective
  apply Lp.ext
  filter_upwards [h, h'] with ξ h1 h2
  rw [h1, h2]

theorem add (h : HasWeakDeriv k Y Z) (h' : HasWeakDeriv k Y' Z') :
    HasWeakDeriv k (Y + Y') (Z + Z') := by
  unfold HasWeakDeriv
  rw [map_add, map_add]
  filter_upwards [h, h', Lp.coeFn_add (fourierC Z) (fourierC Z'),
    Lp.coeFn_add (fourierC Y) (fourierC Y')] with ξ h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2]
  ring

theorem smul (c : ℂ) (h : HasWeakDeriv k Y Z) : HasWeakDeriv k (c • Y) (c • Z) := by
  unfold HasWeakDeriv
  rw [map_smul, map_smul]
  filter_upwards [h, Lp.coeFn_smul c (fourierC Z), Lp.coeFn_smul c (fourierC Y)]
    with ξ h1 h2 h3
  rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
  ring

theorem neg (h : HasWeakDeriv k Y Z) : HasWeakDeriv k (-Y) (-Z) := by
  simpa using h.smul (-1)

theorem sub (h : HasWeakDeriv k Y Z) (h' : HasWeakDeriv k Y' Z') :
    HasWeakDeriv k (Y - Y') (Z - Z') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (t : Finset ι) {Y Z : ι → L2C}
    (h : ∀ i ∈ t, HasWeakDeriv k (Y i) (Z i)) :
    HasWeakDeriv k (∑ i ∈ t, Y i) (∑ i ∈ t, Z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasWeakDeriv_zero k
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Integration by parts: `⟪∂_kY, Y'⟫ = −⟪Y, ∂_kY'⟫`. -/
theorem inner_eq_neg (h : HasWeakDeriv k Y Z) (h' : HasWeakDeriv k Y' Z') :
    ⟪Z, Y'⟫_ℂ = -⟪Y, Z'⟫_ℂ := by
  rw [← inner_fourierC Z, ← inner_fourierC Y, L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_derivSym]
  ring

end HasWeakDeriv

/-- On `H¹`, weak derivatives are the components of the gradient. -/
theorem hasWeakDeriv_H1 (f : LTFixedRank.H1) (i : Fin 2) :
    HasWeakDeriv i (LTFixedRank.complexL2 (LTFixedRank.toL2 f))
      (LTFixedRank.complexL2 (LTFixedRank.gradComp i f)) :=
  LTFixedRank.fourier_gradComp f i

variable {s : ℂ}

/-- `∂_kG(s)f` is the weak derivative of `G(s)f`. -/
theorem hasWeakDeriv_freeResC (hs : 0 < s.re) (k : Fin 2) (f : L2C) :
    HasWeakDeriv k (freeResC s f) (freeGradC k s f) := by
  unfold HasWeakDeriv
  filter_upwards [fourier_freeGradC hs k f, fourier_freeResC hs f] with ξ h1 h2
  rw [h1, h2]

/-- `∂_k∂_kG(s)f` is the weak derivative of `∂_kG(s)f`. -/
theorem hasWeakDeriv_freeGradC (hs : 0 < s.re) (k : Fin 2) (f : L2C) :
    HasWeakDeriv k (freeGradC k s f) (freeHessC k s f) := by
  unfold HasWeakDeriv
  filter_upwards [fourier_freeHessC hs k f, fourier_freeGradC hs k f] with ξ h1 h2
  rw [h1, h2]

theorem fourierC_sub_sum_of_hasWeakDeriv {Y : L2C} {Z W : Fin 2 → L2C}
    (hZ : ∀ k, HasWeakDeriv k Y (Z k)) (hW : ∀ k, HasWeakDeriv k (Z k) (W k)) :
    (fourierC (s • Y - ∑ k, W k) : Plane → ℂ) =ᵐ[volume]
      fun ξ => freeDenom s ξ * fourierC Y ξ := by
  rw [map_sub, map_smul, map_sum, Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_sub (s • fourierC Y) (fourierC (W 0) + fourierC (W 1)),
    Lp.coeFn_smul s (fourierC Y), Lp.coeFn_add (fourierC (W 0)) (fourierC (W 1)),
    hW 0, hW 1, hZ 0, hZ 1] with ξ h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, h6, h7, smul_eq_mul]
  have hsum := sum_derivSym_sq ξ
  rw [Fin.sum_univ_two] at hsum
  simp only [freeDenom]
  linear_combination (-(fourierC Y ξ)) * hsum

/-- If `Y ∈ H²`, with weak derivatives `Z_k` and `∂_kZ_k = W_k`, then `G(s)(−Δ + s)Y = Y`. -/
theorem freeResC_of_hasWeakDeriv (hs : 0 < s.re) {Y : L2C} {Z W : Fin 2 → L2C}
    (hZ : ∀ k, HasWeakDeriv k Y (Z k)) (hW : ∀ k, HasWeakDeriv k (Z k) (W k)) :
    freeResC s (s • Y - ∑ k, W k) = Y := by
  apply fourierC_injective
  apply Lp.ext
  filter_upwards [fourier_freeResC hs (s • Y - ∑ k, W k),
    fourierC_sub_sum_of_hasWeakDeriv hZ hW] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, freeSymbol_mul_freeDenom hs, one_mul]

/-- If `Y ∈ H²`, with weak derivatives `Z_k` and `∂_kZ_k = W_k`, then
`∂_jG(s)(−Δ + s)Y = Z_j`. -/
theorem freeGradC_of_hasWeakDeriv (hs : 0 < s.re) {Y : L2C} {Z W : Fin 2 → L2C}
    (hZ : ∀ k, HasWeakDeriv k Y (Z k)) (hW : ∀ k, HasWeakDeriv k (Z k) (W k)) (j : Fin 2) :
    freeGradC j s (s • Y - ∑ k, W k) = Z j := by
  apply fourierC_injective
  apply Lp.ext
  filter_upwards [fourier_freeGradC hs j (s • Y - ∑ k, W k),
    fourierC_sub_sum_of_hasWeakDeriv hZ hW, hZ j] with ξ h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc (freeSymbol s ξ), freeSymbol_mul_freeDenom hs, one_mul]

/-! ### Multiplication by real `C¹` functions -/

/-- Real bounded multipliers are symmetric. -/
theorem inner_mulL2C_ofReal {m : Plane → ℝ} {M : ℝ} (hm : Measurable m) (hmb : ∀ y, |m y| ≤ M)
    (f g : L2C) :
    ⟪mulL2C (fun y => (m y : ℂ)) f, g⟫_ℂ = ⟪f, mulL2C (fun y => (m y : ℂ)) g⟫_ℂ := by
  have hm' : Measurable fun y => (m y : ℂ) := Complex.measurable_ofReal.comp hm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2C hm' (norm_ofReal_comp_le hmb) f,
    coeFn_mulL2C hm' (norm_ofReal_comp_le hmb) g] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem fderiv_ofReal_mul_apply {m : Plane → ℝ} (hm : Differentiable ℝ m) (φ : 𝓢(Plane, ℂ))
    (y v : Plane) :
    fderiv ℝ (fun x => (m x : ℂ) * φ x) y v =
      (fderiv ℝ m y v : ℂ) * φ y + (m y : ℂ) * fderiv ℝ φ y v := by
  have h1 : HasFDerivAt (fun x => (m x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ m y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (hm y).hasFDerivAt
  have h2 := (φ.differentiableAt (x := y)).hasFDerivAt
  have h3 : HasFDerivAt (fun x => (m x : ℂ) * φ x) _ y := h1.mul h2
  rw [h3.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem fderiv_conj_apply (φ : 𝓢(Plane, ℂ)) (y v : Plane) :
    fderiv ℝ (fun x => conj (φ x)) y v = conj (fderiv ℝ φ y v) := by
  have h : HasFDerivAt (fun x => conj (φ x))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ y)) y :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := φ y)).comp y
      (φ.differentiableAt (x := y)).hasFDerivAt
  rw [h.fderiv]
  rfl

section ProductRule

variable {m : Plane → ℝ} {M M' : ℝ}

theorem norm_partialR_ofReal_le (hmd : ∀ y, ‖fderiv ℝ m y‖ ≤ M') (k : Fin 2) (y : Plane) :
    ‖(partialR m k y : ℂ)‖ ≤ M' := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_partialR_le m k y).trans (hmd y)

/-- Integration by parts for `m φ` against a Schwartz function. -/
theorem integral_conj_lineDeriv_mul (hm : ContDiff ℝ 1 m) (hmb : ∀ y, |m y| ≤ M)
    (hmd : ∀ y, ‖fderiv ℝ m y‖ ≤ M') (k : Fin 2) (φ φ' : 𝓢(Plane, ℂ)) :
    ∫ x, conj ((∂_{EuclideanSpace.single k (1 : ℝ)} φ') x) * ((m x : ℂ) * φ x) =
      -∫ x, conj (φ' x) * ((partialR m k x : ℂ) * φ x +
        (m x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x) := by
  have hmD : Differentiable ℝ m := hm.differentiable one_ne_zero
  have hb1 : ∀ x, ‖((m x : ℂ) * φ x)‖ ≤ M * SchwartzMap.seminorm ℝ 0 0 φ := fun x => by
    rw [norm_mul]
    exact mul_le_mul (norm_ofReal_comp_le hmb x) (φ.norm_le_seminorm ℝ x) (norm_nonneg _)
      ((abs_nonneg _).trans (hmb x))
  have hconj : ∀ ψ : 𝓢(Plane, ℂ), Integrable (fun x => conj (ψ x)) volume := fun ψ =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ψ.integrable
  have hGd : ∀ x, fderiv ℝ (fun x => (m x : ℂ) * φ x) x (EuclideanSpace.single k 1) =
      (partialR m k x : ℂ) * φ x + (m x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x :=
    fun x => fderiv_ofReal_mul_apply hmD φ x _
  have hFd : ∀ x, fderiv ℝ (fun x => conj (φ' x)) x (EuclideanSpace.single k 1) =
      conj ((∂_{EuclideanSpace.single k (1 : ℝ)} φ') x) :=
    fun x => fderiv_conj_apply φ' x _
  have hGm : Continuous fun x => (m x : ℂ) * φ x :=
    (Complex.continuous_ofReal.comp hm.continuous).mul φ.continuous
  have hGdm : Continuous fun x => (partialR m k x : ℂ) * φ x +
      (m x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x :=
    ((Complex.continuous_ofReal.comp (continuous_partialR hm k)).mul φ.continuous).add
      ((Complex.continuous_ofReal.comp hm.continuous).mul
        (∂_{EuclideanSpace.single k (1 : ℝ)} φ).continuous)
  have hb2 : ∀ x, ‖(partialR m k x : ℂ) * φ x +
      (m x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x‖ ≤
      M' * SchwartzMap.seminorm ℝ 0 0 φ +
        M * SchwartzMap.seminorm ℝ 0 0 (∂_{EuclideanSpace.single k (1 : ℝ)} φ) := fun x => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (norm_partialR_ofReal_le hmd k x) (φ.norm_le_seminorm ℝ x)
        (norm_nonneg _) ((norm_nonneg _).trans (norm_partialR_ofReal_le hmd k x))
    · exact mul_le_mul (norm_ofReal_comp_le hmb x)
        ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).norm_le_seminorm ℝ x)
        (norm_nonneg _) ((abs_nonneg _).trans (hmb x))
  have i1 : Integrable (fun x => fderiv ℝ (fun x => conj (φ' x)) x (EuclideanSpace.single k 1) *
      ((m x : ℂ) * φ x)) volume := by
    simp_rw [hFd]
    exact (hconj _).mul_bdd hGm.aestronglyMeasurable (Filter.Eventually.of_forall hb1)
  have i2 : Integrable (fun x => conj (φ' x) *
      fderiv ℝ (fun x => (m x : ℂ) * φ x) x (EuclideanSpace.single k 1)) volume := by
    simp_rw [hGd]
    exact (hconj _).mul_bdd hGdm.aestronglyMeasurable (Filter.Eventually.of_forall hb2)
  have i3 : Integrable (fun x => conj (φ' x) * ((m x : ℂ) * φ x)) volume :=
    (hconj _).mul_bdd hGm.aestronglyMeasurable (Filter.Eventually.of_forall hb1)
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun x _ => (φ'.differentiableAt (x := x)).star)
    (fun x _ => ((Complex.ofRealCLM.differentiableAt.comp x (hmD x)).mul φ.differentiableAt))
  simp_rw [hFd, hGd] at ibp
  exact neg_eq_iff_eq_neg.mp ibp.symm

/-- Integration by parts against Schwartz functions: `⟪∂_kφ', mφ⟫ = −⟪φ', ∂_km φ + m ∂_kφ⟫`. -/
theorem inner_lineDeriv_mul (hm : ContDiff ℝ 1 m) (hmb : ∀ y, |m y| ≤ M)
    (hmd : ∀ y, ‖fderiv ℝ m y‖ ≤ M') (k : Fin 2) (φ φ' : 𝓢(Plane, ℂ)) :
    ⟪(∂_{EuclideanSpace.single k (1 : ℝ)} φ').toLp 2 volume,
        mulL2C (fun y => (m y : ℂ)) (φ.toLp 2 volume)⟫_ℂ =
      -⟪φ'.toLp 2 volume, mulL2C (fun y => (partialR m k y : ℂ)) (φ.toLp 2 volume) +
        mulL2C (fun y => (m y : ℂ)) ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume)⟫_ℂ := by
  have c1 := coeFn_mulL2C (measurable_ofReal_comp hm.continuous) (norm_ofReal_comp_le hmb)
    (φ.toLp 2 volume)
  have c2 := coeFn_mulL2C (measurable_ofReal_comp (continuous_partialR hm k))
    (norm_partialR_ofReal_le hmd k) (φ.toLp 2 volume)
  have c3 := coeFn_mulL2C (measurable_ofReal_comp hm.continuous) (norm_ofReal_comp_le hmb)
    ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume)
  have c4 := Lp.coeFn_add (mulL2C (fun y => (partialR m k y : ℂ)) (φ.toLp 2 volume))
    (mulL2C (fun y => (m y : ℂ)) ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume))
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans ((integral_conj_lineDeriv_mul hm hmb hmd k φ φ').trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [c1, (∂_{EuclideanSpace.single k (1 : ℝ)} φ').coeFn_toLp 2 volume,
      φ.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply]
    ring
  · filter_upwards [c2, c3, c4, (∂_{EuclideanSpace.single k (1 : ℝ)} φ).coeFn_toLp 2 volume,
      φ.coeFn_toLp 2 volume, φ'.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6
    rw [h3, Pi.add_apply, h1, h2, h4, h5, h6, RCLike.inner_apply]
    ring

/-- **Leibniz rule.** For real `m ∈ C¹` with `m`, `∇m` bounded: `∂_k(mA) = m ∂_kA + ∂_km A`. -/
theorem HasWeakDeriv.mul_ofReal (hm : ContDiff ℝ 1 m) (hmb : ∀ y, |m y| ≤ M)
    (hmd : ∀ y, ‖fderiv ℝ m y‖ ≤ M') {k : Fin 2} {A B : L2C} (h : HasWeakDeriv k A B) :
    HasWeakDeriv k (mulL2C (fun y => (m y : ℂ)) A)
      (mulL2C (fun y => (m y : ℂ)) B + mulL2C (fun y => (partialR m k y : ℂ)) A) := by
  have hmm : Measurable m := hm.continuous.measurable
  have hpm : Measurable (partialR m k) := (continuous_partialR hm k).measurable
  have hpb : ∀ y, |partialR m k y| ≤ M' := fun y => (abs_partialR_le m k y).trans (hmd y)
  refine hasWeakDeriv_iff.2 fun φ => ?_
  have hχ : HasWeakDeriv k (mulL2C (fun y => (m y : ℂ)) (φ.toLp 2 volume))
      (mulL2C (fun y => (partialR m k y : ℂ)) (φ.toLp 2 volume) +
        mulL2C (fun y => (m y : ℂ)) ((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume)) :=
    hasWeakDeriv_iff.2 fun φ' => inner_lineDeriv_mul hm hmb hmd k φ φ'
  have h1 := hχ.inner_eq_neg h
  have key : ⟪((∂_{EuclideanSpace.single k (1 : ℝ)} φ).toLp 2 volume : L2C),
      mulL2C (fun y => (m y : ℂ)) A⟫_ℂ = -⟪(φ.toLp 2 volume : L2C),
        mulL2C (fun y => (m y : ℂ)) B + mulL2C (fun y => (partialR m k y : ℂ)) A⟫_ℂ := by
    rw [← inner_mulL2C_ofReal hmm hmb, inner_add_right, ← inner_mulL2C_ofReal hmm hmb,
      ← inner_mulL2C_ofReal hpm hpb]
    rw [inner_add_left] at h1
    linear_combination h1
  exact key

end ProductRule

/-! ### Cutoffs times the free resolvent -/

section Cutoff

variable {ψ : Plane → ℝ} {A C : ℝ}

/-- `∂_k(ψ G(s)f) = ψ ∂_kG(s)f + ∂_kψ G(s)f`. -/
theorem hasWeakDeriv_mul_freeResC (hψ : ContDiff ℝ 1 ψ) (hψ0 : ∀ y, |ψ y| ≤ A)
    (hψd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C) (hs : 0 < s.re) (k : Fin 2) (f : L2C) :
    HasWeakDeriv k (mulL2C (fun y => (ψ y : ℂ)) (freeResC s f))
      (mulL2C (fun y => (ψ y : ℂ)) (freeGradC k s f) +
        mulL2C (fun y => (partialR ψ k y : ℂ)) (freeResC s f)) :=
  (hasWeakDeriv_freeResC hs k f).mul_ofReal hψ hψ0 hψd

/-- `∂_k(ψ ∂_kG(s)f + ∂_kψ G(s)f) = ψ ∂_k∂_kG(s)f + 2∂_kψ ∂_kG(s)f + ∂_k∂_kψ G(s)f`. -/
theorem hasWeakDeriv_mul_freeGradC (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ y, |ψ y| ≤ A)
    (hψd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C) (hs : 0 < s.re) (k : Fin 2)
    (f : L2C) :
    HasWeakDeriv k (mulL2C (fun y => (ψ y : ℂ)) (freeGradC k s f) +
        mulL2C (fun y => (partialR ψ k y : ℂ)) (freeResC s f))
      (mulL2C (fun y => (ψ y : ℂ)) (freeHessC k s f) +
        (2 : ℂ) • mulL2C (fun y => (partialR ψ k y : ℂ)) (freeGradC k s f) +
        mulL2C (fun y => (partialR (partialR ψ k) k y : ℂ)) (freeResC s f)) := by
  have h1 := (hasWeakDeriv_freeGradC hs k f).mul_ofReal (hψ.of_le (by norm_num)) hψ0
    (fun y => (hψd y).1)
  have h2 := (hasWeakDeriv_freeResC hs k f).mul_ofReal (contDiff_partialR hψ k)
    (fun y => (abs_partialR_le ψ k y).trans (hψd y).1)
    (fun y => (norm_fderiv_partialR_le hψ k y).trans (hψd y).2)
  convert h1.add h2 using 1
  rw [two_smul]
  abel

end Cutoff

end LTSmallExp.Comparison
