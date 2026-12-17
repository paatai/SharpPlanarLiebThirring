import LTSmallExp.Comparison.TraceExp.ElimColBS
import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.Analytic.Sobolev

/-!
# Section 10: the form bound at complex momentum (paper, line 1611)

For a bounded potential `W ≥ 0` with `‖W‖_{L^q(Q_n)} ≤ ε` on every lattice unit square (`q > 1`)
put `K = C (q/(q−1)) ε`, `C = formBoundConst` the constant of the real form bound
`∫ W f² ≤ K ‖f‖²_{H¹}` (`Analytic/Sobolev.lean`). For `Re s > 0`:
`‖√W G(s) √W‖ ≤ K / min(1, Re s)`, and `G(s)√W`, `√W G(s)`, `∂_jG(s)√W`, `√W ∂_jG(s)` have norm
at most `√K / min(1, Re s)` (`formBound_of_eLpNorm`). If `‖K_W(s)‖ ≤ 1/2`, then `1 − K_W(s)` is
invertible with `‖(1 − K_W(s))⁻¹‖ ≤ 2` (`isUnit_one_sub_of_norm_le_half`).

## Proof
* *Momentum one, real functions.* For real `f ∈ L²` let `h ∈ H¹` solve `(−Δ + 1)h = √W f`
  weakly. Then `⟪√W f, (−Δ + 1)⁻¹ √W f⟫ = ‖h‖²_{H¹}`, and
  `⟪√W f, h⟫ = ⟪f, √W h⟫ ≤ ‖f‖ (∫ W h²)^{1/2} ≤ ‖f‖ √K ‖h‖_{H¹}`; hence
  `⟪√W f, (−Δ + 1)⁻¹ √W f⟫ ≤ K ‖f‖²`.
* *Complexification.* `G(1)` and `√W` are the complexifications of `(−Δ + 1)⁻¹` and `√W`, so
  `Re ⟪√W φ, G(1) √W φ⟫ ≤ K (‖Re φ‖² + ‖Im φ‖²) = K ‖φ‖²` for `φ ∈ L²(ℝ²; ℂ)`.
* *The Bessel potential.* `J = (1 − Δ)^{−1/2}`, the multiplier `(4π²|ξ|² + 1)^{−1/2}`, is
  self-adjoint with `J² = G(1)`. Hence `‖J√W φ‖² = Re ⟪√W φ, G(1) √W φ⟫ ≤ K ‖φ‖²`, and
  `‖√W J‖ = ‖(J√W)*‖ ≤ √K`.
* *Complex momentum.* `G(s) = J M_s J` with the multiplier `M_s = (4π²|ξ|² + 1)(4π²|ξ|² + s)⁻¹`,
  `|M_s| ≤ 1/min(1, Re s)` (since `|4π²|ξ|² + s| ≥ 4π²|ξ|² + Re s`), and
  `∂_jG(s) = D_j M_s J = J M_s D_j` with `D_j = 2πiξ_j (4π²|ξ|² + 1)^{−1/2}`, `|D_j| ≤ 1`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.ElimS0Trace

open LTSmallExp.Comparison ElimCol ElimReal
open LTFixedRank (L2 L2C H1 toL2 complexL2 mulL2 coeFn_mulL2 inner_mulL2)

/-! ### Momentum one, real functions -/

section Real

variable {W : Plane → ℝ} {B : ℝ}

theorem measurable_sqrt_comp (hW : Measurable W) : Measurable fun y => Real.sqrt (W y) :=
  Real.continuous_sqrt.measurable.comp hW

theorem abs_sqrt_le (hB : ∀ y, W y ≤ B) (y : Plane) : |Real.sqrt (W y)| ≤ Real.sqrt B := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hB y)

/-- Multiplication by `√W` on `L²(ℝ²)`. -/
def sqrtMulR (hW : Measurable W) (hB : ∀ y, W y ≤ B) : L2 →L[ℝ] L2 :=
  mulL2 (fun y => Real.sqrt (W y)) (measurable_sqrt_comp hW) (abs_sqrt_le hB)

theorem inner_sqrtMulR_comm (hW : Measurable W) (hB : ∀ y, W y ≤ B) (f g : L2) :
    ⟪sqrtMulR hW hB f, g⟫_ℝ = ⟪f, sqrtMulR hW hB g⟫_ℝ := by
  rw [real_inner_comm (sqrtMulR hW hB g) f, sqrtMulR, inner_mulL2, inner_mulL2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

theorem norm_sqrtMulR_sq (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B) (g : L2) :
    ‖sqrtMulR hW hB g‖ ^ 2 = ∫ y, W y * g y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sqrtMulR, inner_mulL2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 (measurable_sqrt_comp hW) (abs_sqrt_le hB) g] with y hy
  rw [hy]
  have := Real.mul_self_sqrt (h0 y)
  calc Real.sqrt (W y) * g y * (Real.sqrt (W y) * g y)
      = (Real.sqrt (W y) * Real.sqrt (W y)) * g y ^ 2 := by ring
    _ = W y * g y ^ 2 := by rw [this]

/-- **Momentum one** (line 1611): if `∫ W h² ≤ K ‖h‖²_{H¹}` on `H¹`, then
`⟪√W f, (−Δ + 1)⁻¹ √W f⟫ ≤ K ‖f‖²`. -/
theorem inner_sqrtMulR_resolvent_le (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hB : ∀ y, W y ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (hform : ∀ h : H1, ∫ y, W y * toL2 h y ^ 2 ≤ K * ‖h‖ ^ 2) (f : L2) :
    ⟪sqrtMulR hW hB f, LTFixedRank.resolvent 0 1 (sqrtMulR hW hB f)⟫_ℝ ≤ K * ‖f‖ ^ 2 := by
  obtain ⟨h, hh1, hh2⟩ := LTFixedRank.resolvent_spec (γ := 1) one_pos MemLp.zero
    measurable_zero (fun _ => le_rfl) one_pos (LTFixedRank.Repulsive.noEigenAt_zero one_pos)
    (sqrtMulR hW hB f)
  set X := ⟪sqrtMulR hW hB f, LTFixedRank.resolvent 0 1 (sqrtMulR hW hB f)⟫_ℝ with hXdef
  have hX : X = ‖h‖ ^ 2 := by
    have e := hh2 h
    rw [LTFixedRank.Repulsive.formV_zero, sub_zero, LTFixedRank.innerU_one,
      real_inner_self_eq_norm_sq] at e
    rw [hXdef, ← hh1, ← e]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have h1 : X ≤ ‖f‖ * ‖sqrtMulR hW hB (toL2 h)‖ := by
    rw [hXdef, ← hh1, inner_sqrtMulR_comm]
    exact real_inner_le_norm _ _
  have h2 : ‖sqrtMulR hW hB (toL2 h)‖ ^ 2 ≤ K * X := by
    rw [norm_sqrtMulR_sq hW h0 hB, hX]
    exact hform h
  have h3 : X * X ≤ (K * ‖f‖ ^ 2) * X :=
    calc X * X ≤ (‖f‖ * ‖sqrtMulR hW hB (toL2 h)‖) * (‖f‖ * ‖sqrtMulR hW hB (toL2 h)‖) :=
          mul_le_mul h1 h1 hX0 (by positivity)
      _ = ‖f‖ ^ 2 * ‖sqrtMulR hW hB (toL2 h)‖ ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 * (K * X) := by gcongr
      _ = (K * ‖f‖ ^ 2) * X := by ring
  rcases hX0.eq_or_lt with hz | hpos
  · rw [← hz]
    positivity
  · exact le_of_mul_le_mul_right h3 hpos

end Real

/-! ### Complexification -/

section Complexification

variable {W : Plane → ℝ} {B : ℝ}

theorem re_inner_complexL2_add (x y x' y' : L2) :
    (⟪complexL2 x + Complex.I • complexL2 y, complexL2 x' + Complex.I • complexL2 y'⟫_ℂ).re =
      ⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_complexL2_complexL2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem norm_complexL2_add_sq (x y : L2) :
    ‖complexL2 x + Complex.I • complexL2 y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, re_inner_complexL2_add,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem sqrtMulC_complexL2 (hW : Measurable W) (hB : ∀ y, W y ≤ B) (f : L2) :
    sqrtMulC W (complexL2 f) = complexL2 (sqrtMulR hW hB f) :=
  mulL2C_ofReal_complexL2 (measurable_sqrt_comp hW) (abs_sqrt_le hB) f

theorem freeResC_one_complexL2 (f : L2) :
    freeResC 1 (complexL2 f) = complexL2 (LTFixedRank.resolvent 0 1 f) := by
  have h := freeResC_complexL2_of_pos one_pos f
  rwa [one_pow, Complex.ofReal_one] at h

/-- `Re ⟪√W φ, G(1) √W φ⟫ ≤ K ‖φ‖²` for `φ ∈ L²(ℝ²; ℂ)`. -/
theorem re_inner_bsOpC_one_le (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    {K : ℝ} (hK : 0 ≤ K) (hform : ∀ h : H1, ∫ y, W y * toL2 h y ^ 2 ≤ K * ‖h‖ ^ 2)
    (φ : L2C) : (⟪sqrtMulC W φ, freeResC 1 (sqrtMulC W φ)⟫_ℂ).re ≤ K * ‖φ‖ ^ 2 := by
  have h1 := inner_sqrtMulR_resolvent_le hW h0 hB hK hform (reL2 φ)
  have h2 := inner_sqrtMulR_resolvent_le hW h0 hB hK hform (reL2 (-(Complex.I • φ)))
  rw [← complexL2_reL2_add_I_smul φ]
  simp only [map_add, map_smul, sqrtMulC_complexL2 hW hB, freeResC_one_complexL2]
  rw [re_inner_complexL2_add, norm_complexL2_add_sq]
  linarith

end Complexification

/-! ### The Bessel potential and the factorization of `G(s)` -/

section Symbols

/-- `(4π²|ξ|² + 1)^{1/2}`. -/
def besselRoot (ξ : Plane) : ℝ := Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1)

/-- The symbol `(4π²|ξ|² + 1)^{−1/2}` of `J = (1 − Δ)^{−1/2}`. -/
def besselSym (ξ : Plane) : ℂ := (((besselRoot ξ)⁻¹ : ℝ) : ℂ)

/-- The symbol `(4π²|ξ|² + 1)(4π²|ξ|² + s)⁻¹` of `M_s = (1 − Δ) G(s)`. -/
def msym (s : ℂ) (ξ : Plane) : ℂ := ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) * freeSymbol s ξ

/-- The symbol `2πiξ_j (4π²|ξ|² + 1)^{−1/2}` of `∂_j J`. -/
def dsym (j : Fin 2) (ξ : Plane) : ℂ := ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I * besselSym ξ

theorem besselRoot_sq (ξ : Plane) : besselRoot ξ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

theorem one_le_besselRoot (ξ : Plane) : 1 ≤ besselRoot ξ :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos])

theorem besselRoot_pos (ξ : Plane) : 0 < besselRoot ξ := one_pos.trans_le (one_le_besselRoot ξ)

theorem measurable_besselRoot : Measurable besselRoot := by
  unfold besselRoot
  fun_prop

theorem measurable_besselSym : Measurable besselSym :=
  Complex.measurable_ofReal.comp measurable_besselRoot.inv

theorem measurable_msym (s : ℂ) : Measurable (msym s) :=
  (Complex.measurable_ofReal.comp (by fun_prop)).mul (measurable_freeSymbol s)

theorem measurable_dsym (j : Fin 2) : Measurable (dsym j) :=
  ((Complex.measurable_ofReal.comp (by fun_prop)).mul measurable_const).mul measurable_besselSym

theorem norm_besselSym_le (ξ : Plane) : ‖besselSym ξ‖ ≤ 1 := by
  rw [besselSym, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (besselRoot_pos ξ).le)]
  exact inv_le_one_of_one_le₀ (one_le_besselRoot ξ)

theorem norm_msym_le {s : ℂ} (hs : 0 < s.re) (ξ : Plane) : ‖msym s ξ‖ ≤ 1 / min 1 s.re := by
  have ht : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hm : 0 < min 1 s.re := lt_min one_pos hs
  have hden := re_add_le_norm (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) s
  have hpos : 0 < ‖((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + s‖ := by linarith
  rw [msym, freeSymbol, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv, div_le_div_iff₀ hpos hm]
  have h1 : min 1 s.re ≤ 1 := min_le_left _ _
  have h2 : min 1 s.re ≤ s.re := min_le_right _ _
  nlinarith

theorem norm_dsym_le (j : Fin 2) (ξ : Plane) : ‖dsym j ξ‖ ≤ 1 := by
  have hr := besselRoot_pos ξ
  rw [dsym, norm_mul, norm_mul, Complex.norm_I, mul_one, besselSym, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le), Real.norm_eq_abs,
    ← div_eq_mul_inv, div_le_one hr]
  have hc := abs_coord_le_norm ξ j
  have hsq : |2 * Real.pi * ξ j| ^ 2 ≤ besselRoot ξ ^ 2 := by
    rw [besselRoot_sq, sq_abs]
    have := mul_le_mul hc hc (abs_nonneg _) (norm_nonneg _)
    rw [← sq, ← sq, sq_abs] at this
    nlinarith [Real.pi_pos]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hr.le two_ne_zero).1 hsq

theorem conj_besselSym (ξ : Plane) : conj (besselSym ξ) = besselSym ξ := Complex.conj_ofReal _

theorem besselSym_mul_self (ξ : Plane) : besselSym ξ * besselSym ξ = freeSymbol 1 ξ := by
  have h := besselRoot_sq ξ
  have hr : (besselRoot ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (besselRoot_pos ξ).ne'
  have hc : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + 1 = (besselRoot ξ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, h]
    push_cast
    ring
  rw [besselSym, freeSymbol, hc]
  push_cast
  field_simp

theorem freeSymbol_eq_bessel (s : ℂ) (ξ : Plane) :
    freeSymbol s ξ = besselSym ξ * (msym s ξ * besselSym ξ) := by
  have h := besselRoot_sq ξ
  have hr : (besselRoot ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (besselRoot_pos ξ).ne'
  have hc : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) = (besselRoot ξ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, h]
  rw [besselSym, msym, hc]
  push_cast
  field_simp

theorem gradSymbol_eq_bessel (j : Fin 2) (s : ℂ) (ξ : Plane) :
    gradSymbol j s ξ = dsym j ξ * (msym s ξ * besselSym ξ) := by
  rw [gradSymbol, dsym, freeSymbol_eq_bessel]
  ring

theorem gradSymbol_eq_bessel' (j : Fin 2) (s : ℂ) (ξ : Plane) :
    gradSymbol j s ξ = besselSym ξ * (msym s ξ * dsym j ξ) := by
  rw [gradSymbol, dsym, freeSymbol_eq_bessel]
  ring

end Symbols

section Operators

theorem fmul_comp_comp {a b c : Plane → ℂ} {A B C : ℝ} (ha : Measurable a)
    (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hb : Measurable b) (hB : ∀ ξ, ‖b ξ‖ ≤ B) (hc : Measurable c)
    (hC : ∀ ξ, ‖c ξ‖ ≤ C) :
    fmul a ∘L fmul b ∘L fmul c = fmul fun ξ => a ξ * (b ξ * c ξ) := by
  rw [fmul_comp hb hB hc hC,
    fmul_comp (m' := fun ξ => b ξ * c ξ) ha hA (hb.mul hc) (norm_mul_le_mul hB hC)]

theorem adjoint_besselOp : ContinuousLinearMap.adjoint (fmul besselSym) = fmul besselSym := by
  rw [adjoint_fmul]
  simp only [conj_besselSym]

theorem besselOp_comp_self : fmul besselSym ∘L fmul besselSym = freeResC 1 := by
  rw [fmul_comp measurable_besselSym norm_besselSym_le measurable_besselSym norm_besselSym_le,
    freeResC_eq_fmul]
  congr 1
  funext ξ
  exact besselSym_mul_self ξ

/-- `G(s) = J M_s J`. -/
theorem freeResC_eq_comp {s : ℂ} (hs : 0 < s.re) :
    freeResC s = fmul besselSym ∘L fmul (msym s) ∘L fmul besselSym := by
  rw [fmul_comp_comp measurable_besselSym norm_besselSym_le (measurable_msym s) (norm_msym_le hs)
    measurable_besselSym norm_besselSym_le, freeResC_eq_fmul]
  congr 1
  funext ξ
  exact freeSymbol_eq_bessel s ξ

/-- `∂_jG(s) = D_j M_s J`. -/
theorem freeGradC_eq_comp (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    freeGradC j s = fmul (dsym j) ∘L fmul (msym s) ∘L fmul besselSym := by
  rw [fmul_comp_comp (measurable_dsym j) (norm_dsym_le j) (measurable_msym s) (norm_msym_le hs)
    measurable_besselSym norm_besselSym_le, freeGradC_eq_fmul]
  congr 1
  funext ξ
  exact gradSymbol_eq_bessel j s ξ

/-- `∂_jG(s) = J M_s D_j`. -/
theorem freeGradC_eq_comp' (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    freeGradC j s = fmul besselSym ∘L fmul (msym s) ∘L fmul (dsym j) := by
  rw [fmul_comp_comp measurable_besselSym norm_besselSym_le (measurable_msym s) (norm_msym_le hs)
    (measurable_dsym j) (norm_dsym_le j), freeGradC_eq_fmul]
  congr 1
  funext ξ
  exact gradSymbol_eq_bessel' j s ξ

variable {W : Plane → ℝ} {B : ℝ}

/-- `‖J √W‖ ≤ √K`. -/
theorem norm_besselOp_sqrtMulC_le (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    {K : ℝ} (hK : 0 ≤ K) (hform : ∀ h : H1, ∫ y, W y * toL2 h y ^ 2 ≤ K * ‖h‖ ^ 2) :
    ‖fmul besselSym ∘L sqrtMulC W‖ ≤ Real.sqrt K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ => ?_
  have h1 : ‖(fmul besselSym ∘L sqrtMulC W) φ‖ ^ 2 ≤ K * ‖φ‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_besselOp,
      ← ContinuousLinearMap.comp_apply (fmul besselSym) (fmul besselSym), besselOp_comp_self]
    exact re_inner_bsOpC_one_le hW h0 hB hK hform φ
  calc ‖(fmul besselSym ∘L sqrtMulC W) φ‖
      = Real.sqrt (‖(fmul besselSym ∘L sqrtMulC W) φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (K * ‖φ‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt K * ‖φ‖ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)]

/-- `‖√W J‖ = ‖(J √W)*‖ ≤ √K`. -/
theorem norm_sqrtMulC_besselOp_le (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    {K : ℝ} (hK : 0 ≤ K) (hform : ∀ h : H1, ∫ y, W y * toL2 h y ^ 2 ≤ K * ‖h‖ ^ 2) :
    ‖sqrtMulC W ∘L fmul besselSym‖ ≤ Real.sqrt K := by
  have e : ContinuousLinearMap.adjoint (fmul besselSym ∘L sqrtMulC W) =
      sqrtMulC W ∘L fmul besselSym := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_besselOp, adjoint_sqrtMulC]
  rw [← e, LinearIsometryEquiv.norm_map]
  exact norm_besselOp_sqrtMulC_le hW h0 hB hK hform

theorem norm_comp_comp_le (A B C : L2C →L[ℂ] L2C) : ‖A ∘L B ∘L C‖ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

end Operators

/-! ### The form bound -/

/-- **The form bound at complex momentum** (line 1611): if `‖W‖_{L^q(Q_n)} ≤ ε` on all unit
squares, then `‖√W G(s) √W‖ ≤ C q/(q−1) ε / min(1, Re s)`, and the one-sided operators `G(s)√W`,
`√W G(s)`, `∂_jG(s)√W`, `√W ∂_jG(s)` have norm at most `(C q/(q−1) ε)^{1/2} / min(1, Re s)`. -/
theorem formBound_of_eLpNorm : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 < q → ∀ ε : ℝ, 0 ≤ ε →
    ∀ W : Plane → ℝ, Measurable W → (∀ y, 0 ≤ W y) → BddAbove (Set.range W) →
    (∀ n, eLpNorm W (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε) →
    ∀ s : ℂ, 0 < s.re →
      ‖bsOpC W s‖ ≤ C * (q / (q - 1)) * ε / min 1 s.re ∧
      ‖freeResC s ∘L sqrtMulC W‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
      ‖sqrtMulC W ∘L freeResC s‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
      ∀ j : Fin 2,
        ‖freeGradC j s ∘L sqrtMulC W‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
        ‖sqrtMulC W ∘L freeGradC j s‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re := by
  refine ⟨formBoundConst, formBoundConst_pos, fun q hq ε hε W hW h0 hb hY s hs => ?_⟩
  obtain ⟨B, hB⟩ := hb
  have hB' : ∀ y, W y ≤ B := fun y => hB ⟨y, rfl⟩
  have hK : 0 ≤ formBoundConst * (q / (q - 1)) * ε := by
    have := formBoundConst_pos
    have : 0 < q - 1 := by linarith
    positivity
  have hform : ∀ h : H1, ∫ y, W y * toL2 h y ^ 2 ≤ formBoundConst * (q / (q - 1)) * ε * ‖h‖ ^ 2 :=
    fun h => (integral_mul_sq_le_of_unitSquare hq hε hY h).2
  have hP := norm_besselOp_sqrtMulC_le hW h0 hB' hK hform
  have hQ := norm_sqrtMulC_besselOp_le hW h0 hB' hK hform
  have hM := norm_fmul_le (measurable_msym s) (norm_msym_le hs)
  have hJ := norm_fmul_le measurable_besselSym norm_besselSym_le
  have hD : ∀ j, ‖fmul (dsym j)‖ ≤ 1 := fun j => norm_fmul_le (measurable_dsym j) (norm_dsym_le j)
  have hm : 0 < min 1 s.re := lt_min one_pos hs
  set K := formBoundConst * (q / (q - 1)) * ε
  set m := min 1 s.re
  have hsq : Real.sqrt K * (1 / m * Real.sqrt K) = K / m := by
    rw [mul_left_comm, Real.mul_self_sqrt hK]
    ring
  have hone : ∀ x : ℝ, 1 * (1 / m * x) = x / m := fun x => by ring
  have hone' : ∀ x : ℝ, x * (1 / m * 1) = x / m := fun x => by ring
  refine ⟨?_, ?_, ?_, fun j => ⟨?_, ?_⟩⟩
  · have e : bsOpC W s =
        (sqrtMulC W ∘L fmul besselSym) ∘L fmul (msym s) ∘L (fmul besselSym ∘L sqrtMulC W) := by
      rw [bsOpC, freeResC_eq_comp hs]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [e, ← hsq]
    exact (norm_comp_comp_le _ _ _).trans (by gcongr)
  · have e : freeResC s ∘L sqrtMulC W =
        fmul besselSym ∘L fmul (msym s) ∘L (fmul besselSym ∘L sqrtMulC W) := by
      rw [freeResC_eq_comp hs]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [e, ← hone]
    exact (norm_comp_comp_le _ _ _).trans (by gcongr)
  · have e : sqrtMulC W ∘L freeResC s =
        (sqrtMulC W ∘L fmul besselSym) ∘L fmul (msym s) ∘L fmul besselSym := by
      rw [freeResC_eq_comp hs]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [e, ← hone']
    exact (norm_comp_comp_le _ _ _).trans (by gcongr)
  · have e : freeGradC j s ∘L sqrtMulC W =
        fmul (dsym j) ∘L fmul (msym s) ∘L (fmul besselSym ∘L sqrtMulC W) := by
      rw [freeGradC_eq_comp j hs]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [e, ← hone]
    exact (norm_comp_comp_le _ _ _).trans (by gcongr; exact hD j)
  · have e : sqrtMulC W ∘L freeGradC j s =
        (sqrtMulC W ∘L fmul besselSym) ∘L fmul (msym s) ∘L fmul (dsym j) := by
      rw [freeGradC_eq_comp' j hs]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [e, ← hone']
    exact (norm_comp_comp_le _ _ _).trans (by gcongr; exact hD j)

/-! ### Invertibility of `1 − K` -/

/-- If `‖T‖ ≤ 1/2`, then `1 − T` is invertible with `‖(1 − T)⁻¹‖ ≤ 2` (Neumann series). -/
theorem isUnit_one_sub_of_norm_le_half {T : L2C →L[ℂ] L2C} (hT : ‖T‖ ≤ 1 / 2) :
    IsUnit (1 - T) ∧ ‖Ring.inverse (1 - T)‖ ≤ 2 := by
  have hu : IsUnit (1 - T) := ⟨Units.oneSub T (by linarith), rfl⟩
  refine ⟨hu, ?_⟩
  set U := Ring.inverse (1 - T)
  have hU : U = 1 + T * U := by
    have e := Ring.mul_inverse_cancel (1 - T) hu
    rw [sub_mul, one_mul] at e
    calc U = (U - T * U) + T * U := by abel
      _ = 1 + T * U := by rw [e]
  have h1 : ‖(1 : L2C →L[ℂ] L2C)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖U‖ ≤ 1 + ‖T‖ * ‖U‖ :=
    calc ‖U‖ = ‖1 + T * U‖ := by rw [← hU]
      _ ≤ ‖(1 : L2C →L[ℂ] L2C)‖ + ‖T * U‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ * ‖U‖ := add_le_add h1 (norm_mul_le _ _)
  nlinarith [norm_nonneg U, norm_nonneg T]

end LTSmallExp.Comparison.ElimS0Trace
