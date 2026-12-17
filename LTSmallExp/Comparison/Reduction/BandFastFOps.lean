import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# Section 9: the operators of (fastF)

The operator algebra behind (fastF) (paper, lines 1576–1590), on `L²(ℝ²; ℂ)`, for an arbitrary
weight `q` (the retained fast weight in band units) and `s = k²`. Write `G₁ = (−Δ + 1)⁻¹`,
`P = √q`, `K₁ = P G₁ P`, `R₁ = (1 + K₁)⁻¹` and `G_{1,q} = G₁ − G₁ P R₁ P G₁ = (−Δ + 1 + q)⁻¹`.

* The `H¹` identity `G₁^*G₁ + Σ_j (∂_j G₁)^*(∂_j G₁) = G₁`, i.e.
  `⟪f, G₁ g⟫ = ⟪G₁ f, G₁ g⟫ + Σ_j ⟪∂_j G₁ f, ∂_j G₁ g⟫` (`inner_freeResC_one`).
* `1 + K₁` is invertible and `R₁` is self-adjoint; `‖G_{1,q}‖ ≤ 1`.
* The columns `B_q u = (v, ∂₀v, ∂₁v, P(u − v))` (`bqVec`), `v = G_{1,q}(qu)`, have the Gram
  matrix `⟪B_q u, B_q u'⟫ = ⟪P u, R₁ P u'⟫` (`inner_bqVec`).
* **Polarization** (lines 1586–1588): with `a = s − 1` and `N = (1 + a G_{1,q})⁻¹`,
  `(1 + P G(s) P)⁻¹ = R₁ + a R₁ P G₁ N G₁ P R₁` once `‖a‖ ≤ 1/2`, hence
  `⟪f, (G(s) − G_{s,q}) f'⟫ = ⟪B_q u, B_q u'⟫ + a ⟪v, N v'⟫` for `u = G(s̄) f`, `u' = G(s) f'`
  (`inner_sub_fastResC`), with `‖N‖ ≤ 2`.

All identities hold for every `q`, through the conventions for `mulL2C`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (L2C)
open ElimCol

/-! ### The `H¹` identity at `s = 1` -/

theorem norm_sq_plane (ξ : Plane) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

theorem h1_symbol (ξ : Plane) :
    freeSymbol 1 ξ * freeSymbol 1 ξ - gradSymbol 0 1 ξ * gradSymbol 0 1 ξ -
      gradSymbol 1 1 ξ * gradSymbol 1 1 ξ = freeSymbol 1 ξ := by
  have h0 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 := by positivity
    exact_mod_cast this.ne'
  unfold gradSymbol freeSymbol
  rw [norm_sq_plane] at h0 ⊢
  field_simp
  push_cast
  linear_combination (-(4 : ℂ) * Real.pi ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) : ℂ) * Complex.I_sq

theorem bound_sub {m m' : Plane → ℂ} {b b' : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ b) (hb' : ∀ ξ, ‖m' ξ‖ ≤ b')
    (ξ : Plane) : ‖m ξ - m' ξ‖ ≤ b + b' :=
  (norm_sub_le _ _).trans (add_le_add (hb ξ) (hb' ξ))

/-- `G₁^*G₁ + Σ_j (∂_j G₁)^*(∂_j G₁) = G₁`: the symbol identity
`|ŝ|²(1 + 4π²|ξ|²) = ŝ` for `ŝ = (4π²|ξ|² + 1)⁻¹`. -/
theorem h1_identity :
    ContinuousLinearMap.adjoint (freeResC 1) ∘L freeResC 1 +
      ContinuousLinearMap.adjoint (freeGradC 0 1) ∘L freeGradC 0 1 +
        ContinuousLinearMap.adjoint (freeGradC 1 1) ∘L freeGradC 1 1 = freeResC 1 := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have hb := ElimCol.norm_freeSymbol_le h1
  have hg0 := ElimCol.norm_gradSymbol_le 0 h1
  have hg1 := ElimCol.norm_gradSymbol_le 1 h1
  have hm := ElimCol.measurable_freeSymbol 1
  have hm0 := ElimCol.measurable_gradSymbol 0 1
  have hm1 := ElimCol.measurable_gradSymbol 1 1
  rw [adjoint_freeResC, adjoint_freeGradC, adjoint_freeGradC, map_one,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.neg_comp, ← sub_eq_add_neg,
    ← sub_eq_add_neg, freeResC_eq_fmul, freeGradC_eq_fmul, freeGradC_eq_fmul,
    fmul_comp hm hb hm hb, fmul_comp hm0 hg0 hm0 hg0, fmul_comp hm1 hg1 hm1 hg1,
    ← fmul_sub (m := fun ξ => freeSymbol 1 ξ * freeSymbol 1 ξ)
      (m' := fun ξ => gradSymbol 0 1 ξ * gradSymbol 0 1 ξ) (hm.mul hm) (norm_mul_le_mul hb hb)
      (hm0.mul hm0) (norm_mul_le_mul hg0 hg0),
    ← fmul_sub (m := fun ξ => freeSymbol 1 ξ * freeSymbol 1 ξ - gradSymbol 0 1 ξ * gradSymbol 0 1 ξ)
      (m' := fun ξ => gradSymbol 1 1 ξ * gradSymbol 1 1 ξ) ((hm.mul hm).sub (hm0.mul hm0))
      (bound_sub (norm_mul_le_mul hb hb) (norm_mul_le_mul hg0 hg0)) (hm1.mul hm1)
      (norm_mul_le_mul hg1 hg1)]
  congr 1
  funext ξ
  exact h1_symbol ξ

/-- `⟪f, G₁ g⟫ = ⟪G₁f, G₁g⟫ + Σ_j ⟪∂_j G₁ f, ∂_j G₁ g⟫`. -/
theorem inner_freeResC_one (f g : L2C) :
    ⟪f, freeResC 1 g⟫_ℂ = ⟪freeResC 1 f, freeResC 1 g⟫_ℂ +
      ⟪freeGradC 0 1 f, freeGradC 0 1 g⟫_ℂ + ⟪freeGradC 1 1 f, freeGradC 1 1 g⟫_ℂ := by
  conv_lhs => rw [← h1_identity]
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]

theorem re_inner_self (x : L2C) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq x

theorem norm_freeResC_one_sq_le (f : L2C) : ‖freeResC 1 f‖ ^ 2 ≤ (⟪f, freeResC 1 f⟫_ℂ).re := by
  rw [inner_freeResC_one, Complex.add_re, Complex.add_re, re_inner_self, re_inner_self,
    re_inner_self]
  nlinarith [sq_nonneg ‖freeGradC 0 1 f‖, sq_nonneg ‖freeGradC 1 1 f‖]

/-! ### The operators at `s = 1` -/

theorem inner_bsOpC_one (q : Plane → ℝ) (x : L2C) :
    ⟪bsOpC q 1 x, x⟫_ℂ = ⟪freeResC 1 (sqrtMulC q x), sqrtMulC q x⟫_ℂ := by
  rw [bsOpC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_sqrtMulC]

theorem re_inner_freeResC_one_nonneg (y : L2C) : 0 ≤ (⟪freeResC 1 y, y⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]
  exact (sq_nonneg _).trans (norm_freeResC_one_sq_le y)

/-- `1 + √q G₁ √q` is invertible: `Re⟪(1 + K₁)x, x⟫ ≥ ‖x‖²`. -/
theorem isUnit_one_add_bsOpC_one (q : Plane → ℝ) : IsUnit (1 + bsOpC q 1) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := 1) one_pos fun x => ?_
  have h := re_inner_freeResC_one_nonneg (sqrtMulC q x)
  have hre : (⟪(1 + bsOpC q 1) x, x⟫_ℂ).re =
      ‖x‖ ^ 2 + (⟪freeResC 1 (sqrtMulC q x), sqrtMulC q x⟫_ℂ).re := by
    rw [add_apply, one_apply_eq_self, inner_add_left,
      Complex.add_re, re_inner_self, inner_bsOpC_one]
  calc ‖x‖ ^ 2 * ((1 : NNReal) : ℝ) = ‖x‖ ^ 2 := by simp
    _ ≤ (⟪(1 + bsOpC q 1) x, x⟫_ℂ).re := by rw [hre]; linarith
    _ ≤ ‖⟪(1 + bsOpC q 1) x, x⟫_ℂ‖ := Complex.re_le_norm _

/-- `R₁ = (1 + √q G₁ √q)⁻¹` is self-adjoint. -/
theorem adjoint_ringInverse_one_add_bsOpC_one (q : Plane → ℝ) :
    ContinuousLinearMap.adjoint (Ring.inverse (1 + bsOpC q 1)) = Ring.inverse (1 + bsOpC q 1) := by
  rw [adjoint_ringInverse, adjoint_one_add, adjoint_bsOpC, map_one]

theorem one_add_bsOpC_one_ringInverse (q : Plane → ℝ) (x : L2C) :
    (1 + bsOpC q 1) (Ring.inverse (1 + bsOpC q 1) x) = x := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (isUnit_one_add_bsOpC_one q),
    one_apply_eq_self]

/-- `‖G_{1,q}‖ ≤ 1`: with `φ = G_{1,q} h`, `w = R₁ P G₁ h` one has `P φ = w` and `φ = G₁ ψ`,
`ψ = h − P P φ`, so `Re⟪h, φ⟫ = Re⟪ψ, G₁ψ⟫ + ‖Pφ‖² ≥ ‖φ‖²`. -/
theorem norm_fastResC_one_le (q : Plane → ℝ) : ‖fastResC q 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  set G := freeResC 1
  set P := sqrtMulC q
  set w := Ring.inverse (1 + bsOpC q 1) (P (G h))
  have hφ : fastResC q 1 h = G (h - P w) := by
    simp only [fastResC, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
      G, P, w]
  have hPw : P (fastResC q 1 h) = w := by
    have h1 : w + bsOpC q 1 w = P (G h) := by
      have := one_add_bsOpC_one_ringInverse q (P (G h))
      rwa [add_apply, one_apply_eq_self] at this
    have hK : bsOpC q 1 w = P (G (P w)) := rfl
    rw [hφ, map_sub, map_sub, ← h1, hK, add_sub_cancel_right]
  set φ := fastResC q 1 h
  have hψ : φ = G (h - P (P φ)) := by rw [hPw]; exact hφ
  have key : ‖φ‖ ^ 2 ≤ (⟪h, φ⟫_ℂ).re := by
    have e : ⟪h, φ⟫_ℂ = ⟪h - P (P φ), φ⟫_ℂ + ⟪P φ, P φ⟫_ℂ := by
      rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left P, adjoint_sqrtMulC]
      ring
    have h2 := norm_freeResC_one_sq_le (h - P (P φ))
    rw [← hψ] at h2
    rw [e, Complex.add_re, re_inner_self]
    nlinarith [sq_nonneg ‖P φ‖]
  have hle : (⟪h, φ⟫_ℂ).re ≤ ‖h‖ * ‖φ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm h φ)
  rw [one_mul]
  nlinarith [norm_nonneg φ, norm_nonneg h]

/-! ### Polarization in a ring -/

section Polar

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The algebra of the polarization identity: with `G − G(s) = a G G(s) = a G(s) G`,
`R₁ = (1 + P G P)⁻¹`, `Q = G − G P R₁ P G` and `N = (1 + aQ)⁻¹`, the element
`R₁ + a R₁ P G N G P R₁` is a two-sided inverse of `1 + P G(s) P`. -/
theorem polar_units (a : ℂ) {G Gs P R₁ N : R}
    (hGs : G - Gs = a • (G * Gs)) (hGs' : G - Gs = a • (Gs * G))
    (hR : (1 + P * (G * P)) * R₁ = 1) (hR' : R₁ * (1 + P * (G * P)) = 1)
    (hN : (1 + a • (G - G * (P * (R₁ * (P * G))))) * N = 1)
    (hN' : N * (1 + a • (G - G * (P * (R₁ * (P * G))))) = 1) :
    (1 + P * (Gs * P)) * (R₁ + a • (R₁ * (P * (G * (N * (G * (P * R₁))))))) = 1 ∧
    (R₁ + a • (R₁ * (P * (G * (N * (G * (P * R₁))))))) * (1 + P * (Gs * P)) = 1 := by
  have h1 : ∀ X Y : R, X * (Gs * Y) = X * (G * Y) - a • (X * (Gs * (G * Y))) := by
    intro X Y
    conv_lhs => rw [show Gs = G - a • (Gs * G) by rw [← hGs']; abel]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have h2 : ∀ X Y : R, X * (Gs * Y) = X * (G * Y) - a • (X * (G * (Gs * Y))) := by
    intro X Y
    conv_lhs => rw [show Gs = G - a • (G * Gs) by rw [← hGs]; abel]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hR1 : ∀ X : R, R₁ * X + P * (G * (P * (R₁ * X))) = X := by
    intro X
    have := congrArg (· * X) hR
    simpa only [add_mul, one_mul, mul_assoc] using this
  have hR2 : ∀ X : R, X * R₁ + X * (R₁ * (P * (G * P))) = X := by
    intro X
    have := congrArg (X * ·) hR'
    simpa only [mul_add, mul_one, mul_assoc] using this
  have hN1 : ∀ X : R,
      N * X + a • (G * (N * X)) - a • (G * (P * (R₁ * (P * (G * (N * X)))))) = X := by
    intro X
    have := congrArg (· * X) hN
    simpa only [add_mul, sub_mul, one_mul, smul_mul_assoc, mul_sub, smul_sub, mul_assoc,
      add_sub_assoc] using this
  have hN2 : ∀ X Y : R, X * (N * Y) + a • (X * (N * (G * Y))) -
      a • (X * (N * (G * (P * (R₁ * (P * (G * Y))))))) = X * Y := by
    intro X Y
    have := congrArg (fun T => X * (T * Y)) hN'
    simpa only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, smul_sub, mul_assoc, add_sub_assoc] using this
  constructor
  · have E1 := h1 P (P * R₁)
    have E2 := hR1 1
    have E3 := h1 P (P * (R₁ * (P * (G * (N * (G * (P * R₁)))))))
    have E4 := hR1 (P * (G * (N * (G * (P * R₁)))))
    have E5 := congrArg (fun T => P * (Gs * T)) (hN1 (G * (P * R₁)))
    have E6 := h1 P (N * (G * (P * R₁)))
    simp only [mul_one, one_mul, mul_add, add_mul, mul_sub, mul_smul_comm, mul_assoc] at E2 E5 ⊢
    linear_combination (norm := module) E1 + E2 + a • E3 + a • E4 + a • E5 - a • E6
  · have E1 := h2 (R₁ * P) P
    have E2 := hR2 1
    have E3 := h2 (R₁ * (P * (G * (N * (G * (P * (R₁ * P))))))) P
    have E4 := hR2 (R₁ * (P * (G * (N * (G * P)))))
    have E5 := hN2 (R₁ * (P * G)) (Gs * P)
    have E6 := h2 (R₁ * (P * (G * N))) P
    simp only [mul_one, one_mul, mul_add, add_mul, smul_mul_assoc, mul_assoc]
      at E1 E2 E3 E4 E5 E6 ⊢
    linear_combination (norm := module) E1 + E2 + a • E3 + a • E4 + a • E5 - a • E6

end Polar

/-! ### The columns `B_q u` -/

/-- `P(u − v) = (1 + P G₁ P)⁻¹ P u`, `P = √q`, for the minimizer `v` of `E_{1,q}(u)`. -/
def bqRes (q : Plane → ℝ) (u : L2C) : L2C := Ring.inverse (1 + bsOpC q 1) (sqrtMulC q u)

/-- The minimizer `v = G₁ P (1 + P G₁ P)⁻¹ P u = G_{1,q}(qu)` of `E_{1,q}(u)`. -/
def bqMin (q : Plane → ℝ) (u : L2C) : L2C := freeResC 1 (sqrtMulC q (bqRes q u))

/-- The column `B_q u = (v, ∂₀v, ∂₁v, P(u − v))`. -/
def bqVec (q : Plane → ℝ) (u : L2C) : PiLp 2 (fun _ : Fin 4 => L2C) :=
  WithLp.toLp 2 ![bqMin q u, freeGradC 0 1 (sqrtMulC q (bqRes q u)),
    freeGradC 1 1 (sqrtMulC q (bqRes q u)), bqRes q u]

theorem inner_bqVec_eq (q : Plane → ℝ) (u u' : L2C) :
    ⟪bqVec q u, bqVec q u'⟫_ℂ = ⟪bqMin q u, bqMin q u'⟫_ℂ +
      ⟪freeGradC 0 1 (sqrtMulC q (bqRes q u)), freeGradC 0 1 (sqrtMulC q (bqRes q u'))⟫_ℂ +
      ⟪freeGradC 1 1 (sqrtMulC q (bqRes q u)), freeGradC 1 1 (sqrtMulC q (bqRes q u'))⟫_ℂ +
      ⟪bqRes q u, bqRes q u'⟫_ℂ := by
  simp [bqVec, PiLp.inner_apply, Fin.sum_univ_four]

/-- **The Gram matrix of the columns**: `⟪B_q u, B_q u'⟫ = ⟪P u, (1 + P G₁ P)⁻¹ P u'⟫`, the
polarization of `E_{1,q}`. -/
theorem inner_bqVec (q : Plane → ℝ) (u u' : L2C) :
    ⟪bqVec q u, bqVec q u'⟫_ℂ =
      ⟪sqrtMulC q u, Ring.inverse (1 + bsOpC q 1) (sqrtMulC q u')⟫_ℂ := by
  rw [inner_bqVec_eq, bqMin, bqMin, ← inner_freeResC_one]
  set r := bqRes q u
  set r' := bqRes q u'
  have h1 : ⟪sqrtMulC q r, freeResC 1 (sqrtMulC q r')⟫_ℂ + ⟪r, r'⟫_ℂ =
      ⟪r, (1 + bsOpC q 1) r'⟫_ℂ := by
    rw [add_apply, one_apply_eq_self, inner_add_right,
      ← ContinuousLinearMap.adjoint_inner_right (sqrtMulC q), adjoint_sqrtMulC, add_comm]
    rfl
  rw [h1, show r' = Ring.inverse (1 + bsOpC q 1) (sqrtMulC q u') from rfl,
    one_add_bsOpC_one_ringInverse, show r = Ring.inverse (1 + bsOpC q 1) (sqrtMulC q u) from rfl,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_ringInverse_one_add_bsOpC_one]

/-- `‖Σ_k c_k v_k‖ ≤ ‖Σ_k c_k B_q u_k‖`: the minimizers are the first components. -/
theorem norm_sum_bqMin_le {n : Type*} [Fintype n] (q : Plane → ℝ) (u : n → L2C) (c : n → ℂ) :
    ‖∑ k, c k • bqMin q (u k)‖ ≤ ‖∑ k, c k • bqVec q (u k)‖ := by
  have h : (∑ k, c k • bqVec q (u k)) 0 = ∑ k, c k • bqMin q (u k) := by
    simp [bqVec]
  rw [← h]
  exact PiLp.norm_apply_le _ 0

/-! ### The polarization identity -/

theorem freeResC_one_sub (s : ℂ) (hs : 0 < s.re) :
    freeResC 1 - freeResC s = (s - 1) • (freeResC 1 * freeResC s) :=
  freeResC_sub_freeResC (by norm_num) hs

theorem freeResC_one_sub' (s : ℂ) (hs : 0 < s.re) :
    freeResC 1 - freeResC s = (s - 1) • (freeResC s * freeResC 1) := by
  have h := freeResC_sub_freeResC hs (show (0 : ℝ) < (1 : ℂ).re by norm_num)
  have e : freeResC 1 - freeResC s = -(freeResC s - freeResC 1) := (neg_sub _ _).symm
  rw [e, h, show (s - 1 : ℂ) = -(1 - s) by ring]
  exact (neg_smul (1 - s) (freeResC s * freeResC 1)).symm

theorem norm_smul_fastResC_le {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (q : Plane → ℝ) :
    ‖a • fastResC q 1‖ ≤ 1 / 2 := by
  rw [norm_smul]
  calc ‖a‖ * ‖fastResC q 1‖ ≤ 1 / 2 * 1 :=
        mul_le_mul ha (norm_fastResC_one_le q) (norm_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

theorem isUnit_one_add_smul_fastResC {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (q : Plane → ℝ) :
    IsUnit (1 + a • fastResC q 1) := by
  have h : ‖-(a • fastResC q 1)‖ < 1 := by
    rw [norm_neg]; linarith [norm_smul_fastResC_le ha q]
  have := (Units.oneSub _ h).isUnit
  rwa [Units.val_oneSub, sub_neg_eq_add] at this

/-- `‖(1 + a G_{1,q})⁻¹‖ ≤ 2` for `‖a‖ ≤ 1/2`. -/
theorem norm_ringInverse_le {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (q : Plane → ℝ) :
    ‖Ring.inverse (1 + a • fastResC q 1)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  set x := Ring.inverse (1 + a • fastResC q 1) y
  have hx : x + (a • fastResC q 1) x = y := by
    have := Ring.mul_inverse_cancel _ (isUnit_one_add_smul_fastResC ha q)
    have h2 := congrArg (fun T : L2C →L[ℂ] L2C => T y) this
    simpa only [mul_apply_eq_comp, add_apply, one_apply_eq_self] using h2
  have h3 : ‖(a • fastResC q 1) x‖ ≤ 1 / 2 * ‖x‖ :=
    ((a • fastResC q 1).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_smul_fastResC_le ha q) (norm_nonneg x))
  have h4 : ‖x‖ ≤ ‖y‖ + ‖(a • fastResC q 1) x‖ := by
    rw [← hx]
    calc ‖x‖ = ‖(x + (a • fastResC q 1) x) - (a • fastResC q 1) x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- **Polarization** (lines 1586–1588): `(1 + P G(s) P)⁻¹ = R₁ + a R₁ P G₁ N G₁ P R₁` for
`a = s − 1`, `‖a‖ ≤ 1/2`, `N = (1 + a G_{1,q})⁻¹`. -/
theorem ringInverse_one_add_bsOpC {q : Plane → ℝ} {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 2) :
    Ring.inverse (1 + bsOpC q s) = Ring.inverse (1 + bsOpC q 1) + (s - 1) •
      (Ring.inverse (1 + bsOpC q 1) * (sqrtMulC q * (freeResC 1 *
        (Ring.inverse (1 + (s - 1) • fastResC q 1) * (freeResC 1 *
          (sqrtMulC q * Ring.inverse (1 + bsOpC q 1))))))) := by
  have hre : 0 < s.re := by
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.1 (h1.trans hs)).1]
  have hu₁ := isUnit_one_add_bsOpC_one q
  have huN := isUnit_one_add_smul_fastResC hs q
  obtain ⟨h1, h2⟩ := polar_units (s - 1) (G := freeResC 1) (Gs := freeResC s)
    (P := sqrtMulC q) (R₁ := Ring.inverse (1 + bsOpC q 1))
    (N := Ring.inverse (1 + (s - 1) • fastResC q 1)) (freeResC_one_sub s hre)
    (freeResC_one_sub' s hre) (Ring.mul_inverse_cancel _ hu₁) (Ring.inverse_mul_cancel _ hu₁)
    (Ring.mul_inverse_cancel _ huN) (Ring.inverse_mul_cancel _ huN)
  exact Ring.inverse_unit ⟨_, _, h1, h2⟩

/-- **The polarized form** (lines 1586–1588): for `u = G(s̄) f`, `u' = G(s) f'`,
`⟪f, (G(s) − G_{s,q}) f'⟫ = ⟪B_q u, B_q u'⟫ + a ⟪v, (1 + a G_{1,q})⁻¹ v'⟫`, `a = s − 1`. -/
theorem inner_sub_fastResC (q : Plane → ℝ) {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 2) (f f' : L2C) :
    ⟪f, (freeResC s - fastResC q s) f'⟫_ℂ =
      ⟪bqVec q (freeResC (conj s) f), bqVec q (freeResC s f')⟫_ℂ +
        (s - 1) * ⟪bqMin q (freeResC (conj s) f),
          Ring.inverse (1 + (s - 1) • fastResC q 1) (bqMin q (freeResC s f'))⟫_ℂ := by
  have e1 : (freeResC s - fastResC q s) f' = freeResC s (sqrtMulC q
      (Ring.inverse (1 + bsOpC q s) (sqrtMulC q (freeResC s f')))) := by
    simp only [fastResC, sub_sub_cancel]
    rfl
  rw [e1, ← ContinuousLinearMap.adjoint_inner_left, adjoint_freeResC,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_sqrtMulC, ringInverse_one_add_bsOpC hs,
    add_apply, inner_add_right, inner_bqVec, smul_apply, inner_smul_right]
  congr 2
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_ringInverse_one_add_bsOpC_one,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_sqrtMulC,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_freeResC, map_one]
  rfl

end LTSmallExp.Comparison.FastF
