import LTSmallExp.Comparison.Reduction.BandFastFOps

/-!
# Section 9: (fastF), the norms

(paper, lines 1576–1590.) `‖F‖ ≤ Cg^{−C}λ` and `‖F‖^{3/2}_{𝔖_{3/2}} ≤ Cg^{−C}λ^{3/2} Σ e_{iℓ}` from
(cubes) for `c ↦ B_q U`. By the polarization identity (`FastF.inner_sub_fastResC`),
`F(z) = λ X(z̄)^* X(z) + λa V(z̄)^* N V(z)`, where `X(z)` is the family of the columns
`B_q u_k(z)`, `V(z)` that of the minimizers `v_k(z)` (the first components of the columns),
`a = e^{2z} − 1` and `N = (1 + aG_{1,q})⁻¹`, `‖N‖ ≤ 2` once `|a| ≤ 1/2`. The bounds follow from
the Hölder inequality for operator matrices (`schattenPow_sesqMatrix_le`) and its spectral case
`specNorm_sesqMatrix_le`.

* `BandSites.Fm_eq`, `BandSites.Fm_bounds`: the factorization and the bounds for any band, from
  bounds on the columns at `z` and `z̄`; they serve configurations and compact configurations.
* `fastF_of_cubesBq : CubesBqStatement → FastFStatement` and
  `compactFastF_of_cubesBq : CompactCubesBqStatement → CompactFastFStatement`.
-/

open MeasureTheory Matrix Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-! ### The spectral norm of an operator matrix -/

section Spectral

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F]

/-- `‖(⟪v_i, M w_j⟫)‖ ≤ ‖M‖ ‖v‖ ‖w‖`, the spectral case of `schattenPow_sesqMatrix_le`. -/
theorem specNorm_sesqMatrix_le (v : m → F) (M : E →L[𝕜] F) (w : n → E) :
    specNorm (sesqMatrix v M w) ≤ ‖M‖ * (famSingularValue 𝕜 v 0 * famSingularValue 𝕜 w 0) := by
  obtain ⟨d, u, hu, hexp⟩ : ∃ (d : ℕ) (u : Fin d → F), Orthonormal 𝕜 u ∧
      ∀ i z, inner 𝕜 (v i) z = ∑ a, starRingEnd 𝕜 (inner 𝕜 (u a) (v i)) * inner 𝕜 (u a) z := by
    let K := Submodule.span 𝕜 (Set.range v)
    have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    let b := stdOrthonormalBasis 𝕜 K
    refine ⟨_, fun a => (b a : F), b.orthonormal.comp_linearIsometry K.subtypeₗᵢ, fun i z => ?_⟩
    have hvi : v i = ∑ a, inner 𝕜 (b a : F) (v i) • (b a : F) := by
      have h := congrArg (fun x : K => (x : F))
        (b.sum_repr' (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : K))
      simpa [Submodule.coe_inner] using h.symm
    conv_lhs => rw [hvi]
    simp only [sum_inner, inner_smul_left]
  set V : Matrix (Fin d) m 𝕜 := Matrix.of fun a i => inner 𝕜 (u a) (v i) with hV
  set U : Matrix (Fin d) n 𝕜 := Matrix.of fun a j => inner 𝕜 (u a) (M (w j)) with hU
  have hsesq : sesqMatrix v M w = Vᴴ * U := by
    ext i j
    simp only [sesqMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hV, hU,
      RCLike.star_def]
    exact hexp i (M (w j))
  have hVk : ∀ k, famSingularValue 𝕜 v k = singularValue V k := by
    intro k
    rw [famSingularValue_eq_sqrtEig, singularValue_eq_sqrtEig]
    refine congrFun (MinMax.sqrtEig_congr _ _ ?_) k
    ext i j
    simp only [gram_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hV,
      RCLike.star_def]
    exact hexp i (v j)
  have hUk : ∀ k, singularValue U k ≤ ‖M‖ * famSingularValue 𝕜 w k := by
    intro k
    rw [singularValue_eq_sqrtEig, famSingularValue_eq_sqrtEig]
    refine MinMax.sqrtEig_le_mul_of_le (isSqrtForm_conjTranspose_mul_self U) (isSqrtForm_gram w)
      (norm_nonneg M) (fun c => ?_) k
    beta_reduce
    have hUc : ∀ a, (Matrix.toEuclideanLin U c).ofLp a =
        inner 𝕜 (u a) (M (∑ j, c.ofLp j • w j)) := by
      intro a
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, hU,
        Matrix.of_apply, map_sum, map_smul, _root_.inner_sum, _root_.inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hbes : ‖Matrix.toEuclideanLin U c‖ ^ 2 ≤ ‖M (∑ j, c.ofLp j • w j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hUc]
      exact hu.sum_inner_products_le _
    exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hbes).trans
      (M.le_opNorm _)
  rw [specNorm, hsesq]
  calc singularValue (Vᴴ * U) (0 + 0) ≤ singularValue Vᴴ 0 * singularValue U 0 :=
        singularValue_mul_le _ _ _ _
    _ = famSingularValue 𝕜 v 0 * singularValue U 0 := by rw [singularValue_conjTranspose, hVk]
    _ ≤ famSingularValue 𝕜 v 0 * (‖M‖ * famSingularValue 𝕜 w 0) :=
        mul_le_mul_of_nonneg_left (hUk 0) (famSingularValue_nonneg _ _)
    _ = ‖M‖ * (famSingularValue 𝕜 v 0 * famSingularValue 𝕜 w 0) := by ring

theorem famSchattenPow_le_of_norm_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    {s : ℝ} (hs : 0 ≤ s) (v : n → E) (w : n → G)
    (h : ∀ c : n → 𝕜, ‖∑ i, c i • v i‖ ≤ ‖∑ i, c i • w i‖) :
    famSchattenPow 𝕜 s v ≤ famSchattenPow 𝕜 s w :=
  Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (famSingularValue_nonneg v k)
    (famSingularValue_le_of_norm_le v w h k) hs

/-- `‖v‖^{3/2}_{𝔖₃} = (‖v‖³_{𝔖₃})^{1/2}`. -/
theorem famSchattenNorm_three_rpow (v : n → E) :
    famSchattenNorm 𝕜 3 v ^ (3 / 2 : ℝ) = Real.sqrt (famSchattenPow 𝕜 3 v) := by
  rw [famSchattenNorm, ← Real.rpow_mul (famSchattenPow_nonneg 3 v), Real.sqrt_eq_rpow]
  norm_num

end Spectral

namespace FastF

theorem two_rpow_three_halves_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  have h0 : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by positivity
  have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith

/-- On the band rectangle of size `d ≤ 1/12`, `|e^{2z} − 1| ≤ 1/2`. -/
theorem norm_exp_two_mul_sub_one_le {d : ℝ} (hd : d ≤ 1 / 12) {z : ℂ} (hz : z ∈ bandRect d) :
    ‖Complex.exp (2 * z) - 1‖ ≤ 1 / 2 := by
  obtain ⟨hx, hy⟩ := hz
  have hz1 := Complex.norm_le_abs_re_add_abs_im z
  have h2 : ‖2 * z‖ = 2 * ‖z‖ := by rw [norm_mul]; norm_num
  have h3 : ‖2 * z‖ ≤ 1 := by rw [h2]; linarith
  calc ‖Complex.exp (2 * z) - 1‖ ≤ 2 * ‖2 * z‖ := Complex.norm_exp_sub_one_le h3
    _ ≤ 1 / 2 := by rw [h2]; linarith

theorem eventually_d₀'_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ ε := by
  have hc : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    simpa [Real.zero_rpow (show (30 / 1000 : ℝ) ≠ 0 by norm_num)] using this
  exact (hc.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hε)

end FastF

/-! ### The factorization and the bounds for a band -/

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

theorem bqCol_eq (κc : BandConsts) (k : Fin S.nAct) (z : ℂ) :
    S.bqCol κc k z = FastF.bqVec S.qb (S.actField κc (S.site k) z) := rfl

theorem bqMin_eq (κc : BandConsts) (i : ι) (z : ℂ) :
    S.bqMin κc i z = FastF.bqMin S.qb (S.actField κc i z) := rfl

theorem freeResC_conj_actSrc (κc : BandConsts) (i : ι) (z : ℂ) :
    freeResC (conj (Complex.exp (2 * z))) (S.actSrc κc i (conj z)) = S.actField κc i (conj z) := by
  rw [actField, exp_two_mul_conj]

/-- **The factorization of `F`** (lines 1586–1588): for `|a| ≤ 1/2`, `a = e^{2z} − 1`,
`F(z) = λ X(z̄)^* X(z) + λa V(z̄)^* (1 + aG_{1,q})⁻¹ V(z)` with the columns `X = B_q U` and the
minimizers `V`. -/
theorem Fm_eq (lam : ℝ) (κc : BandConsts) {z : ℂ} (hz : ‖Complex.exp (2 * z) - 1‖ ≤ 1 / 2) :
    S.Fm lam κc z =
      sesqMatrix (fun k => S.bqCol κc k (conj z))
          ((lam : ℂ) • ContinuousLinearMap.id ℂ (PiLp 2 fun _ : Fin 4 => L2C))
          (fun k => S.bqCol κc k z) +
        sesqMatrix (fun k => S.bqMin κc (S.site k) (conj z))
          (((lam : ℂ) * (Complex.exp (2 * z) - 1)) •
            Ring.inverse (1 + (Complex.exp (2 * z) - 1) • fastResC S.qb 1))
          (fun k => S.bqMin κc (S.site k) z) := by
  ext k l
  simp only [Fm, Matrix.of_apply, Matrix.add_apply, sesqMatrix, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right]
  rw [FastF.inner_sub_fastResC S.qb hz, S.freeResC_conj_actSrc]
  simp only [bqCol_eq, bqMin_eq, actField]
  ring

/-- **The bounds for a band** (lines 1586–1590): from `‖X(z)‖, ‖X(z̄)‖ ≤ B` and
`‖X(z)‖³_{𝔖₃}, ‖X(z̄)‖³_{𝔖₃} ≤ E` for the columns of `c ↦ B_q U`,
`‖F(z)‖ ≤ 2λB²` and `‖F(z)‖^{3/2}_{𝔖_{3/2}} ≤ 12λ^{3/2}E`. -/
theorem Fm_bounds {lam : ℝ} (hlam : 0 ≤ lam) (κc : BandConsts) {z : ℂ}
    (hz : ‖Complex.exp (2 * z) - 1‖ ≤ 1 / 2) {B E : ℝ}
    (h1 : famSingularValue ℂ (fun k => S.bqCol κc k z) 0 ≤ B)
    (h1' : famSingularValue ℂ (fun k => S.bqCol κc k (conj z)) 0 ≤ B)
    (h3 : famSchattenPow ℂ 3 (fun k => S.bqCol κc k z) ≤ E)
    (h3' : famSchattenPow ℂ 3 (fun k => S.bqCol κc k (conj z)) ≤ E) :
    specNorm (S.Fm lam κc z) ≤ 2 * lam * B ^ 2 ∧
      schattenPow (3 / 2) (S.Fm lam κc z) ≤ 12 * lam ^ (3 / 2 : ℝ) * E := by
  set X := fun k => S.bqCol κc k z
  set Xc := fun k => S.bqCol κc k (conj z)
  set V := fun k => S.bqMin κc (S.site k) z
  set Vc := fun k => S.bqMin κc (S.site k) (conj z)
  set a := Complex.exp (2 * z) - 1
  set N := Ring.inverse (1 + a • fastResC S.qb 1)
  set M₁ := (lam : ℂ) • ContinuousLinearMap.id ℂ (PiLp 2 fun _ : Fin 4 => L2C)
  set M₂ := ((lam : ℂ) * a) • N
  have hB : 0 ≤ B := (famSingularValue_nonneg _ _).trans h1
  have hE : 0 ≤ E := (famSchattenPow_nonneg _ _).trans h3
  have hdom : ∀ w : ℂ, ∀ c : Fin S.nAct → ℂ, ‖∑ i, c i • S.bqMin κc (S.site i) w‖ ≤
      ‖∑ i, c i • S.bqCol κc i w‖ := fun w c =>
    FastF.norm_sum_bqMin_le S.qb (fun k => S.actField κc (S.site k) w) c
  have hV : famSingularValue ℂ V 0 ≤ B :=
    (famSingularValue_le_of_norm_le V X (hdom z) 0).trans h1
  have hVc : famSingularValue ℂ Vc 0 ≤ B :=
    (famSingularValue_le_of_norm_le Vc Xc (hdom (conj z)) 0).trans h1'
  have hV3 : famSchattenPow ℂ 3 V ≤ E :=
    (famSchattenPow_le_of_norm_le (by norm_num) V X (hdom z)).trans h3
  have hVc3 : famSchattenPow ℂ 3 Vc ≤ E :=
    (famSchattenPow_le_of_norm_le (by norm_num) Vc Xc (hdom (conj z))).trans h3'
  have hM₁ : ‖M₁‖ ≤ lam := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam]
    calc lam * ‖ContinuousLinearMap.id ℂ (PiLp 2 fun _ : Fin 4 => L2C)‖ ≤ lam * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) hlam
      _ = lam := mul_one lam
  have hM₂ : ‖M₂‖ ≤ lam := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam]
    have hN := FastF.norm_ringInverse_le hz S.qb
    calc lam * ‖a‖ * ‖N‖ ≤ lam * (1 / 2) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz hlam) hN (norm_nonneg _) (by positivity)
      _ = lam := by ring
  rw [S.Fm_eq lam κc hz]
  constructor
  · have hA := specNorm_sesqMatrix_le Xc M₁ X
    have hA' := specNorm_sesqMatrix_le Vc M₂ V
    have hX := famSingularValue_nonneg (𝕜 := ℂ) X 0
    have hXc := famSingularValue_nonneg (𝕜 := ℂ) Xc 0
    have hV0 := famSingularValue_nonneg (𝕜 := ℂ) V 0
    have hVc0 := famSingularValue_nonneg (𝕜 := ℂ) Vc 0
    have e1 : ‖M₁‖ * (famSingularValue ℂ Xc 0 * famSingularValue ℂ X 0) ≤ lam * (B * B) :=
      mul_le_mul hM₁ (mul_le_mul h1' h1 hX hB) (by positivity) hlam
    have e2 : ‖M₂‖ * (famSingularValue ℂ Vc 0 * famSingularValue ℂ V 0) ≤ lam * (B * B) :=
      mul_le_mul hM₂ (mul_le_mul hVc hV hV0 hB) (by positivity) hlam
    calc specNorm _ = singularValue _ (0 + 0) := rfl
      _ ≤ singularValue (sesqMatrix Xc M₁ X) 0 + singularValue (sesqMatrix Vc M₂ V) 0 :=
          singularValue_add_le _ _ 0 0
      _ ≤ lam * (B * B) + lam * (B * B) := add_le_add (hA.trans e1) (hA'.trans e2)
      _ = 2 * lam * B ^ 2 := by ring
  · have hp : (1 : ℝ) / (3 / 2) = 1 / 3 + 1 / 3 := by norm_num
    have hA := schattenPow_sesqMatrix_le (by norm_num) (by norm_num) (by norm_num) hp Xc M₁ X
    have hA' := schattenPow_sesqMatrix_le (by norm_num) (by norm_num) (by norm_num) hp Vc M₂ V
    rw [famSchattenNorm_three_rpow, famSchattenNorm_three_rpow] at hA hA'
    have hsq : ∀ x y : ℝ, 0 ≤ x → x ≤ E → 0 ≤ y → y ≤ E → Real.sqrt x * Real.sqrt y ≤ E := by
      intro x y hx hxE hy hyE
      calc Real.sqrt x * Real.sqrt y ≤ Real.sqrt E * Real.sqrt E :=
            mul_le_mul (Real.sqrt_le_sqrt hxE) (Real.sqrt_le_sqrt hyE) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = E := Real.mul_self_sqrt hE
    have hl : 0 ≤ lam ^ (3 / 2 : ℝ) := by positivity
    have e1 : 2 * ‖M₁‖ ^ (3 / 2 : ℝ) * Real.sqrt (famSchattenPow ℂ 3 Xc) *
        Real.sqrt (famSchattenPow ℂ 3 X) ≤ 2 * lam ^ (3 / 2 : ℝ) * E := by
      rw [mul_assoc (2 * _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hM₁ (by norm_num)) (by norm_num))
        (hsq _ _ (famSchattenPow_nonneg _ _) h3' (famSchattenPow_nonneg _ _) h3)
        (by positivity) (by positivity)
    have e2 : 2 * ‖M₂‖ ^ (3 / 2 : ℝ) * Real.sqrt (famSchattenPow ℂ 3 Vc) *
        Real.sqrt (famSchattenPow ℂ 3 V) ≤ 2 * lam ^ (3 / 2 : ℝ) * E := by
      rw [mul_assoc (2 * _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hM₂ (by norm_num)) (by norm_num))
        (hsq _ _ (famSchattenPow_nonneg _ _) hVc3 (famSchattenPow_nonneg _ _) hV3)
        (by positivity) (by positivity)
    have h2 := FastF.two_rpow_three_halves_le
    calc schattenPow (3 / 2) _ ≤ 2 ^ (3 / 2 : ℝ) * (schattenPow (3 / 2) (sesqMatrix Xc M₁ X) +
          schattenPow (3 / 2) (sesqMatrix Vc M₂ V)) := schattenPow_add_le (by norm_num) _ _
      _ ≤ 3 * (2 * lam ^ (3 / 2 : ℝ) * E + 2 * lam ^ (3 / 2 : ℝ) * E) :=
          mul_le_mul h2 (add_le_add (hA.trans e1) (hA'.trans e2))
            (add_nonneg (schattenPow_nonneg _ _) (schattenPow_nonneg _ _)) (by norm_num)
      _ = 12 * lam ^ (3 / 2 : ℝ) * E := by ring

end BandSites

/-! ### (fastF), norms -/

namespace FastF

/-- The constants: `2λ(Cg^{−C})² ≤ C'g^{−C'}λ` and `12λ^{3/2}Cg^{−C}e ≤ C'g^{−C'}λ^{3/2}e` for
`C' = 2C + 2C² + 12C`, `0 < g < 1`. -/
theorem constants {C g lam l32 e : ℝ} (hC : 0 < C) (hg0 : 0 < g) (hg1 : g < 1) (hlam : 0 ≤ lam)
    (hl32 : 0 ≤ l32) (he : 0 ≤ e) :
    2 * lam * (C * g ^ (-C)) ^ 2 ≤
        (2 * C + 2 * C ^ 2 + 12 * C) * g ^ (-(2 * C + 2 * C ^ 2 + 12 * C)) * lam ∧
      12 * l32 * (C * g ^ (-C) * e) ≤
        (2 * C + 2 * C ^ 2 + 12 * C) * g ^ (-(2 * C + 2 * C ^ 2 + 12 * C)) * l32 * e := by
  set C' := 2 * C + 2 * C ^ 2 + 12 * C
  have hgC' : 0 ≤ g ^ (-C') := by positivity
  have h2 : (g ^ (-C)) ^ 2 ≤ g ^ (-C') := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg0 hg1.le (by push_cast; nlinarith)
  have h1 : g ^ (-C) ≤ g ^ (-C') :=
    Real.rpow_le_rpow_of_exponent_ge hg0 hg1.le (by nlinarith)
  constructor
  · rw [mul_pow]
    calc 2 * lam * (C ^ 2 * (g ^ (-C)) ^ 2) ≤ 2 * lam * (C ^ 2 * g ^ (-C')) := by gcongr
      _ = (2 * C ^ 2) * g ^ (-C') * lam := by ring
      _ ≤ C' * g ^ (-C') * lam := by gcongr; nlinarith
  · calc 12 * l32 * (C * g ^ (-C) * e) ≤ 12 * l32 * (C * g ^ (-C') * e) := by gcongr
      _ = (12 * C) * g ^ (-C') * l32 * e := by ring
      _ ≤ C' * g ^ (-C') * l32 * e := by gcongr; nlinarith

end FastF

/-- **(fastF), norms** (lines 1576–1590), from (cubes) for `c ↦ B_q U`. -/
theorem fastF_of_cubesBq (h : CubesBqStatement) : FastFStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC, hcub⟩ := h c β hc hβ κc hρ hρ1 hcξ hCξ
  refine ⟨2 * C + 2 * C ^ 2 + 12 * C, by positivity, fun ν c₀ CZ M hν hν2 hc₀ hCZ hM => ?_⟩
  filter_upwards [hcub ν c₀ CZ hν hν2 hc₀ hCZ,
    FastF.eventually_d₀'_le (by norm_num : (0 : ℝ) < 1 / 12),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hg hd hg01
  intro ι _ cfg hB hH hS n z hz
  obtain ⟨h1, h3⟩ := hg ι cfg hB hH hS n z hz
  obtain ⟨h1', h3'⟩ := hg ι cfg hB hH hS n _ (conj_mem_bandRect hz)
  have hlam : 0 ≤ g ^ M := Real.rpow_nonneg hg01.1.le M
  obtain ⟨hspec, hsch⟩ := (cfg.bandSites g c₀ CZ β n).Fm_bounds hlam κc
    (FastF.norm_exp_two_mul_sub_one_le hd hz) h1 h1' h3 h3'
  have he : 0 ≤ (cfg.bandSites g c₀ CZ β n).eSum κc :=
    nonneg_of_mul_nonneg_right ((famSchattenPow_nonneg _ _).trans h3)
      (mul_pos hC (Real.rpow_pos_of_pos hg01.1 _))
  obtain ⟨k1, k2⟩ := FastF.constants (l32 := (g ^ M) ^ (3 / 2 : ℝ)) hC hg01.1 hg01.2
    hlam (Real.rpow_nonneg hlam _) he
  exact ⟨hspec.trans k1, hsch.trans k2⟩

/-- **(fastF), norms, compact case** (lines 1576–1590, 1712), from (cubes) for `c ↦ B_q U`. -/
theorem compactFastF_of_cubesBq (h : CompactCubesBqStatement) : CompactFastFStatement := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC, hcub⟩ := h β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨2 * C + 2 * C ^ 2 + 12 * C, by positivity, fun ν M hν hν2 hM => ?_⟩
  filter_upwards [hcub ν hν hν2, FastF.eventually_d₀'_le (by norm_num : (0 : ℝ) < 1 / 12),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hg hd hg01
  intro ι _ cc hH hS n z hz
  obtain ⟨h1, h3⟩ := hg ι cc hH hS n z hz
  obtain ⟨h1', h3'⟩ := hg ι cc hH hS n _ (conj_mem_bandRect hz)
  have hlam : 0 ≤ g ^ M := Real.rpow_nonneg hg01.1.le M
  obtain ⟨hspec, hsch⟩ := (cc.bandSites g n).Fm_bounds hlam κc
    (FastF.norm_exp_two_mul_sub_one_le hd hz) h1 h1' h3 h3'
  have he : 0 ≤ (cc.bandSites g n).eSum κc :=
    nonneg_of_mul_nonneg_right ((famSchattenPow_nonneg _ _).trans h3)
      (mul_pos hC (Real.rpow_pos_of_pos hg01.1 _))
  obtain ⟨k1, k2⟩ := FastF.constants (l32 := (g ^ M) ^ (3 / 2 : ℝ)) hC hg01.1 hg01.2
    hlam (Real.rpow_nonneg hlam _) he
  exact ⟨hspec.trans k1, hsch.trans k2⟩

end LTSmallExp.Comparison
