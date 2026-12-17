import LTSmallExp.Comparison.TraceExp.ElimTraceInv
import LTSmallExp.Comparison.TraceExp.ElimTraceCauchy
import LTSmallExp.Comparison.TraceExp.IndexMatrix
import LTSmallExp.Comparison.TraceExp.ExpansionAux
import LTSmallExp.Comparison.TraceExp.ElimColOpsBound

/-!
# Section 10: the imaginary part of the band matrix

(paper, lines 1790–1797.) For `|x| ≤ 0.65d`, `0 < y ≤ 0.6d`, `z = x + iy` and `0 ≤ t ≤ 1`,
`Im(D + tH) ≤ −y/2`, `H = Q + J′ + S′`. The diagonal `D` has `Im D = −y`. The analytic part
`Q + J₀ + S₀ − B^#G_{A₀}B` has norm `O(d/C_s + e^{−c′K})` on the band rectangle and is real
symmetric on the real axis, so by Cauchy's estimate its imaginary part is
`O(y(1/C_s + e^{−c′K}/d))`; `8π diag(A′)` is real. For the remaining term, with `b = B(z)v`,
`b̃ = B(z̄)v` and `s = e^{2z}`,

  `Im⟨b̃, G_A b⟩ ≤ −Im s ‖G_A b‖² + ‖b̃ − b‖ ‖G_A b‖ ≤ ‖b̃ − b‖²/(4 Im s)`,

and `‖b̃ − b‖ = O(y e^{−c′K/2}/d)` by Cauchy's estimate, `Im s ≥ y/4`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

variable {N : ℕ}

/-! ### Quadratic forms -/

theorem star_dotProduct_mulVec_add (A B : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ ((A + B) *ᵥ u) = star u ⬝ᵥ (A *ᵥ u) + star u ⬝ᵥ (B *ᵥ u) := by
  rw [add_mulVec, dotProduct_add]

theorem star_dotProduct_mulVec_smul (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ ((c • A) *ᵥ u) = c * star u ⬝ᵥ (A *ᵥ u) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem re_star_dotProduct_self (u : Fin N → ℂ) : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
  rw [star_dotProduct_self_eq_vnorm, Complex.ofReal_re, vnorm_sq]

theorem norm_star_dotProduct_mulVec_le (M : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ specNorm M * (star u ⬝ᵥ u).re := by
  have h1 := norm_star_dotProduct_le u (M *ᵥ u)
  have h2 : vnorm (M *ᵥ u) ≤ specNorm M * vnorm u := by
    have := norm_toEuclideanLin_le M (WithLp.toLp 2 u)
    rwa [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at this
  rw [star_dotProduct_self_eq_vnorm, Complex.ofReal_re]
  calc ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ vnorm u * vnorm (M *ᵥ u) := h1
    _ ≤ vnorm u * (specNorm M * vnorm u) :=
        mul_le_mul_of_nonneg_left h2 (vnorm_nonneg _)
    _ = specNorm M * vnorm u ^ 2 := by ring

theorem conj_star_dotProduct_mulVec (M : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    conj (star u ⬝ᵥ (M *ᵥ u)) = star u ⬝ᵥ (Mᴴ *ᵥ u) := by
  simp only [dotProduct, mulVec, conjTranspose_apply, map_sum, map_mul, Pi.star_apply,
    RCLike.star_def, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem im_star_dotProduct_diagonal_ofReal (d : Fin N → ℝ) (u : Fin N → ℂ) :
    (star u ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ u)).im = 0 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_im]

theorem im_star_dotProduct_markDiag (zm : Fin N → ℝ) (z : ℂ) (u : Fin N → ℂ) :
    (star u ⬝ᵥ (markDiag zm z *ᵥ u)).im = -z.im * (star u ⬝ᵥ u).re := by
  rw [re_star_dotProduct_self]
  simp only [markDiag, dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def,
    Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.ofReal_im]
  ring

/-- `u* (⟨a_i, T b_j⟩)_{ij} u = ⟨Σ u_i a_i, T Σ u_j b_j⟩`. -/
theorem star_dotProduct_of_inner (a b : Fin N → L2C) (T : L2C →L[ℂ] L2C) (u : Fin N → ℂ) :
    star u ⬝ᵥ ((Matrix.of fun i j => ⟪a i, T (b j)⟫_ℂ) *ᵥ u) =
      ⟪∑ i, u i • a i, T (∑ j, u j • b j)⟫_ℂ := by
  simp only [map_sum, map_smul, _root_.inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply,
    RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem differentiableAt_star_dotProduct_mulVec {M : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z) (u : Fin N → ℂ) :
    DifferentiableAt ℂ (fun w => star u ⬝ᵥ (M w *ᵥ u)) z := by
  simp only [dotProduct, mulVec]
  exact DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul
    (DifferentiableAt.fun_sum fun j _ => (h i j).mul (differentiableAt_const _))

/-! ### The resolvent bound -/

/-- `Im ⟨a, G_W(s) b⟩ ≤ ‖a − b‖²/(4 Im s)` for `Im s > 0`. -/
theorem im_inner_potResC_le {W : Plane → ℝ} {s : ℂ} (hs : 0 < s.re) (him : 0 < s.im)
    (hu : IsUnit (1 - bsOpC W s)) (hu' : IsUnit (1 - bsOpC W (conj s))) (a b : L2C) :
    (⟪a, potResC W s b⟫_ℂ).im ≤ ‖a - b‖ ^ 2 / (4 * s.im) := by
  have h1 := im_inner_potResC hs hu hu' b
  have h2 : (⟪a - b, potResC W s b⟫_ℂ).im ≤ ‖a - b‖ * ‖potResC W s b‖ :=
    (Complex.im_le_norm _).trans (norm_inner_le_norm _ _)
  have e : ⟪a, potResC W s b⟫_ℂ = ⟪b, potResC W s b⟫_ℂ + ⟪a - b, potResC W s b⟫_ℂ := by
    rw [inner_sub_left]
    ring
  rw [e, Complex.add_im, h1, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * s.im * ‖potResC W s b‖ - ‖a - b‖)]

/-- `√W G_W √W = K + K (1 − K)⁻¹ K`. -/
theorem sqrtMulC_comp_potResC_comp (W : Plane → ℝ) (s : ℂ) :
    sqrtMulC W ∘L potResC W s ∘L sqrtMulC W =
      bsOpC W s + bsOpC W s ∘L Ring.inverse (1 - bsOpC W s) ∘L bsOpC W s := by
  simp only [potResC, bsOpC, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_assoc]

theorem norm_sqrtMulC_comp_potResC_comp_le {W : Plane → ℝ} {s : ℂ}
    (h1 : ‖bsOpC W s‖ ≤ 1 / 2) (h2 : ‖Ring.inverse (1 - bsOpC W s)‖ ≤ 2) :
    ‖sqrtMulC W ∘L potResC W s ∘L sqrtMulC W‖ ≤ 1 := by
  rw [sqrtMulC_comp_potResC_comp]
  have h0 := norm_nonneg (bsOpC W s)
  calc ‖bsOpC W s + bsOpC W s ∘L Ring.inverse (1 - bsOpC W s) ∘L bsOpC W s‖
      ≤ ‖bsOpC W s‖ + ‖bsOpC W s‖ * (‖Ring.inverse (1 - bsOpC W s)‖ * ‖bsOpC W s‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) h0
    _ ≤ 1 / 2 + 1 / 2 * (2 * (1 / 2)) := by gcongr
    _ = 1 := by norm_num

/-- `‖G_{A₀}‖` is bounded on the band rectangle by an absolute constant (`g ≤ 1`). -/
theorem norm_GA₀_le : ∃ MG : ℝ, 0 < MG ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ), D.Hyp Cu →
    ∀ z ∈ bandRect D.d, ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))‖ ≤ 2 →
      ‖D.GA₀ z‖ ≤ MG := by
  obtain ⟨Cf, hCf, hform⟩ := formBound_Y₀
  refine ⟨50 + 2 * (50 * Cf) ^ 2, by positivity, fun N D Cu hD z hz hinv => ?_⟩
  set s := Complex.exp (2 * z) with hsdef
  have hre : 1 / 50 ≤ s.re := re_exp_two_mul_ge hD.d_le hz
  have hs : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  obtain ⟨-, h2, h3, -⟩ := hform N D Cu hD s hs
  have hmin : 1 / 50 ≤ min 1 s.re := le_min (by norm_num) hre
  have hg9 : D.g ^ 9 ≤ 1 := pow_le_one₀ hD.g_pos.le hD.g_le
  have hb : Cf * D.g ^ 9 / min 1 s.re ≤ 50 * Cf := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hmin)]
    nlinarith [mul_le_mul_of_nonneg_left hg9 hCf.le, mul_le_mul_of_nonneg_left hmin hCf.le]
  have hG : ‖freeResC s‖ ≤ 50 := by
    refine (norm_freeResC_le hs).trans ?_
    rw [div_le_iff₀ hs]
    linarith
  have hGS : ‖freeResC s ∘L sqrtMulC D.Y₀‖ ≤ 50 * Cf := h2.trans hb
  have hSG : ‖sqrtMulC D.Y₀ ∘L freeResC s‖ ≤ 50 * Cf := h3.trans hb
  have e : D.GA₀ z = freeResC s + (freeResC s ∘L sqrtMulC D.Y₀) ∘L
      (Ring.inverse (1 - bsOpC D.Y₀ s) ∘L (sqrtMulC D.Y₀ ∘L freeResC s)) := by
    simp only [RealFormData.GA₀, potResC, ContinuousLinearMap.comp_assoc, hsdef]
  rw [e]
  calc ‖freeResC s + (freeResC s ∘L sqrtMulC D.Y₀) ∘L
        (Ring.inverse (1 - bsOpC D.Y₀ s) ∘L (sqrtMulC D.Y₀ ∘L freeResC s))‖
      ≤ ‖freeResC s‖ + ‖freeResC s ∘L sqrtMulC D.Y₀‖ *
        (‖Ring.inverse (1 - bsOpC D.Y₀ s)‖ * ‖sqrtMulC D.Y₀ ∘L freeResC s‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 50 + 50 * Cf * (2 * (50 * Cf)) := by gcongr
    _ = 50 + 2 * (50 * Cf) ^ 2 := by ring

/-- `Im e^{2z} ≥ y/4` for `|x| ≤ 0.65d`, `0 < y ≤ 0.6d`, `d ≤ 1`. -/
theorem im_exp_two_mul_ge {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hx : |z.re| ≤ 13 / 20 * d)
    (hy0 : 0 < z.im) (hy : z.im ≤ 3 / 5 * d) : z.im / 4 ≤ (Complex.exp (2 * z)).im := by
  have hd0 : 0 < d := by linarith
  rw [Complex.exp_im]
  have hre : (2 * z).re = 2 * z.re := by simp
  have him : (2 * z).im = 2 * z.im := by simp
  rw [hre, him]
  have hx1 := (abs_le.1 hx).1
  have he : Real.exp (-(7 / 5)) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.2 (by linarith)
  have hexp : 1 / 5 ≤ Real.exp (-(7 / 5)) := by
    have h1 : Real.exp (-(7 / 5)) = Real.exp (-1) * Real.exp (-(2 / 5)) := by
      rw [← Real.exp_add]; norm_num
    have h2 : 3 / 5 ≤ Real.exp (-(2 / 5)) := by linarith [Real.add_one_le_exp (-(2 / 5))]
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    rw [h1]
    nlinarith [Real.exp_pos (-1)]
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hsin : 2 / Real.pi * (2 * z.im) ≤ Real.sin (2 * z.im) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpi2 : 5 / 4 * z.im ≤ 2 / Real.pi * (2 * z.im) := by
    have e : 2 / Real.pi * (2 * z.im) = 4 * z.im / Real.pi := by ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hpi' hy0]
  calc z.im / 4 = 1 / 5 * (5 / 4 * z.im) := by ring
    _ ≤ Real.exp (2 * z.re) * Real.sin (2 * z.im) :=
        mul_le_mul (hexp.trans he) (hpi2.trans hsin) (by positivity) (Real.exp_pos _).le

namespace RealFormData

variable {Cu Cψ : ℝ} {D : RealFormData N} {P : ElimChoice}

/-- `Im(D + tH) ≤ −y/2` for `|x| ≤ 0.65d`, `0 < y ≤ 0.6d`, `0 ≤ t ≤ 1` (paper, lines
1790–1797), given the bounds `‖G_{A₀}‖ ≤ M_G`, `‖Q‖, ‖J₀‖ ≤ q` and the column bound `ε` for
`W₀` and `B` on the band rectangle, with `25(2q + (4π + M_G)ε)/d + 2500ε/d² ≤ 1/2`. -/
theorem imLe_band (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ)
    (hY : ∀ w ∈ bandRect D.d, ‖bsOpC D.Y₀ (Complex.exp (2 * w))‖ ≤ 1 / 2 ∧
      IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))) ∧
      ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))‖ ≤ 2)
    {MG q ε : ℝ} (hMG : ∀ w ∈ bandRect D.d, ‖D.GA₀ w‖ ≤ MG)
    (hQ : ∀ w ∈ bandRect D.d, specNorm (D.Q w) ≤ q)
    (hJ : ∀ w ∈ bandRect D.d, specNorm (D.J₀ w) ≤ q) (hε : 0 ≤ ε)
    (hcol : ∀ w ∈ bandRect D.d, ∀ c : Fin N → ℂ,
      ‖∑ i, c i • D.W₀ P i w‖ ^ 2 + ‖∑ i, c i • D.Bcol P i w‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2)
    (hsmall : 25 * (2 * q + (4 * Real.pi + MG) * ε) / D.d + 2500 * ε / D.d ^ 2 ≤ 1 / 2) :
    ∀ z ∈ upperRect D.d, |z.re| ≤ 13 / 20 * D.d → z.im ≤ 3 / 5 * D.d →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ImLe (z.im / 2) (markDiag D.zm z + (t : ℂ) • (D.Q z + D.Jp P z + D.extS P z)) := by
  intro z hz hx hy t ht
  rw [imLe_iff]
  intro u
  have hd := hD.d_pos
  have hy0 : 0 < z.im := hz.2.1
  have hzb : z ∈ bandRect D.d := ⟨hz.1, by rw [abs_of_pos hy0]; exact hz.2.2⟩
  have hzc : z ∈ cauchyRect D.d := ⟨hx, by rw [abs_of_pos hy0]; exact hy⟩
  have hU' : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))) :=
    fun w hw => (hY w hw).2.1
  have hA : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := re_star_dotProduct_self u
  have hA0 : 0 ≤ (star u ⬝ᵥ u).re := re_star_dotProduct_self_nonneg u
  set A := (star u ⬝ᵥ u).re with hAdef
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG z hzb)
  -- the columns
  have hFb : ∀ w ∈ bandRect D.d, ‖∑ j, u j • D.Bcol P j w‖ ^ 2 ≤ ε * A := fun w hw => by
    have := hcol w hw u
    rw [← hA] at this
    nlinarith [sq_nonneg ‖∑ j, u j • D.W₀ P j w‖]
  have hVb : ∀ w ∈ bandRect D.d, ‖∑ j, u j • D.W₀ P j w‖ ^ 2 ≤ ε * A := fun w hw => by
    have := hcol w hw u
    rw [← hA] at this
    nlinarith [sq_nonneg ‖∑ j, u j • D.Bcol P j w‖]
  have hprod : ∀ a b : ℝ, a ^ 2 ≤ ε * A → b ^ 2 ≤ ε * A → a * b ≤ ε * A := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b)]
  have hFd : ∀ w ∈ bandRect D.d, DifferentiableAt ℂ (fun w => ∑ j, u j • D.Bcol P j w) w :=
    fun w hw => DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_Bcol hD hC hU' j hw).const_smul (u j)
  -- the analytic part
  set φ : ℂ → ℂ := fun w => star u ⬝ᵥ ((D.Q w + D.J₀ w + D.S₀ P w) *ᵥ u) -
    ⟪∑ j, u j • D.Bcol P j (conj w), D.GA₀ w (∑ j, u j • D.Bcol P j w)⟫_ℂ with hφdef
  have hφd : DifferentiableOn ℂ φ (bandRect D.d) := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have hQ' := hD.Q_holo.differentiableAt ((isOpen_bandRect _).mem_nhds hw)
    have hJ' := hD.J₀_holo.differentiableAt ((isOpen_bandRect _).mem_nhds hw)
    have he : ∀ i j, DifferentiableAt ℂ (fun w => (D.Q w + D.J₀ w + D.S₀ P w) i j) w :=
      fun i j => ((differentiableAt_pi.1 (differentiableAt_pi.1 hQ' i) j).add
        (differentiableAt_pi.1 (differentiableAt_pi.1 hJ' i) j)).add
        (differentiableAt_S₀_apply hD hU' hw i j)
    have h1 : DifferentiableAt ℂ (fun w => star u ⬝ᵥ ((D.Q w + D.J₀ w + D.S₀ P w) *ᵥ u)) w :=
      differentiableAt_star_dotProduct_mulVec he u
    have hg : DifferentiableAt ℂ (fun w => D.GA₀ w (∑ j, u j • D.Bcol P j w)) w :=
      (differentiableAt_GA₀ hD hw (hU' w hw)).clm_apply (hFd w hw)
    have h2 : DifferentiableAt ℂ (fun w => ⟪∑ j, u j • D.Bcol P j (conj w),
        D.GA₀ w (∑ j, u j • D.Bcol P j w)⟫_ℂ) w :=
      DifferentiableAt.inner_conj (f := fun w => ∑ j, u j • D.Bcol P j w)
        (g := fun w => D.GA₀ w (∑ j, u j • D.Bcol P j w)) (hFd _ (conj_mem_bandRect hw)) hg
    exact h1.sub h2
  have hS₀ : ∀ w, star u ⬝ᵥ (D.S₀ P w *ᵥ u) = ((2 * Real.pi : ℝ) : ℂ) *
      ⟪∑ j, u j • D.W₀ P j (conj w), (1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀)
        (∑ j, u j • D.W₀ P j w)⟫_ℂ := by
    intro w
    have e : D.S₀ P w = ((2 * Real.pi : ℝ) : ℂ) • Matrix.of fun i j =>
        ⟪(fun i => D.W₀ P i (conj w)) i, (1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀)
          ((fun j => D.W₀ P j w) j)⟫_ℂ := by
      ext i j
      simp only [RealFormData.S₀, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [e, star_dotProduct_mulVec_smul, star_dotProduct_of_inner]
  have hφb : ∀ w ∈ bandRect D.d, ‖φ w‖ ≤ (2 * q + (4 * Real.pi + MG) * ε) * A := by
    intro w hw
    have hwc := conj_mem_bandRect hw
    have hop : ‖1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀‖ ≤ 2 := by
      have h1 := norm_sqrtMulC_comp_potResC_comp_le (hY w hw).1 (hY w hw).2.2
      have h2 : ‖(1 : L2C →L[ℂ] L2C)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact (norm_add_le _ _).trans (by unfold RealFormData.GA₀; linarith)
    have hq1 := (norm_star_dotProduct_mulVec_le (D.Q w) u).trans
      (mul_le_mul_of_nonneg_right (hQ w hw) hA0)
    have hq2 := (norm_star_dotProduct_mulVec_le (D.J₀ w) u).trans
      (mul_le_mul_of_nonneg_right (hJ w hw) hA0)
    have hs0 : ‖((2 * Real.pi : ℝ) : ℂ) * ⟪∑ j, u j • D.W₀ P j (conj w),
        (1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀) (∑ j, u j • D.W₀ P j w)⟫_ℂ‖ ≤
        4 * Real.pi * ε * A := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := (norm_inner_le_norm (𝕜 := ℂ) (∑ j, u j • D.W₀ P j (conj w))
        ((1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀) (∑ j, u j • D.W₀ P j w))).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      have h2 := hprod _ _ (hVb _ hwc) (hVb w hw)
      have h3 : ‖∑ j, u j • D.W₀ P j (conj w)‖ *
          (‖1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀‖ * ‖∑ j, u j • D.W₀ P j w‖) ≤
          2 * (ε * A) := by
        calc _ ≤ ‖∑ j, u j • D.W₀ P j (conj w)‖ * (2 * ‖∑ j, u j • D.W₀ P j w‖) := by
              gcongr
          _ = 2 * (‖∑ j, u j • D.W₀ P j (conj w)‖ * ‖∑ j, u j • D.W₀ P j w‖) := by ring
          _ ≤ 2 * (ε * A) := by gcongr
      calc 2 * Real.pi * ‖_‖ ≤ 2 * Real.pi * (2 * (ε * A)) := by gcongr; exact h1.trans h3
        _ = 4 * Real.pi * ε * A := by ring
    have h1 : ‖star u ⬝ᵥ ((D.Q w + D.J₀ w + D.S₀ P w) *ᵥ u)‖ ≤
        (2 * q + 4 * Real.pi * ε) * A := by
      rw [star_dotProduct_mulVec_add, star_dotProduct_mulVec_add, hS₀]
      calc _ ≤ ‖star u ⬝ᵥ (D.Q w *ᵥ u)‖ + ‖star u ⬝ᵥ (D.J₀ w *ᵥ u)‖ + ‖((2 * Real.pi : ℝ) : ℂ) *
            ⟪∑ j, u j • D.W₀ P j (conj w), (1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀)
              (∑ j, u j • D.W₀ P j w)⟫_ℂ‖ := norm_add₃_le
        _ ≤ q * A + q * A + 4 * Real.pi * ε * A := by gcongr
        _ = (2 * q + 4 * Real.pi * ε) * A := by ring
    have h2 : ‖⟪∑ j, u j • D.Bcol P j (conj w), D.GA₀ w (∑ j, u j • D.Bcol P j w)⟫_ℂ‖ ≤
        MG * ε * A := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖∑ j, u j • D.Bcol P j (conj w)‖ * (MG * ‖∑ j, u j • D.Bcol P j w‖) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hMG w hw) (norm_nonneg _))
        _ = MG * (‖∑ j, u j • D.Bcol P j (conj w)‖ * ‖∑ j, u j • D.Bcol P j w‖) := by ring
        _ ≤ MG * (ε * A) := mul_le_mul_of_nonneg_left (hprod _ _ (hFb _ hwc) (hFb w hw)) hMG0
        _ = MG * ε * A := by ring
    calc ‖φ w‖ ≤ _ := norm_sub_le _ _
      _ ≤ (2 * q + 4 * Real.pi * ε) * A + MG * ε * A := add_le_add h1 h2
      _ = (2 * q + (4 * Real.pi + MG) * ε) * A := by ring
  have hadj : ContinuousLinearMap.adjoint (D.GA₀ z) = D.GA₀ (conj z) := by
    simp only [RealFormData.GA₀]
    rw [adjoint_potResC, ← exp_two_mul_conj]
  have hφc : φ (conj z) = conj (φ z) := by
    simp only [hφdef, Complex.conj_conj, map_sub]
    rw [conj_star_dotProduct_mulVec, conjTranspose_add, conjTranspose_add, ← hD.Q_conj z hzb,
      ← hD.J₀_conj z hzb, ← ElimCol.S₀_conj (D := D) (P := P) z, inner_conj_symm,
      ← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hφim := abs_im_le_of_bandRect hd hφd hφb hzc hφc
  -- the resolvent term
  set s := Complex.exp (2 * z) with hsdef
  have hsre : 0 < s.re := re_exp_pos_band hD hzb
  have hsim : z.im / 4 ≤ s.im := im_exp_two_mul_ge hD.d_le hx hy0 hy
  have hsim0 : 0 < s.im := by linarith
  have hXu : IsUnit (1 - bsOpC D.Xκ s) :=
    isUnit_one_sub_bsOpC_of_im_ne (Hyp.measurable_Xκ hD) (Hyp.bddAbove_Xκ hD) hsre hsim0.ne'
  have hXu' : IsUnit (1 - bsOpC D.Xκ (conj s)) :=
    isUnit_one_sub_bsOpC_of_im_ne (Hyp.measurable_Xκ hD) (Hyp.bddAbove_Xκ hD)
      (by rwa [Complex.conj_re]) (by rw [Complex.conj_im]; exact neg_ne_zero.2 hsim0.ne')
  have hGA := im_inner_potResC_le hsre hsim0 hXu hXu' (∑ j, u j • D.Bcol P j (conj z))
    (∑ j, u j • D.Bcol P j z)
  have hFdiff : ‖(∑ j, u j • D.Bcol P j z) - ∑ j, u j • D.Bcol P j (conj z)‖ ≤
      50 * Real.sqrt (ε * A) / D.d * |z.im| :=
    norm_sub_conj_le_of_bandRect (f := fun w => ∑ j, u j • D.Bcol P j w) hd
      (fun w hw => (hFd w hw).differentiableWithinAt)
      (fun w hw => by
        rw [← Real.sqrt_sq (norm_nonneg (∑ j, u j • D.Bcol P j w))]
        exact Real.sqrt_le_sqrt (hFb w hw)) hzc
  have hFd2 : ‖(∑ j, u j • D.Bcol P j (conj z)) - ∑ j, u j • D.Bcol P j z‖ ^ 2 ≤
      2500 * (ε * A) / D.d ^ 2 * z.im ^ 2 := by
    rw [norm_sub_rev]
    have h := pow_le_pow_left₀ (norm_nonneg _) hFdiff 2
    rw [abs_of_pos hy0] at h
    calc _ ≤ (50 * Real.sqrt (ε * A) / D.d * z.im) ^ 2 := h
      _ = 2500 * Real.sqrt (ε * A) ^ 2 / D.d ^ 2 * z.im ^ 2 := by ring
      _ = 2500 * (ε * A) / D.d ^ 2 * z.im ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have h2 : (⟪∑ j, u j • D.Bcol P j (conj z), D.GA z (∑ j, u j • D.Bcol P j z)⟫_ℂ).im ≤
      2500 * ε * A / D.d ^ 2 * z.im := by
    refine hGA.trans ?_
    calc _ ≤ 2500 * (ε * A) / D.d ^ 2 * z.im ^ 2 / (4 * s.im) := by gcongr
      _ ≤ 2500 * (ε * A) / D.d ^ 2 * z.im ^ 2 / z.im := by
          gcongr
          linarith
      _ = 2500 * ε * A / D.d ^ 2 * z.im := by field_simp
  -- the decomposition
  have hm : D.Q z + D.Jp P z + D.extS P z = (D.Q z + D.J₀ z + D.S₀ P z) +
      ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) + D.extS P z := by
    simp only [RealFormData.Jp]
    abel
  have hext : star u ⬝ᵥ (D.extS P z *ᵥ u) =
      ⟪∑ j, u j • D.Bcol P j (conj z), D.GA z (∑ j, u j • D.Bcol P j z)⟫_ℂ -
        ⟪∑ j, u j • D.Bcol P j (conj z), D.GA₀ z (∑ j, u j • D.Bcol P j z)⟫_ℂ := by
    have e : D.extS P z = Matrix.of fun i j => ⟪(fun i => D.Bcol P i (conj z)) i,
        (D.GA z - D.GA₀ z) ((fun j => D.Bcol P j z) j)⟫_ℂ := rfl
    rw [e, star_dotProduct_of_inner, sub_apply, inner_sub_right]
  have hdiag : (star u ⬝ᵥ ((((8 * Real.pi : ℝ) : ℂ) •
      diagonal (fun i => (D.excA P i : ℂ))) *ᵥ u)).im = 0 := by
    rw [star_dotProduct_mulVec_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      im_star_dotProduct_diagonal_ofReal, mul_zero, zero_mul, add_zero]
  have hH : (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im ≤ z.im / 2 * A := by
    have hdec : (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im = (φ z).im +
        (⟪∑ j, u j • D.Bcol P j (conj z), D.GA z (∑ j, u j • D.Bcol P j z)⟫_ℂ).im := by
      rw [hm, star_dotProduct_mulVec_add, star_dotProduct_mulVec_add, hext, Complex.add_im,
        Complex.add_im, hdiag, add_zero, hφdef]
      simp only [Complex.sub_im]
      ring
    rw [hdec]
    have h1 : (φ z).im ≤ 25 * ((2 * q + (4 * Real.pi + MG) * ε) * A) / D.d * z.im := by
      have := (le_abs_self _).trans hφim
      rwa [abs_of_pos hy0] at this
    have key : 25 * ((2 * q + (4 * Real.pi + MG) * ε) * A) / D.d * z.im +
        2500 * ε * A / D.d ^ 2 * z.im ≤ z.im / 2 * A := by
      have h := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hA0 hy0.le)
      calc _ = (25 * (2 * q + (4 * Real.pi + MG) * ε) / D.d + 2500 * ε / D.d ^ 2) *
            (A * z.im) := by ring
        _ ≤ 1 / 2 * (A * z.im) := h
        _ = z.im / 2 * A := by ring
    linarith
  -- the conclusion
  rw [star_dotProduct_mulVec_add, star_dotProduct_mulVec_smul, Complex.add_im,
    im_star_dotProduct_markDiag, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  obtain ⟨ht0, ht1⟩ := ht
  rcases le_or_gt 0 (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im with h | h
  · have : t * (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im ≤
        (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im := by nlinarith
    nlinarith
  · have : t * (star u ⬝ᵥ ((D.Q z + D.Jp P z + D.extS P z) *ᵥ u)).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 h.le
    nlinarith [mul_nonneg hy0.le hA0]

end RealFormData

end LTSmallExp.Comparison
