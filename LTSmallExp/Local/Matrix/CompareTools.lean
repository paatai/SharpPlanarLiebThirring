import LTSmallExp.Local.Matrix.TraceLog

/-!
# Matrix tools for (compare) (paper, lines 620–629)

Along `S_τ = M − P + τ(S − M)` the proof of (compare) needs two facts about the perturbation
`K = S − M`, which is holomorphic, complex symmetric, real on the real axis and of operator norm
at most `e^{-c/g}`. Operator norms of complex matrices are `ℓ²` operator norms
(`Matrix.Norms.L2Operator`).

* `abs_im_form_le` ("by reflection and Cauchy's estimate the imaginary bound persists for `S_t`"):
  `|Im ⟨u, K(x + iy) u⟩| ≤ (|y| ε / r) ‖u‖²` near a real point `x`. For real `a`,
  `h(w) = Σ aᵢ K(w)ᵢⱼ aⱼ` is holomorphic, real at `x` and `|h| ≤ ε ‖a‖²`, so
  `|Im h(x + iy)| ≤ |h(x + iy) − h(x)| ≤ |y| ε ‖a‖² / r` by Cauchy's estimate for `h'`; for
  `u = a + ib`, symmetry gives `⟨u, K u⟩ = h_a + h_b`.
* `norm_trace_inv_sub_le` ("the two inverses, extended by zero, differ by rank at most `|J|` by
  block inversion"): for `Im A ≤ −c < 0`, `D = A⁻¹ − (A_{Jᶜ})⁻¹ ⊕ 0` vanishes on `A(ℂ^{Jᶜ})`, so it
  has rank at most `|J|`, and `‖D‖ ≤ 2/c`; hence
  `|tr(A⁻¹K) − tr((A_{Jᶜ})⁻¹K_{Jᶜ})| = |tr(DK)| ≤ 2 |J| ‖K‖ / c`.
* `differentiableAt_apply`: the entries of a family of matrices which is differentiable for the
  operator norm are differentiable.
-/

open Matrix Complex Filter Topology Set
open scoped ComplexConjugate Matrix.Norms.L2Operator
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Local

namespace CompareTools

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entries of a family of matrices which is differentiable for the operator norm are
differentiable. -/
theorem differentiableAt_apply {F : ℂ → Matrix n n ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z)
    (i j : n) : DifferentiableAt ℂ (fun w => F w i j) z := by
  let L : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).differentiableAt.comp z hF

/-! ### Euclidean norms of complex vectors -/

omit [DecidableEq n] in
theorem star_dotProduct_eq_inner (u w : n → ℂ) :
    star u ⬝ᵥ w = ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℂ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

omit [DecidableEq n] in
theorem re_dot_self_eq_norm_sq (u : n → ℂ) : (star u ⬝ᵥ u).re = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [TraceLog.re_dot_self_eq, EuclideanSpace.norm_sq_eq]

/-- `|aᵀ M a| ≤ ‖M‖ Σ aᵢ²` for a real vector `a`. -/
theorem norm_real_form_le (M : Matrix n n ℂ) (a : n → ℝ) :
    ‖(fun i => (a i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (a i : ℂ))‖ ≤ ‖M‖ * ∑ i, a i ^ 2 := by
  set v : n → ℂ := fun i => (a i : ℂ) with hv
  have hsv : star v = v := by
    funext i
    simp [hv]
  have h1 : v ⬝ᵥ (M *ᵥ v) = ⟪WithLp.toLp 2 v, WithLp.toLp 2 (M *ᵥ v)⟫_ℂ := by
    rw [← star_dotProduct_eq_inner, hsv]
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [← re_dot_self_eq_norm_sq, hsv]
    simp only [hv, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have h3 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
    rw [Matrix.cstar_norm_def, ← Matrix.toEuclideanCLM_toLp]
    exact ContinuousLinearMap.le_opNorm _ _
  calc ‖v ⬝ᵥ (M *ᵥ v)‖ = ‖⟪WithLp.toLp 2 v, WithLp.toLp 2 (M *ᵥ v)⟫_ℂ‖ := by rw [h1]
    _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (M *ᵥ v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖M‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
    _ = ‖M‖ * ∑ i, a i ^ 2 := by rw [h2]

/-- The real case of `abs_im_form_le`. -/
theorem abs_im_real_form_le {F : ℂ → Matrix n n ℂ} {x r ε : ℝ} (hr : 0 < r)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (Metric.ball (x : ℂ) (2 * r)))
    (hreal : ∀ i j, (F x i j).im = 0)
    (hbound : ∀ z ∈ Metric.ball (x : ℂ) (2 * r), ‖F z‖ ≤ ε) {y : ℝ} (hy : |y| < r)
    (a : n → ℝ) :
    |((fun i => (a i : ℂ)) ⬝ᵥ (F ((x : ℂ) + (y : ℂ) * Complex.I) *ᵥ fun i => (a i : ℂ))).im| ≤
      |y| * ε / r * ∑ i, a i ^ 2 := by
  set v : n → ℂ := fun i => (a i : ℂ) with hv
  set h : ℂ → ℂ := fun w => v ⬝ᵥ (F w *ᵥ v) with hh
  set Q : ℝ := ∑ i, a i ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : h = fun w => ∑ i, ∑ j, v i * (F w i j * v j) := by
    funext w
    simp [hh, dotProduct, mulVec, Finset.mul_sum]
  have hdiff : DifferentiableOn ℂ h (Metric.ball (x : ℂ) (2 * r)) := by
    rw [hexp]
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      ((hF i j).mul_const _).const_mul _
  have hhb : ∀ w ∈ Metric.ball (x : ℂ) (2 * r), ‖h w‖ ≤ ε * Q := fun w hw =>
    (norm_real_form_le (F w) a).trans (mul_le_mul_of_nonneg_right (hbound w hw) hQ0)
  have hhx : (h x).im = 0 := by
    rw [hexp]
    simp only [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [hv, Complex.mul_im, hreal i j]
  have hder : ∀ w ∈ Metric.ball (x : ℂ) r, ‖deriv h w‖ ≤ ε * Q / r := by
    intro w hw
    have hsub : Metric.closedBall w r ⊆ Metric.ball (x : ℂ) (2 * r) := by
      refine Metric.closedBall_subset_ball' ?_
      rw [Metric.mem_ball] at hw
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun z hz =>
      hhb z (hsub (Metric.sphere_subset_closedBall hz))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w hr.ne']
    exact hdiff.mono hsub
  have hdiffAt : ∀ w ∈ Metric.ball (x : ℂ) r, DifferentiableAt ℂ h w := fun w hw =>
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) hw))
  have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact hy
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiffAt hder (convex_ball _ _)
    (Metric.mem_ball_self hr) hmem
  have hyn : ‖(x : ℂ) + (y : ℂ) * Complex.I - x‖ = |y| := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hyn] at hmvt
  calc |(h ((x : ℂ) + (y : ℂ) * Complex.I)).im|
      = |(h ((x : ℂ) + (y : ℂ) * Complex.I) - h x).im| := by rw [Complex.sub_im, hhx, sub_zero]
    _ ≤ ‖h ((x : ℂ) + (y : ℂ) * Complex.I) - h x‖ := Complex.abs_im_le_norm _
    _ ≤ ε * Q / r * |y| := hmvt
    _ = |y| * ε / r * Q := by ring

/-- **Reflection and Cauchy's estimate** (paper, line 623): if `F` is holomorphic on the disc
`|z − x| < 2r` about a real point `x`, real at `x`, of operator norm at most `ε` on the disc, and
complex symmetric at `x + iy` with `|y| < r`, then `|Im ⟨u, F(x + iy) u⟩| ≤ (|y| ε / r) ‖u‖²`. -/
theorem abs_im_form_le {F : ℂ → Matrix n n ℂ} {x r ε : ℝ} (hr : 0 < r)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (Metric.ball (x : ℂ) (2 * r)))
    (hreal : ∀ i j, (F x i j).im = 0)
    (hbound : ∀ z ∈ Metric.ball (x : ℂ) (2 * r), ‖F z‖ ≤ ε) {y : ℝ} (hy : |y| < r)
    (hsymm : (F ((x : ℂ) + (y : ℂ) * Complex.I))ᵀ = F ((x : ℂ) + (y : ℂ) * Complex.I))
    (u : n → ℂ) :
    |(star u ⬝ᵥ (F ((x : ℂ) + (y : ℂ) * Complex.I) *ᵥ u)).im| ≤
      |y| * ε / r * (star u ⬝ᵥ u).re := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with hw
  set a : n → ℝ := fun i => (u i).re with ha
  set b : n → ℝ := fun i => (u i).im with hb
  set va : n → ℂ := fun i => (a i : ℂ) with hva
  set vb : n → ℂ := fun i => (b i : ℂ) with hvb
  have hu : u = va + Complex.I • vb := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hva, hvb, ha, hb]
    rw [mul_comm]
    exact (Complex.re_add_im (u i)).symm
  have hsu : star u = va - Complex.I • vb := by
    funext i
    apply Complex.ext <;> simp [hva, hvb, ha, hb]
  have hs : va ⬝ᵥ (F w *ᵥ vb) = vb ⬝ᵥ (F w *ᵥ va) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have key : star u ⬝ᵥ (F w *ᵥ u) = va ⬝ᵥ (F w *ᵥ va) + vb ⬝ᵥ (F w *ᵥ vb) := by
    rw [hsu, hu]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hs]
    linear_combination (-(vb ⬝ᵥ (F w *ᵥ vb))) * Complex.I_sq
  have hre : (star u ⬝ᵥ u).re = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 := by
    rw [TraceLog.re_dot_self_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [ha, hb]
    ring
  rw [key, Complex.add_im, hre]
  have h1 := abs_im_real_form_le hr hF hreal hbound hy a
  have h2 := abs_im_real_form_le hr hF hreal hbound hy b
  calc |(va ⬝ᵥ (F w *ᵥ va)).im + (vb ⬝ᵥ (F w *ᵥ vb)).im|
      ≤ |(va ⬝ᵥ (F w *ᵥ va)).im| + |(vb ⬝ᵥ (F w *ᵥ vb)).im| := abs_add_le _ _
    _ ≤ |y| * ε / r * ∑ i, a i ^ 2 + |y| * ε / r * ∑ i, b i ^ 2 := add_le_add h1 h2
    _ = |y| * ε / r * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by ring

/-! ### Traces of maps of small rank -/

/-- `|tr T| ≤ dim W · ‖T‖` for a map `T` with range in `W`. -/
theorem norm_trace_le_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (W : Submodule ℂ E) (hW : ∀ v, T v ∈ W) :
    ‖LinearMap.trace ℂ E (T : E →ₗ[ℂ] E)‖ ≤ Module.finrank ℂ W * ‖T‖ := by
  set T' : E →ₗ[ℂ] W := (T : E →ₗ[ℂ] E).codRestrict W hW with hT'
  have h1 : (T : E →ₗ[ℂ] E) = W.subtype ∘ₗ T' := by
    ext v
    rfl
  rw [h1, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ W)]
  set b := stdOrthonormalBasis ℂ W
  have hterm : ∀ i, ‖⟪b i, (T' ∘ₗ W.subtype) (b i)⟫_ℂ‖ ≤ ‖T‖ := by
    intro i
    have hb : ‖b i‖ = 1 := b.orthonormal.1 i
    calc ‖⟪b i, (T' ∘ₗ W.subtype) (b i)⟫_ℂ‖ ≤ ‖b i‖ * ‖(T' ∘ₗ W.subtype) (b i)‖ :=
          norm_inner_le_norm _ _
      _ = ‖T ((b i : W) : E)‖ := by rw [hb, one_mul]; rfl
      _ ≤ ‖T‖ * ‖((b i : W) : E)‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [show ‖((b i : W) : E)‖ = ‖b i‖ from rfl, hb, mul_one]
  calc ‖∑ i, ⟪b i, (T' ∘ₗ W.subtype) (b i)⟫_ℂ‖ ≤ ∑ i, ‖⟪b i, (T' ∘ₗ W.subtype) (b i)⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ W), ‖T‖ := Finset.sum_le_sum fun i _ => hterm i
    _ = Module.finrank ℂ W * ‖T‖ := by simp

theorem trace_toEuclideanLin (X : Matrix n n ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ n) (Matrix.toEuclideanLin X) = X.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun n ℂ).toBasis,
    LinearMap.toMatrix_toLin]

/-- Extension by zero of vectors on `J` to Euclidean vectors on `n`. -/
def extendZero (J : Finset n) : (↥J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ n where
  toFun f := WithLp.toLp 2 fun i => if h : i ∈ J then f ⟨i, h⟩ else 0
  map_add' f g := by
    rw [← WithLp.toLp_add]
    congr 1
    funext i
    by_cases h : i ∈ J <;> simp [h]
  map_smul' a f := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    funext i
    by_cases h : i ∈ J <;> simp [h]

/-! ### Negative imaginary part and inverses -/

theorem le_of_mul_sq_le {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c * a ^ 2 ≤ a * b) : a ≤ 1 / c * b := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h1 : c * a ≤ b := by
      have h2 : a * (c * a) ≤ a * b := by nlinarith
      exact le_of_mul_le_mul_left h2 hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith

omit [DecidableEq n] in
theorem imNeg_mul_norm_sq_le {c : ℝ} {M : Matrix n n ℂ} (h : ImNeg c M) (u : n → ℂ) :
    c * ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (M *ᵥ u)‖ := by
  have h1 := h u
  rw [re_dot_self_eq_norm_sq] at h1
  have h2 : -(star u ⬝ᵥ (M *ᵥ u)).im ≤ ‖star u ⬝ᵥ (M *ᵥ u)‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have h3 : ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (M *ᵥ u)‖ := by
    rw [star_dotProduct_eq_inner]
    exact norm_inner_le_norm _ _
  linarith

/-- `‖M⁻¹‖ ≤ 1/c` for `Im M ≤ −c < 0`. -/
theorem imNeg_norm_inv_le {c : ℝ} (hc : 0 < c) {M : Matrix n n ℂ} (h : ImNeg c M) :
    ‖M⁻¹‖ ≤ 1 / c := by
  have hdet := h.det_ne_zero hc
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set u : n → ℂ := M⁻¹ *ᵥ WithLp.ofLp v with hu
  have hMu : M *ᵥ u = WithLp.ofLp v := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have key := imNeg_mul_norm_sq_le h u
  rw [hMu, WithLp.toLp_ofLp] at key
  have hv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M⁻¹ v = WithLp.toLp 2 u := rfl
  rw [hv]
  exact le_of_mul_sq_le hc (norm_nonneg _) (norm_nonneg _) key

omit [DecidableEq n] in
theorem sum_eq_sum_subtype (L : Finset n) (f : n → ℂ) (hf : ∀ j, j ∉ L → f j = 0) :
    ∑ j, f j = ∑ j : ↥L, f j := by
  rw [Finset.sum_coe_sort L f]
  exact (Finset.sum_subset (Finset.subset_univ L) fun j _ hj => hf j hj).symm

theorem norm_trace_inv_sub_le_aux {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (L : Finset n) (K : Matrix n n ℂ) :
    ‖(A⁻¹ * K).trace - ((A.submatrix (Subtype.val : ↥L → n) (Subtype.val : ↥L → n))⁻¹ *
        K.submatrix (Subtype.val : ↥L → n) (Subtype.val : ↥L → n)).trace‖ ≤
      2 * Lᶜ.card * ‖K‖ / c := by
  have hdet := hA.det_ne_zero hc
  have hdetL : (A.submatrix (Subtype.val : ↥L → n) Subtype.val).det ≠ 0 :=
    (hA.submatrix Subtype.val_injective).det_ne_zero hc
  generalize hB : (A.submatrix (Subtype.val : ↥L → n) (Subtype.val : ↥L → n))⁻¹ = B
  have hALB : A.submatrix (Subtype.val : ↥L → n) Subtype.val * B = 1 := by
    rw [← hB]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetL)
  set P : Matrix n n ℂ := Matrix.of fun i j =>
    if hi : i ∈ L then if hj : j ∈ L then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 with hP
  have hAP : ∀ i, i ∈ L → ∀ j, (A * P) i j = (1 : Matrix n n ℂ) i j := by
    intro i hi j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ L
    · have e : ∑ l, A i l * P l j =
          ∑ l : ↥L, A.submatrix (Subtype.val : ↥L → n) Subtype.val ⟨i, hi⟩ l * B l ⟨j, hj⟩ := by
        rw [sum_eq_sum_subtype L _ (fun l hl => by simp [hP, hl])]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [hP, l.2, hj]
      rw [e, ← Matrix.mul_apply, hALB]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne fun h => hij (congrArg Subtype.val h)]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Matrix.one_apply_ne hij]
      exact Finset.sum_eq_zero fun l _ => by simp [hP, hj]
  have htr : (B * K.submatrix (Subtype.val : ↥L → n) Subtype.val).trace = (P * K).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    symm
    rw [sum_eq_sum_subtype L _ (fun i hi => Finset.sum_eq_zero fun j _ => by simp [hP, hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_sum_subtype L _ (fun j hj => by simp [hP, hj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hP, i.2, j.2]
  have hPnorm : ‖P‖ ≤ 1 / c := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set w : n → ℂ := P *ᵥ WithLp.ofLp v with hw
    have hw0 : ∀ i, i ∉ L → w i = 0 := fun i hi => by
      simp [hw, Matrix.mulVec, dotProduct, hP, hi]
    have hAw : ∀ i, i ∈ L → (A *ᵥ w) i = WithLp.ofLp v i := fun i hi => by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      simp_rw [hAP i hi]
      simp [Matrix.one_apply]
    have hform : star w ⬝ᵥ (A *ᵥ w) = star w ⬝ᵥ WithLp.ofLp v := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ L
      · rw [hAw i hi]
      · simp [hw0 i hi]
    have h1 := hA w
    rw [hform, re_dot_self_eq_norm_sq] at h1
    have h2 : -(star w ⬝ᵥ WithLp.ofLp v).im ≤ ‖WithLp.toLp 2 w‖ * ‖v‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
      rw [star_dotProduct_eq_inner, WithLp.toLp_ofLp]
      exact norm_inner_le_norm _ _
    have key : c * ‖WithLp.toLp 2 w‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ * ‖v‖ := by linarith
    have hv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P v = WithLp.toLp 2 w := rfl
    rw [hv]
    exact le_of_mul_sq_le hc (norm_nonneg _) (norm_nonneg _) key
  set D : Matrix n n ℂ := A⁻¹ - P with hD
  have hAD : ∀ i, i ∈ L → ∀ j, (A * D) i j = 0 := by
    intro i hi j
    rw [hD, Matrix.mul_sub, Matrix.sub_apply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), hAP i hi j, sub_self]
  have hADK : ∀ i, i ∈ L → ∀ j, (A * (D * K)) i j = 0 := by
    intro i hi j
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hAD i hi l, zero_mul]
  set W : Submodule ℂ (EuclideanSpace ℂ n) :=
    LinearMap.range ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹ :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) ∘ₗ extendZero Lᶜ) with hW
  have hWdim : Module.finrank ℂ W ≤ Lᶜ.card := by
    refine (LinearMap.finrank_range_le _).trans ?_
    simp
  have hWmem : ∀ v, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (D * K) v ∈ W := by
    intro v
    set u : n → ℂ := (A * (D * K)) *ᵥ WithLp.ofLp v with hu
    have hu0 : ∀ i, i ∉ Lᶜ → u i = 0 := by
      intro i hi
      have hiL : i ∈ L := by simpa using hi
      simp only [hu, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hADK i hiL j, zero_mul]
    refine ⟨fun j => u j, ?_⟩
    have hext : extendZero Lᶜ (fun j => u j) = WithLp.toLp 2 u := by
      change WithLp.toLp 2 (fun i => if h : i ∈ Lᶜ then u i else 0) = WithLp.toLp 2 u
      congr 1
      funext i
      by_cases hi : i ∈ Lᶜ
      · simp [hi]
      · simp [hi, hu0 i hi]
    rw [LinearMap.comp_apply, hext, ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_toLp]
    change WithLp.toLp 2 (A⁻¹ *ᵥ u) = WithLp.toLp 2 ((D * K) *ᵥ WithLp.ofLp v)
    rw [hu, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
  have hdiff : (A⁻¹ * K).trace - (B * K.submatrix (Subtype.val : ↥L → n) Subtype.val).trace =
      (D * K).trace := by
    rw [htr, hD, Matrix.sub_mul, Matrix.trace_sub]
  rw [hdiff]
  have htrace : (D * K).trace = LinearMap.trace ℂ (EuclideanSpace ℂ n)
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (D * K) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
        EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, trace_toEuclideanLin]
  rw [htrace]
  refine (norm_trace_le_of_mem _ W hWmem).trans ?_
  rw [← Matrix.cstar_norm_def]
  have hDn : ‖D‖ ≤ 2 / c := by
    calc ‖D‖ ≤ ‖A⁻¹‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ 1 / c + 1 / c := add_le_add (imNeg_norm_inv_le hc hA) hPnorm
      _ = 2 / c := by ring
  have hDK : ‖D * K‖ ≤ 2 / c * ‖K‖ :=
    (Matrix.l2_opNorm_mul D K).trans (mul_le_mul_of_nonneg_right hDn (norm_nonneg _))
  have hW' : (Module.finrank ℂ W : ℝ) ≤ Lᶜ.card := by exact_mod_cast hWdim
  calc (Module.finrank ℂ W : ℝ) * ‖D * K‖ ≤ Lᶜ.card * (2 / c * ‖K‖) :=
        mul_le_mul hW' hDK (norm_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * Lᶜ.card * ‖K‖ / c := by ring

/-- **Block inversion** (paper, lines 627–629): for `Im A ≤ −c < 0`,
`|tr(A⁻¹K) − tr((A_{Jᶜ})⁻¹K_{Jᶜ})| ≤ 2 |J| ‖K‖ / c`. -/
theorem norm_trace_inv_sub_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (J : Finset n) (K : Matrix n n ℂ) :
    ‖(A⁻¹ * K).trace - ((A.submatrix (Subtype.val : ↥Jᶜ → n) Subtype.val)⁻¹ *
        K.submatrix (Subtype.val : ↥Jᶜ → n) Subtype.val).trace‖ ≤ 2 * J.card * ‖K‖ / c := by
  have h := norm_trace_inv_sub_le_aux hc hA Jᶜ K
  rw [compl_compl] at h
  exact h

end CompareTools

end LTSmallExp.Local
