import LTFixedRank.Matrix.Rayleigh

/-!
# The operator inequality `(D - τM)^{γ-1} ≤ 2^{1-γ} D^{γ-1}` and the compression loss

Let `D = diag(d)` with `d > 0`, `0 ≤ M ≤ D/2` real symmetric, `0 < γ < 1`, and
`A = D - M` (more generally any symmetric `A ≥ diag(e)` with `e > 0`). For a real symmetric
matrix `A` with positive eigenvalues `aᵢ` and eigenvectors `uᵢ`, the quadratic form of `A^{γ-1}` is
`v ↦ ∑ᵢ aᵢ^{γ-1} (uᵢ ⬝ v)²` (`rpowForm`).

* `rpowForm_le`: `A ≥ diag(e) > 0` implies `v ⬝ A^{γ-1} v ≤ ∑ⱼ eⱼ^{γ-1} vⱼ²`
  (operator antitonicity of `x^{γ-1}`, via `x^{γ-1} = K⁻¹ ∫₀^∞ t^{γ-1} (x+t)⁻¹ dt`
  and the elementary antitonicity of the inverse, `inv_quad_le_inv_quad`);
* `rpow_trace_pairing_le`: the same paired with a positive semidefinite `M`:
  `tr(A^{γ-1} M) ≤ ∑ⱼ eⱼ^{γ-1} Mⱼⱼ`;
* `matrix_compression_loss`: `∑ⱼ dⱼ^γ - ∑ᵢ aᵢ^γ ≤ 2γ ∑ⱼ dⱼ^{γ-1} Mⱼⱼ` for `A = D - M`, `0 ≤ M ≤ D/2`.
  This is the bound on the loss obtained in the paper by differentiating `tr (D - τM)^γ` in `τ`;
  here it follows from the tangent-line (Klein) inequality for `x^γ` and the operator inequality.
-/

open Matrix MeasureTheory Set

namespace LTFixedRank

/-! ### The scalar integral representation -/

section Scalar

variable {γ : ℝ}

lemma integrableOn_rpow_mul_inv_add (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (γ - 1) * (x + t)⁻¹) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (γ - 1) * (x + t)⁻¹) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl ht'.ne')).mul
      ((continuousAt_const.add continuousAt_id).inv₀ (add_pos hx ht').ne')).continuousWithinAt
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => x⁻¹ * t ^ (γ - 1)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith) (a := 0) (b := 1)).1
    refine h1.mono' (hmeas.mono_set (hsplit ▸ subset_union_left)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hx (by linarith)) (by positivity)
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (γ - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine h1.mono' (hmeas.mono_set (hsplit ▸ subset_union_right)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : t ^ (γ - 2) = t ^ (γ - 1) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ht0 (by linarith)) (by positivity)

/-- `K γ = ∫₀^∞ t^{γ-1} (1+t)⁻¹ dt`. -/
noncomputable def resolventConst (γ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * (1 + t)⁻¹

lemma resolventConst_pos (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 < resolventConst γ := by
  have hint := integrableOn_rpow_mul_inv_add hγ0 hγ1 zero_lt_one
  unfold resolventConst
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Function.support (fun t : ℝ => t ^ (γ - 1) * (1 + t)⁻¹) ∩ Ioi 0 = Ioi 0 := by
      refine inter_eq_right.2 fun t ht => ?_
      have : (0 : ℝ) < t := ht
      exact (by positivity : (0 : ℝ) < t ^ (γ - 1) * (1 + t)⁻¹).ne'
    rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have : (0 : ℝ) < t := ht
    positivity

/-- `x^{γ-1} K γ = ∫₀^∞ t^{γ-1} (x+t)⁻¹ dt` for `x > 0`. -/
lemma integral_rpow_mul_inv_add {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * (x + t)⁻¹ = x ^ (γ - 1) * resolventConst γ := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ (γ - 1) * (x + t)⁻¹) 0 hx
  rw [mul_zero] at h
  have hpt : ∀ s ∈ Ioi (0 : ℝ), (x * s) ^ (γ - 1) * (x + x * s)⁻¹ =
      x ^ (γ - 2) * (s ^ (γ - 1) * (1 + s)⁻¹) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [Real.mul_rpow hx.le hs0.le, show x + x * s = x * (1 + s) by ring, mul_inv]
    have : x ^ (γ - 1) * x⁻¹ = x ^ (γ - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; ring_nf
    rw [← this]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at h
  unfold resolventConst
  rw [smul_eq_mul] at h
  have hxx : x ^ (γ - 1) = x * x ^ (γ - 2) := by
    rw [show γ - 1 = 1 + (γ - 2) by ring, Real.rpow_add hx, Real.rpow_one]
  rw [hxx, mul_assoc, h, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

end Scalar

/-! ### Inverse antitonicity without inverses -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Antitonicity of the inverse**, phrased through solutions: if `X ≥ Y ≥ 0` are symmetric,
`X w = v` and `Y z = v`, then `v ⬝ w ≤ v ⬝ z`. -/
lemma inv_quad_le_inv_quad {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hY0 : ∀ u, 0 ≤ u ⬝ᵥ Y *ᵥ u) (hXY : ∀ u, u ⬝ᵥ Y *ᵥ u ≤ u ⬝ᵥ X *ᵥ u) {v w z : n → ℝ}
    (hw : X *ᵥ w = v) (hz : Y *ᵥ z = v) : v ⬝ᵥ w ≤ v ⬝ᵥ z := by
  have h1 : v ⬝ᵥ w = w ⬝ᵥ X *ᵥ w := by rw [hw, dotProduct_comm]
  have h2 := hY0 (w - z)
  have hYsymm : ∀ a b : n → ℝ, a ⬝ᵥ Y *ᵥ b = b ⬝ᵥ Y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec_symm hY, dotProduct_comm]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at h2
  have e1 : w ⬝ᵥ Y *ᵥ z = v ⬝ᵥ w := by rw [hz, dotProduct_comm]
  have e2 : z ⬝ᵥ Y *ᵥ w = v ⬝ᵥ w := by rw [hYsymm, e1]
  have e3 : z ⬝ᵥ Y *ᵥ z = v ⬝ᵥ z := by rw [hz, dotProduct_comm]
  have h3 := hXY w
  linarith

variable {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The quadratic form `v ↦ v ⬝ f(A) v = ∑ᵢ f(aᵢ) (uᵢ ⬝ v)²`. -/
noncomputable def funForm (f : ℝ → ℝ) (v : n → ℝ) : ℝ :=
  ∑ i, f (hA.eigenvalues i) * (eigBasis hA i ⬝ᵥ v) ^ 2

include hA in
/-- Resolvent form: `∑ᵢ (aᵢ+t)⁻¹ (uᵢ ⬝ v)² ≤ ∑ⱼ (eⱼ+t)⁻¹ vⱼ²` when `A ≥ diag(e) ≥ 0`, `t > 0`. -/
lemma funForm_resolvent_le {e : n → ℝ} (he : ∀ j, 0 ≤ e j)
    (hAe : ∀ u, ∑ j, e j * u j ^ 2 ≤ u ⬝ᵥ A *ᵥ u) {t : ℝ} (ht : 0 < t) (v : n → ℝ) :
    funForm hA (fun a => (a + t)⁻¹) v ≤ ∑ j, (e j + t)⁻¹ * v j ^ 2 := by
  have ha : ∀ i, 0 ≤ hA.eigenvalues i := fun i => by
    have := hAe (eigBasis hA i)
    rw [mulVec_eigBasis hA, dotProduct_smul, eigBasis_dotProduct_self, smul_eq_mul,
      mul_one] at this
    exact le_trans (Finset.sum_nonneg fun j _ => mul_nonneg (he j) (sq_nonneg _)) this
  set Y : Matrix n n ℝ := diagonal (fun j => e j + t)
  set X : Matrix n n ℝ := A + diagonal (fun _ => t)
  set z : n → ℝ := fun j => (e j + t)⁻¹ * v j
  set w : n → ℝ := ∑ i, ((hA.eigenvalues i + t)⁻¹ * (eigBasis hA i ⬝ᵥ v)) • eigBasis hA i
  have hz : Y *ᵥ z = v := by
    ext j
    simp only [Y, z, mulVec_diagonal]
    field_simp [(by linarith [he j] : e j + t ≠ 0)]
  have hw : X *ᵥ w = v := by
    simp only [X, add_mulVec, mulVec_sum, mulVec_smul, mulVec_eigBasis hA, w]
    conv_rhs => rw [← sum_coeff_smul_eigBasis hA v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : diagonal (fun _ : n => t) *ᵥ eigBasis hA i = t • eigBasis hA i := by
      ext k; simp [mulVec_diagonal]
    rw [hd, ← add_smul, smul_smul]
    congr 1
    have : hA.eigenvalues i + t ≠ 0 := by linarith [ha i]
    field_simp
  have hX : X.IsHermitian := hA.add (isHermitian_diagonal_of_self_adjoint _ (by
    ext j; simp))
  have hY : Y.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hYq : ∀ u : n → ℝ, u ⬝ᵥ Y *ᵥ u = ∑ j, (e j + t) * u j ^ 2 := fun u => by
    simp only [Y, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun j _ => by ring
  have key := inv_quad_le_inv_quad hX hY
    (fun u => by
      rw [hYq]; exact Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [he j]) (sq_nonneg _))
    (fun u => by
      rw [hYq]
      simp only [X, add_mulVec, dotProduct_add]
      have : u ⬝ᵥ diagonal (fun _ => t) *ᵥ u = ∑ j, t * u j ^ 2 := by
        simp only [mulVec_diagonal, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      have := hAe u
      simp only [add_mul, Finset.sum_add_distrib]
      linarith) hw hz
  have hvw : v ⬝ᵥ w = funForm hA (fun a => (a + t)⁻¹) v := by
    simp only [w, funForm, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm]; ring
  have hvz : v ⬝ᵥ z = ∑ j, (e j + t)⁻¹ * v j ^ 2 := by
    simp only [z, dotProduct]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hvw, ← hvz]; exact key

include hA in
/-- `A ≥ diag(e)` with `e > 0` forces all eigenvalues of `A` to be positive. -/
lemma eigenvalues_pos_of_ge_diagonal {e : n → ℝ} (he : ∀ j, 0 < e j)
    (hAe : ∀ u, ∑ j, e j * u j ^ 2 ≤ u ⬝ᵥ A *ᵥ u) (i : n) : 0 < hA.eigenvalues i := by
  have := hAe (eigBasis hA i)
  rw [mulVec_eigBasis hA, dotProduct_smul, eigBasis_dotProduct_self, smul_eq_mul,
    mul_one] at this
  refine lt_of_lt_of_le ?_ this
  have h1 : (1 : ℝ) = ∑ j, eigBasis hA i j ^ 2 := by
    have := eigBasis_dotProduct_self hA i
    rw [← this, dotProduct]; exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨j, hj⟩ : ∃ j, eigBasis hA i j ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero fun j _ => by rw [h j]; ring] at h1; exact one_ne_zero h1
  exact Finset.sum_pos' (fun k _ => mul_nonneg (he k).le (sq_nonneg _))
    ⟨j, Finset.mem_univ _, mul_pos (he j) (by positivity)⟩

include hA in
/-- **Operator inequality** for `x^{γ-1}`, `0 < γ < 1`: if `A ≥ diag(e)` with `e > 0`, then
`v ⬝ A^{γ-1} v ≤ ∑ⱼ eⱼ^{γ-1} vⱼ²`. -/
theorem funForm_rpow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {e : n → ℝ} (he : ∀ j, 0 < e j)
    (hAe : ∀ u, ∑ j, e j * u j ^ 2 ≤ u ⬝ᵥ A *ᵥ u) (v : n → ℝ) :
    funForm hA (fun a => a ^ (γ - 1)) v ≤ ∑ j, e j ^ (γ - 1) * v j ^ 2 := by
  have ha := eigenvalues_pos_of_ge_diagonal hA he hAe
  have hK := resolventConst_pos hγ0 hγ1
  have hint : ∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ => t ^ (γ - 1) * (x + t)⁻¹) (Ioi 0) :=
    fun x hx => integrableOn_rpow_mul_inv_add hγ0 hγ1 hx
  have hL : ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * funForm hA (fun a => (a + t)⁻¹) v =
      funForm hA (fun a => a ^ (γ - 1)) v * resolventConst γ := by
    simp only [funForm, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ?_]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ t : ℝ, t ^ (γ - 1) * ((hA.eigenvalues i + t)⁻¹ * (eigBasis hA i ⬝ᵥ v) ^ 2) =
          (eigBasis hA i ⬝ᵥ v) ^ 2 * (t ^ (γ - 1) * (hA.eigenvalues i + t)⁻¹) := fun t => by ring
      simp_rw [this]
      rw [integral_const_mul, integral_rpow_mul_inv_add (ha i)]; ring
    · have : (fun t : ℝ => t ^ (γ - 1) * ((hA.eigenvalues i + t)⁻¹ * (eigBasis hA i ⬝ᵥ v) ^ 2)) =
          fun t => (eigBasis hA i ⬝ᵥ v) ^ 2 * (t ^ (γ - 1) * (hA.eigenvalues i + t)⁻¹) := by
        ext t; ring
      rw [this]; exact (hint _ (ha i)).const_mul _
  have hR : ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * ∑ j, (e j + t)⁻¹ * v j ^ 2 =
      (∑ j, e j ^ (γ - 1) * v j ^ 2) * resolventConst γ := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => ?_]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∀ t : ℝ, t ^ (γ - 1) * ((e j + t)⁻¹ * v j ^ 2) =
          v j ^ 2 * (t ^ (γ - 1) * (e j + t)⁻¹) := fun t => by ring
      simp_rw [this]
      rw [integral_const_mul, integral_rpow_mul_inv_add (he j)]; ring
    · have : (fun t : ℝ => t ^ (γ - 1) * ((e j + t)⁻¹ * v j ^ 2)) =
          fun t => v j ^ 2 * (t ^ (γ - 1) * (e j + t)⁻¹) := by ext t; ring
      rw [this]; exact (hint _ (he j)).const_mul _
  have hmono : ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * funForm hA (fun a => (a + t)⁻¹) v ≤
      ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * ∑ j, (e j + t)⁻¹ * v j ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
    · simp only [funForm, Finset.mul_sum]
      refine integrable_finsetSum _ fun i _ => ?_
      have : (fun t : ℝ => t ^ (γ - 1) * ((hA.eigenvalues i + t)⁻¹ * (eigBasis hA i ⬝ᵥ v) ^ 2)) =
          fun t => (eigBasis hA i ⬝ᵥ v) ^ 2 * (t ^ (γ - 1) * (hA.eigenvalues i + t)⁻¹) := by
        ext t; ring
      rw [this]; exact (hint _ (ha i)).const_mul _
    · simp only [Finset.mul_sum]
      refine integrable_finsetSum _ fun j _ => ?_
      have : (fun t : ℝ => t ^ (γ - 1) * ((e j + t)⁻¹ * v j ^ 2)) =
          fun t => v j ^ 2 * (t ^ (γ - 1) * (e j + t)⁻¹) := by ext t; ring
      rw [this]; exact (hint _ (he j)).const_mul _
    · have ht0 : (0 : ℝ) < t := ht
      exact mul_le_mul_of_nonneg_left
        (funForm_resolvent_le hA (fun j => (he j).le) hAe ht0 v) (by positivity)
  rw [hL, hR] at hmono
  exact le_of_mul_le_mul_right hmono hK

omit [DecidableEq n] in
lemma dotProduct_single_one (v : n → ℝ) (j : n) [DecidableEq n] :
    v ⬝ᵥ Pi.single j 1 = v j := by
  simp [dotProduct_single]

include hA in
/-- `uᵢ ⬝ A uᵢ = aᵢ`. -/
lemma eigBasis_dotProduct_mulVec_self (i : n) :
    eigBasis hA i ⬝ᵥ A *ᵥ eigBasis hA i = hA.eigenvalues i := by
  rw [mulVec_eigBasis hA, dotProduct_smul, eigBasis_dotProduct_self, smul_eq_mul, mul_one]

include hA in
/-- Diagonal entries through the eigen-expansion: `A j j = ∑ₖ aₖ (uₖ j)²`. -/
lemma diag_eq_sum (j : n) : A j j = ∑ k, hA.eigenvalues k * eigBasis hA k j ^ 2 := by
  have h := dotProduct_mulVec_eq_sum hA (Pi.single j 1)
  simp only [dotProduct_single_one] at h
  rw [← h]
  simp [mulVec, dotProduct, Pi.single_apply]

include hA in
/-- Columns of the eigenvector matrix have unit length: `∑ᵢ (uᵢ j)² = 1`. -/
lemma sum_eigBasis_sq (j : n) : ∑ i, eigBasis hA i j ^ 2 = 1 := by
  have h := dotProduct_self_eq_sum hA (Pi.single j 1)
  simp only [dotProduct_single_one] at h
  rw [← h]; simp

include hA in
/-- Rows of the eigenvector matrix have unit length: `∑ⱼ (uᵢ j)² = 1`. -/
lemma sum_eigBasis_sq' (i : n) : ∑ j, eigBasis hA i j ^ 2 = 1 := by
  rw [← eigBasis_dotProduct_self hA i, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

include hA in
/-- **Trace pairing of the operator inequality**: for `M ≥ 0`,
`tr (A^{γ-1} M) = ∑ᵢ aᵢ^{γ-1} (uᵢ ⬝ M uᵢ) ≤ ∑ⱼ eⱼ^{γ-1} Mⱼⱼ` when `A ≥ diag(e) > 0`. -/
theorem rpow_trace_pairing_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {e : n → ℝ}
    (he : ∀ j, 0 < e j) (hAe : ∀ u, ∑ j, e j * u j ^ 2 ≤ u ⬝ᵥ A *ᵥ u) {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (hM0 : ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u) :
    ∑ i, hA.eigenvalues i ^ (γ - 1) * (eigBasis hA i ⬝ᵥ M *ᵥ eigBasis hA i) ≤
      ∑ j, e j ^ (γ - 1) * M j j := by
  have hμ : ∀ k, 0 ≤ hM.eigenvalues k := fun k => by
    rw [← eigBasis_dotProduct_mulVec_self hM]; exact hM0 _
  calc ∑ i, hA.eigenvalues i ^ (γ - 1) * (eigBasis hA i ⬝ᵥ M *ᵥ eigBasis hA i)
      = ∑ k, hM.eigenvalues k * funForm hA (fun a => a ^ (γ - 1)) (eigBasis hM k) := by
        simp only [dotProduct_mulVec_eq_sum hM, funForm, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_comm]; ring
    _ ≤ ∑ k, hM.eigenvalues k * ∑ j, e j ^ (γ - 1) * eigBasis hM k j ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (funForm_rpow_le hA hγ0 hγ1 he hAe _) (hμ k)
    _ = ∑ j, e j ^ (γ - 1) * M j j := by
        simp only [diag_eq_sum hM, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Tangent-line inequality for `x^γ`, `0 ≤ γ ≤ 1`: `c^γ ≤ a^γ + γ a^{γ-1} (c - a)`. -/
lemma rpow_le_tangent {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    c ^ γ ≤ a ^ γ + γ * a ^ (γ - 1) * (c - a) := by
  have h := rpow_one_add_le_one_add_mul_self (s := c / a - 1)
    (by have : 0 ≤ c / a := div_nonneg hc ha.le; linarith) hγ0 hγ1
  rw [show 1 + (c / a - 1) = c / a by ring, Real.div_rpow hc ha.le] at h
  have hapos : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
  rw [div_le_iff₀ hapos] at h
  have : a ^ (γ - 1) = a ^ γ / a := Real.rpow_sub_one ha.ne' γ
  rw [this]
  calc c ^ γ ≤ (1 + γ * (c / a - 1)) * a ^ γ := h
    _ = a ^ γ + γ * (a ^ γ / a) * (c - a) := by field_simp

/-- **Klein-type step**: for `A = diag(d) - M` with positive eigenvalues,
`∑ⱼ dⱼ^γ - ∑ᵢ aᵢ^γ ≤ γ ∑ᵢ aᵢ^{γ-1} (uᵢ ⬝ M uᵢ)`. -/
theorem sum_rpow_sub_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {d : n → ℝ} (hd : ∀ j, 0 < d j)
    {M : Matrix n n ℝ} (hA : (diagonal d - M).IsHermitian) (ha : ∀ i, 0 < hA.eigenvalues i) :
    ∑ j, d j ^ γ - ∑ i, hA.eigenvalues i ^ γ ≤
      γ * ∑ i, hA.eigenvalues i ^ (γ - 1) * (eigBasis hA i ⬝ᵥ M *ᵥ eigBasis hA i) := by
  set u := eigBasis hA
  set c : n → ℝ := fun i => ∑ j, u i j ^ 2 * d j
  have hc : ∀ i, hA.eigenvalues i = c i - u i ⬝ᵥ M *ᵥ u i := fun i => by
    rw [← eigBasis_dotProduct_mulVec_self hA i, sub_mulVec, dotProduct_sub]
    congr 1
    simp only [c, mulVec_diagonal, dotProduct, u]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hjensen : ∀ i, ∑ j, u i j ^ 2 * d j ^ γ ≤ c i ^ γ := fun i => by
    have := (Real.concaveOn_rpow hγ0.le hγ1.le).le_map_sum (t := Finset.univ)
      (w := fun j => u i j ^ 2) (p := d) (fun j _ => sq_nonneg _) (sum_eigBasis_sq' hA i)
      (fun j _ => (hd j).le)
    simpa [smul_eq_mul, c] using this
  have hc0 : ∀ i, 0 ≤ c i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hd j).le
  calc ∑ j, d j ^ γ - ∑ i, hA.eigenvalues i ^ γ
      = ∑ i, ∑ j, u i j ^ 2 * d j ^ γ - ∑ i, hA.eigenvalues i ^ γ := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, sum_eigBasis_sq hA j, one_mul]
    _ ≤ ∑ i, c i ^ γ - ∑ i, hA.eigenvalues i ^ γ := by
        gcongr with i; exact hjensen i
    _ ≤ ∑ i, (γ * hA.eigenvalues i ^ (γ - 1) * (c i - hA.eigenvalues i)) := by
        rw [sub_le_iff_le_add, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := rpow_le_tangent hγ0.le hγ1.le (ha i) (hc0 i)
        linarith
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i]; ring

/-- **Compression loss**: for `D = diag(d)`, `d > 0`, `0 ≤ M ≤ D/2` and `0 < γ < 1`, the eigenvalues
`aᵢ` of `D - M` satisfy `∑ⱼ dⱼ^γ - ∑ᵢ aᵢ^γ ≤ 2γ ∑ⱼ dⱼ^{γ-1} Mⱼⱼ`. -/
theorem matrix_compression_loss {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {d : n → ℝ} (hd : ∀ j, 0 < d j)
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (hM0 : ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u)
    (hMD : ∀ u, 2 * (u ⬝ᵥ M *ᵥ u) ≤ ∑ j, d j * u j ^ 2) (hA : (diagonal d - M).IsHermitian) :
    ∑ j, d j ^ γ - ∑ i, hA.eigenvalues i ^ γ ≤ 2 * γ * ∑ j, d j ^ (γ - 1) * M j j := by
  have hAe : ∀ u, ∑ j, d j / 2 * u j ^ 2 ≤ u ⬝ᵥ (diagonal d - M) *ᵥ u := fun u => by
    rw [sub_mulVec, dotProduct_sub]
    have : u ⬝ᵥ diagonal d *ᵥ u = ∑ j, d j * u j ^ 2 := by
      simp only [mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have h2 := hMD u
    have : ∑ j, d j / 2 * u j ^ 2 = (∑ j, d j * u j ^ 2) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have he : ∀ j, 0 < d j / 2 := fun j => by linarith [hd j]
  have ha := eigenvalues_pos_of_ge_diagonal hA he hAe
  have h1 := sum_rpow_sub_le hγ0 hγ1 hd hA ha
  have h2 := rpow_trace_pairing_le hA hγ0 hγ1 he hAe hM hM0
  have hdiv : ∀ j, (d j / 2) ^ (γ - 1) = (2 : ℝ) ^ (1 - γ) * d j ^ (γ - 1) := fun j => by
    rw [Real.div_rpow (hd j).le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      neg_sub, mul_comm]
  simp only [hdiv, mul_assoc, ← Finset.mul_sum] at h2
  have hMjj : 0 ≤ ∑ j, d j ^ (γ - 1) * M j j := Finset.sum_nonneg fun j _ => by
    have hjj : M j j = Pi.single j 1 ⬝ᵥ M *ᵥ Pi.single j 1 := by
      simp [mulVec, dotProduct, Pi.single_apply]
    exact mul_nonneg (Real.rpow_nonneg (hd j).le _) (hjj ▸ hM0 (Pi.single j 1))
  have h2le : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - γ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  calc _ ≤ γ * ∑ i, hA.eigenvalues i ^ (γ - 1) * (eigBasis hA i ⬝ᵥ M *ᵥ eigBasis hA i) := h1
    _ ≤ γ * ((2 : ℝ) ^ (1 - γ) * ∑ j, d j ^ (γ - 1) * M j j) :=
        mul_le_mul_of_nonneg_left h2 hγ0.le
    _ ≤ γ * (2 * ∑ j, d j ^ (γ - 1) * M j j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le hMjj) hγ0.le
    _ = _ := by ring

/-- The operator inequality in the form used in the paper: for `τ ≤ 1` and `0 ≤ M ≤ D/2`,
`v ⬝ (D - τM)^{γ-1} v ≤ 2^{1-γ} v ⬝ D^{γ-1} v`. -/
theorem operator_inequality {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {d : n → ℝ}
    (hd : ∀ j, 0 < d j) {M : Matrix n n ℝ} (hM0 : ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u)
    (hMD : ∀ u, 2 * (u ⬝ᵥ M *ᵥ u) ≤ ∑ j, d j * u j ^ 2) {τ : ℝ} (hτ1 : τ ≤ 1)
    (hA : (diagonal d - τ • M).IsHermitian) (v : n → ℝ) :
    funForm hA (fun a => a ^ (γ - 1)) v ≤ (2 : ℝ) ^ (1 - γ) * ∑ j, d j ^ (γ - 1) * v j ^ 2 := by
  have hAe : ∀ u, ∑ j, d j / 2 * u j ^ 2 ≤ u ⬝ᵥ (diagonal d - τ • M) *ᵥ u := fun u => by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have : u ⬝ᵥ diagonal d *ᵥ u = ∑ j, d j * u j ^ 2 := by
      simp only [mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have h2 := hMD u
    have h3 := hM0 u
    have : ∑ j, d j / 2 * u j ^ 2 = (∑ j, d j * u j ^ 2) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    nlinarith
  have h := funForm_rpow_le hA hγ0 hγ1 (fun j => by linarith [hd j]) hAe v
  have hdiv : ∀ j, (d j / 2) ^ (γ - 1) = (2 : ℝ) ^ (1 - γ) * d j ^ (γ - 1) := fun j => by
    rw [Real.div_rpow (hd j).le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      neg_sub, mul_comm]
  simp only [hdiv, mul_assoc, ← Finset.mul_sum] at h
  exact h

end Matrix

end LTFixedRank
