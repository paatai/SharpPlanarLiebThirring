import LTSmallExp.Comparison.Fields.OneSiteVectorOp

/-!
# One site: the Schur complement construction on a Hilbert space (paper, lines 1222–1233)

For a unit vector `e` of a complex Hilbert space `H` and an operator `T`, let `Π = ⟨e,·⟩e`,
`P₀ = 1 − Π` and `N = P₀(1 − T)P₀ + Π`. If `Re⟨f, (1 − T) f⟩ ≥ c‖f‖²` on `e^⊥` (`c ≤ 1`), then
`Re⟨f, N f⟩ ≥ c‖f‖²`, so `N` is invertible with `‖N⁻¹‖ ≤ 1/c`, and `u = e + N⁻¹ P₀ T e` is the
unique vector with `⟨e,u⟩ = 1` and `(T − 1)u ∈ ℂe`; `(T − 1)u = s e` defines the Schur
complement `s`. Comparison with a reference operator `T₀` with `T₀ζ = ζ`, `⟨e,ζ⟩ = 1` gives
`‖u − ζ‖ ≤ ‖D‖‖ζ‖/c` and `|s + β| ≤ ‖T₀ − 1‖‖u − ζ‖ + ‖D‖‖u‖`, `D = T − T₀ + βΠ`.
-/

open Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Π f = ⟨e, f⟩ e`. -/
def projE (e : H) : H →L[ℂ] H := (innerSL ℂ e).smulRight e

/-- `N = P₀ (1 − T) P₀ + Π`, `P₀ = 1 − Π`. -/
def schurN (e : H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - projE e) * (1 - T) * (1 - projE e) + projE e

/-- `u = e + N⁻¹ P₀ T e`. -/
def schurU (e : H) (T : H →L[ℂ] H) : H := e + Ring.inverse (schurN e T) ((1 - projE e) (T e))

/-- The Schur complement `s = ⟨e, (T − 1) u⟩`. -/
def schurS (e : H) (T : H →L[ℂ] H) : ℂ := ⟪e, (T - 1) (schurU e T)⟫_ℂ

variable {e : H}

lemma projE_apply (e f : H) : projE e f = ⟪e, f⟫_ℂ • e := rfl

lemma compl_apply (e f : H) : (1 - projE e) f = f - ⟪e, f⟫_ℂ • e := rfl

lemma inner_self_e (he : ‖e‖ = 1) : ⟪e, e⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, he]; simp

lemma inner_e_compl (he : ‖e‖ = 1) (f : H) : ⟪e, (1 - projE e) f⟫_ℂ = 0 := by
  rw [compl_apply, inner_sub_right, inner_smul_right, inner_self_e he, mul_one, sub_self]

lemma compl_of_inner_eq_zero {f : H} (hf : ⟪e, f⟫_ℂ = 0) : (1 - projE e) f = f := by
  rw [compl_apply, hf, zero_smul, sub_zero]

lemma projE_compl (he : ‖e‖ = 1) (f : H) : projE e ((1 - projE e) f) = 0 := by
  rw [projE_apply, inner_e_compl he, zero_smul]

lemma inner_compl_left (f g : H) :
    ⟪(1 - projE e) f, g⟫_ℂ = ⟪f, (1 - projE e) g⟫_ℂ := by
  rw [compl_apply, compl_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

lemma inner_compl_e (he : ‖e‖ = 1) (f : H) : ⟪(1 - projE e) f, e⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_e_compl he, map_zero]

lemma norm_compl_le (he : ‖e‖ = 1) (f : H) : ‖(1 - projE e) f‖ ≤ ‖f‖ := by
  have h1 : ‖(1 - projE e) f‖ ^ 2 = RCLike.re ⟪(1 - projE e) f, f⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    change ⟪(1 - projE e) f, f - ⟪e, f⟫_ℂ • e⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, inner_compl_e he, mul_zero, sub_zero]
  have h2 : RCLike.re ⟪(1 - projE e) f, f⟫_ℂ ≤ ‖(1 - projE e) f‖ * ‖f‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg ((1 - projE e) f)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

lemma norm_compl_op_le (he : ‖e‖ = 1) : ‖(1 : H →L[ℂ] H) - projE e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_compl_le he f

lemma projE_mul_schurN (he : ‖e‖ = 1) (T : H →L[ℂ] H) :
    projE e * schurN e T = projE e := by
  ext f
  simp only [schurN, mul_apply_eq_comp, add_apply, map_add,
    projE_compl he, zero_add]
  rw [projE_apply, projE_apply, inner_smul_right, inner_self_e he, mul_one]

lemma schurN_apply (T : H →L[ℂ] H) (f : H) :
    schurN e T f = (1 - projE e) ((1 - T) ((1 - projE e) f)) + ⟪e, f⟫_ℂ • e := rfl

/-- Coercivity of `N` from coercivity of `1 − T` on `e^⊥`. -/
lemma schurN_coercive (he : ‖e‖ = 1) {T : H →L[ℂ] H} {c : ℝ} (hc1 : c ≤ 1)
    (hT : ∀ f, ⟪e, f⟫_ℂ = 0 → c * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, (1 - T) f⟫_ℂ) (f : H) :
    c * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, schurN e T f⟫_ℂ := by
  set a := ⟪e, f⟫_ℂ
  set f₀ := (1 - projE e) f
  have hf₀ : ⟪e, f₀⟫_ℂ = 0 := inner_e_compl he f
  have hf : f = a • e + f₀ := by simp only [f₀, compl_apply, a]; abel
  have hf₀e : ⟪f₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hf₀, map_zero]
  have key : ⟪f, schurN e T f⟫_ℂ = ⟪f₀, (1 - T) f₀⟫_ℂ + a * conj a := by
    rw [schurN_apply, inner_add_right, inner_smul_right, ← inner_compl_left,
      ← inner_conj_symm f e]
  have hpyth : ‖f‖ ^ 2 = ‖a‖ ^ 2 + ‖f₀‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • e) f₀
      (by rw [inner_smul_left, hf₀, mul_zero])
    rw [← hf, norm_smul, he, mul_one] at h
    rw [sq, sq, sq]; linarith
  have h1 := hT f₀ hf₀
  have h2 : RCLike.re (a * conj a) = ‖a‖ ^ 2 := by
    rw [RCLike.mul_conj]; norm_cast
  rw [key, map_add, h2, hpyth]
  nlinarith [sq_nonneg ‖a‖]

variable [CompleteSpace H] in
lemma schurN_isUnit (he : ‖e‖ = 1) {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT : ∀ f, ⟪e, f⟫_ℂ = 0 → c * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, (1 - T) f⟫_ℂ) :
    IsUnit (schurN e T) ∧ ‖Ring.inverse (schurN e T)‖ ≤ c⁻¹ :=
  isUnit_of_coercive _ hc (schurN_coercive he hc1 hT)

lemma schurN_inverse_apply {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) (w : H) :
    schurN e T (Ring.inverse (schurN e T) w) = w := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hN, one_apply_eq_self]

lemma inverse_schurN_apply {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) (w : H) :
    Ring.inverse (schurN e T) (schurN e T w) = w := by
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hN, one_apply_eq_self]

lemma inner_e_inverse_schurN (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) {w : H}
    (hw : ⟪e, w⟫_ℂ = 0) : ⟪e, Ring.inverse (schurN e T) w⟫_ℂ = 0 := by
  set v := Ring.inverse (schurN e T) w
  have h1 : projE e (schurN e T v) = projE e v := by
    rw [← mul_apply_eq_comp, projE_mul_schurN he]
  rw [schurN_inverse_apply hN, projE_apply, projE_apply, hw, zero_smul] at h1
  have h2 := congrArg (fun x => ⟪e, x⟫_ℂ) h1
  simp only [inner_zero_right, inner_smul_right, inner_self_e he, mul_one] at h2
  exact h2.symm

lemma inner_e_schurU (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) :
    ⟪e, schurU e T⟫_ℂ = 1 := by
  rw [schurU, inner_add_right, inner_self_e he,
    inner_e_inverse_schurN he hN (inner_e_compl he _), add_zero]

lemma compl_schurU_spec (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) :
    (1 - projE e) ((T - 1) (schurU e T)) = 0 := by
  set w := (1 - projE e) (T e)
  set v := Ring.inverse (schurN e T) w
  have hv : ⟪e, v⟫_ℂ = 0 := inner_e_inverse_schurN he hN (inner_e_compl he _)
  have hNv : schurN e T v = w := schurN_inverse_apply hN w
  rw [schurN_apply, hv, zero_smul, add_zero, compl_of_inner_eq_zero hv] at hNv
  have hPe : (1 - projE e) e = 0 := by
    rw [compl_apply, inner_self_e he, one_smul, sub_self]
  change (1 - projE e) ((T - 1) (e + v)) = 0
  have e1 : (T - 1) (e + v) = T e - e - (1 - T) v := by
    simp only [sub_apply, one_apply_eq_self, map_add]; abel
  rw [e1, map_sub, map_sub, hPe, sub_zero, hNv, sub_self]

lemma eq_projE_of_compl_eq_zero {f : H} (hf : (1 - projE e) f = 0) : f = ⟪e, f⟫_ℂ • e := by
  rw [compl_apply, sub_eq_zero] at hf; exact hf

/-- `(T − 1) u = s e`. -/
lemma schurU_spec (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) :
    (T - 1) (schurU e T) = schurS e T • e :=
  eq_projE_of_compl_eq_zero (compl_schurU_spec he hN)

/-- Uniqueness of the normalized vector with `(T − 1) f ∈ ℂe`. -/
lemma eq_schurU (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hN : IsUnit (schurN e T)) {f : H}
    (h1 : ⟪e, f⟫_ℂ = 1) {c : ℂ} (h2 : (T - 1) f = c • e) : f = schurU e T := by
  set d := f - schurU e T
  have hd : ⟪e, d⟫_ℂ = 0 := by rw [inner_sub_right, h1, inner_e_schurU he hN, sub_self]
  have hTd : (1 - projE e) ((T - 1) d) = 0 := by
    rw [map_sub, map_sub, h2, compl_schurU_spec he hN, sub_zero, map_smul, compl_apply,
      inner_self_e he, one_smul, sub_self, smul_zero]
  have hNd : schurN e T d = 0 := by
    rw [schurN_apply, hd, zero_smul, add_zero, compl_of_inner_eq_zero hd]
    have : (1 - T) d = -((T - 1) d) := by
      simp only [sub_apply, one_apply_eq_self]; abel
    rw [this, map_neg, hTd, neg_zero]
  have := inverse_schurN_apply hN d
  rw [hNd, map_zero] at this
  exact sub_eq_zero.1 this.symm

/-- Comparison with an eigenvector `ζ` of a reference operator `T₀`. -/
lemma norm_schurU_sub_le (he : ‖e‖ = 1) {T T₀ : H →L[ℂ] H} (hN : IsUnit (schurN e T)) {c : ℝ}
    (hinv : ‖Ring.inverse (schurN e T)‖ ≤ c⁻¹) {ζ : H} (hζ1 : ⟪e, ζ⟫_ℂ = 1) (hζ : T₀ ζ = ζ)
    (β : ℂ) : ‖schurU e T - ζ‖ ≤ c⁻¹ * ‖T - T₀ + β • projE e‖ * ‖ζ‖ := by
  set u := schurU e T
  set d := u - ζ
  set D := T - T₀ + β • projE e
  have hd : ⟪e, d⟫_ℂ = 0 := by rw [inner_sub_right, inner_e_schurU he hN, hζ1, sub_self]
  have hu := schurU_spec he hN
  have hNd : schurN e T d = (1 - projE e) (D ζ) := by
    rw [schurN_apply, hd, zero_smul, add_zero, compl_of_inner_eq_zero hd]
    have e1 : (1 - T) d = (T - T₀) ζ - schurS e T • e := by
      have : (1 - T) d = -((T - 1) u) + (T - 1) ζ := by
        simp only [d, sub_apply, one_apply_eq_self, map_sub]
        abel
      rw [this, hu]
      simp only [sub_apply, one_apply_eq_self]
      nth_rewrite 2 [← hζ]
      abel
    have e2 : D ζ = (T - T₀) ζ + (β * ⟪e, ζ⟫_ℂ) • e := by
      simp only [D, add_apply, smul_apply, projE_apply,
        smul_smul]
    rw [e1, e2, map_sub, map_add, map_smul, map_smul, compl_apply e e, inner_self_e he, one_smul,
      sub_self, smul_zero, smul_zero, sub_zero, add_zero]
  have hd' : d = Ring.inverse (schurN e T) ((1 - projE e) (D ζ)) := by
    rw [← hNd, inverse_schurN_apply hN]
  calc ‖d‖ = ‖Ring.inverse (schurN e T) ((1 - projE e) (D ζ))‖ := by rw [← hd']
    _ ≤ ‖Ring.inverse (schurN e T)‖ * ‖(1 - projE e) (D ζ)‖ :=
        (Ring.inverse (schurN e T)).le_opNorm _
    _ ≤ c⁻¹ * (‖D‖ * ‖ζ‖) :=
        mul_le_mul hinv ((norm_compl_le he _).trans (D.le_opNorm ζ)) (norm_nonneg _)
          ((norm_nonneg _).trans hinv)
    _ = c⁻¹ * ‖D‖ * ‖ζ‖ := by ring

/-- The Schur complement: `|s + β| ≤ ‖T₀ − 1‖ ‖u − ζ‖ + ‖D‖ ‖u‖`. -/
lemma norm_schurS_add_le (he : ‖e‖ = 1) {T T₀ : H →L[ℂ] H} (hN : IsUnit (schurN e T)) {ζ : H}
    (hζ : T₀ ζ = ζ) (β : ℂ) :
    ‖schurS e T + β‖ ≤ ‖T₀ - 1‖ * ‖schurU e T - ζ‖ + ‖T - T₀ + β • projE e‖ * ‖schurU e T‖ := by
  set u := schurU e T
  set D := T - T₀ + β • projE e
  have hT0ζ : (T₀ - 1) ζ = 0 := by
    simp only [sub_apply, one_apply_eq_self, hζ, sub_self]
  have e1 : schurS e T + β = ⟪e, (T₀ - 1) (u - ζ)⟫_ℂ + ⟪e, D u⟫_ℂ := by
    have hTu : (T - 1) u = (T₀ - 1) (u - ζ) + D u - β • projE e u := by
      rw [map_sub (T₀ - 1), hT0ζ, sub_zero]
      simp only [D, sub_apply, add_apply,
        smul_apply, one_apply_eq_self]
      abel
    rw [schurS, hTu, inner_sub_right, inner_add_right, inner_smul_right, projE_apply,
      inner_smul_right, inner_e_schurU he hN, inner_self_e he]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [he, one_mul]; exact (T₀ - 1).le_opNorm _
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [he, one_mul]; exact D.le_opNorm _

/-- Conjugation symmetry: for an antiunitary involution `J` fixing `e` and intertwining `T` and
`T'`, `u(T') = J u(T)` and `s(T') = conj s(T)`. -/
lemma schurU_conj (he : ‖e‖ = 1) (J : H → H) (hJadd : ∀ x y, J (x + y) = J x + J y)
    (hJsmul : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJinner : ∀ x y, ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ) (hJe : J e = e) {T T' : H →L[ℂ] H}
    (hJT : ∀ x, J (T x) = T' (J x)) (hN : IsUnit (schurN e T)) (hN' : IsUnit (schurN e T')) :
    schurU e T' = J (schurU e T) ∧ schurS e T' = conj (schurS e T) := by
  have hJsub : ∀ x y, J (x - y) = J x - J y := by
    intro x y
    rw [sub_eq_add_neg, hJadd, show -y = (-1 : ℂ) • y by simp, hJsmul]
    simp [sub_eq_add_neg]
  set u := schurU e T
  have h1 : ⟪e, J u⟫_ℂ = 1 := by
    rw [← hJe, hJinner, inner_e_schurU he hN, map_one]
  have h2 : (T' - 1) (J u) = conj (schurS e T) • e := by
    have : (T' - 1) (J u) = J ((T - 1) u) := by
      simp only [sub_apply, one_apply_eq_self, hJsub, hJT]
    rw [this, schurU_spec he hN, hJsmul, hJe]
  have hu' := (eq_schurU he hN' h1 h2).symm
  refine ⟨hu', ?_⟩
  rw [schurS, hu', h2, inner_smul_right, inner_self_e he, mul_one]

/-- Differentiability of `u(T(z))` and `s(T(z))`. -/
lemma differentiableAt_schur [CompleteSpace H] {T : ℂ → H →L[ℂ] H} {z : ℂ}
    (hT : DifferentiableAt ℂ T z) (hN : IsUnit (schurN e (T z))) :
    DifferentiableAt ℂ (fun w => schurU e (T w)) z ∧
      DifferentiableAt ℂ (fun w => schurS e (T w)) z := by
  have hNd : DifferentiableAt ℂ (fun w => schurN e (T w)) z := by
    simp only [schurN]
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub hT)).mul
      (differentiableAt_const _) |>.add (differentiableAt_const _)
  have hInv : DifferentiableAt ℂ (fun w => Ring.inverse (schurN e (T w))) z := by
    exact (differentiableAt_inverse (𝕜 := ℂ) hN).comp z hNd
  have hw : DifferentiableAt ℂ (fun w => (1 - projE e) (T w e)) z := by
    have : DifferentiableAt ℂ (fun w => T w e) z := hT.clm_apply (differentiableAt_const e)
    exact ((1 - projE e).differentiableAt).comp z this
  have hU : DifferentiableAt ℂ (fun w => schurU e (T w)) z :=
    (differentiableAt_const e).add (hInv.clm_apply hw)
  refine ⟨hU, ?_⟩
  have h1 : DifferentiableAt ℂ (fun w => (T w - 1) (schurU e (T w))) z :=
    (hT.sub (differentiableAt_const _)).clm_apply hU
  exact ((innerSL ℂ e).differentiableAt).comp z h1

end LTSmallExp.Comparison.OneSiteVector
