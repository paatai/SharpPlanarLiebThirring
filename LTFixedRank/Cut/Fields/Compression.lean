import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Cut.Fields.TraceBound

/-!
# Retained-space compression on `H¹`

Paper, Section 4.2, proof of `(deepfar)`: compress `-Δ - (V - X)` to the span of `m`
orthonormal eigenfunctions `e_i` of `-Δ - V` (levels `-κ_i²`). On coefficients `c ∈ ℝ^m` the
compressed form is `⟪c, T c⟫ = Σ κ_i² c_i² - ∫ X (Σ c_i e_i)²` (`inner_compOp`), and
Rayleigh–Ritz on the spans of its top eigenvectors gives `kSq (V - X) (j+1) ≥ λ_j(T)`
(`ofReal_eigenvalues_le_kSqH1`). The trace bound of `TraceBound.lean` then gives
`compression_loss'`.
-/

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

variable {m : ℕ}

/-- `c ↦ Σ c_i e_i`. -/
def combo (e : Fin m → H1) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H1 :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap.smulRight (e i)

lemma combo_apply (e : Fin m → H1) (c : EuclideanSpace ℝ (Fin m)) :
    combo e c = ∑ i, c i • e i := by
  simp [combo]

lemma coeFn_finset_sum_ae {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 (volume : Measure Plane)) :
    ⇑(∑ i ∈ s, f i) =ᵐ[volume] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with x
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma toL2_combo_ae (e : Fin m → H1) (c : EuclideanSpace ℝ (Fin m)) :
    ⇑(toL2 (combo e c)) =ᵐ[volume] fun x => ∑ i, c i * toL2 (e i) x := by
  rw [combo_apply, map_sum]
  simp_rw [map_smul]
  filter_upwards [coeFn_finset_sum_ae Finset.univ (fun i => c i • toL2 (e i)),
    ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (toL2 (e i))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by rw [h2 i]; rfl

variable {e : Fin m → H1} (he : Orthonormal ℝ fun i => toL2 (e i))

include he in
lemma inner_toL2_combo_right (i : Fin m) (c : EuclideanSpace ℝ (Fin m)) :
    ⟪toL2 (e i), toL2 (combo e c)⟫ = c i := by
  rw [combo_apply, map_sum]
  simp_rw [map_smul]
  exact he.inner_right_fintype (fun j => c j) i

include he in
lemma inner_toL2_combo (c c' : EuclideanSpace ℝ (Fin m)) :
    ⟪toL2 (combo e c), toL2 (combo e c')⟫ = ⟪c, c'⟫ := by
  conv_lhs => rw [combo_apply e c, map_sum]
  simp_rw [map_smul, sum_inner, real_inner_smul_left, inner_toL2_combo_right he]
  simp [PiLp.inner_apply, mul_comm]

include he in
lemma norm_toL2_combo (c : EuclideanSpace ℝ (Fin m)) : ‖toL2 (combo e c)‖ = ‖c‖ := by
  have h := inner_toL2_combo he c c
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

include he in
lemma combo_injective : Function.Injective (combo e) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have := norm_toL2_combo he c
  rw [hc, map_zero, norm_zero] at this
  exact norm_eq_zero.1 this.symm

lemma formV_combo_left (X : Plane → ℝ) (c : EuclideanSpace ℝ (Fin m)) (g : H1) :
    formV X (combo e c) g = ∑ i, c i * formV X (e i) g := by
  simp [combo_apply, map_sum, map_smul]

/-- The compressed operator on coefficients: `⟪c', T c⟫ = Σ κ_i² c'_i c_i - ∫ X (Σc'e)(Σce)`. -/
def compOp (e : Fin m → H1) (κ : Fin m → ℝ) (X : Plane → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ i, (κ i ^ 2 • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap -
    (formV X (e i)).toLinearMap.comp (combo e)).smulRight (EuclideanSpace.single i 1)

lemma inner_compOp (κ : Fin m → ℝ) (X : Plane → ℝ) (c' c : EuclideanSpace ℝ (Fin m)) :
    ⟪c', compOp e κ X c⟫ = ∑ i, κ i ^ 2 * c' i * c i - formV X (combo e c') (combo e c) := by
  simp only [compOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_sum,
    inner_smul_right, EuclideanSpace.inner_single_right, formV_combo_left]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.proj]
  ring

lemma compOp_isSymmetric (κ : Fin m → ℝ) (X : Plane → ℝ) : (compOp e κ X).IsSymmetric := by
  intro x y
  rw [real_inner_comm, inner_compOp, inner_compOp, formV_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma formV_sub {V X : Plane → ℝ} (hV : FormBounded V) (hX : FormBounded X)
    (hW : FormBounded (V - X)) (f g : H1) : formV (V - X) f g = formV V f g - formV X f g := by
  rw [formV_apply hV, formV_apply hX, formV_apply hW, ← integral_sub (hV.1 f g) (hX.1 f g)]
  congr 1; ext x; simp only [Pi.sub_apply]; ring

lemma beta_combo {V : Plane → ℝ} {κ : Fin m → ℝ} (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (c : EuclideanSpace ℝ (Fin m)) (g : H1) :
    ⟪grad (combo e c), grad g⟫ - formV V (combo e c) g =
      -∑ i, κ i ^ 2 * c i * ⟪toL2 (e i), toL2 g⟫ := by
  have h1 : ⟪grad (combo e c), grad g⟫ = ∑ i, c i * ⟪grad (e i), grad g⟫ := by
    rw [combo_apply, map_sum]
    simp [sum_inner, real_inner_smul_left]
  rw [h1, formV_combo_left, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, heig i]
  ring

include he in
/-- The compressed form is minus the energy of `V - X` on `Σ c_i e_i`. -/
lemma neg_energyH1_combo {V X : Plane → ℝ} (hV : FormBounded V) (hX : FormBounded X)
    (hW : FormBounded (V - X)) {κ : Fin m → ℝ} (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (c : EuclideanSpace ℝ (Fin m)) :
    -energyH1 (V - X) (combo e c) = ⟪c, compOp e κ X c⟫ := by
  have hβ := beta_combo heig c (combo e c)
  simp only [inner_toL2_combo_right he] at hβ
  rw [inner_compOp, energyH1, formV_sub hV hX hW, ← real_inner_self_eq_norm_sq]
  linarith

include he in
/-- Rayleigh–Ritz: the `j`-th eigenvalue of the compressed operator is at most `k_{j+1}²`. -/
lemma ofReal_eigenvalues_le_kSqH1 {V X : Plane → ℝ} (hV : FormBounded V) (hX : FormBounded X)
    (hW : FormBounded (V - X)) {κ : Fin m → ℝ} (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (j : Fin m) :
    ENNReal.ofReal ((compOp_isSymmetric (e := e) κ X).eigenvalues finrank_euclideanSpace_fin j) ≤
      kSqH1 (V - X) ((j : ℕ) + 1) := by
  set hT := compOp_isSymmetric (e := e) κ X
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  set S := Submodule.span ℝ (Set.range fun t : Fin (j + 1) => b (Fin.castLE j.2 t))
  have hS : Module.finrank ℝ S = (j : ℕ) + 1 := by
    have h := finrank_span_eq_card (b.orthonormal.linearIndependent.comp (Fin.castLE j.2) (Fin.castLE_injective j.2))
    simp only [Function.comp_def, Fintype.card_fin] at h
    exact h
  have hF : Module.finrank ℝ (S.map (combo e)) = (j : ℕ) + 1 := by
    rw [← (Submodule.equivMapOfInjective _ (combo_injective he) S).finrank_eq, hS]
  refine le_iSup_of_le (S.map (combo e)) (le_iSup_of_le hF
    (le_iInf fun f => le_iInf fun hf => le_iInf fun hf0 => ?_))
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hf
  have hc0 : c ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  have hn : 0 < ‖c‖ ^ 2 := by positivity
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_toL2_combo he, ← neg_div, neg_energyH1_combo he hV hX hW heig, le_div_iff₀ hn]
  exact eigenvalues_mul_norm_sq_le finrank_euclideanSpace_fin hT j hc

lemma formV_combo_self_eq {X : Plane → ℝ} (hX : FormBounded X) (c : EuclideanSpace ℝ (Fin m)) :
    formV X (combo e c) (combo e c) = ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 := by
  rw [formV_apply hX]
  refine integral_congr_ae ?_
  filter_upwards [toL2_combo_ae e c] with x hx
  rw [hx]; ring

include he in
/-- `V - X` is admissible when the compression hypothesis holds for at least one
eigenfunction (removing all of `V` would violate `M ≤ D/2`). -/
theorem admissible_sub_of_compression {γ : ℝ} (hγ : 0 < γ) {V X : Plane → ℝ}
    (hV : Admissible γ V) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (hXV : ∀ x, X x ≤ V x)
    (κ : Fin m → ℝ) (hκ : ∀ i, 0 < κ i) (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (hM : ∀ c : Fin m → ℝ, ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 ≤
      (1 / 2) * ∑ i, κ i ^ 2 * c i ^ 2) (hm : m ≠ 0) : Admissible γ (V - X) := by
  have hXp : MemLp X (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.mono hX.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hX0 x), Real.norm_of_nonneg (hV.2.1 x)]; exact hXV x)
  have hVF := formBounded_of_memLp hγ hV.1 hV.2.2.1
  have hXF := formBounded_of_memLp hγ hX hXp
  have hXii : ∀ i, formV X (e i) (e i) = ∫ x, X x * toL2 (e i) x ^ 2 := fun i => by
    rw [formV_apply hXF]; congr 1; ext x; ring
  refine ⟨hV.1.sub hX, fun x => sub_nonneg.2 (hXV x), hV.2.2.1.sub hXp, fun h0 => ?_⟩
  have i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hXV' : formV X (e i) (e i) = formV V (e i) (e i) := by
    rw [formV_apply hXF, formV_apply hVF]
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    have : V x = X x := by have := hx; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
    rw [this]
  have h1 := hM (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_ite, mul_one, mul_zero] at h1
  rw [← hXii, hXV'] at h1
  have h2 := heig i (e i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he.1 i] at h2
  have := hκ i
  nlinarith [sq_nonneg ‖grad (e i)‖, sq_pos_of_pos (hκ i)]

include he in
/-- Retained-space compression in terms of the min–max values of `V - X`. -/
theorem compression_loss' {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {V X : Plane → ℝ}
    (hV : Admissible γ V) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (hXV : ∀ x, X x ≤ V x)
    (κ : Fin m → ℝ) (hκ : ∀ i, 0 < κ i) (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (hM : ∀ c : Fin m → ℝ, ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 ≤
      (1 / 2) * ∑ i, κ i ^ 2 * c i ^ 2) :
    ∑ i, (κ i ^ 2) ^ γ - 2 * γ * ∑ i, (κ i ^ 2) ^ (γ - 1) * ∫ x, X x * toL2 (e i) x ^ 2 ≤
      ∑ i : Fin m, (kSq (V - X) ((i : ℕ) + 1)).toReal ^ γ := by
  have hXp : MemLp X (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.mono hX.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hX0 x), Real.norm_of_nonneg (hV.2.1 x)]; exact hXV x)
  have hVF := formBounded_of_memLp hγ hV.1 hV.2.2.1
  have hXF := formBounded_of_memLp hγ hX hXp
  have hWF := formBounded_of_memLp hγ (hV.1.sub hX) (hV.2.2.1.sub hXp)
  have hcomboX : ∀ c : EuclideanSpace ℝ (Fin m),
      formV X (combo e c) (combo e c) ≤ (1 / 2) * ∑ i, κ i ^ 2 * c i ^ 2 := fun c => by
    rw [formV_combo_self_eq hXF]; exact hM fun i => c i
  have hcombo0 : ∀ c : EuclideanSpace ℝ (Fin m), 0 ≤ formV X (combo e c) (combo e c) :=
    fun c => by
      rw [formV_apply hXF]
      exact integral_nonneg fun x => by
        show 0 ≤ _
        have := hX0 x
        nlinarith [mul_self_nonneg (toL2 (combo e c) x)]
  have hXii : ∀ i, formV X (e i) (e i) = ∫ x, X x * toL2 (e i) x ^ 2 := fun i => by
    rw [formV_apply hXF]; congr 1; ext x; ring
  -- `V - X` is admissible (for `m ≥ 1`)
  by_cases hm : m = 0
  · subst hm; simp
  have hWadm := admissible_sub_of_compression he hγ hV hX hX0 hXV κ hκ heig hM hm
  set hT := compOp_isSymmetric (e := e) κ X
  set ε := EuclideanSpace.basisFun (Fin m) ℝ
  have hεc : ∀ (i : Fin m) (c : EuclideanSpace ℝ (Fin m)), ⟪ε i, c⟫ = c i := fun i c => by
    simp [ε, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hq : ∀ (f : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)),
      quadSum ε f c = ∑ i, f i * c i ^ 2 := fun f c => by
    simp only [quadSum, hεc]
  have hTc : ∀ c, ⟪c, compOp e κ X c⟫ = ∑ i, κ i ^ 2 * c i ^ 2 - formV X (combo e c) (combo e c) :=
    fun c => by
      rw [inner_compOp]; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have hTD : ∀ w, ⟪w, compOp e κ X w⟫ ≤ quadSum ε (fun i => κ i ^ 2) w := fun w => by
    rw [hTc, hq]; linarith [hcombo0 w]
  have hhalf : ∀ w, quadSum ε (fun i => κ i ^ 2 / 2) w ≤ ⟪w, compOp e κ X w⟫ := fun w => by
    rw [hTc, hq]
    have h := hcomboX w
    have e2 : ∑ i, κ i ^ 2 / 2 * w i ^ 2 = (1 / 2) * ∑ i, κ i ^ 2 * w i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have key := sum_rpow_sub_le_eigenvalues finrank_euclideanSpace_fin hT ε
    (fun i => pow_pos (hκ i) 2) hTD hhalf hγ hγ1
  have hdiag : ∀ i, κ i ^ 2 - ⟪ε i, compOp e κ X (ε i)⟫ = ∫ x, X x * toL2 (e i) x ^ 2 := by
    intro i
    have hce : combo e (ε i) = e i := by
      rw [combo_apply]
      simp [ε, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [hTc, hce, ← hXii]
    simp [ε, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [hdiag] at key
  refine key.trans (Finset.sum_le_sum fun j _ => ?_)
  have hj0 : 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin j := by
    rw [eigenvalues_eq_inner finrank_euclideanSpace_fin hT]
    refine le_trans ?_ (hhalf _)
    rw [hq]
    exact Finset.sum_nonneg fun i _ => by positivity
  refine Real.rpow_le_rpow hj0 ?_ hγ.le
  have h := ofReal_eigenvalues_le_kSqH1 he hVF hXF hWF heig j
  rw [← kSq_eq_H1 hγ hWadm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (kSq_ne_top hγ hWadm (by omega))).1 h

end LTFixedRank
