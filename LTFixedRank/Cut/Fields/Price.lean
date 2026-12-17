import LTFixedRank.Cut.Fields.Compression
import LTFixedRank.Optimizer.EulerLagrange
import LTFixedRank.Scalar.ScalarBound

/-!
# The price deep in the exterior from the retained-space compression

Paper, Section 4.2, last step of the proof of `(deepfar)`: if the retained eigenfunctions
`e_1, …, e_m` of an optimizer carry little mass on `E`,
`Σ_{i<m} κ_i^{-2} ∫_E V e_i² ≤ 1/2`, then the mass matrix `M = (∫_E V e_i e_l)` satisfies
`M ≤ D/2` (Cauchy–Schwarz), and removing `V 𝟙_E` costs at most `2γ Σ_i κ_i^{r-2} M_ii` in the
first `m` moments (`compression_loss'`). Subtracting from the optimizer budget
`L_j ∫ V^p = Σ_{i ≤ j} t_i` gives `potInt_le_of_compression`:
`L_j ∫_E V^p ≤ Σ_{m < i ≤ j} t_i + 2γ Σ_{i<m} κ_i^{r-2} ∫_E V e_i²`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Pointwise Cauchy–Schwarz for the mass matrix: a small weighted trace gives `M ≤ D/2`. -/
lemma mass_matrix_le {m : ℕ} {e : Fin m → H1} {X : Plane → ℝ} (hX0 : ∀ x, 0 ≤ X x)
    (hXF : FormBounded X) {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i)
    (hsmall : ∑ i, (κ i)⁻¹ ^ 2 * ∫ x, X x * toL2 (e i) x ^ 2 ≤ 1 / 2) (c : Fin m → ℝ) :
    ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 ≤ (1 / 2) * ∑ i, κ i ^ 2 * c i ^ 2 := by
  set S := ∑ i, κ i ^ 2 * c i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hint : ∀ i, Integrable fun x => X x * toL2 (e i) x ^ 2 := fun i =>
    (hXF.1 (e i) (e i)).congr (Eventually.of_forall fun x => by ring)
  have hpt : ∀ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 ≤
      S * ∑ i, (κ i)⁻¹ ^ 2 * (X x * toL2 (e i) x ^ 2) := fun x => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => κ i * c i)
      (fun i => (κ i)⁻¹ * toL2 (e i) x)
    have e1 : ∑ i, κ i * c i * ((κ i)⁻¹ * toL2 (e i) x) = ∑ i, c i * toL2 (e i) x :=
      Finset.sum_congr rfl fun i _ => by field_simp [(hκ i).ne']
    have e2 : ∑ i, (κ i * c i) ^ 2 = S := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at hcs
    have e3 : ∑ i, (κ i)⁻¹ ^ 2 * (X x * toL2 (e i) x ^ 2) =
        X x * ∑ i, ((κ i)⁻¹ * toL2 (e i) x) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left hcs (hX0 x)
    nlinarith [this]
  have hRint : Integrable fun x => S * ∑ i, (κ i)⁻¹ ^ 2 * (X x * toL2 (e i) x ^ 2) :=
    (integrable_finsetSum _ fun i _ => (hint i).const_mul _).const_mul _
  calc ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2
      ≤ ∫ x, S * ∑ i, (κ i)⁻¹ ^ 2 * (X x * toL2 (e i) x ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) hRint
          (Eventually.of_forall hpt)
        exact mul_nonneg (hX0 x) (sq_nonneg _)
    _ = S * ∑ i, (κ i)⁻¹ ^ 2 * ∫ x, X x * toL2 (e i) x ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ S * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hS
    _ = (1 / 2) * S := by ring

/-- `∫ (Eᶜ 𝟙 V)^p = ∫_E V^p` split: `∫ V^p = ∫_E V^p + ∫ (V 𝟙_{Eᶜ})^p`. -/
lemma potInt_univ_split {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {E : Set Plane} (hE : MeasurableSet E) :
    potInt γ V univ = potInt γ V E + potInt γ (Eᶜ.indicator V) univ := by
  have hint := integrable_rpow_of_admissible hγ hV
  have hp : Exps.p γ = 1 + γ := rfl
  unfold potInt
  simp only [Measure.restrict_univ]
  rw [hp]
  have h2 : (fun x => Eᶜ.indicator V x ^ (1 + γ)) = Eᶜ.indicator fun x => V x ^ (1 + γ) := by
    funext x
    by_cases hx : x ∈ Eᶜ
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      exact Real.zero_rpow (by linarith)
  rw [h2, integral_indicator hE.compl, integral_add_compl hE hint]

/-- **Price deep in the exterior.** If the first `m ≤ j` eigenfunctions of an optimizer carry
weighted mass at most `1/2` on `E`, then
`L_j ∫_E V^p ≤ Σ_{m ≤ i < j} k_{i+1}^r + 2γ Σ_{i<m} κ_i^{r-2} ∫_E V e_i²`. -/
theorem potInt_le_of_compression {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {O : Optimizer j γ}
    (D : ELData O) {E : Set Plane} (hE : MeasurableSet E) {m : ℕ} (hm : m ≤ j)
    (hsmall : ∑ i : Fin m, (D.κ (Fin.castLE (hm.trans D.j_le_M) i))⁻¹ ^ 2 *
      ∫ x in E, O.V x * toL2 (D.e (Fin.castLE (hm.trans D.j_le_M) i)) x ^ 2 ≤ 1 / 2) :
    (L j γ).toReal * potInt γ O.V E ≤
      ∑ i ∈ Finset.Ico m j, momentum O.V (i + 1) ^ Exps.r γ +
        2 * γ * ∑ i : Fin m, D.κ (Fin.castLE (hm.trans D.j_le_M) i) ^ (Exps.r γ - 2) *
          ∫ x in E, O.V x * toL2 (D.e (Fin.castLE (hm.trans D.j_le_M) i)) x ^ 2 := by
  set ι := Fin.castLE (hm.trans D.j_le_M)
  set e : Fin m → H1 := fun i => D.e (ι i)
  set κ : Fin m → ℝ := fun i => D.κ (ι i)
  have hV := O.admissible
  set X := E.indicator O.V
  have hXm : Measurable X := hV.1.indicator hE
  have hX0 : ∀ x, 0 ≤ X x := fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hXV : ∀ x, X x ≤ O.V x := fun x => Set.indicator_le_self' (fun y _ => hV.2.1 y) x
  have hXp : MemLp X (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.mono hXm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hX0 x), Real.norm_of_nonneg (hV.2.1 x)]; exact hXV x)
  have hXF := formBounded_of_memLp hγ hXm hXp
  have hXset : ∀ f : Plane → ℝ, ∫ x, X x * f x = ∫ x in E, O.V x * f x := fun f => by
    rw [← integral_indicator hE]
    congr 1; funext x
    by_cases hx : x ∈ E <;> simp [X, hx]
  have he : Orthonormal ℝ fun i => toL2 (e i) :=
    D.orthonormal.comp ι (Fin.castLE_injective _)
  have hκ : ∀ i, 0 < κ i := fun i => D.κ_pos _
  have heig : ∀ i, IsEigenfunction O.V (κ i) (e i) := fun i => D.eigen _
  have hsmall' : ∑ i, (κ i)⁻¹ ^ 2 * ∫ x, X x * toL2 (e i) x ^ 2 ≤ 1 / 2 := by
    simp only [hXset]; exact hsmall
  have hM := mass_matrix_le hX0 hXF hκ hsmall'
  have hloss := compression_loss' he hγ hγ1 hV hXm hX0 hXV κ hκ heig hM
  set W := O.V - X
  have hWX : W = Eᶜ.indicator O.V := by
    funext x; by_cases hx : x ∈ E <;> simp [W, X, hx]
  -- the moments of `W` are paid by `L_j ∫ W^p`
  have hLW : ∑ i : Fin m, (kSq W ((i : ℕ) + 1)).toReal ^ γ ≤
      (L j γ).toReal * potInt γ W univ := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      exact integral_nonneg fun x => Real.rpow_nonneg (by
        rw [hWX]; exact Set.indicator_nonneg (fun y _ => hV.2.1 y) x) _
    have hWadm := admissible_sub_of_compression he hγ hV hXm hX0 hXV κ hκ heig hM hm0.ne'
    have hle : momentSum j γ W / potentialNorm γ W ≤ L j γ :=
      le_iSup₂_of_le (f := fun V (_ : Admissible γ V) => momentSum j γ V / potentialNorm γ V)
        W hWadm le_rfl
    have hpn0 := potentialNorm_ne_zero' hγ hWadm
    have hpnt := potentialNorm_ne_top hγ hWadm
    rw [ENNReal.div_le_iff hpn0 hpnt] at hle
    have hsub : ∑ i : Fin m, kSq W ((i : ℕ) + 1) ^ γ ≤ momentSum j γ W := by
      rw [momentSum, Fin.sum_univ_eq_sum_range (fun i => kSq W (i + 1) ^ γ)]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hm)
    have htop : ∀ i : Fin m, kSq W ((i : ℕ) + 1) ^ γ ≠ ⊤ := fun i =>
      ENNReal.rpow_ne_top_of_nonneg hγ.le (kSq_ne_top hγ hWadm (by omega))
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (L_ne_top hγ j) hpnt) (hsub.trans hle)
    rw [ENNReal.toReal_sum fun i _ => htop i, ENNReal.toReal_mul,
      potentialNorm_eq_ofReal hγ hWadm, ENNReal.toReal_ofReal (potInt_pos hγ hWadm).le] at h
    simpa only [ENNReal.toReal_rpow, mul_comm] using h
  have hsplit := potInt_univ_split hγ hV hE
  rw [← hWX] at hsplit
  have hbud := D.budget
  have hmom : ∀ i : Fin m, (κ i ^ 2) ^ γ = momentum O.V ((i : ℕ) + 1) ^ Exps.r γ := fun i => by
    have hk : κ i = momentum O.V ((i : ℕ) + 1) := D.κ_eq (ι i) (by simp [ι]; omega)
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul (by unfold momentum; exact Real.sqrt_nonneg _), Exps.r]
    norm_num [mul_comm]
  have hrexp : ∀ i : Fin m, (κ i ^ 2) ^ (γ - 1) = κ i ^ (Exps.r γ - 2) := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hκ i).le, Exps.r]
    congr 1; push_cast; ring
  simp only [hmom, hrexp, hXset] at hloss
  have hrange : ∑ i ∈ Finset.range j, momentum O.V (i + 1) ^ Exps.r γ =
      ∑ i : Fin m, momentum O.V ((i : ℕ) + 1) ^ Exps.r γ +
        ∑ i ∈ Finset.Ico m j, momentum O.V (i + 1) ^ Exps.r γ := by
    rw [← Finset.sum_range_add_sum_Ico _ hm,
      Fin.sum_univ_eq_sum_range (fun i => momentum O.V (i + 1) ^ Exps.r γ)]
  have hL0 : 0 ≤ (L j γ).toReal := ENNReal.toReal_nonneg
  rw [hsplit, mul_add, hrange] at hbud
  linarith

end LTFixedRank
