import LTFixedRank.Shallow.Budget.Scale
import LTFixedRank.Cut.Fields
import LTFixedRank.Optimizer.Existence.Basic

/-!
# Passing the disjoint test through the optimizer budget (Section 5.3)

In original units the cut `X_o(y) = s² X(s y)` of the final-units cut `X ≤ V'`
(`V' = rescale s 0 V`, `s = k_{m+1}`) is removed from the optimizer `V`. The retained-space
compression with `M ≤ D/2` (`compression_loss`) and the definition of `L_j` give
`Σ_{i ≤ m} k_i^r - 2 p L_j s^r ∫ X D_f ≤ L_j s^r ∫ (V' - X)^p` (`compression_step`), where
`D_f = Σ_{i < m} F'_i²` is the retained density in final units. The optimizer budget reads
`L_j s^r ∫ V'^p = Σ_{i ≤ j} k_i^r` (`budget_final_units`).
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Budget

/-- Reindexing a sum over the first `m` indices. -/
theorem sum_castLE {M m : ℕ} (h : m ≤ M) {β : Type*} [AddCommMonoid β] (g : Fin M → β) :
    ∑ i : Fin m, g (Fin.castLE h i) = ∑ i : Fin M, if (i : ℕ) < m then g i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => Fin.castLE h i) (fun k hk => ⟨k, by simpa using hk⟩)
    (fun i _ => by simp) (fun k _ => Finset.mem_univ _) (fun i _ => rfl) (fun k _ => rfl)
    (fun i _ => rfl)

variable {γ : ℝ} {j : ℕ} {O : Optimizer j γ}

/-- The field `F'_i(x) = s^{-γ} F_i(x / s)` in the units of `s`. -/
def fieldAt (D : ELData O) (s : ℝ) (i : Fin D.M) (x : Plane) : ℝ :=
  s ^ (-γ) * elField D i (s⁻¹ • x)

/-- The retained density `Σ_{i < m} F'_i²` in the units of `s`. -/
def densAt (D : ELData O) (s : ℝ) (m : ℕ) (x : Plane) : ℝ :=
  ∑ i : Fin D.M, if (i : ℕ) < m then fieldAt D s i x ^ 2 else 0

theorem measurable_fieldAt (D : ELData O) (s : ℝ) (i : Fin D.M) : Measurable (fieldAt D s i) := by
  unfold fieldAt elField
  exact measurable_const.mul (measurable_const.mul
    ((Lp.stronglyMeasurable (toL2 (D.e i))).measurable.comp (measurable_const_smul _)))

theorem measurable_densAt (D : ELData O) (s : ℝ) (m : ℕ) : Measurable (densAt D s m) := by
  unfold densAt
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (measurable_fieldAt D s i).pow_const 2
  · exact measurable_const

theorem densAt_nonneg (D : ELData O) (s : ℝ) (m : ℕ) (x : Plane) : 0 ≤ densAt D s m x := by
  unfold densAt
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- With weight one, `e_i(x/s)² = s^{2γ} (p L/γ) κ_i^{2-2γ} F'_i(x)²`. -/
theorem sq_eigen_eq (hγ : 0 < γ) (D : ELData O) {s : ℝ} (hs : 0 < s) (hL : 0 < (L j γ).toReal)
    {i : Fin D.M} (hw : D.w i = 1) (x : Plane) :
    (toL2 (D.e i) (s⁻¹ • x)) ^ 2 = s ^ (2 * γ) * (Exps.p γ * (L j γ).toReal / γ) *
      D.κ i ^ (2 - 2 * γ) * fieldAt D s i x ^ 2 := by
  have hκ := D.κ_pos i
  have hp := Exps.p_pos hγ
  unfold fieldAt elField
  rw [hw, one_mul]
  have h1 : (s ^ (-γ)) ^ 2 = (s ^ (2 * γ))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hs.le, ← rpow_neg hs.le]; ring_nf
  have h2 : (D.κ i ^ (γ - 1)) ^ 2 = (D.κ i ^ (2 - 2 * γ))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hκ.le, ← rpow_neg hκ.le]; ring_nf
  have h3 : (Real.sqrt (γ / (Exps.p γ * (L j γ).toReal))) ^ 2 = γ / (Exps.p γ * (L j γ).toReal) :=
    Real.sq_sqrt (by positivity)
  have hs2 : 0 < s ^ (2 * γ) := rpow_pos_of_pos hs _
  have hk2 : 0 < D.κ i ^ (2 - 2 * γ) := rpow_pos_of_pos hκ _
  simp only [mul_pow, h1, h2, h3]
  field_simp

theorem integral_rescale_pow {V X : Plane → ℝ} {s : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hXV : ∀ x, X x ≤ rescale s 0 V x) :
    ∫ y, (V y - s ^ 2 * X (s • y)) ^ Exps.p γ =
      s ^ Exps.r γ * ∫ x, (rescale s 0 V x - X x) ^ Exps.p γ := by
  have hp := Exps.p_pos hγ
  have hpt : ∀ y, (V y - s ^ 2 * X (s • y)) ^ Exps.p γ =
      (s ^ 2) ^ Exps.p γ * (rescale s 0 V (s • y) - X (s • y)) ^ Exps.p γ := fun y => by
    rw [← mul_rpow (by positivity) (by linarith [hXV (s • y)]), mul_sub, rescale_smul hs]
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_smul_plane' (fun x => (rescale s 0 V x - X x) ^ Exps.p γ) hs,
    ← mul_assoc]
  congr 1
  rw [← rpow_natCast, ← rpow_mul hs.le, ← rpow_neg hs.le, ← rpow_add hs]
  congr 1
  simp [Exps.p, Exps.r]; ring

theorem integral_rescale_mul {X g : Plane → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ y, s ^ 2 * X (s • y) * g y = ∫ x, X x * g (s⁻¹ • x) := by
  have key := integral_comp_smul_plane' (fun x => X x * g (s⁻¹ • x)) hs
  simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at key
  have : ∀ y, s ^ 2 * X (s • y) * g y = s ^ 2 * (X (s • y) * g y) := fun y => by ring
  simp_rw [this]
  rw [integral_const_mul, key]
  field_simp

/-- **Compression step.** Removing `X_o(y) = s² X(s y)` from the optimizer, with the mass bound on
the retained fields, costs at most `2 p L s^r ∫ X D_f` in the first `m` moments. -/
theorem compression_step (hγ : 0 < γ) (hγ1 : γ < 1) (D : ELData O) {m : ℕ} (hmj : m ≤ j)
    {s : ℝ} (hs : 0 < s) (hL : 0 < (L j γ).toReal) (hLt : L j γ ≠ ⊤)
    (hw : ∀ i : Fin D.M, (i : ℕ) < m → D.w i = 1) {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x)
    (hXV : ∀ x, X x ≤ rescale s 0 O.V x) (hXΩ : ∀ x ∉ Ω, X x = 0)
    (hmass : ∀ i : Fin D.M, (i : ℕ) < m →
      ∫⁻ x in Ω, ENNReal.ofReal (rescale s 0 O.V x * fieldAt D s i x ^ 2) ≤
        ENNReal.ofReal (γ * (D.κ i / s) ^ (2 * γ) / (2 * m * Exps.p γ * (L j γ).toReal)))
    (hfin : ∫⁻ x, ENNReal.ofReal (X x * densAt D s m x) ≠ ⊤) :
    ∑ i ∈ Finset.range m, momentum O.V (i + 1) ^ Exps.r γ -
        2 * Exps.p γ * (L j γ).toReal * s ^ Exps.r γ *
          (∫⁻ x, ENNReal.ofReal (X x * densAt D s m x)).toReal ≤
      (L j γ).toReal * s ^ Exps.r γ * ∫ x, (rescale s 0 O.V x - X x) ^ Exps.p γ := by
  set V := O.V with hVdef
  set Lr := (L j γ).toReal with hLr
  have hp := Exps.p_pos hγ
  have hV := O.admissible
  have hmM : m ≤ D.M := hmj.trans D.j_le_M
  set Xo : Plane → ℝ := fun y => s ^ 2 * X (s • y) with hXo
  have hXom : Measurable Xo := measurable_const.mul (hXm.comp (measurable_const_smul s))
  have hXo0 : ∀ y, 0 ≤ Xo y := fun y => mul_nonneg (sq_nonneg s) (hX0 _)
  have hXoV : ∀ y, Xo y ≤ V y := fun y => by
    rw [← rescale_smul (V := V) hs y]
    exact mul_le_mul_of_nonneg_left (hXV _) (sq_nonneg s)
  set e' : Fin m → H1 := fun i => D.e (Fin.castLE hmM i)
  set κ' : Fin m → ℝ := fun i => D.κ (Fin.castLE hmM i)
  have hκ' : ∀ i, 0 < κ' i := fun i => D.κ_pos _
  have he' : Orthonormal ℝ fun i => toL2 (e' i) :=
    D.orthonormal.comp _ (Fin.castLE_injective hmM)
  have heig : ∀ i, IsEigenfunction V (κ' i) (e' i) := fun i => D.eigen _
  set ê : Fin D.M → Plane → ℝ := fun i x => toL2 (D.e i) (s⁻¹ • x)
  have hFm := measurable_fieldAt D s
  -- the mass matrix bound
  have hM : ∀ c : Fin m → ℝ, ∫ x, Xo x * (∑ i, c i * toL2 (e' i) x) ^ 2 ≤
      (1 / 2) * ∑ i, κ' i ^ 2 * c i ^ 2 := by
    intro c
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0; simp
    have hres := integral_rescale_mul (X := X) (g := fun y => (∑ i, c i * toL2 (e' i) y) ^ 2) hs
    simp only [hXo] at hres ⊢
    rw [hres]
    set G : Plane → ℝ := fun x => X x * (∑ i, c i * ê (Fin.castLE hmM i) x) ^ 2
    have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (hX0 x) (sq_nonneg _)
    rw [integral_eq_lintegral_of_nonneg_ae (f := G) (Filter.Eventually.of_forall hG0)
      (by
        refine (hXm.mul ?_).aestronglyMeasurable
        refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_) 2
        exact (Lp.stronglyMeasurable _).measurable.comp (measurable_const_smul _))]
    have hrhs : 0 ≤ (1 / 2) * ∑ i, κ' i ^ 2 * c i ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity)
    refine ENNReal.toReal_le_of_le_ofReal hrhs ?_
    have hK : ∀ i : Fin m, ∀ x, ê (Fin.castLE hmM i) x ^ 2 =
        s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ) *
          fieldAt D s (Fin.castLE hmM i) x ^ 2 := fun i x =>
      sq_eigen_eq hγ D hs hL (hw _ (by simp)) x
    have hpt : ∀ x, G x ≤ Ω.indicator (fun x => ∑ i : Fin m, (m * c i ^ 2 *
        (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ))) *
          (rescale s 0 V x * fieldAt D s (Fin.castLE hmM i) x ^ 2)) x := fun x => by
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin m => c i * ê (Fin.castLE hmM i) x)
        simp only [Finset.card_univ, Fintype.card_fin] at hcs
        calc G x ≤ rescale s 0 V x * (m * ∑ i : Fin m, (c i * ê (Fin.castLE hmM i) x) ^ 2) :=
              mul_le_mul (hXV x) hcs (sq_nonneg _) (le_trans (hX0 x) (hXV x))
          _ = _ := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, hK i x]; ring
      · rw [Set.indicator_of_notMem hx]
        simp [G, hXΩ x hx]
    have hκm : ∀ i : Fin m, 0 ≤ m * c i ^ 2 *
        (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ)) := fun i => by
      have := rpow_pos_of_pos hs (2 * γ); have := rpow_pos_of_pos (hκ' i) (2 - 2 * γ)
      positivity
    have hV0 : ∀ x, 0 ≤ rescale s 0 V x := fun x => by
      unfold rescale; exact mul_nonneg (sq_nonneg _) (hV.2.1 _)
    calc ∫⁻ x, ENNReal.ofReal (G x)
        ≤ ∫⁻ x, Ω.indicator (fun x => ∑ i : Fin m, ENNReal.ofReal (m * c i ^ 2 *
            (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ))) *
              ENNReal.ofReal (rescale s 0 V x * fieldAt D s (Fin.castLE hmM i) x ^ 2)) x := by
          refine lintegral_mono fun x => ?_
          refine (ENNReal.ofReal_le_ofReal (hpt x)).trans (le_of_eq ?_)
          by_cases hx : x ∈ Ω
          · simp only [Set.indicator_of_mem hx]
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
              mul_nonneg (hκm i) (mul_nonneg (hV0 x) (sq_nonneg _))]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ENNReal.ofReal_mul (hκm i)]
          · simp [Set.indicator_of_notMem hx]
      _ = ∑ i : Fin m, ENNReal.ofReal (m * c i ^ 2 *
            (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ))) *
            ∫⁻ x in Ω, ENNReal.ofReal (rescale s 0 V x * fieldAt D s (Fin.castLE hmM i) x ^ 2) := by
          rw [lintegral_indicator hΩ, lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul]
            exact ENNReal.measurable_ofReal.comp
              ((measurable_rescale' hV.1 s).mul ((hFm _).pow_const 2))
          · intro i _
            exact measurable_const.mul (ENNReal.measurable_ofReal.comp
              ((measurable_rescale' hV.1 s).mul ((hFm _).pow_const 2)))
      _ ≤ ∑ i : Fin m, ENNReal.ofReal (m * c i ^ 2 *
            (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ))) *
            ENNReal.ofReal (γ * (κ' i / s) ^ (2 * γ) / (2 * m * Exps.p γ * Lr)) := by
          gcongr with i
          exact hmass _ (by simp)
      _ = ENNReal.ofReal ((1 / 2) * ∑ i, κ' i ^ 2 * c i ^ 2) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul (hκm i)]
          congr 1
          have hκi := hκ' i
          have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
          rw [div_rpow hκi.le hs.le]
          have h1 : κ' i ^ (2 - 2 * γ) * κ' i ^ (2 * γ) = κ' i ^ 2 := by
            rw [← rpow_add hκi]; norm_num
          have hs2 : 0 < s ^ (2 * γ) := rpow_pos_of_pos hs _
          have hk2 : 0 < κ' i ^ (2 * γ) := rpow_pos_of_pos hκi _
          field_simp
          rw [← h1]
          ring_nf
  have hcomp := compression_loss hγ hγ1 hV hXom hXo0 hXoV e' κ' hκ' he' heig hM
  -- the right side: the definition of `L_j`
  have hsubV : ∀ y, 0 ≤ V y - Xo y := fun y => by linarith [hXoV y]
  have hpot : IsPot γ (V - Xo) := by
    refine ⟨hV.1.sub hXom, fun y => hsubV y, ?_⟩
    refine hV.2.2.1.of_le (hV.1.sub hXom).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hsubV y), abs_of_nonneg (hV.2.1 y)]
    linarith [hXo0 y]
  have hms := momentSum_le hγ hpot j
  have hpn := potentialNorm_ne_top_of_isPot hγ hpot
  have hms_top : momentSum j γ (V - Xo) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hLt hpn) hms
  have hterm : ∀ i ∈ Finset.range j, kSq (V - Xo) (i + 1) ^ γ ≠ ⊤ :=
    ENNReal.sum_ne_top.1 hms_top
  have hRHS : ∑ i : Fin m, (kSq (V - Xo) ((i : ℕ) + 1)).toReal ^ γ ≤
      Lr * ∫ y, (V y - Xo y) ^ Exps.p γ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (kSq (V - Xo) (i + 1)).toReal ^ γ)]
    calc ∑ i ∈ Finset.range m, (kSq (V - Xo) (i + 1)).toReal ^ γ
        ≤ ∑ i ∈ Finset.range j, (kSq (V - Xo) (i + 1)).toReal ^ γ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hmj)
            fun i _ _ => rpow_nonneg ENNReal.toReal_nonneg _
      _ = (momentSum j γ (V - Xo)).toReal := by
          unfold momentSum
          rw [ENNReal.toReal_sum hterm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.toReal_rpow]
      _ ≤ (L j γ * potentialNorm γ (V - Xo)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hLt hpn) hms
      _ = Lr * ∫ y, (V y - Xo y) ^ Exps.p γ := by
          rw [ENNReal.toReal_mul]
          congr 1
          unfold potentialNorm
          rw [integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun y => rpow_nonneg (hsubV y) _)
            ((hV.1.sub hXom).pow_const _).aestronglyMeasurable]
          rfl
  rw [integral_rescale_pow hs hγ hXV] at hRHS
  -- the left side
  have hκeq : ∀ i : Fin m, κ' i = momentum V ((i : ℕ) + 1) := fun i =>
    D.κ_eq _ (by simp; omega)
  have hL1 : ∑ i : Fin m, (κ' i ^ 2) ^ γ = ∑ i ∈ Finset.range m, momentum V (i + 1) ^ Exps.r γ := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => momentum V (i + 1) ^ Exps.r γ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hκeq i, ← rpow_natCast, ← rpow_mul (by unfold momentum; exact Real.sqrt_nonneg _)]
    simp [Exps.r]
  have hloss : ∀ i : Fin m, 2 * γ * (κ' i ^ (Exps.r γ - 2) * ∫ x, Xo x * toL2 (e' i) x ^ 2) =
      2 * Exps.p γ * Lr * s ^ Exps.r γ *
        (∫⁻ x, ENNReal.ofReal (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2)).toReal := by
    intro i
    have hres := integral_rescale_mul (X := X) (g := fun y => toL2 (e' i) y ^ 2) hs
    simp only [hXo] at hres ⊢
    rw [hres]
    have hK := fun x => sq_eigen_eq hγ D hs hL (hw (Fin.castLE hmM i) (by simp)) x
    have : (fun x => X x * toL2 (e' i) (s⁻¹ • x) ^ 2) = fun x =>
        s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ) *
          (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2) := by
      funext x; rw [hK x]; ring
    rw [this, integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => mul_nonneg (hX0 x) (sq_nonneg _))
      (hXm.mul ((hFm _).pow_const 2)).aestronglyMeasurable]
    have hκi := hκ' i
    have h1 : κ' i ^ (Exps.r γ - 2) * κ' i ^ (2 - 2 * γ) = 1 := by
      rw [← rpow_add hκi]; simp [Exps.r]
    set Tt := (∫⁻ x, ENNReal.ofReal (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2)).toReal
    calc 2 * γ * (κ' i ^ (Exps.r γ - 2) *
          (s ^ (2 * γ) * (Exps.p γ * Lr / γ) * κ' i ^ (2 - 2 * γ) * Tt))
        = 2 * Exps.p γ * Lr * s ^ (2 * γ) * Tt *
          (κ' i ^ (Exps.r γ - 2) * κ' i ^ (2 - 2 * γ)) := by field_simp
      _ = 2 * Exps.p γ * Lr * s ^ Exps.r γ * Tt := by rw [h1, mul_one]; rfl
  have hsumloss : ∑ i : Fin m, (∫⁻ x, ENNReal.ofReal
      (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2)).toReal =
      (∫⁻ x, ENNReal.ofReal (X x * densAt D s m x)).toReal := by
    have heq : ∫⁻ x, ENNReal.ofReal (X x * densAt D s m x) =
        ∑ i : Fin m, ∫⁻ x, ENNReal.ofReal (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2) := by
      rw [← lintegral_finsetSum Finset.univ (f := fun i x => ENNReal.ofReal
        (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2)) fun i _ => ENNReal.measurable_ofReal.comp
        (hXm.mul ((hFm _).pow_const 2))]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hX0 x) (sq_nonneg _),
        ← Finset.mul_sum]
      congr 2
      unfold densAt
      rw [sum_castLE hmM (fun i => fieldAt D s i x ^ 2)]
    rw [heq, ENNReal.toReal_sum]
    intro i _
    refine ne_top_of_le_ne_top hfin ?_
    rw [heq]
    exact Finset.single_le_sum (f := fun i : Fin m => ∫⁻ x, ENNReal.ofReal
      (X x * fieldAt D s (Fin.castLE hmM i) x ^ 2)) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hloss' : 2 * γ * ∑ i, κ' i ^ (Exps.r γ - 2) * ∫ x, Xo x * toL2 (e' i) x ^ 2 =
      2 * Exps.p γ * Lr * s ^ Exps.r γ * (∫⁻ x, ENNReal.ofReal (X x * densAt D s m x)).toReal := by
    rw [Finset.mul_sum, ← hsumloss, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hloss i
  rw [hL1, hloss'] at hcomp
  linarith

/-- The optimizer budget in final units: `L s^r ∫ V'^p = Σ_{i ≤ j} k_i^r`. -/
theorem budget_final_units (hγ : 0 < γ) (D : ELData O) {s : ℝ} (hs : 0 < s) :
    (L j γ).toReal * s ^ Exps.r γ * ∫ x, rescale s 0 O.V x ^ Exps.p γ =
      ∑ i ∈ Finset.range j, momentum O.V (i + 1) ^ Exps.r γ := by
  rw [← D.budget]
  have h := integral_rescale_pow (V := O.V) (X := 0) hs hγ (fun x => by
    unfold rescale; exact mul_nonneg (sq_nonneg _) (O.admissible.2.1 _))
  simp only [Pi.zero_apply, mul_zero, sub_zero] at h
  unfold potInt
  rw [Measure.restrict_univ, h, mul_assoc]

end Budget

end LTFixedRank
