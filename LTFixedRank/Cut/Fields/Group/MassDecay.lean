import LTFixedRank.Cut.Fields.Group.Comparable
import LTFixedRank.Cut.Fields.Group.Scalar
import LTFixedRank.Cut.Fields.GroupMass
import LTFixedRank.Scalar.RankOne

/-!
# Mass decay (i) from the field bounds

Paper, Section 4.2, (i): for a zero gap at `b < j`, `(retainF)` for the new fields and the
stage's `(retainF)` for the old ones give
`Σ_{i+1 ≤ b} k_i^{-2} ∫_E V e_i² ≤ C γ⁻¹ e^{-y/4}` on every `E ⊆ deepSet y`
(`group_mass_decay`): Hölder against the exponential (`inv_sq_mul_integral_le_of_price`), the
exterior price `L_j ∫_Ω V^p ≤ Σ_{i ≥ a} t_i + t_a`, `c/γ ≤ L_1 ≤ L_j ≤ j L_1 ≤ jC/γ`, and
comparable powers in the group (`mass_constant_le`).
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

lemma L_one_le_of_one_le {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) : L 1 γ ≤ L N γ :=
  iSup₂_mono fun _ _ => ENNReal.div_le_div_right
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hN)) _

/-- `c/γ ≤ L_j ≤ K/γ` for `0 < γ ≤ 1`, with `K ≥ 1`. -/
lemma L_toReal_bounds {N : ℕ} (hN : 1 ≤ N) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ γ, 0 < γ → γ ≤ 1 →
      c / γ ≤ (L N γ).toReal ∧ (L N γ).toReal ≤ K / γ := by
  obtain ⟨c, C, hc, hC, h⟩ := L1_bounds
  refine ⟨c, max 1 (N * C), hc, le_max_left _ _, fun γ hγ hγ1 => ⟨?_, ?_⟩⟩
  · refine (h γ hγ hγ1).1.trans ?_
    exact ENNReal.toReal_mono (L_ne_top hγ N) (L_one_le_of_one_le hN)
  · have h1 : (L N γ).toReal ≤ N * (L 1 γ).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (L_ne_top hγ 1)) (L_le_mul N hγ)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    calc (L N γ).toReal ≤ N * (L 1 γ).toReal := h1
      _ ≤ N * (C / γ) := by gcongr; exact (h γ hγ hγ1).2
      _ = N * C / γ := by ring
      _ ≤ max 1 (N * C) / γ := by gcongr; exact le_max_right _ _

/-- A zero gap at `b < j` separates `k_{b+1} < k_b` eventually. -/
lemma OptSeq.k_succ_lt_of_zeroGap {b : ℕ} (hb : 1 ≤ b) (hbj : b < j) (hz : T.ZeroGap b) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (b + 1) < T.k n b := by
  have h := (isO1_iff.1 hz) 1 one_pos
  filter_upwards [h] with n hn
  rw [abs_of_nonneg (T.ratio_nonneg n b)] at hn
  have hk := T.k_pos n hb hbj.le
  have hk1 := T.k_pos n (i := b + 1) (by omega) (by omega)
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ T.k n (b + 1) / T.k n b := (one_le_div hk).2 hge
  have : 1 ≤ T.ratio n b := by
    unfold OptSeq.ratio
    exact one_le_rpow h1 (by unfold Exps.r; linarith [T.γ_pos n])
  linarith

lemma potInt_mono_set {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {E F : Set Plane} (hEF : E ⊆ F) : potInt γ V E ≤ potInt γ V F := by
  unfold potInt
  exact setIntegral_mono_set (by simpa [Exps.p] using
      (integrable_rpow_of_admissible hγ hV).integrableOn)
    (Eventually.of_forall fun x => rpow_nonneg (hV.2.1 x) _) (Eventually.of_forall hEF)

/-- **(i)** for the retained fields of a group across a zero gap. -/
theorem group_mass_decay (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b < j)
    (hz : T.ZeroGap b) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (Sel : GroupSeeds T S b)
    (hR : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Sel.X n l‖ / 4))) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
      ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSet S b Sel n y →
        ∑ i ∈ Finset.univ.filter (fun i : Fin (T.el n).M => (i : ℕ) + 1 ≤ b),
            ((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2 ≤
          C / T.γ n * Real.exp (-(y / 4)) := by
  have ha := S.one_le_a
  obtain ⟨Cn, hRn⟩ := hR
  obtain ⟨Co, hRo⟩ := S.retainF
  obtain ⟨c, hc, hc1, hcomp⟩ := group_comparable (T := T) ha hbj.le hmin
  obtain ⟨cL, K, hcL, hK, hLb⟩ := L_toReal_bounds (N := j) (by omega)
  have hprice := S.exterior_price 1 one_pos
  have hgap := T.k_succ_lt_of_zeroGap (by omega) hbj hz
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  set A := max |Cn| |Co|
  set N : ℝ := (b + 1 - S.a : ℕ) + S.npole with hNdef
  set J : ℝ := (j : ℝ) + 1 with hJdef
  set B := 6 * K * J * (32 * π) / c * (A ^ 2 * N ^ 2) with hBdef
  refine ⟨j * B, ?_⟩
  filter_upwards [hRn, hRo, hcomp, hprice, hgap, hγ1] with n hRn hRo hcomp hprice hgap hγ1
  intro y hy E hE hEd
  set D := T.el n
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  have hLb' := hLb γ hγ hγ1
  have hL : 0 < (L j γ).toReal := lt_of_lt_of_le (by positivity) hLb'.1
  have hEΩ : E ⊆ S.Ω n := fun x hx => (hEd hx).1
  have hka := T.k_pos n ha S.a_le_j
  -- the price of `E`
  have hP : potInt γ (T.V n) E ≤ J * T.k n S.a ^ (2 * γ) / (L j γ).toReal := by
    rw [le_div_iff₀ hL]
    have h1 : potInt γ (T.V n) E ≤ potInt γ (T.V n) (S.Ω n) :=
      potInt_mono_set hγ (T.opt n).admissible hEΩ
    have hsum : ∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r γ ≤ j * T.k n S.a ^ (2 * γ) := by
      have hle : ∀ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r γ ≤ T.k n S.a ^ (2 * γ) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hki := T.k_pos n (by omega : 1 ≤ i) hi.2
        exact rpow_le_rpow hki.le (T.k_anti n ha hi.1) (by unfold Exps.r; linarith)
      refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
      rw [nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 - S.a ≤ j))
        (rpow_pos_of_pos hka _).le
    have := mul_le_mul_of_nonneg_left h1 hL.le
    simp only [Exps.r, one_mul] at hprice hsum
    calc potInt γ (T.V n) E * (L j γ).toReal ≤ (L j γ).toReal * potInt γ (T.V n) (S.Ω n) := by
          linarith
      _ ≤ _ := hprice
      _ ≤ j * T.k n S.a ^ (2 * γ) + T.k n S.a ^ (2 * γ) := by linarith
      _ = J * T.k n S.a ^ (2 * γ) := by rw [hJdef]; ring
  -- one field
  have hfield : ∀ i : Fin D.M, (i : ℕ) + 1 ≤ b →
      (D.κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 (D.e i) x ^ 2 ≤ B / γ * exp (-(y / 4)) := by
    intro i hi
    have hκeq : D.κ i = T.k n ((i : ℕ) + 1) := D.κ_eq i (by omega)
    have hκ := D.κ_pos i
    have hw : D.w i = 1 := by
      refine D.w_one i ?_
      calc momentum (T.opt n).V j ≤ T.k n (b + 1) := T.k_anti n (by omega) (by omega)
        _ < T.k n b := hgap
        _ ≤ T.k n ((i : ℕ) + 1) := T.k_anti n (by omega) hi
        _ = D.κ i := hκeq.symm
    have hkb : T.k n b ≤ D.κ i := hκeq ▸ T.k_anti n (by omega) hi
    have hgen : ∀ {ι : Type} (s : Finset ι) (X : ι → Plane), (s.card : ℝ) ≤ N →
        (∀ l ∈ s, ∀ x ∈ E, y ≤ D.κ i * ‖x - X l‖) →
        (∀ᵐ x ∂volume, x ∈ E →
          |elField D i x| ≤ A * D.κ i ^ γ * ∑ l ∈ s, exp (-(D.κ i * ‖x - X l‖ / 4))) →
        (T.k n S.a ≤ D.κ i ∨ c ≤ (D.κ i / T.k n S.a) ^ (2 * γ)) →
        (D.κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 (D.e i) x ^ 2 ≤ B / γ * exp (-(y / 4)) := by
      intro ι s X hsN hY hF hcmp
      have h := inv_sq_mul_integral_le_of_price hγ D i hw hL hE s X hY hF hP
      have hM := mass_constant_le (J := J) (ka := T.k n S.a) (κ := D.κ i) hγ hγ1 hL hLb'.2 hK (by rw [hJdef]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        hka hκ hc hc1 hcmp
      have hAe : 0 ≤ A ^ 2 * s.card ^ 2 * exp (-(y / 4)) := by positivity
      calc (D.κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 (D.e i) x ^ 2
          ≤ Exps.p γ * (L j γ).toReal / γ * (A ^ 2 * s.card ^ 2 * exp (-(y / 4))) *
            ((J * T.k n S.a ^ (2 * γ) / (L j γ).toReal) ^ (1 / Exps.p γ) *
              ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ)))) := h
        _ = (A ^ 2 * s.card ^ 2 * exp (-(y / 4))) * (Exps.p γ * (L j γ).toReal / γ *
            ((J * T.k n S.a ^ (2 * γ) / (L j γ).toReal) ^ (1 / Exps.p γ) *
              ((32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ))))) := by ring
        _ ≤ (A ^ 2 * s.card ^ 2 * exp (-(y / 4))) * (6 * K * J * (32 * π) / c / γ) :=
            mul_le_mul_of_nonneg_left hM hAe
        _ ≤ (A ^ 2 * N ^ 2 * exp (-(y / 4))) * (6 * K * J * (32 * π) / c / γ) := by
            have : 0 ≤ 6 * K * J * (32 * π) / c / γ := by
              have : (0 : ℝ) ≤ J := by rw [hJdef]; positivity
              have := hc.le
              positivity
            gcongr
        _ = B / γ * exp (-(y / 4)) := by rw [hBdef]; ring
    have hAC : ∀ C : ℝ, |C| ≤ A → ∀ z : ℝ, 0 ≤ z → C * D.κ i ^ γ * z ≤ A * D.κ i ^ γ * z :=
      fun C hC z hz => by
        have := le_abs_self C
        have : 0 ≤ D.κ i ^ γ := by positivity
        gcongr; linarith
    rcases Nat.lt_or_ge ((i : ℕ) + 1) S.a with hold | hnew
    · -- an old field
      refine hgen (Finset.univ.filter fun l => S.s n l ≤ D.κ i ∧
          D.κ i ^ Exps.r γ ≤ Co * S.s n l ^ Exps.r γ) (S.X n) ?_ ?_ ?_ ?_
      · have : ((Finset.univ.filter fun l => S.s n l ≤ D.κ i ∧
            D.κ i ^ Exps.r γ ≤ Co * S.s n l ^ Exps.r γ).card : ℝ) ≤ S.npole := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        rw [hNdef]; linarith [(Nat.cast_nonneg (b + 1 - S.a) : (0 : ℝ) ≤ _)]
      · intro l hl x hx
        have h1 := (hEd hx).2.1 l
        have h2 := (Finset.mem_filter.1 hl).2.1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      · filter_upwards [hRo i hold] with x hx hxE
        exact (hx (hEΩ hxE)).trans (hAC Co (le_max_right _ _) _
          (Finset.sum_nonneg fun l _ => (exp_pos _).le))
      · left
        exact hκeq ▸ T.k_anti n (by omega) hold.le
    · -- a new field
      refine hgen Finset.univ (Sel.X n) ?_ ?_ ?_ ?_
      · rw [Finset.card_univ, Fintype.card_fin, hNdef]
        linarith [(Nat.cast_nonneg S.npole : (0 : ℝ) ≤ _)]
      · intro l _ x hx
        have h1 := (hEd hx).2.2 l
        exact h1.trans (mul_le_mul_of_nonneg_right hkb (norm_nonneg _))
      · filter_upwards [hRn i hnew hi] with x hx hxE
        exact (hx (hEΩ hxE)).trans (hAC Cn (le_max_left _ _) _
          (Finset.sum_nonneg fun l _ => (exp_pos _).le))
      · right
        have := hcomp ((i : ℕ) + 1) hnew hi
        rw [hκeq]; simpa [Exps.r] using this
  -- sum over the retained fields
  have hcard : ((Finset.univ.filter fun i : Fin D.M => (i : ℕ) + 1 ≤ b).card : ℝ) ≤ j := by
    have : (Finset.univ.filter fun i : Fin D.M => (i : ℕ) + 1 ≤ b).card ≤ b := by
      calc (Finset.univ.filter fun i : Fin D.M => (i : ℕ) + 1 ≤ b).card
          ≤ (Finset.range b).card := Finset.card_le_card_of_injOn (fun i => (i : ℕ))
            (fun i hi => by
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
              simp only [Finset.coe_range, Set.mem_Iio]; omega)
            (fun i _ i' _ h => Fin.ext h)
        _ = b := Finset.card_range b
    exact_mod_cast this.trans hbj.le
  have hB0 : 0 ≤ B / γ * exp (-(y / 4)) := by
    have : (0 : ℝ) ≤ J := by rw [hJdef]; positivity
    have : 0 ≤ B := by rw [hBdef]; have := hc.le; positivity
    positivity
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin D.M => (i : ℕ) + 1 ≤ b),
        (D.κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 (D.e i) x ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin D.M => (i : ℕ) + 1 ≤ b),
          B / γ * exp (-(y / 4)) :=
        Finset.sum_le_sum fun i hi => hfield i (Finset.mem_filter.1 hi).2
    _ = _ * (B / γ * exp (-(y / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ j * (B / γ * exp (-(y / 4))) := mul_le_mul_of_nonneg_right hcard hB0
    _ = j * B / γ * exp (-(y / 4)) := by ring

end LTFixedRank
