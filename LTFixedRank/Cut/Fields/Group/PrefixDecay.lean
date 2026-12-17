import LTFixedRank.Cut.Fields.Group.DeepFar

/-!
# Mass decay and `(deepfar)` for a retained prefix

The proofs of `group_mass_decay`, `group_loss_le` and `group_deepfar_of` with the retained end `b`
as a parameter: the new sites are an arbitrary family `Xs` (the retained sites), and the zero gap
at `b` is replaced by its only use, `k_{b+1} < k_b` eventually.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- Points of the exterior at native distance `≥ y` from the old poles and from the sites `Xs`
(native momentum `k_b`). -/
def deepSetX (S : GroupStage T) (b : ℕ) {d' : ℕ} (Xs : ℕ → Fin d' → Plane) (n : ℕ) (y : ℝ) :
    Set Plane :=
  {x | x ∈ S.Ω n ∧ (∀ l, y ≤ S.s n l * ‖x - S.X n l‖) ∧ ∀ l, y ≤ T.k n b * ‖x - Xs n l‖}

/-- **(i)** for the retained fields of a group across a zero gap. -/
theorem group_mass_decay_gen (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b < j)
    (hgapk : ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (b + 1) < T.k n b)
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    {d' : ℕ} (Xs : ℕ → Fin d' → Plane)
    (hR : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Xs n l‖ / 4))) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
      ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSetX S b Xs n y →
        ∑ i ∈ Finset.univ.filter (fun i : Fin (T.el n).M => (i : ℕ) + 1 ≤ b),
            ((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2 ≤
          C / T.γ n * Real.exp (-(y / 4)) := by
  have ha := S.one_le_a
  obtain ⟨Cn, hRn⟩ := hR
  obtain ⟨Co, hRo⟩ := S.retainF
  obtain ⟨c, hc, hc1, hcomp⟩ := group_comparable (T := T) ha hbj.le hmin
  obtain ⟨cL, K, hcL, hK, hLb⟩ := L_toReal_bounds (N := j) (by omega)
  have hprice := S.exterior_price 1 one_pos
  have hgap := hgapk
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  set A := max |Cn| |Co|
  set N : ℝ := (d' : ℕ) + S.npole with hNdef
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
        rw [hNdef]; linarith [(Nat.cast_nonneg d' : (0 : ℝ) ≤ _)]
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
      refine hgen Finset.univ (Xs n) ?_ ?_ ?_ ?_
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

set_option maxHeartbeats 1000000 in
/-- Per-field loss `2γ t_i k_i^{-2} ∫_E V e_i² ≤ C t_a e^{-y/8}` for all retained fields. -/
theorem group_loss_le_gen (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b < j)
    (hgapk : ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (b + 1) < T.k n b)
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    {d' : ℕ} (Xs : ℕ → Fin d' → Plane)
    (hR : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Xs n l‖ / 4))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, 0 ≤ y →
      ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSetX S b Xs n y →
        ∀ i : Fin (T.el n).M, (i : ℕ) + 1 ≤ b →
          2 * T.γ n * ((T.el n).κ i ^ (2 * T.γ n) *
            (((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2)) ≤
            C * T.k n S.a ^ (2 * T.γ n) * Real.exp (-(y / 8)) := by
  have ha := S.one_le_a
  obtain ⟨Cn, hRn⟩ := hR
  obtain ⟨Co, hRo⟩ := S.retainF
  obtain ⟨θ, hθ, hclear⟩ := S.clearance
  obtain ⟨c, hc, hc1, hcomp⟩ := group_comparable (T := T) ha hbj.le hmin
  obtain ⟨cL, K, hcL, hK, hLb⟩ := L_toReal_bounds (N := j) (by omega)
  have hprice := S.exterior_price 1 one_pos
  have hgap := hgapk
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  have hdeep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, 0 ≤ Real.log (S.s n l / T.k n S.a) := by
    rw [Filter.eventually_all]
    intro l
    have := (S.deep l).eventually (Filter.eventually_ge_atTop 0)
    filter_upwards [this, Filter.Eventually.of_forall (fun n => T.γ_pos n)] with n hn hγn
    exact (mul_nonneg_iff_of_pos_left hγn).1 hn
  set A := max |Cn| |Co| with hAdef
  set N : ℝ := (d' : ℕ) + S.npole with hNdef
  set J : ℝ := (j : ℝ) + 1 with hJdef
  set M₀ := max 1 Co * exp (16 / θ ^ 2) with hM₀
  set C := 12 * K * J * (32 * π) * (A ^ 2 * N) * (N * M₀) with hCdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hJ0 : 0 ≤ J := by rw [hJdef]; positivity
  have hM₀1 : 1 ≤ M₀ := by
    rw [hM₀]; exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_exp (by positivity))
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  filter_upwards [hRn, hRo, hcomp, hprice, hgap, hγ1, hdeep, hclear] with
    n hRn hRo hcomp hprice hgap hγ1 hdeep hclear
  intro y hy E hE hEd i hi
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  have hLb' := hLb γ hγ hγ1
  have hL : 0 < (L j γ).toReal := lt_of_lt_of_le (by positivity) hLb'.1
  have hEΩ : E ⊆ S.Ω n := fun x hx => (hEd hx).1
  have hka := T.k_pos n ha S.a_le_j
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
  have hκeq : (T.el n).κ i = T.k n ((i : ℕ) + 1) := (T.el n).κ_eq i (by omega)
  have hκ := (T.el n).κ_pos i
  have hw : (T.el n).w i = 1 := by
    refine (T.el n).w_one i ?_
    calc momentum (T.opt n).V j ≤ T.k n (b + 1) := T.k_anti n (by omega) (by omega)
      _ < T.k n b := hgap
      _ ≤ T.k n ((i : ℕ) + 1) := T.k_anti n (by omega) hi
      _ = (T.el n).κ i := hκeq.symm
  have hkb : T.k n b ≤ (T.el n).κ i := hκeq ▸ T.k_anti n (by omega) hi
  have hAC : ∀ C' : ℝ, |C'| ≤ A → ∀ z : ℝ, 0 ≤ z → C' * (T.el n).κ i ^ γ * z ≤ A * (T.el n).κ i ^ γ * z :=
    fun C' hC' z hz => by
      have := le_abs_self C'
      have : 0 ≤ (T.el n).κ i ^ γ := by positivity
      gcongr; linarith
  have hratio := mass_constant_le_ratio (J := J) (ka := T.k n S.a) (κ := (T.el n).κ i) hγ hγ1 hL
    hLb'.2 hK (by rw [hJdef]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hka hκ
  set ρ := ((T.k n S.a / (T.el n).κ i) ^ (2 * γ)) ^ (1 / Exps.p γ) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  -- the generic step: `2γ κ^{2γ} κ^{-2}∫ ≤ 12 K J 32π A² N (κ^{2γ} ρ Σ_l e^{-Y_l})`
  have hgen : ∀ {ι : Type} (s : Finset ι) (X : ι → Plane) (Y : ι → ℝ), (s.card : ℝ) ≤ N →
      (∀ l ∈ s, ∀ x ∈ E, Y l ≤ (T.el n).κ i * ‖x - X l‖ / 4) →
      (∀ᵐ x ∂volume, x ∈ E →
        |elField (T.el n) i x| ≤ A * (T.el n).κ i ^ γ * ∑ l ∈ s, exp (-((T.el n).κ i * ‖x - X l‖ / 4))) →
      2 * γ * ((T.el n).κ i ^ (2 * γ) * (((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2)) ≤
        12 * K * J * (32 * π) * (A ^ 2 * N) * ((T.el n).κ i ^ (2 * γ) * ρ * ∑ l ∈ s, exp (-Y l)) := by
    intro ι s X Y hsN hY hF
    have h := inv_sq_mul_integral_le_of_price' hγ (T.el n) i hw hL hE s X Y hY hF hP
    set Sm := ∑ l ∈ s, exp (-Y l) with hSm
    have hS0 : 0 ≤ Sm := Finset.sum_nonneg fun l _ => (exp_pos _).le
    set κγ := (T.el n).κ i ^ (2 * γ) with hκγdef
    have hκγ : 0 < κγ := rpow_pos_of_pos hκ _
    set I := ((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2 with hIdef
    set Kc := 6 * K * J * (32 * π) with hKc
    have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
    have hAS : 0 ≤ A ^ 2 * s.card * Sm := by positivity
    have h' : I ≤ (A ^ 2 * s.card * Sm) * (Kc / γ * ρ) :=
      h.trans (mul_le_mul_of_nonneg_left hratio hAS)
    have e : 2 * γ * (κγ * ((A ^ 2 * s.card * Sm) * (Kc / γ * ρ))) =
        2 * Kc * (A ^ 2 * s.card) * (κγ * ρ * Sm) := by
      exact loss_algebra hγ.ne' _ _ _ _ _ _
    have hc : (s.card : ℝ) ≤ N := hsN
    calc 2 * γ * (κγ * I) ≤ 2 * γ * (κγ * ((A ^ 2 * s.card * Sm) * (Kc / γ * ρ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hκγ.le) (by positivity)
      _ = 2 * Kc * (A ^ 2 * s.card) * (κγ * ρ * Sm) := e
      _ ≤ 2 * Kc * (A ^ 2 * N) * (κγ * ρ * Sm) := by
          have : 0 ≤ κγ * ρ * Sm := by positivity
          gcongr
      _ = 12 * K * J * (32 * π) * (A ^ 2 * N) * (κγ * ρ * Sm) := by rw [hKc]; ring
  have hCfin : ∀ z : ℝ, z ≤ N * M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) →
      12 * K * J * (32 * π) * (A ^ 2 * N) * z ≤ C * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by
    intro z hz
    have : 0 ≤ 12 * K * J * (32 * π) * (A ^ 2 * N) := by positivity
    calc 12 * K * J * (32 * π) * (A ^ 2 * N) * z
        ≤ 12 * K * J * (32 * π) * (A ^ 2 * N) * (N * M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8))) :=
          mul_le_mul_of_nonneg_left hz this
      _ = _ := by rw [hCdef]; ring
  rcases Nat.lt_or_ge ((i : ℕ) + 1) S.a with hold | hnew
  · -- an old field: clearance from its own sites
    set s := Finset.univ.filter fun l => S.s n l ≤ (T.el n).κ i ∧
      (T.el n).κ i ^ Exps.r γ ≤ Co * S.s n l ^ Exps.r γ
    set Y : Fin S.npole → ℝ := fun l => y / 8 + exp (θ * Real.log (S.s n l / T.k n S.a)) / 8
    have hsN : (s.card : ℝ) ≤ N := by
      have : (s.card : ℝ) ≤ S.npole := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      rw [hNdef]; linarith [(Nat.cast_nonneg d' : (0 : ℝ) ≤ _)]
    have hY : ∀ l ∈ s, ∀ x ∈ E, Y l ≤ (T.el n).κ i * ‖x - S.X n l‖ / 4 := by
      intro l hl x hx
      have h1 := (hEd hx).2.1 l
      have h2 := hclear l x (hEΩ hx)
      have h3 := (Finset.mem_filter.1 hl).2.1
      have h4 : S.s n l * ‖x - S.X n l‖ ≤ (T.el n).κ i * ‖x - S.X n l‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      simp only [Y]; linarith
    have hF : ∀ᵐ x ∂volume, x ∈ E →
        |elField (T.el n) i x| ≤ A * (T.el n).κ i ^ γ * ∑ l ∈ s, exp (-((T.el n).κ i * ‖x - S.X n l‖ / 4)) := by
      filter_upwards [hRo i hold] with x hx hxE
      exact (hx (hEΩ hxE)).trans (hAC Co (le_max_right _ _) _
        (Finset.sum_nonneg fun l _ => (exp_pos _).le))
    refine (hgen s (S.X n) Y hsN hY hF).trans (hCfin _ ?_)
    -- each term: `κ^{2γ} ρ e^{-Y_l} ≤ M₀ t_a e^{-y/8}`
    have hterm : ∀ l ∈ s, (T.el n).κ i ^ (2 * γ) * ρ * exp (-Y l) ≤
        M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by
      intro l hl
      have hsl := S.s_pos n l
      have hT := hdeep l
      set Tl := Real.log (S.s n l / T.k n S.a)
      have hfil := (Finset.mem_filter.1 hl).2
      -- `κ^{2γ} ρ = t_a ((κ/k_a)^{2γ})^{γ/p}`
      have hsplit : (T.el n).κ i ^ (2 * γ) * ρ =
          T.k n S.a ^ (2 * γ) * (((T.el n).κ i / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ) := by
        have hp : Exps.p γ = 1 + γ := rfl
        set Z := ((T.el n).κ i / T.k n S.a) ^ (2 * γ) with hZdef
        have hZ : 0 < Z := by rw [hZdef]; positivity
        have h1 : (T.el n).κ i ^ (2 * γ) = T.k n S.a ^ (2 * γ) * Z := by
          rw [hZdef, div_rpow hκ.le hka.le]
          have : 0 < T.k n S.a ^ (2 * γ) := rpow_pos_of_pos hka _
          field_simp
        have h2 : (T.k n S.a / (T.el n).κ i) ^ (2 * γ) = Z⁻¹ := by
          rw [hZdef, ← inv_rpow (by positivity), inv_div]
        have h3 : Z * Z ^ (-(1 / Exps.p γ)) = Z ^ (γ / Exps.p γ) := by
          conv_lhs => arg 1; rw [← rpow_one Z]
          rw [← rpow_add hZ]
          congr 1; rw [hp]; field_simp; ring
        rw [hρ, h2, h1, inv_rpow hZ.le, ← rpow_neg hZ.le, mul_assoc, h3]
      -- `(κ/k_a)^{2γ} ≤ max 1 Co · (s_l/k_a)^{2γ}`
      have hκs : ((T.el n).κ i / T.k n S.a) ^ (2 * γ) ≤ max 1 Co * (S.s n l / T.k n S.a) ^ (2 * γ) := by
        rw [div_rpow hκ.le hka.le, div_rpow hsl.le hka.le]
        have := hfil.2
        simp only [Exps.r] at this
        have hka0 : 0 < T.k n S.a ^ (2 * γ) := rpow_pos_of_pos hka _
        rw [div_le_iff₀ hka0]
        calc (T.el n).κ i ^ (2 * γ) ≤ Co * S.s n l ^ (2 * γ) := this
          _ ≤ max 1 Co * S.s n l ^ (2 * γ) := by
              gcongr; exact le_max_right _ _
          _ = _ := by field_simp
      have hs1 : 1 ≤ S.s n l / T.k n S.a := by
        by_contra h; push Not at h
        have := Real.log_neg (div_pos hsl hka) h
        linarith
      have hpow : (((T.el n).κ i / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ) ≤
          max 1 Co * exp (2 * Tl) := by
        have hgp0 : 0 ≤ γ / Exps.p γ := by unfold Exps.p; positivity
        have hgp1 : γ / Exps.p γ ≤ 1 := by
          rw [div_le_one (by unfold Exps.p; linarith)]; unfold Exps.p; linarith
        calc (((T.el n).κ i / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ)
            ≤ (max 1 Co * (S.s n l / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ) :=
              rpow_le_rpow (by positivity) hκs hgp0
          _ = (max 1 Co) ^ (γ / Exps.p γ) * ((S.s n l / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ) :=
              mul_rpow (by positivity) (by positivity)
          _ ≤ max 1 Co * exp (2 * Tl) := by
              gcongr
              · calc (max 1 Co) ^ (γ / Exps.p γ) ≤ (max 1 Co) ^ (1 : ℝ) :=
                    rpow_le_rpow_of_exponent_le (le_max_left _ _) hgp1
                  _ = max 1 Co := rpow_one _
              · rw [← rpow_mul (by positivity), rpow_def_of_pos (by positivity)]
                apply exp_le_exp.2
                have : 2 * γ * (γ / Exps.p γ) ≤ 2 := by
                  have : γ * (γ / Exps.p γ) ≤ 1 := by nlinarith
                  linarith
                nlinarith
      have hYe : exp (-Y l) = exp (-(y / 8)) * exp (-(exp (θ * Tl) / 8)) := by
        rw [← exp_add]; congr 1; simp only [Y, Tl]; ring
      rw [hsplit, hYe]
      have hka0 : 0 < T.k n S.a ^ (2 * γ) := rpow_pos_of_pos hka _
      calc T.k n S.a ^ (2 * γ) * (((T.el n).κ i / T.k n S.a) ^ (2 * γ)) ^ (γ / Exps.p γ) *
            (exp (-(y / 8)) * exp (-(exp (θ * Tl) / 8)))
          ≤ T.k n S.a ^ (2 * γ) * (max 1 Co * exp (2 * Tl)) *
            (exp (-(y / 8)) * exp (-(exp (θ * Tl) / 8))) := by gcongr
        _ = max 1 Co * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) *
            (exp (2 * Tl) * exp (-(exp (θ * Tl) / 8))) := by ring
        _ ≤ max 1 Co * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) * exp (16 / θ ^ 2) := by
            gcongr; exact exp_two_mul_le hθ hT
        _ = M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by rw [hM₀]; ring
    calc (T.el n).κ i ^ (2 * γ) * ρ * ∑ l ∈ s, exp (-Y l)
        = ∑ l ∈ s, (T.el n).κ i ^ (2 * γ) * ρ * exp (-Y l) := by rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := Finset.sum_le_sum hterm
      _ = s.card * (M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8))) := by
          have : 0 ≤ M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by positivity
          gcongr
      _ = N * M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by ring
  · -- a new field
    have hsN : ((Finset.univ : Finset (Fin d')).card : ℝ) ≤ N := by
      rw [Finset.card_univ, Fintype.card_fin, hNdef]
      linarith [(Nat.cast_nonneg S.npole : (0 : ℝ) ≤ _)]
    have hY : ∀ l ∈ (Finset.univ : Finset (Fin d')), ∀ x ∈ E,
        (fun _ => y / 8) l ≤ (T.el n).κ i * ‖x - Xs n l‖ / 4 := by
      intro l _ x hx
      have h1 := (hEd hx).2.2 l
      have h2 : T.k n b * ‖x - Xs n l‖ ≤ (T.el n).κ i * ‖x - Xs n l‖ :=
        mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
      simp only; linarith
    have hF : ∀ᵐ x ∂volume, x ∈ E →
        |elField (T.el n) i x| ≤ A * (T.el n).κ i ^ γ * ∑ l, exp (-((T.el n).κ i * ‖x - Xs n l‖ / 4)) := by
      filter_upwards [hRn i hnew hi] with x hx hxE
      exact (hx (hEΩ hxE)).trans (hAC Cn (le_max_left _ _) _
        (Finset.sum_nonneg fun l _ => (exp_pos _).le))
    refine (hgen Finset.univ (Xs n) (fun _ => y / 8) hsN hY hF).trans (hCfin _ ?_)
    have hκa : (T.el n).κ i ≤ T.k n S.a := hκeq ▸ T.k_anti n ha hnew
    have hρ1 : (T.el n).κ i ^ (2 * γ) * ρ ≤ T.k n S.a ^ (2 * γ) := by
      have hr1 : 1 ≤ (T.k n S.a / (T.el n).κ i) ^ (2 * γ) :=
        one_le_rpow ((one_le_div hκ).2 hκa) (by linarith)
      have hp1 : 1 / Exps.p γ ≤ 1 := by
        rw [div_le_one (by unfold Exps.p; linarith)]; unfold Exps.p; linarith
      calc (T.el n).κ i ^ (2 * γ) * ρ ≤ (T.el n).κ i ^ (2 * γ) * (T.k n S.a / (T.el n).κ i) ^ (2 * γ) := by
            gcongr
            calc ρ ≤ ((T.k n S.a / (T.el n).κ i) ^ (2 * γ)) ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le hr1 hp1
              _ = _ := rpow_one _
        _ = T.k n S.a ^ (2 * γ) := by
            rw [div_rpow hka.le hκ.le]
            field_simp
    have hcard : ((Finset.univ : Finset (Fin d')).card : ℝ) ≤ N := hsN
    calc (T.el n).κ i ^ (2 * γ) * ρ * ∑ l : Fin d', exp (-(y / 8))
        = (Finset.univ : Finset (Fin d')).card *
            ((T.el n).κ i ^ (2 * γ) * ρ * exp (-(y / 8))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ N * (T.k n S.a ^ (2 * γ) * exp (-(y / 8))) := by
          have : 0 ≤ (T.el n).κ i ^ (2 * γ) * ρ * exp (-(y / 8)) := by positivity
          gcongr
      _ ≤ N * M₀ * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by
          have : 0 ≤ T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hN0 this) (sub_nonneg.2 hM₀1)]

private lemma exp_neg_le_inv_gen {t : ℝ} (ht : 0 < t) : exp (-t) ≤ 1 / t := by
  rw [exp_neg, one_div]
  exact inv_anti₀ ht (by linarith [add_one_le_exp t])

/-- **`(deepfar)`** across a zero gap, from the field bounds. -/
theorem group_deepfar_gen (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b < j)
    (hgapk : ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (b + 1) < T.k n b)
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    {d' : ℕ} (Xs : ℕ → Fin d' → Plane)
    (hR : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Xs n l‖ / 4))) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
      ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSetX S b Xs n y →
        ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
          ENNReal.ofReal (∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) +
            C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8))) := by
  have ha := S.one_le_a
  obtain ⟨Cm, hmass⟩ := group_mass_decay_gen S b hab hbj hgapk hmin Xs hR
  obtain ⟨Cl, hCl0, hloss⟩ := group_loss_le_gen S b hab hbj hgapk hmin Xs hR
  obtain ⟨c, hc, hc1, hcomp⟩ := group_comparable (T := T) ha hbj.le hmin
  set Cm' := max Cm 0
  have hγsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 ∧ 4 * Cm' * T.γ n ≤ 1 / 2 := by
    have h1 := T.γ_lim.eventually (gt_mem_nhds one_pos)
    have h2 : ∀ᶠ n in (𝔘 : Filter ℕ), 4 * Cm' * T.γ n < 1 / 2 := by
      have : Tendsto (fun n => 4 * Cm' * T.γ n) (𝔘 : Filter ℕ) (𝓝 0) := by
        simpa using T.γ_lim.const_mul (4 * Cm')
      exact this.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with n h1 h2 using ⟨h1, h2.le⟩
  refine ⟨j * Cl / c, ?_⟩
  filter_upwards [hmass, hloss, hcomp, hγsmall] with n hmass hloss hcomp hγs
  intro y hy E hE hEd
  set D := T.el n
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hbM : b ≤ D.M := hbj.le.trans D.j_le_M
  -- smallness of the mass matrix
  have hsmall : ∑ i : Fin b, (D.κ (Fin.castLE hbM i))⁻¹ ^ 2 *
      ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2 ≤ 1 / 2 := by
    have h := hmass y hy E hE hEd
    rw [← sum_castLE_eq_sum_filter hbM] at h
    refine h.trans ?_
    have he : exp (-(y / 4)) ≤ 4 * γ ^ 2 := by
      refine (exp_neg_le_inv_gen (by positivity)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : γ⁻¹ ^ 2 * γ ^ 2 = 1 := by field_simp
      nlinarith
    calc Cm / γ * exp (-(y / 4)) ≤ Cm' / γ * exp (-(y / 4)) := by
          gcongr; exact le_max_left _ _
      _ ≤ Cm' / γ * (4 * γ ^ 2) := by
          have : 0 ≤ Cm' / γ := div_nonneg (le_max_right _ _) hγ.le
          gcongr
      _ = 4 * Cm' * γ := by field_simp
      _ ≤ 1 / 2 := hγs.2
  have hcomp' := potInt_le_of_compression hγ hγs.1 D hE hbj.le hsmall
  -- the loss
  have hka := T.k_pos n ha S.a_le_j
  have hkb := T.k_pos n (by omega : 1 ≤ b) hbj.le
  have htab : T.k n S.a ^ (2 * γ) ≤ T.k n b ^ (2 * γ) / c := by
    have h := hcomp b hab le_rfl
    simp only [Exps.r] at h
    rw [div_rpow hkb.le hka.le, le_div_iff₀ (rpow_pos_of_pos hka _)] at h
    rw [le_div_iff₀ hc]; linarith
  have hlossb : 2 * γ * ∑ i : Fin b, D.κ (Fin.castLE hbM i) ^ (Exps.r γ - 2) *
      ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2 ≤
        j * Cl / c * T.k n b ^ (2 * γ) * exp (-(y / 8)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin b, 2 * γ * (D.κ (Fin.castLE hbM i) ^ (Exps.r γ - 2) *
        ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2) ≤
          Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by
      intro i
      have hκ := D.κ_pos (Fin.castLE hbM i)
      have e : D.κ (Fin.castLE hbM i) ^ (Exps.r γ - 2) =
          D.κ (Fin.castLE hbM i) ^ (2 * γ) * (D.κ (Fin.castLE hbM i))⁻¹ ^ 2 := by
        rw [Exps.r, rpow_sub hκ, rpow_two, div_eq_mul_inv, inv_pow]
      rw [e]
      have hi : ((Fin.castLE hbM i : Fin D.M) : ℕ) + 1 ≤ b := by
        simp only [Fin.val_castLE]; omega
      have h : 2 * γ * (D.κ (Fin.castLE hbM i) ^ (2 * γ) * ((D.κ (Fin.castLE hbM i))⁻¹ ^ 2 *
          ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2)) ≤
            Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) :=
        hloss y hy0.le E hE hEd (Fin.castLE hbM i) hi
      calc _ = 2 * γ * (D.κ (Fin.castLE hbM i) ^ (2 * γ) * ((D.κ (Fin.castLE hbM i))⁻¹ ^ 2 *
            ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2)) := by ring
        _ ≤ _ := h
    calc ∑ i : Fin b, 2 * γ * (D.κ (Fin.castLE hbM i) ^ (Exps.r γ - 2) *
          ∫ x in E, (T.opt n).V x * toL2 (D.e (Fin.castLE hbM i)) x ^ 2)
        ≤ ∑ _i : Fin b, Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = b * (Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ j * (Cl * (T.k n b ^ (2 * γ) / c) * exp (-(y / 8))) := by
          have : (b : ℝ) ≤ j := by exact_mod_cast hbj.le
          have : 0 ≤ Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) := by positivity
          have : Cl * T.k n S.a ^ (2 * γ) * exp (-(y / 8)) ≤
              Cl * (T.k n b ^ (2 * γ) / c) * exp (-(y / 8)) := by gcongr
          have : 0 ≤ Cl * (T.k n b ^ (2 * γ) / c) * exp (-(y / 8)) := by positivity
          nlinarith
      _ = j * Cl / c * T.k n b ^ (2 * γ) * exp (-(y / 8)) := by ring
  -- the shifted sum
  have hshift : ∑ i ∈ Finset.Ico b j, momentum (T.opt n).V (i + 1) ^ Exps.r γ =
      ∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r γ := by
    rw [show Finset.Icc (b + 1) j = Finset.Ico (b + 1) (j + 1) from rfl,
      ← Finset.sum_Ico_add' (fun i => T.k n i ^ Exps.r γ) b j 1]
    rfl
  -- the lintegral form
  have hpot := lintegral_rpow_toReal_eq_potInt hγ (T.opt n).admissible E
  have hfin : ∫⁻ x in E, ENNReal.ofReal ((T.opt n).V x) ^ Exps.p γ ≠ ⊤ := by
    have := potentialNorm_ne_top hγ (T.opt n).admissible
    refine ne_top_of_le_ne_top this ?_
    unfold potentialNorm
    refine (setLIntegral_le_lintegral E _).trans (le_of_eq (lintegral_congr fun x => ?_))
    rw [ENNReal.ofReal_rpow_of_nonneg ((T.opt n).admissible.2.1 x) (by unfold Exps.p; linarith)]
    rfl
  have hlin : ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + γ) =
      ENNReal.ofReal (potInt γ (T.V n) E) := by
    show ∫⁻ x in E, ENNReal.ofReal ((T.opt n).V x) ^ Exps.p γ =
      ENNReal.ofReal (potInt γ (T.opt n).V E)
    rw [← hpot, ENNReal.ofReal_toReal hfin]
  rw [hlin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Exps.r] at hshift hcomp' hlossb ⊢
  rw [hshift] at hcomp'
  change (L j γ).toReal * potInt γ (T.opt n).V E ≤ _
  linarith

end LTFixedRank
