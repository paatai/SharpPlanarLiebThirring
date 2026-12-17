import LTFixedRank.Cut.NextExterior.PositiveGap
import LTFixedRank.Cut.NextExterior.FinalAux
import LTFixedRank.Cut.Fields.Group
import LTFixedRank.Selection.FreeCounts
import LTFixedRank.Cut.NextExterior.FinalUnits

/-!
# The last group of the cut construction

Paper, Sections 4.3 and the end of Section 4: at the last group (no zero gap after `a`), select the
whole list of comparable powers, including the final shallow states, stop retaining at the last
strict power gap `m`, make the final cut at a positive gap if `m ≥ a` (`PositiveGapStep`), and
produce the `FinalStage` in the final units `k_{m+1} = 1`. The generic seed, Hilbert–Schmidt and
window tools are in `Cut/NextExterior/FinalAux.lean`, the change of units in
`Cut/NextExterior/FinalUnits.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace FinalAux
/-! ### The flat case: counts and window -/

section FlatStage

variable {j : ℕ} {T : OptSeq j} (S : GroupStage T)

theorem extPot_measurable (n : ℕ) : Measurable ((S.Ω n).indicator (T.V n)) :=
  (T.opt n).admissible.1.indicator (S.Ω_meas n)

theorem extPot_nonneg (n : ℕ) (x : Plane) : 0 ≤ (S.Ω n).indicator (T.V n) x :=
  Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x

theorem extPot_memLp (n : ℕ) :
    MemLp ((S.Ω n).indicator (T.V n)) (ENNReal.ofReal (1 + T.γ n)) :=
  (T.opt n).admissible.2.2.1.indicator (S.Ω_meas n).nullMeasurableSet

theorem flat_of_noGap (hs : ∀ b, S.a ≤ b → b < j → ¬ T.StrictGap b) :
    Tendsto (fun n => (T.k n j / T.k n S.a) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  have := pow_div_tendsto T S.one_le_a hs (j - S.a) (by have := S.a_le_j; omega)
  rwa [show S.a + (j - S.a) = j by have := S.a_le_j; omega] at this

theorem window_flat (hs : ∀ b, S.a ≤ b → b < j → ¬ T.StrictGap b) :
    ∃ Cw : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw := by
  refine ⟨1, ?_⟩
  have hl := tendsto_gamma_log_flat T S.one_le_a S.a_le_j (flat_of_noGap S hs)
  filter_upwards [(tendsto_order.1 hl).1 (-1) (by norm_num)] with n hn i hi
  obtain ⟨hai, hij⟩ := Finset.mem_Icc.1 hi
  have ha := S.one_le_a
  have hγn := T.γ_pos n
  have hka := k_pos T n ha S.a_le_j
  have hkj := k_pos T n (by omega : 1 ≤ j) le_rfl
  constructor
  · have h1 : T.k n S.a * Real.exp (-(1 / T.γ n)) ≤ T.k n j := by
      have : Real.exp (-(1 / T.γ n)) ≤ T.k n j / T.k n S.a := by
        rw [← Real.exp_log (div_pos hkj hka), Real.exp_le_exp, neg_le, le_div_iff₀ hγn]
        nlinarith
      rw [le_div_iff₀ hka] at this; linarith
    exact h1.trans (k_anti T n (by omega) hij)
  · calc T.k n i ≤ T.k n S.a := k_anti T n ha hai
      _ ≤ T.k n S.a * Real.exp (1 / T.γ n) := le_mul_of_one_le_right hka.le
          (Real.one_le_exp (by positivity))

theorem hcount_flat (hj : 2 ≤ j) (hs : ∀ b, S.a ≤ b → b < j → ¬ T.StrictGap b) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1) := by
  intro ε hε
  filter_upwards [free_counts hj S j S.a_le_j le_rfl (window_flat S hs) ε hε] with n hn l
  have hl : S.a + (l : ℕ) ∈ Finset.Icc S.a j := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h := hn _ hl
  have ha := S.one_le_a
  have hka := k_pos T n ha S.a_le_j
  have hkl := k_pos T n (i := S.a + l) (by omega) (by omega)
  rw [show S.a + (l : ℕ) - S.a + 1 = (l : ℕ) + 1 by omega] at h
  have e := Cells.eig_bsMul_rescale' (T.γ_pos n) hka 0 (extPot_measurable S n) (extPot_nonneg S n)
    (extPot_memLp S n) (div_pos hkl hka) (n := (l : ℕ) + 1) (by omega)
  unfold stageExterior groupUnits
  rw [e, mul_div_cancel₀ _ hka.ne']
  exact h

theorem sum_Icc_eq_sum_fin (a j : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a j, f i = ∑ l : Fin (j + 1 - a), f (a + l) := by
  rw [show Finset.Icc a j = Finset.Ico a (j + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun l => f (a + l))]

theorem L_one_le_L {γ : ℝ} (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) : L1 γ ≤ (L j γ).toReal :=
  ENNReal.toReal_mono (L_ne_top hγ j) (iSup₂_mono fun _ _ => ENNReal.div_le_div_right
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)) _)

theorem stageExterior_eq (n : ℕ) : stageExterior T S n =
    rescale (T.k n S.a) 0 ((S.Ω n).indicator (T.V n)) := rfl

theorem stageExterior_nonneg (n : ℕ) (x : Plane) : 0 ≤ stageExterior T S n x := by
  rw [stageExterior_eq]; unfold rescale
  exact mul_nonneg (sq_nonneg _) (extPot_nonneg S n _)

theorem stageExterior_measurable (n : ℕ) : Measurable (stageExterior T S n) := by
  rw [stageExterior_eq]; unfold rescale
  exact measurable_const.mul ((extPot_measurable S n).comp
    (measurable_const.add (measurable_const_smul _)))

theorem stageExterior_memLp (hj : 2 ≤ j) (n : ℕ) :
    MemLp (stageExterior T S n) (ENNReal.ofReal (1 + T.γ n)) := by
  rw [stageExterior_eq]
  exact Cells.memLp_rescale (T.γ_pos n) (k_pos T n S.one_le_a S.a_le_j) 0 (extPot_measurable S n)
    (extPot_nonneg S n) (extPot_memLp S n)

theorem hprice_flat (hj : 2 ≤ j) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (stageExterior T S n) Set.univ ≤
      ∑ l : Fin (j + 1 - S.a), groupUnits T S.a n l ^ Exps.r (T.γ n) + ε := by
  intro ε hε
  filter_upwards [S.exterior_price ε hε] with n hn
  have hγn := T.γ_pos n
  have hka := k_pos T n S.one_le_a S.a_le_j
  have hr := Exps.r_pos hγn
  rw [stageExterior_eq, Cells.price_rescale hka 0 (extPot_nonneg S n),
    price_univ_indicator hγn _ (S.Ω_meas n)]
  have hL := L_one_le_L hγn (by omega : 1 ≤ j)
  have hP0 : 0 ≤ potInt (T.γ n) (T.V n) (S.Ω n) :=
    OneScaleAux.potInt_nonneg (T.opt n).admissible.2.1 _
  have hkr : 0 < T.k n S.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hka _
  have hsum : ∑ l : Fin (j + 1 - S.a), groupUnits T S.a n l ^ Exps.r (T.γ n) =
      (∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n)) / T.k n S.a ^ Exps.r (T.γ n) := by
    rw [sum_Icc_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold groupUnits
    rw [Real.div_rpow (k_pos T n (by have := S.one_le_a; omega) (by omega)).le hka.le]
  rw [hsum, Real.rpow_neg hka.le, price]
  have : L1 (T.γ n) * potInt (T.γ n) (T.V n) (S.Ω n) ≤
      ∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n S.a ^ Exps.r (T.γ n) :=
    (mul_le_mul_of_nonneg_right hL hP0).trans hn
  rw [inv_mul_eq_div, div_le_iff₀ hkr, add_mul, div_mul_cancel₀ _ hkr.ne']
  linarith

theorem groupUnits_pos (n : ℕ) (l : Fin (j + 1 - S.a)) : 0 < groupUnits T S.a n l :=
  div_pos (k_pos T n (by have := S.one_le_a; omega) (by have := l.2; omega))
    (k_pos T n S.one_le_a S.a_le_j)

theorem groupUnits_le_one (n : ℕ) (l : Fin (j + 1 - S.a)) : groupUnits T S.a n l ≤ 1 := by
  unfold groupUnits
  rw [div_le_one (k_pos T n S.one_le_a S.a_le_j)]
  exact k_anti T n S.one_le_a (by omega)

theorem groupUnits_anti (n : ℕ) : Antitone (groupUnits (d := j + 1 - S.a) T S.a n) := by
  intro l l' h
  unfold groupUnits
  exact div_le_div_of_nonneg_right (k_anti T n (by have := S.one_le_a; omega)
    (by have : (l : ℕ) ≤ l' := h; omega)) (k_pos T n S.one_le_a S.a_le_j).le

/-- The selection of the last group in the flat case. -/
theorem exists_seeds_flat (hj : 2 ≤ j) (hs : ∀ b, S.a ≤ b → b < j → ¬ T.StrictGap b) :
    Nonempty (GroupSeeds T S j) := by
  classical
  set d := j + 1 - S.a
  set ua : ℕ → Fin d → ℝ := groupUnits T S.a
  set Y : ℕ → Plane → ℝ := stageExterior T S
  set good : ℕ → Prop := fun n => (∀ l, (1 / 2 : ℝ) ≤ ua n l ^ Exps.r (T.γ n)) ∧
    Admissible (T.γ n) (Y n)
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), good n := by
    have h1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, (1 / 2 : ℝ) ≤ ua n l ^ Exps.r (T.γ n) := by
      rw [Filter.eventually_all]
      intro l
      have := pow_div_tendsto T S.one_le_a hs l (by have := l.2; omega)
      exact ((tendsto_order.1 this).1 (1 / 2) (by norm_num)).mono fun n hn => hn.le
    have h2 := hcount_flat S hj hs (1 / 2) (by norm_num)
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1, stageExterior_measurable S n, stageExterior_nonneg S n,
      stageExterior_memLp S hj n, fun h0 => ?_⟩
    have hd : 0 < d := by have := S.a_le_j; omega
    have := hn2 ⟨0, hd⟩
    rw [Cells.bsMul_eq_zero_of_ae h0, Cells.eig_zero_op] at this
    norm_num at this
  set a' : ℕ → Fin d → ℝ := fun n => if good n then ua n else fun _ => 1
  set Y' : ℕ → Plane → ℝ := fun n => if good n then Y n else
    rescale (T.k n S.a) 0 (T.V n)
  have ha'eq : ∀ᶠ n in (𝔘 : Filter ℕ), a' n = ua n :=
    hgood.mono fun n hn => by simp only [a', if_pos hn]
  have hY'eq : ∀ᶠ n in (𝔘 : Filter ℕ), Y' n = Y n :=
    hgood.mono fun n hn => by simp only [Y', if_pos hn]
  have hsel := selection T.γ T.γ_pos T.γ_lim d a'
    (fun n i => by
      by_cases hn : good n
      · simp only [a', if_pos hn]
        exact ⟨groupUnits_pos S n i, groupUnits_le_one S n i⟩
      · simp only [a', if_neg hn]; norm_num)
    (fun n => by
      by_cases hn : good n
      · simp only [a', if_pos hn]; exact groupUnits_anti S n
      · simp only [a', if_neg hn]; exact antitone_const)
    ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun n i => by
      by_cases hn : good n
      · simp only [a', if_pos hn]; exact hn.1 i
      · simp only [a', if_neg hn, Real.one_rpow]; norm_num⟩
    Y'
    (Filter.Eventually.of_forall fun n => by
      by_cases hn : good n
      · simp only [Y', if_pos hn]; exact hn.2
      · simp only [Y', if_neg hn]
        exact Cells.admissible_rescale (T.γ_pos n) (k_pos T n S.one_le_a S.a_le_j) 0
          (T.opt n).admissible)
    (fun ε hε => by
      filter_upwards [hprice_flat S hj ε hε, ha'eq, hY'eq] with n hn h1 h2
      rw [h1, h2]; exact hn)
    (fun ε hε => by
      filter_upwards [hcount_flat S hj hs ε hε, ha'eq, hY'eq] with n hn h1 h2
      rw [h1, h2]; exact hn)
  obtain ⟨S'⟩ := hsel
  refine ⟨⟨selection_congr S' ha'eq hY'eq fun n i => ?_⟩⟩
  have hP := S'.P_pos n i
  have hm : MemLp (rescale (S'.P n i) (S'.x n i) ((S'.E n i).indicator (Y n)))
      (ENNReal.ofReal (1 + T.γ n)) :=
    Cells.memLp_rescale (T.γ_pos n) hP _
      ((stageExterior_measurable S n).indicator (S'.measurable n i))
      (fun x => Set.indicator_nonneg (fun y _ => stageExterior_nonneg S n y) x)
      ((stageExterior_memLp S hj n).indicator (S'.measurable n i).nullMeasurableSet)
  have : IsFiniteMeasure (volume.restrict (cellAnnulus (T.γ n) (S'.v n i) 0)) :=
    isFiniteMeasure_restrict.2 (OneScaleAux.volume_cellAnnulus_ne_top _ _)
  exact (hm.restrict _).integrable (by simp; linarith [T.γ_pos n])

theorem price_rescale_set {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) {A : Set Plane} (hA : MeasurableSet A) :
    price γ (rescale s x₀ V) A = s ^ (-Exps.r γ) * price γ V (Cells.unscaleSet s x₀ A) := by
  rw [← price_univ_indicator hγ _ hA, Cells.indicator_rescale hs,
    Cells.price_rescale hs _ (fun x => Set.indicator_nonneg (fun y _ => hV0 y) x),
    price_univ_indicator hγ _ (measurableSet_unscale x₀ hA)]

theorem tendsto_gamma_log_t {j : ℕ} (T : OptSeq j) {a : ℕ} (ha : 1 ≤ a) {t : ℕ} (ht : a + t ≤ j)
    (hlim : Tendsto (fun n => (T.k n (a + t) / T.k n a) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1)) :
    Tendsto (fun n => T.γ n * Real.log (T.k n (a + t) / T.k n a)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h := hlim.log one_ne_zero
  rw [Real.log_one] at h
  have := h.div_const 2
  rw [zero_div] at this
  refine this.congr fun n => ?_
  have : 0 < T.k n (a + t) / T.k n a :=
    div_pos (k_pos T n (by omega) ht) (k_pos T n ha (by omega))
  rw [Real.log_rpow this, Exps.r]; ring

theorem tendsto_exp_neg_div {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {c : ℝ} (hc : 0 < c) : Tendsto (fun n => Real.exp (-(c / γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
  have hw : Tendsto γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩
  have h1 : Tendsto (fun n => c / γ n) (𝔘 : Filter ℕ) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).const_mul_atTop hc |>.congr fun n => by
      simp [div_eq_mul_inv]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

/-- From `2γ log(1/(k (D + R₁ + R₂))) ≤ ε'` and `k R_i ≤ e^{-1/(4γ)}` to `k D ≥ e^{-ε/γ}`. -/
theorem sep_of_log {γ k D R₁ R₂ ε ε' : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hD : 0 ≤ D) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hε' : ε' ≤ ε)
    (hlog : 2 * γ * Real.log (1 / (k * (D + R₁ + R₂))) ≤ ε')
    (h1 : k * R₁ ≤ Real.exp (-(1 / (4 * γ)))) (h2 : k * R₂ ≤ Real.exp (-(1 / (4 * γ))))
    (hsmall : Real.exp (-(ε' / γ)) + 2 * Real.exp (-(1 / (4 * γ))) ≤ Real.exp (-(ε' / (2 * γ)))) :
    Real.exp (-(ε / γ)) ≤ k * D := by
  have hpos : 0 < k * (D + R₁ + R₂) := by positivity
  have hlow : Real.exp (-(ε' / (2 * γ))) ≤ k * (D + R₁ + R₂) := by
    rw [one_div, Real.log_inv, mul_neg, neg_le] at hlog
    have : -(ε' / (2 * γ)) ≤ Real.log (k * (D + R₁ + R₂)) := by
      rw [neg_le, le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-(ε' / (2 * γ))) ≤ Real.exp (Real.log (k * (D + R₁ + R₂))) :=
          Real.exp_le_exp.2 this
      _ = _ := Real.exp_log hpos
  have hεε : Real.exp (-(ε / γ)) ≤ Real.exp (-(ε' / γ)) := by
    apply Real.exp_le_exp.2; apply neg_le_neg; exact div_le_div_of_nonneg_right hε' hγ.le
  nlinarith

theorem hint_stage (hj : 2 ≤ j) (n : ℕ) {P : ℝ} (hP : 0 < P) (x : Plane) {E : Set Plane}
    (hE : MeasurableSet E) (v : ℝ) :
    IntegrableOn (rescale P x (E.indicator (stageExterior T S n))) (cellAnnulus (T.γ n) v 0) := by
  have hm : MemLp (rescale P x (E.indicator (stageExterior T S n))) (ENNReal.ofReal (1 + T.γ n)) :=
    Cells.memLp_rescale (T.γ_pos n) hP _ ((stageExterior_measurable S n).indicator hE)
      (fun x => Set.indicator_nonneg (fun y _ => stageExterior_nonneg S n y) x)
      ((stageExterior_memLp S hj n).indicator hE.nullMeasurableSet)
  have : IsFiniteMeasure (volume.restrict (cellAnnulus (T.γ n) v 0)) :=
    isFiniteMeasure_restrict.2 (OneScaleAux.volume_cellAnnulus_ne_top _ _)
  exact (hm.restrict _).integrable (by simp; linarith [T.γ_pos n])

theorem integrable_pow_stage (hj : 2 ≤ j) (n : ℕ) :
    Integrable fun x => stageExterior T S n x ^ Exps.p (T.γ n) := by
  have hp : 0 < 1 + T.γ n := by linarith [T.γ_pos n]
  have := (integrable_norm_rpow_iff (stageExterior_measurable S n).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).2 (stageExterior_memLp S hj n)
  rw [ENNReal.toReal_ofReal hp.le] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (stageExterior_nonneg S n x)]
  rfl

end FlatStage

end FinalAux



variable {j : ℕ}

/-- `PreFinal → FinalStage`: rescaling by `k_a` (`m = a - 1`). -/
theorem final_of_preFinal (hj : 2 ≤ j) {T : OptSeq j} (P : PreFinal T) : Nonempty (FinalStage T) := by
  have ha1 := P.one_le_a
  have haj := P.a_le_j
  have hm : P.a - 1 + 1 = P.a := by omega
  have hk : ∀ n, 0 < T.k n P.a := FinalUnits.ka_pos P
  set W' : ℕ → Plane → ℝ := fun n => (FinalUnits.Ω' P n)ᶜ.indicator (FinalUnits.V' P n)
  have hW' : ∀ n, W' n = rescale (T.k n P.a) 0 ((P.Ω n)ᶜ.indicator (T.V n)) :=
    FinalUnits.indicator_compl P
  let CC := FinalUnits.cutComponentsRescale hk P.components W' hW'
  let PCr := FinalUnits.poleCellsRescale T.γ_pos P.s_pos hk P.cells W' hW'
  obtain ⟨cd, hcd, hd⟩ := P.deep
  -- depth of the components
  have hLC : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c,
      cd / T.γ n ≤ Real.log (P.components.sC n c / T.k n P.a) := by
    filter_upwards [hd] with n hn c
    obtain ⟨l, -, hsl⟩ := P.components.sC_eq n c
    rw [hsl]; exact hn l
  have hdepth : ∃ c' > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c,
      c' ≤ T.γ n * Real.log (P.components.sC n c / T.k n P.a) := by
    refine ⟨cd, hcd, hLC.mono fun n hn c => ?_⟩
    have := hn c
    rw [div_le_iff₀ (T.γ_pos n)] at this
    linarith
  have hwin : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c,
      ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
        u * (T.k n P.a * P.components.A n c) ≤
          Real.exp (-(κ * Real.log (P.components.sC n c / T.k n P.a))) := by
    obtain ⟨κ0, hκ0, hcs⟩ := P.comp_small
    refine ⟨κ0 / 2, by positivity, ?_⟩
    filter_upwards [hcs, hLC, FinalUnits.window_le P (c := κ0 * cd / 2) (by positivity)]
      with n h1 h2 h3 c u hu
    have hγn := T.γ_pos n
    have hh : 0 < T.k n j / T.k n P.a :=
      div_pos (FinalUnits.k_pos n (by omega) le_rfl) (hk n)
    have hu0 := FinalUnits.shallowWindow_pos hh hu
    set L := Real.log (P.components.sC n c / T.k n P.a)
    have hlu : Real.log u ≤ κ0 / 2 * L := by
      have := h3 u hu
      have hL := h2 c
      have : κ0 * cd / 2 / T.γ n = κ0 / 2 * (cd / T.γ n) := by ring
      nlinarith
    calc u * (T.k n P.a * P.components.A n c) ≤ u * Real.exp (-(κ0 * L)) :=
          mul_le_mul_of_nonneg_left (h1 c) hu0.le
      _ = Real.exp (Real.log u - κ0 * L) := by
          rw [Real.exp_sub, Real.exp_log hu0, Real.exp_neg]; ring
      _ ≤ Real.exp (-(κ0 / 2 * L)) := Real.exp_le_exp.2 (by linarith)
  have hcellm : ∀ n l, Measurable (rescale (T.k n P.a) 0 (P.cells.seed n l + P.cells.add n l)) :=
    fun n l => FinalUnits.rescale_measurable _ ((P.cells.seed_measurable n l).add
      (P.cells.add_measurable n l))
  have hcell0 : ∀ n l x, 0 ≤ rescale (T.k n P.a) 0 (P.cells.seed n l + P.cells.add n l) x :=
    fun n l => FinalUnits.rescale_nonneg _ fun x =>
      add_nonneg (P.cells.seed_nonneg n l x) (P.cells.add_nonneg n l x)
  let comps : FinalComponents T (P.a - 1) (FinalUnits.V' P) (FinalUnits.Ω' P) P.npole
      (fun n l => T.k n P.a • P.X n l) (fun n l => P.s n l / T.k n P.a) :=
    { nc := CC.nc
      centre := CC.centre
      A := CC.A
      A_pos := CC.A_pos
      sC := CC.sC
      sC_pos := CC.sC_pos
      comp := CC.comp
      sC_le := CC.sC_le
      pole_in := CC.pole_in
      cut_sub := CC.cut_sub
      disc_sub := CC.disc_sub
      sep := CC.sep
      sA_large := CC.sA_large
      depth := hdepth
      window_small := by simp only [hm]; exact hwin
      wf := CC.wf
      cell := fun n l => rescale (T.k n P.a) 0 (P.cells.seed n l + P.cells.add n l)
      ρ := fun n l => P.cells.ρ n l / (P.s n l / T.k n P.a)
      ρ_pos := fun n l => div_pos (P.cells.ρ_pos n l) (div_pos (P.s_pos n l) (hk n))
      cell_measurable := hcellm
      cell_nonneg := hcell0
      cell_memLp := fun n l => Cells.memLp_rescale (T.γ_pos n) (hk n) 0
        ((P.cells.seed_measurable n l).add (P.cells.add_measurable n l))
        (fun x => add_nonneg (P.cells.seed_nonneg n l x) (P.cells.add_nonneg n l x))
        ((P.cells.seed_memLp n l).add (P.cells.add_memLp n l))
      cells_sum := fun n => by
        show W' n = _
        rw [hW' n, P.cells.sum n, FinalUnits.rescale_sum]
      cells_disjoint := fun n l l' h =>
        FinalUnits.disjoint_support_rescale (hk n) (P.cells.disjoint n h)
      cell_in := CC.cell_in
      poles := PCr
      cell_eq := fun n l => FinalUnits.rescale_add _ _ _
      ρ_eq := fun n l => rfl
      rank_one := FinalUnits.rank_one_rescale T.γ_pos T.γ_lim P.s_pos P.cells hk
      count := CC.count }
  have hIoc : Finset.Ioc (P.a - 1) j = Finset.Icc P.a j := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  exact ⟨{ m := P.a - 1
           q := j - P.a + 1
           m_add_q := by omega
           one_le_q := by omega
           gap := fun h1 => FinalUnits.gap_final P h1
           shallow_flat := by simp only [hm]; exact P.flat
           V' := FinalUnits.V' P
           V'_eq := fun n => by simp only [hm]; rfl
           Ω := FinalUnits.Ω' P
           Ω_meas := FinalUnits.measurableSet_Ω' P
           Ω_compl_bdd := FinalUnits.isBounded_compl_Ω' P
           npole := P.npole
           X := fun n l => T.k n P.a • P.X n l
           s := fun n l => P.s n l / T.k n P.a
           s_pos := fun n l => div_pos (P.s_pos n l) (hk n)
           background := by
             simp only [hm]
             filter_upwards [FinalUnits.background_final P] with n hn
             exact ⟨hn.1, fun u hu h1 => hn.2 u hu h1⟩
           screen := by simp only [hm]; exact FinalUnits.screen_final P
           components := comps
           deep := by simp only [hm]; exact FinalUnits.deep_final P
           exterior_price := by
             simp only [hm, hIoc]; exact FinalUnits.exterior_price_final P
           retainF := by
             simp only [hm]
             obtain ⟨C, h⟩ := FinalUnits.retainF_final P
             exact ⟨C, h.mono fun n hn i hi => hn i (by omega)⟩
           clearance := FinalUnits.clearance_final P
           seed := fun n i => T.k n P.a • P.seed n i
           seedSet := FinalUnits.seedSet' P
           seed_meas := FinalUnits.measurableSet_seedSet' P
           seed_disjoint := fun n i i' h =>
             (P.seed_disjoint n h).preimage (fun x => (T.k n P.a)⁻¹ • x)
           seed_in_Ω := fun n i x hx => P.seed_in_Ω n i hx
           seed_radius := FinalUnits.seed_radius_final P
           seed_mass := FinalUnits.seed_mass_final P
           seed_hs := FinalUnits.seed_hs_final P
           seed_residual := FinalUnits.seed_residual_final P
           seed_sep := by simp only [hm]; exact FinalUnits.seed_sep_final P
           pole_alt := FinalUnits.pole_alt_final P }⟩

/-- The flat case: at the last group with no strict gap, the stage itself is pre-final once the
shallow seeds are selected. -/
theorem preFinal_of_flat (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T)
    (hz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b) (hs : ∀ b, S.a ≤ b → b < j → ¬ T.StrictGap b) :
    ∃ P : PreFinal T, P.a = S.a := by
  classical
  open FinalAux in
  obtain ⟨Sel⟩ := exists_seeds_flat S hj hs
  have GF := group_fields hj S j S.a_le_j le_rfl (fun h => absurd h (lt_irrefl j)) hz
    (FinalAux.hcount_flat S hj hs) Sel
  have ha1 := S.one_le_a
  have haj := S.a_le_j
  have hk : ∀ n, 0 < T.k n S.a := fun n => FinalAux.k_pos T n ha1 haj
  have hkj : ∀ n, 0 < T.k n j := fun n => FinalAux.k_pos T n (by omega) le_rfl
  set Ω'' : ℕ → Set Plane := fun n => {x : Plane | (T.k n S.a)⁻¹ • x ∈ S.Ω n}
  set V'' : ℕ → Plane → ℝ := fun n => rescale (T.k n S.a) 0 (T.V n)
  have hΩ'' : ∀ n, MeasurableSet (Ω'' n) := fun n => (measurable_const_smul _) (S.Ω_meas n)
  have hunΩ : ∀ n, Cells.unscaleSet (T.k n S.a) 0 (Ω'' n) = S.Ω n := fun n => by
    ext y
    simp only [Cells.unscaleSet, Ω'', Set.mem_ofPred_eq, sub_zero, smul_smul,
      inv_mul_cancel₀ (hk n).ne', one_smul]
  have hY : ∀ n, stageExterior T S n = (Ω'' n).indicator (V'' n) := fun n => by
    rw [FinalAux.stageExterior_eq, Cells.indicator_rescale (hk n), hunΩ]
  have hV''m : ∀ n, Measurable (V'' n) := fun n => by
    simp only [V'', rescale]
    exact measurable_const.mul ((T.opt n).admissible.1.comp
      (measurable_const.add (measurable_const_smul _)))
  have hV''0 : ∀ n x, 0 ≤ V'' n x := fun n x => by
    simp only [V'', rescale]; exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)
  set d := j + 1 - S.a
  let Sel2 : Selection T.γ d (groupUnits T S.a) (fun n => (Ω'' n).indicator (V'' n)) :=
    FinalAux.selection_congr Sel.sel (Eventually.of_forall fun n => rfl)
      (Eventually.of_forall fun n => hY n) fun n i => by
        rw [← hY n]
        exact FinalAux.hint_stage S hj n (Sel.sel.P_pos n i) _ (Sel.sel.measurable n i) _
  have hflatU : ∀ i : Fin d, Tendsto (fun n => groupUnits T S.a n i ^ Exps.r (T.γ n))
      (𝔘 : Filter ℕ) (𝓝 1) := fun i =>
    FinalAux.pow_div_tendsto T ha1 hs i (by have := i.2; omega)
  have hYp : ∀ n, Integrable fun x => ((Ω'' n).indicator (V'' n)) x ^ Exps.p (T.γ n) := fun n => by
    rw [← hY n]; exact FinalAux.integrable_pow_stage S hj n
  have e : j - S.a + 1 = d := by omega
  have hflat := FinalAux.flat_of_noGap S hs
  have hw := FinalAux.shallowWindow_sub T.γ_pos T.γ_lim (h := fun n => T.k n j / T.k n S.a)
    (fun n => div_pos (hkj n) (hk n)) (FinalAux.tendsto_gamma_log_flat T ha1 haj hflat)
  -- window fields
  have hbg : ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((S.Ω n)ᶜ.indicator (T.V n)) S.a = 0 ∧
        ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n S.a),
          2 ≤ S.a → ENNReal.ofReal (4 * (T.k n S.a * u) ^ 2) ≤
            kSq ((S.Ω n)ᶜ.indicator (T.V n)) (S.a - 1) := by
    filter_upwards [S.background 1, hw] with n h1 h2
    exact ⟨h1.1, fun u hu ha2 => h1.2 _ ⟨mul_le_mul_of_nonneg_left (h2 u hu).1 (hk n).le,
      mul_le_mul_of_nonneg_left (h2 u hu).2 (hk n).le⟩ ha2⟩
  have hscr : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n S.a),
        ScreenOut (resolventKernel ((S.Ω n)ᶜ.indicator (T.V n)) (T.k n S.a * u)) (T.k n S.a * u)
          (S.Ω n) (S.X n) (fun l => Real.log (S.s n l / (T.k n S.a * u))) c C := by
    obtain ⟨c, C, hc, hs'⟩ := S.screen
    refine ⟨c, C, hc, ?_⟩
    filter_upwards [hs' 1, hw] with n h1 h2 u hu
    exact h1 _ ⟨mul_le_mul_of_nonneg_left (h2 u hu).1 (hk n).le,
      mul_le_mul_of_nonneg_left (h2 u hu).2 (hk n).le⟩
  have hdeep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      c / T.γ n ≤ Real.log (S.s n l / T.k n S.a) := by
    refine ⟨1, one_pos, ?_⟩
    rw [Filter.eventually_all]
    intro l
    filter_upwards [(S.deep l).eventually_ge_atTop 1] with n hn
    rw [div_le_iff₀ (T.γ_pos n)]; linarith
  have hprev : S.a = 1 ∨ T.StrictGap (S.a - 1) := S.prev_gap.imp id fun hz' =>
    ⟨1 / 2, by norm_num, ((tendsto_order.1 hz').2 (1 / 2) (by norm_num)).mono fun n hn => hn.le⟩
  have hext : ∃ θS : ℝ, 0 < θS ∧ θS ≤ 1 / 4 ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), (S.Ω n)ᶜ ⊆
        ⋃ l, closedBall (S.X n l) (2 * Real.exp (θS * Real.log (S.s n l / T.k n S.a)) / S.s n l)) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, S.cells.seed n l x + S.cells.add n l x ≠ 0 →
        x ∈ closedBall (S.X n l) (2 * Real.exp (θS * Real.log (S.s n l / T.k n S.a)) / S.s n l) := by
    obtain ⟨θS, h0, hle, hev, hcell⟩ := S.extent
    refine ⟨θS, h0, ?_, hev, hcell⟩
    have haj' : (S.a : ℝ) ≤ j := by exact_mod_cast haj
    have hj0 : (0 : ℝ) < j := by have : (2 : ℝ) ≤ j := by exact_mod_cast hj
                                 linarith
    have : 2 * ((S.a : ℝ) - 1) / (16 * j) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- seeds
  set seedU : ℕ → Fin d → Set Plane := fun n c => FinalAux.seedSet Sel2 n c
  set seedN : ℕ → Fin (j - S.a + 1) → Set Plane := fun n i =>
    Cells.unscaleSet (T.k n S.a) 0 (seedU n (Fin.cast e i))
  have hseedU_meas : ∀ n c, MeasurableSet (seedU n c) := fun n c =>
    FinalAux.measurableSet_seedSet Sel2 hΩ'' n c
  have hres : Tendsto (fun n => price (T.γ n) (V'' n) (Ω'' n \ ⋃ c, seedU n c))
      (𝔘 : Filter ℕ) (𝓝 0) :=
    FinalAux.seed_residual Sel2 T.γ_pos hflatU hV''0 hΩ'' hYp
  have hunres : ∀ n, Cells.unscaleSet (T.k n S.a) 0 (Ω'' n \ ⋃ c, seedU n c) =
      S.Ω n \ ⋃ i, seedN n i := fun n => by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [← hunΩ n]; exact h1, fun h3 => h2 ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
      exact Set.mem_iUnion.2 ⟨Fin.cast e i, hi⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [← hunΩ n] at h1; exact h1, fun h3 => h2 ?_⟩
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1 h3
      refine Set.mem_iUnion.2 ⟨Fin.cast e.symm c, ?_⟩
      show y ∈ Cells.unscaleSet (T.k n S.a) 0 (seedU n (Fin.cast e (Fin.cast e.symm c)))
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact hc
  have hRpos : ∀ n c, 0 < GroupSeeds.R Sel n c := fun n c => by
    unfold GroupSeeds.R refRadius
    have := Sel.sel.P_pos n c
    have := hk n
    positivity
  have hRb : ∀ c : Fin d, ∀ᶠ n in (𝔘 : Filter ℕ),
      T.k n j * GroupSeeds.R Sel n c ≤ Real.exp (-(1 / (4 * T.γ n))) := by
    intro c
    have hP := FinalAux.tendsto_gamma_log_P Sel2 hflatU c
    filter_upwards [(tendsto_order.1 (Sel.sel.one_scale c).v_lim).2 (1 / 8) (by norm_num),
      (tendsto_order.1 hP).1 (-(1 / 8)) (by norm_num)] with n hv hPn
    change -(1 / 8) < T.γ n * Real.log (Sel.sel.P n c) at hPn
    have hP0 := Sel.sel.P_pos n c
    have hγn := T.γ_pos n
    have hkk : T.k n j / T.k n S.a ≤ 1 := by
      rw [div_le_one (hk n)]; exact FinalAux.k_anti T n ha1 haj
    have e1 : T.k n j * GroupSeeds.R Sel n c = (T.k n j / T.k n S.a) *
        Real.exp ((-(1 / 2) + Sel.sel.v n c - T.γ n * Real.log (Sel.sel.P n c)) / T.γ n) := by
      unfold GroupSeeds.R refRadius
      rw [show (-(1 / 2) + Sel.sel.v n c - T.γ n * Real.log (Sel.sel.P n c)) / T.γ n =
        -(1 / (2 * T.γ n)) + Sel.sel.v n c / T.γ n - Real.log (Sel.sel.P n c) by field_simp,
        Real.exp_sub, Real.exp_add, Real.exp_log hP0]
      have := hk n
      field_simp
    rw [e1]
    have hexp : Real.exp ((-(1 / 2) + Sel.sel.v n c - T.γ n * Real.log (Sel.sel.P n c)) / T.γ n) ≤
        Real.exp (-(1 / (4 * T.γ n))) := by
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hγn, show -(1 / (4 * T.γ n)) * T.γ n = -(1 / 4) by field_simp]
      linarith
    calc (T.k n j / T.k n S.a) * Real.exp ((-(1 / 2) + Sel.sel.v n c -
          T.γ n * Real.log (Sel.sel.P n c)) / T.γ n)
        ≤ 1 * Real.exp (-(1 / (4 * T.γ n))) :=
          mul_le_mul hkk hexp (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  have hΔ : ∀ c : Fin d, Tendsto (fun n => Exps.r (T.γ n) * Real.log (T.k n (S.a + c) / T.k n j))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    intro c
    have h1 := FinalAux.tendsto_gamma_log_t T ha1 (t := c) (by have := c.2; omega) (hflatU c)
    have h2 := FinalAux.tendsto_gamma_log_flat T ha1 haj hflat
    have := (h1.sub h2).const_mul 2
    rw [sub_zero, mul_zero] at this
    refine this.congr fun n => ?_
    have hc := FinalAux.k_pos T n (i := S.a + c) (by omega) (by have := c.2; omega)
    rw [Real.log_div hc.ne' (hk n).ne', Real.log_div (hkj n).ne' (hk n).ne',
      Real.log_div hc.ne' (hkj n).ne', Exps.r]
    ring
  have hsep : ∀ i i' : Fin (j - S.a + 1), i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      Real.exp (-(ε / T.γ n)) ≤ T.k n j * ‖(T.k n S.a)⁻¹ • Sel.sel.x n (Fin.cast e i) -
        (T.k n S.a)⁻¹ • Sel.sel.x n (Fin.cast e i')‖ := by
    intro i i' hii ε hε
    set l := Fin.cast e i
    set l' := Fin.cast e i'
    have hll : l ≠ l' := fun h => hii (Fin.cast_injective e h)
    set ε' := min ε (1 / 8)
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'1 : ε' ≤ 1 / 8 := min_le_right _ _
    have hε'ε : ε' ≤ ε := min_le_left _ _
    have hsq : Tendsto (fun n => Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j) *
        (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n j)))) (𝔘 : Filter ℕ) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto (0 * 0)).comp ((hΔ l).mul (hΔ l'))
      rw [mul_zero, Real.sqrt_zero] at this
      exact this
    have hA := FinalAux.tendsto_exp_neg_div T.γ_pos T.γ_lim (c := ε' / 2) (by positivity)
    have hB := FinalAux.tendsto_exp_neg_div T.γ_pos T.γ_lim (c := 1 / 4 - ε' / 2) (by linarith)
    filter_upwards [GF.separation l l' hll (ε' / 2) (by positivity),
      (tendsto_order.1 hsq).2 (ε' / 2) (by positivity), hRb l, hRb l',
      (tendsto_order.1 hA).2 (1 / 2) (by norm_num), (tendsto_order.1 hB).2 (1 / 4) (by norm_num)]
      with n h1 h2 h3 h4 h5 h6
    have hγn := T.γ_pos n
    have hsmall : Real.exp (-(ε' / T.γ n)) + 2 * Real.exp (-(1 / (4 * T.γ n))) ≤
        Real.exp (-(ε' / (2 * T.γ n))) := by
      set A := Real.exp (-((ε' / 2) / T.γ n))
      set B := Real.exp (-((1 / 4 - ε' / 2) / T.γ n))
      have eA : Real.exp (-(ε' / (2 * T.γ n))) = A := by congr 1; field_simp
      have eAA : Real.exp (-(ε' / T.γ n)) = A * A := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have eAB : Real.exp (-(1 / (4 * T.γ n))) = A * B := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rw [eA, eAA, eAB]
      have hA0 : 0 ≤ A := (Real.exp_pos _).le
      nlinarith
    unfold GroupSeeds.X at h1
    exact FinalAux.sep_of_log hγn (hkj n) (norm_nonneg _) (hRpos n l) (hRpos n l') hε'ε
      (by linarith) h3 h4 hsmall
  refine ⟨{ a := S.a
            one_le_a := ha1
            a_le_j := haj
            flat := hflat
            prev_gap := hprev
            Ω := S.Ω
            Ω_meas := S.Ω_meas
            Ω_compl_bdd := S.Ω_compl_bdd
            npole := S.npole
            X := S.X
            s := S.s
            s_pos := S.s_pos
            npole_eq := S.npole_eq
            pole_le := S.pole_le
            native := fun l => by
              obtain ⟨g, h1, h2, hz, hs⟩ := S.native l
              exact ⟨g, h1, h2, Or.inl hz, hs⟩
            deep := hdeep
            background := hbg
            screen := hscr
            exterior_price := S.exterior_price
            retainF := S.retainF
            extent := hext
            cells := S.cells
            components := S.components
            comp_small := S.comp_small
            clearance := S.clearance
            seed := fun n i => (T.k n S.a)⁻¹ • Sel.sel.x n (Fin.cast e i)
            seedSet := seedN
            seed_meas := fun n i => FinalAux.measurableSet_unscale 0 (hseedU_meas n _)
            seed_disjoint := fun n i i' hii =>
              (FinalAux.seedSet_disjoint Sel2 n (fun h => hii (Fin.cast_injective e h))).preimage
                (fun y => T.k n S.a • (y - 0))
            seed_in_Ω := fun n i y hy => by
              have h := FinalAux.seedSet_subset_Ω Sel2 n _ hy
              rw [← hunΩ n]; exact h
            seed_radius := fun ε hε => by
              filter_upwards [FinalAux.seed_radius Sel2 T.γ_pos hflatU hε] with n hn i y hy
              have h := hn (Fin.cast e i) hy
              rw [mem_closedBall, dist_eq_norm] at h ⊢
              have : y - (T.k n S.a)⁻¹ • Sel.sel.x n (Fin.cast e i) =
                  (T.k n S.a)⁻¹ • (T.k n S.a • (y - 0) - Sel.sel.x n (Fin.cast e i)) := by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ (hk n).ne', one_smul, sub_zero]
              rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hk n)), inv_mul_eq_div]
              exact div_le_div_of_nonneg_right h (hk n).le
            seed_mass := fun i => (FinalAux.seed_mass Sel2 hΩ'' (Fin.cast e i)).congr fun n => by
              rw [show V'' n = rescale (T.k n S.a) 0 (T.V n) from rfl,
                FinalAux.mass_rescale (hk n) 0 (T.V n) (hseedU_meas n _)
                  (FinalAux.measurableSet_unscale 0 (hseedU_meas n _))]
            seed_hs := ⟨fun n i => FinalAux.seedRadius Sel2 n (Fin.cast e i) / T.k n S.a,
              ⟨3 / 2, fun n i => by
                rw [mul_div_cancel₀ _ (hk n).ne']; exact FinalAux.seedRadius_ge Sel2 T.γ_pos n _⟩,
              fun i δ hδ => by
                filter_upwards [FinalAux.seed_hs Sel2 T.γ_pos hflatU hV''m hΩ'' (Fin.cast e i) hδ]
                  with n hn u hu
                have h := hn (u / T.k n S.a) (div_pos hu (hk n))
                rw [show V'' n = rescale (T.k n S.a) 0 (T.V n) from rfl,
                  Cells.indicator_rescale (hk n), FinalAux.hsInt_rescale (hk n) 0
                    (W := (Cells.unscaleSet (T.k n S.a) 0 (seedU n (Fin.cast e i))).indicator (T.V n))
                    ((T.opt n).admissible.1.indicator
                      (FinalAux.measurableSet_unscale 0 (hseedU_meas n _))),
                  div_mul_cancel₀ _ (hk n).ne'] at h
                exact h⟩
            seed_residual := fun ε hε => by
              filter_upwards [(tendsto_order.1 hres).2 ε hε] with n hn
              have hAm : MeasurableSet (Ω'' n \ ⋃ c, seedU n c) :=
                (hΩ'' n).diff (MeasurableSet.iUnion fun c => hseedU_meas n c)
              have h := FinalAux.price_rescale_set (T.γ_pos n) (hk n) 0 (V := T.V n)
                (T.opt n).admissible.2.1 hAm
              rw [hunres] at h
              have hkr : 0 < T.k n S.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos (hk n) _
              have e2 : price (T.γ n) (T.V n) (S.Ω n \ ⋃ i, seedN n i) =
                  T.k n S.a ^ Exps.r (T.γ n) * price (T.γ n) (V'' n) (Ω'' n \ ⋃ c, seedU n c) := by
                rw [show V'' n = rescale (T.k n S.a) 0 (T.V n) from rfl, h, ← mul_assoc,
                  ← Real.rpow_add (hk n), add_neg_cancel, Real.rpow_zero, one_mul]
              rw [e2, mul_comm ε]
              exact mul_le_mul_of_nonneg_left hn.le hkr.le
            seed_sep := hsep
            pole_alt := fun l => Or.inl (S.deep l) }, rfl⟩

/-- The last group: split at the last strict gap. -/
theorem stage_final_of (hP : PositiveGapStep j) (hj : 2 ≤ j) : StageFinal j := by
  intro T S hz
  classical
  by_cases h : ∃ m, S.a ≤ m ∧ m < j ∧ T.StrictGap m
  · set Pm : ℕ → Prop := fun m => S.a ≤ m ∧ T.StrictGap m
    obtain ⟨m₀, hm₀a, hm₀j, hm₀s⟩ := h
    set m := Nat.findGreatest Pm (j - 1)
    have hm : Pm m := Nat.findGreatest_spec (P := Pm) (by omega) ⟨hm₀a, hm₀s⟩
    have hmj : m ≤ j - 1 := Nat.findGreatest_le _
    have hmax : ∀ m', m < m' → m' < j → ¬ T.StrictGap m' := fun m' h1 h2 h3 =>
      Nat.findGreatest_is_greatest (P := Pm) h1 (by omega) ⟨by omega, h3⟩
    obtain ⟨P, -⟩ := hP S m hm.1 (by omega) hz hm.2 hmax
    exact final_of_preFinal hj P
  · push Not at h
    obtain ⟨P, -⟩ := preFinal_of_flat hj S hz fun b h1 h2 => h b h1 h2
    exact final_of_preFinal hj P

theorem stage_final (hj : 2 ≤ j) : StageFinal j :=
  stage_final_of (positive_gap_step hj) hj

end LTFixedRank
