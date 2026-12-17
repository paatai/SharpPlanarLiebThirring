import LTFixedRank.Cut.NextExterior.StepComponents
import LTFixedRank.Cut.NextExterior.Hcount
import LTFixedRank.Selection.FreeCounts

/-!
# The induction step of the cut construction (paper §4.3)

`stage_step` (across a zero gap) and `positive_gap_step` (at the last strict gap). Both use the
transition of `Cut/NextExterior/Transition.lean` (Prop. `cut` for the next cut, the next
exterior, its price and fields), the cells (`StepCells.lean`) and components
(`StepComponents.lean`) of the next cut, `cut_counts` for the background and `screen_of_stage`
for the exterior kernel.
-/

noncomputable section

namespace LTFixedRank


/-- Geometry of the next exterior at a valid index. -/
lemma geo_of_transGood {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ} (hbj : b < j)
    (hab : S.a ≤ b) (Sel : GroupSeeds T S b) {θ σ ν C₁ C₂ : ℝ}
    {G : SimpleGraph (Fin (S.npole + (b + 1 - S.a)))} (hν : 0 ≤ ν) {n : ℕ}
    (hn : TransGood Sel θ σ ν C₁ C₂ G n) :
    nextΩ Sel θ σ n ⊆ S.Ω n ∧
      (∀ x ∈ nextΩ Sel θ σ n, ∀ i, Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) <
        stepS Sel n i * ‖x - stepX Sel n i‖) ∧ ∀ i, T.k n b ≤ stepS Sel n i := by
  obtain ⟨hH, hcov, -, hprim, -, hT, -⟩ := hn
  have hj1 : 1 ≤ j := by omega
  have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
  have hkb := stepK_pos T hj1 n (show 1 ≤ b by have := S.one_le_a; omega) hbj.le
  refine ⟨nextΩ_subset Sel n hH hν hT hprim hcov, fun x hx i =>
    clearance_of_nextΩ Sel n hkp (stepS_pos Sel hbj hab n) hprim hx i, fun i => ?_⟩
  have h := hH.Tm_le i
  simp only [transData, Cut.unitsData] at h
  have hs := stepS_pos Sel hbj hab n i
  have := Real.exp_le_exp.2 h
  rw [Real.exp_log (div_pos hkb hkp), Real.exp_log (div_pos hs hkp)] at this
  exact (div_le_div_iff_of_pos_right hkp).1 this

namespace StepAux

open Filter Topology MeasureTheory

variable {j : ℕ} {T : OptSeq j}

lemma extPot_nonneg (S : GroupStage T) (n : ℕ) (x : Plane) : 0 ≤ (S.Ω n).indicator (T.V n) x :=
  Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x

lemma stageExterior_nonneg (S : GroupStage T) (n : ℕ) (x : Plane) :
    0 ≤ stageExterior T S n x := by
  unfold stageExterior rescale
  exact mul_nonneg (sq_nonneg _) (extPot_nonneg S n _)

lemma stageExterior_measurable (S : GroupStage T) (n : ℕ) :
    Measurable (stageExterior T S n) := by
  unfold stageExterior rescale
  exact measurable_const.mul (((T.opt n).admissible.1.indicator (S.Ω_meas n)).comp
    (measurable_const.add (measurable_const_smul _)))

lemma stageExterior_memLp (S : GroupStage T) (n : ℕ) :
    MemLp (stageExterior T S n) (ENNReal.ofReal (1 + T.γ n)) :=
  Cells.memLp_rescale (T.γ_pos n)
    (stepK_pos T (S.one_le_a.trans S.a_le_j) n S.one_le_a S.a_le_j) 0
    ((T.opt n).admissible.1.indicator (S.Ω_meas n)) (extPot_nonneg S n)
    ((T.opt n).admissible.2.2.1.indicator (S.Ω_meas n).nullMeasurableSet)

/-- The price of the stage exterior, in units of `k_a`, against the powers `a, …, j`. -/
lemma price_stageExterior_le (S : GroupStage T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (stageExterior T S n) Set.univ ≤
      ∑ i ∈ Finset.Icc S.a j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) + ε := by
  filter_upwards [S.exterior_price ε hε] with n hn
  have hj1 : 1 ≤ j := S.one_le_a.trans S.a_le_j
  have hγn := T.γ_pos n
  have hka := stepK_pos T hj1 n S.one_le_a S.a_le_j
  have hkr : 0 < T.k n S.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hka _
  have hP0 : 0 ≤ potInt (T.γ n) (T.V n) (S.Ω n) :=
    OneScaleAux.potInt_nonneg (T.opt n).admissible.2.1 _
  have hL := L1_le_L hγn hj1
  have hsum : ∑ i ∈ Finset.Icc S.a j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) =
      (∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n)) / T.k n S.a ^ Exps.r (T.γ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hai, hij⟩ := Finset.mem_Icc.1 hi
    rw [Real.div_rpow (stepK_pos T hj1 n (S.one_le_a.trans hai) hij).le hka.le]
  unfold stageExterior
  rw [Cells.price_rescale hka 0 (extPot_nonneg S n)]
  unfold price
  rw [Cells.potInt_indicator' hγn Set.univ (S.Ω_meas n), Set.univ_inter, hsum,
    Real.rpow_neg hka.le]
  have : L1 (T.γ n) * potInt (T.γ n) (T.V n) (S.Ω n) ≤
      ∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n S.a ^ Exps.r (T.γ n) :=
    (mul_le_mul_of_nonneg_right hL hP0).trans hn
  rw [inv_mul_eq_div, div_le_iff₀ hkr, add_mul, div_mul_cancel₀ _ hkr.ne']
  linarith

lemma sum_Icc_eq_sum_fin (a b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a b, f i = ∑ l : Fin (b + 1 - a), f (a + l) := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun l => f (a + l))]

/-- The inputs of `selection` for the group `a, …, b` before a zero gap at `b`. -/
theorem exists_groupSeeds (S : GroupStage T) {b : ℕ} (hab : S.a ≤ b) (hbj : b < j)
    (hz : T.ZeroGap b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1)) :
    Nonempty (GroupSeeds T S b) := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  have hka : ∀ n, 0 < T.k n S.a := fun n => stepK_pos T hj1 n ha1 S.a_le_j
  have hki : ∀ n (l : Fin (b + 1 - S.a)), 0 < T.k n (S.a + l) := fun n l =>
    stepK_pos T hj1 n (by omega) (by have := l.2; omega)
  obtain ⟨Cw, hCw⟩ := hwin
  have hc : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      c ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) := by
    refine ⟨Real.exp (-(2 * Cw)), Real.exp_pos _, ?_⟩
    filter_upwards [hCw] with n hn l
    have hγn := T.γ_pos n
    have hlo := (hn (S.a + l) (Finset.mem_Icc.2 ⟨by omega, by have := l.2; omega⟩)).1
    have h1 : Real.exp (-(Cw / T.γ n)) ≤ groupUnits T S.a n l := by
      unfold groupUnits
      rw [le_div_iff₀ (hka n)]; linarith
    calc Real.exp (-(2 * Cw)) = Real.exp (-(Cw / T.γ n)) ^ Exps.r (T.γ n) := by
          rw [← Real.exp_mul, Exps.r]; congr 1; field_simp
      _ ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) :=
          Real.rpow_le_rpow (Real.exp_pos _).le h1 (Exps.r_pos hγn).le
  have hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (stageExterior T S n) := by
    filter_upwards [hcount (1 / 2) (by norm_num)] with n hn
    refine ⟨stageExterior_measurable S n, stageExterior_nonneg S n, stageExterior_memLp S n,
      fun h0 => ?_⟩
    have := hn ⟨0, by omega⟩
    rw [Cells.bsMul_eq_zero_of_ae h0, Cells.eig_zero_op] at this
    norm_num at this
  have hprice : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (stageExterior T S n) Set.univ ≤
      ∑ l : Fin (b + 1 - S.a), groupUnits T S.a n l ^ Exps.r (T.γ n) + ε := by
    intro ε hε
    have hδ : 0 < ε / (2 * (j + 1)) := by positivity
    have htail : ∀ᶠ n in (𝔘 : Filter ℕ),
        (T.k n (b + 1) / T.k n b) ^ Exps.r (T.γ n) ≤ ε / (2 * (j + 1)) := by
      have hlim : Tendsto (fun n => Real.exp (-(2 * (T.γ n * Real.log (T.k n b / T.k n (b + 1))))))
          (𝔘 : Filter ℕ) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop two_pos (deep_new (by omega) hbj hz)))
      filter_upwards [(tendsto_order.1 hlim).2 _ hδ] with n hn
      have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
      have hkb1 := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
      refine le_of_eq_of_le ?_ hn.le
      rw [Exps.r, Real.rpow_def_of_pos (div_pos hkb1 hkb), Real.log_div hkb1.ne' hkb.ne',
        Real.log_div hkb.ne' hkb1.ne']
      ring_nf
    filter_upwards [price_stageExterior_le S (half_pos hε), htail] with n hn ht
    have hsplit : ∑ i ∈ Finset.Icc S.a j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) =
        ∑ i ∈ Finset.Icc S.a b, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) +
          ∑ i ∈ Finset.Ioc b j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) := by
      rw [← Finset.sum_union]
      · congr 1
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      · rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
    have hγn := T.γ_pos n
    have hterm : ∀ i ∈ Finset.Ioc b j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) ≤
        ε / (2 * (j + 1)) := by
      intro i hi
      obtain ⟨hbi, hij⟩ := Finset.mem_Ioc.1 hi
      have hk := stepK_pos T hj1 n (show 1 ≤ i by omega) hij
      refine le_trans (Real.rpow_le_rpow (div_pos hk (hka n)).le ?_ (Exps.r_pos hγn).le) ht
      calc T.k n i / T.k n S.a ≤ T.k n (b + 1) / T.k n S.a :=
            div_le_div_of_nonneg_right (stepK_antitone T n (by omega) hbi) (hka n).le
        _ ≤ T.k n (b + 1) / T.k n b :=
            div_le_div_of_nonneg_left (stepK_pos T hj1 n (by omega) hbj).le hkb
              (stepK_antitone T n ha1 hab)
    have htail' : ∑ i ∈ Finset.Ioc b j, (T.k n i / T.k n S.a) ^ Exps.r (T.γ n) ≤ ε / 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [Nat.card_Ioc, nsmul_eq_mul]
      have hcard : ((j - b : ℕ) : ℝ) ≤ j + 1 := by
        have : ((j - b : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j b
        linarith
      calc ((j - b : ℕ) : ℝ) * (ε / (2 * (j + 1))) ≤ (j + 1) * (ε / (2 * (j + 1))) :=
            mul_le_mul_of_nonneg_right hcard hδ.le
        _ = ε / 2 := by field_simp
    rw [hsplit, sum_Icc_eq_sum_fin] at hn
    simp only [groupUnits]
    linarith
  obtain ⟨Sel⟩ := selection T.γ T.γ_pos T.γ_lim (b + 1 - S.a) (groupUnits T S.a)
    (fun n l => ⟨div_pos (hki n l) (hka n), (div_le_one (hka n)).2
      (stepK_antitone T n ha1 (by omega))⟩)
    (fun n l l' h => div_le_div_of_nonneg_right (stepK_antitone T n (by omega)
      (by have : (l : ℕ) ≤ l' := h; omega)) (hka n).le)
    hc (stageExterior T S) hY hprice hcount
  exact ⟨⟨Sel⟩⟩

end StepAux

open Filter Topology in
theorem stage_step {j : ℕ} (hj : 2 ≤ j) : StageStep j := by
  intro T S b hab hbj hz hmin
  have ha1 := S.one_le_a
  have hb1 : 1 ≤ b := le_trans ha1 hab
  have hwin := window_of_no_zeroGap hj ha1 hbj.le hmin
  have hcount := hcount_of_free_counts S b hab hbj.le (free_counts hj S b hab hbj.le hwin)
  obtain ⟨Sel⟩ := StepAux.exists_groupSeeds S hab hbj hz hwin hcount
  have F := group_fields hj S b hab hbj.le (fun _ => hz) hmin hcount Sel
  have hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      c ≤ T.γ n * Real.log (T.k n b / T.k n (b + 1)) :=
    ⟨1, one_pos, (deep_new hb1 hbj hz).eventually_ge_atTop 1⟩
  obtain ⟨θ, hθ1, hθ2, c, c₁, C₂, h⟩ := transition_cutSeqHyp hj S hab hbj Sel F hwin hgap
  set σ₀ : ℝ := 1 / (64 * j * ((S.npole + (b + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2) with hσ₀
  obtain ⟨G, hP⟩ := exists_transGood Sel h
  obtain ⟨Pc, hPc, hPcX⟩ := step_cells hj S hab hbj Sel F hwin h G hP
  obtain ⟨Cc, hext, hdisc, hdeep, hsmall, hsep, hslow, hpolein, hinner, hcnt⟩ :=
    step_components hj S hab hbj Sel F hwin h G hP Pc hPc
  have hnp : S.npole + (b + 1 - S.a) = b := by have := S.npole_eq; omega
  have hbg : ∀ Cw : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((stepΩ Sel θ σ₀ (TransGood Sel θ σ₀ (1 / (32 * j)) j C₂ G) n)ᶜ.indicator (T.V n))
          (S.npole + (b + 1 - S.a) + 1) = 0 ∧
        ∀ u ∈ groupWindow (T.γ n) (T.k n (b + 1)) Cw, ENNReal.ofReal (4 * u ^ 2) ≤
          kSq ((stepΩ Sel θ σ₀ (TransGood Sel θ σ₀ (1 / (32 * j)) j C₂ G) n)ᶜ.indicator (T.V n))
            (S.npole + (b + 1 - S.a)) := by
    intro Cw
    filter_upwards [hcnt, (deep_new hb1 hbj hz).eventually_ge_atTop (Cw + Real.log 3),
      eventually_γ_le_one T] with n hn hl hγ1
    refine ⟨hn.1, fun u hu => le_trans (ENNReal.ofReal_le_ofReal ?_) hn.2⟩
    have hγ := T.γ_pos n
    have hkb := stepK_pos T (by omega) n hb1 hbj.le
    have hk1 := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) hbj
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1 : Cw / T.γ n + Real.log 3 ≤ Real.log (T.k n b / T.k n (b + 1)) := by
      rw [div_add' _ _ _ hγ.ne', div_le_iff₀ hγ]; nlinarith
    have h2 : Real.exp (Cw / T.γ n) * 3 ≤ T.k n b / T.k n (b + 1) := by
      have := Real.exp_le_exp.2 h1
      rwa [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (div_pos hkb hk1)] at this
    rw [le_div_iff₀ hk1] at h2
    have hu0 : 0 < u := lt_of_lt_of_le (mul_pos hk1 (Real.exp_pos _)) hu.1
    have hu3 : 3 * u ≤ T.k n b := by nlinarith [hu.2]
    nlinarith
  refine ⟨{ a := b + 1
            one_le_a := by omega
            a_le_j := hbj
            prev_gap := Or.inr (by simpa using hz)
            Ω := stepΩ Sel θ σ₀ (TransGood Sel θ σ₀ (1 / (32 * j)) j C₂ G)
            Ω_meas := measurableSet_stepΩ Sel θ σ₀ _
            Ω_compl_bdd := ?_
            npole := S.npole + (b + 1 - S.a)
            npole_eq := by have := S.npole_eq; omega
            pole_le := ?_
            native := ?_
            X := stepX Sel
            s := stepS Sel
            s_pos := fun n l => stepS_pos Sel hbj hab n l
            deep := ?_
            background := ?_
            screen := ?_
            exterior_price := ?_
            retainF := ?_
            extent := ?_
            cells := Pc
            components := Cc
            comp_small := hsmall
            clearance := ?_ }, rfl⟩
  · intro n
    by_cases hn : TransGood Sel θ σ₀ (1 / (32 * j)) j C₂ G n
    · rw [stepΩ_of_good Sel θ σ₀ hn]
      exact nextΩ_compl_bdd Sel θ σ₀ n (stepK_pos T (by omega) n (by omega) hbj)
    · rw [stepΩ_of_bad Sel θ σ₀ hn, Set.compl_univ]
      exact Bornology.isBounded_empty
  · intro n l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa [stepS] using S.pole_le n l
    · have hl : (l : ℕ) + S.a < b + 1 := Nat.add_lt_of_lt_sub l.2
      have := S.npole_eq
      simp only [stepS, Fin.append_right, Fin.coe_natAdd]
      exact stepK_antitone T n (by omega) (by omega)
  · intro l
    have := S.npole_eq
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · obtain ⟨g, h1, h2, h3, h4⟩ := S.native l
      exact ⟨g, by simpa using h1, by omega, h3, fun n => by simp [stepS, h4]⟩
    · have hl := l.2
      exact ⟨b, by simp; omega, by omega, hz, fun n => by simp [stepS]⟩
  · intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa [stepS] using deep_old S hab hbj l
    · simpa [stepS] using deep_new hb1 hbj hz
  · -- background
    intro Cw
    filter_upwards [hbg Cw] with n hn
    rw [hnp] at hn
    exact ⟨hn.1, fun u hu _ => by rw [Nat.add_sub_cancel]; exact hn.2 u hu⟩
  · -- screen
    obtain ⟨cs, Cs, hcs, hW⟩ := screen_of_stage Pc Cc (measurableSet_stepΩ Sel θ σ₀ _) hext
      (fun n => by
        obtain ⟨c, C, hc, hC⟩ := optimizer_bounded_decay (T.γ_pos n) (by omega) (T.opt n)
        refine ⟨max C 0, hC.mono fun x hx => hx.trans ?_⟩
        rcases le_total 0 C with h | h
        · exact (mul_le_of_le_one_right h (Real.exp_le_one_iff.2
            (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg x))))).trans (le_max_left _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le).trans (le_max_right _ _))
      (fun n => T.k n (b + 1)) (fun n => stepK_pos T (by omega) n (by omega) hbj)
      hdeep hsmall hsep hpolein hinner
    refine ⟨cs, Cs, hcs, fun Cw => hW (fun n => groupWindow (T.γ n) (T.k n (b + 1)) Cw)
      (fun n u hu => lt_of_lt_of_le
        (mul_pos (stepK_pos T (by omega) n (by omega) hbj) (Real.exp_pos _)) hu.1)
      (fun ε hε => ?_) ((hbg Cw).mono fun n hn u hu => ⟨hn.1, fun _ => hn.2 u hu⟩)⟩
    filter_upwards [hP, (deep_new hb1 hbj hz).eventually_ge_atTop (|Cw| / ε)] with n hn hd u hu i
    have hγ := T.γ_pos n
    have hkb := stepK_pos T (by omega) n hb1 hbj.le
    have hk1 := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) hbj
    obtain ⟨l, -, hl⟩ := hslow n i
    have hsl : T.k n b ≤ Cc.sC n i :=
      hl ▸ (geo_of_transGood hbj hab Sel (div_nonneg zero_le_one (by positivity)) hn).2.2 l
    have hu0 : 0 < u := lt_of_lt_of_le (mul_pos hk1 (Real.exp_pos _)) hu.1
    have hlo : -(Cw / T.γ n) ≤ Real.log (u / T.k n (b + 1)) := by
      rw [Real.le_log_iff_exp_le (div_pos hu0 hk1), le_div_iff₀ hk1]; linarith [hu.1]
    have hhi : Real.log (u / T.k n (b + 1)) ≤ Cw / T.γ n := by
      rw [Real.log_le_iff_le_exp (div_pos hu0 hk1), div_le_iff₀ hk1]; linarith [hu.2]
    have hCw : Cw / T.γ n ≤ |Cw| / T.γ n := div_le_div_of_nonneg_right (le_abs_self _) hγ.le
    have hCw' : -Cw / T.γ n ≤ |Cw| / T.γ n := div_le_div_of_nonneg_right (neg_le_abs _) hγ.le
    have habs : |Real.log (u / T.k n (b + 1))| ≤ |Cw| / T.γ n := by
      rw [abs_le, neg_div] at *; constructor <;> linarith
    have hmono : Real.log (T.k n b / T.k n (b + 1)) ≤ Real.log (Cc.sC n i / T.k n (b + 1)) :=
      Real.log_le_log (div_pos hkb hk1) (div_le_div_of_nonneg_right hsl hk1.le)
    have hd' : |Cw| / T.γ n ≤ ε * Real.log (T.k n b / T.k n (b + 1)) := by
      rw [div_le_iff₀ hε] at hd; rw [div_le_iff₀ hγ]; linarith
    exact habs.trans (hd'.trans (mul_le_mul_of_nonneg_left hmono hε.le))
  · -- exterior price
    intro ε hε
    have hgeo : ∀ᶠ n in (𝔘 : Filter ℕ), nextΩ Sel θ σ₀ n ⊆ S.Ω n ∧
        (∀ x ∈ nextΩ Sel θ σ₀ n, ∀ i, Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) <
          stepS Sel n i * ‖x - stepX Sel n i‖) ∧ ∀ i, T.k n b ≤ stepS Sel n i := by
      filter_upwards [hP] with n hn
      exact geo_of_transGood hbj hab Sel (div_nonneg zero_le_one (by positivity)) hn
    have hθ0 : 0 < θ := by
      have ha1' : (1 : ℝ) ≤ S.a := by exact_mod_cast ha1
      have : (0 : ℝ) ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
      linarith
    filter_upwards [exterior_price_next hj S hab hbj Sel F hθ0 hgap hgeo ε hε, hP] with n hn hgn
    rw [stepΩ_of_good Sel θ σ₀ hgn]
    exact hn
  · -- retainF
    have hsub : ∀ᶠ n in (𝔘 : Filter ℕ), stepΩ Sel θ σ₀ (TransGood Sel θ σ₀ (1 / (32 * j)) j C₂ G) n ⊆
        S.Ω n := by
      filter_upwards [hP] with n hn
      rw [stepΩ_of_good Sel θ σ₀ hn]
      exact (geo_of_transGood hbj hab Sel (div_nonneg zero_le_one (by positivity)) hn).1
    exact retainF_next hj S hab hbj Sel F hwin hsub
  · -- extent
    have hθ0 : 0 < θ := by
      have ha1' : (1 : ℝ) ≤ S.a := by exact_mod_cast ha1
      have : (0 : ℝ) ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
      linarith
    refine ⟨θ, hθ0, ?_, ?_, ?_⟩
    · have hab' : (S.a : ℝ) ≤ b := by exact_mod_cast hab
      have : 2 * (S.a : ℝ) / (16 * j) ≤ 2 * (((b + 1 : ℕ) : ℝ) - 1) / (16 * j) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast; linarith
      linarith
    · filter_upwards [hP] with n hn
      rw [stepΩ_of_good Sel θ σ₀ hn]
      exact extent_of_nextΩ Sel n (stepK_pos T (by omega) n (by omega) hbj)
        (stepS_pos Sel hbj hab n)
    · exact hPcX
  · -- clearance
    have hθ0 : 0 < θ := by
      have ha1' : (1 : ℝ) ≤ S.a := by exact_mod_cast ha1
      have : (0 : ℝ) ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
      linarith
    refine ⟨θ, hθ0, ?_⟩
    filter_upwards [hP] with n hn l x hx
    rw [stepΩ_of_good Sel θ σ₀ hn] at hx
    exact ((geo_of_transGood hbj hab Sel (div_nonneg zero_le_one (by positivity)) hn).2.1 x hx l).le

end LTFixedRank
