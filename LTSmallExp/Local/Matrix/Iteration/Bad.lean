import LTSmallExp.Local.Matrix.Iteration.Traces
import LTSmallExp.Local.Matrix.Iteration.Asymp
import LTSmallExp.Local.Matrix.Pairs

/-!
# Bad sites (paper, lines 739–741)

Plan: `docs/blueprint/local-iteration.md` §4.

* `card_bad_le`: for `1 ≤ R ≤ e^T`, `J(2R)` has at most `C (1 + D(4R)) + C T³ e^{60A} P(4R)` sites
  which are not good. Sites with `σ_i < -3T` are counted by `card_lowMarks_le`; sites with
  `σ_i ≥ -3T`, `v_i = p_i D_i < 30A` and `D_i ≤ R` have their nearest neighbour in `J(4R)`, and
  (pairs) (`pairs_main`) with `e^{-2v_i} ≥ e^{-60A}` counts them; sites with `D_i > R` are
  `R`-separated in a disk of radius `2R`, so there are at most `25` of them.
* `neg_extraErr_le_card_bad`, `neg_extraErr_le_of_card_bad`, `neg_extraErr_le`: their cost in
  (extra) is `-E_J ≤ e^{-F₀/2} #bad ≤ o(1) (1 + Q_R)` for `J ⊆ J(2R)`.
-/

open Filter Topology

open LTFixedRank.Exps (r)

noncomputable section

namespace LTSmallExp.Local

variable {m : ℕ}

open Classical in
/-- **Bad sites** (lines 739–741): for `1 ≤ R ≤ e^T`, at most `C (1 + D(4R)) + C T³ e^{60A} P(4R)`
sites of `J(2R)` are not good. -/
theorem card_bad_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ ν : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R : ℝ), 1 ≤ R → R ≤ Real.exp (Scales.T g) →
          (((sitesNear x c (2 * R)).filter fun i => ¬ IsGood g b Z x i).card : ℝ) ≤
            C * (1 + staticNeg g b Z x (sitesNear x c (4 * R))) +
              C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) *
                excessInt g b Z x (sitesNear x c (4 * R)) := by
  intro b csep hb hcsep
  obtain ⟨C₁, hC₁, hlow⟩ := card_lowMarks_le b csep hb hcsep
  obtain ⟨Cp, hCp, hpairs⟩ := pairs_main
  set K : ℝ := 2 * 961 * 21 with hK
  refine ⟨max (C₁ + 25) (K * Cp), lt_max_of_lt_left (by linarith), fun ν => ?_⟩
  filter_upwards [hlow ν, Scales.tendsto_T.eventually_ge_atTop 1,
    eventually_g_mul_T_pow_le (k := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 20),
    self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hlowg hT1 hgT (hg : 0 < g) hg1 n Cs lam ε Z m x H c R hR1 hR
  set T := Scales.T g with hT
  set A := Scales.A g with hA
  set J2 := sitesNear x c (2 * R) with hJ2
  set J4 := sitesNear x c (4 * R) with hJ4
  set D := staticNeg g b Z x J4 with hD
  set P := excessInt g b Z x J4 with hP
  have hD0 : 0 ≤ D := staticNeg_nonneg _ _ _ _ _
  have hP0 : 0 ≤ P := excessInt_nonneg _ _ _ _ _
  have hA0 : 0 < A := Scales.A_pos hg
  have hAT : A ≤ T := A_le_T hg hg1.2.le
  have hx := H.sites_injective hcsep
  have hJ24 : J2 ⊆ J4 := sitesNear_mono x c (by linarith)
  have hmemJ2 : ∀ i ∈ J2, dist (x i) c ≤ 2 * R := fun i hi => by
    simpa [hJ2, sitesNear] using hi
  have hnear : ∀ i ∈ J2, ∀ j, dist (x i) (x j) ≤ 2 * R → j ∈ J4 := by
    intro i hi j hij
    have h1 := hmemJ2 i hi
    have h2 := dist_triangle (x j) (x i) c
    rw [dist_comm (x j) (x i)] at h2
    simp only [hJ4, sitesNear, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  -- low marks, near pairs, isolated sites
  set B1 := J2.filter fun i => markAt g b Z x i < -(3 * T) with hB1
  set B2 := J2.filter fun i => -(3 * T) ≤ markAt g b Z x i ∧
      (∃ j, j ≠ i ∧ poleAt g b Z x i * dist (x i) (x j) < 30 * A) ∧
        ∃ j, j ≠ i ∧ dist (x i) (x j) ≤ R with hB2
  set B3 := J2.filter fun i => ∀ j, j ≠ i → R < dist (x i) (x j) with hB3
  have hsub : J2.filter (fun i => ¬ IsGood g b Z x i) ⊆ B1 ∪ B2 ∪ B3 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiJ, hbad⟩ := hi
    unfold IsGood at hbad
    rw [Finset.mem_union, Finset.mem_union, hB1, hB2, hB3, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : markAt g b Z x i < -(3 * T)
    · exact Or.inl (Or.inl ⟨hiJ, h1⟩)
    have h1' : -(3 * T) ≤ markAt g b Z x i := le_of_not_gt h1
    have h2 : ∃ j, j ≠ i ∧ poleAt g b Z x i * dist (x i) (x j) < 30 * A := by
      by_contra hcon
      push Not at hcon
      exact hbad ⟨h1', hcon⟩
    by_cases h3 : ∀ j, j ≠ i → R < dist (x i) (x j)
    · exact Or.inr ⟨hiJ, h3⟩
    push Not at h3
    exact Or.inl (Or.inr ⟨hiJ, h1', h2, h3⟩)
  have hB1c : (B1.card : ℝ) ≤ C₁ * (1 + D) := by
    refine le_trans ?_ (hlowg n Cs lam ε Z m x H c R hR1 hR)
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
    rw [hB1, Finset.mem_filter] at hi
    exact Finset.mem_filter.2 ⟨hJ24 hi.1, hi.2⟩
  have hB3c : (B3.card : ℝ) ≤ 25 := by
    have h := Selection.card_le_of_separated B3 x c (R := 2 * R) (ρ := R) (by linarith)
      (fun i hi => hmemJ2 i (by rw [hB3, Finset.mem_filter] at hi; exact hi.1))
      (fun i hi j _ hij => by
        rw [hB3, Finset.mem_filter] at hi
        exact (hi.2 j (Ne.symm hij)).le)
    have h4 : 2 * (2 * R) / R = 4 := by rw [div_eq_iff (by linarith)]; ring
    rw [h4] at h
    norm_num at h
    exact_mod_cast h
  have hB2c : (B2.card : ℝ) ≤ K * Cp * T ^ 3 * Real.exp (60 * A) * P := by
    rcases B2.eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    rw [hB2, Finset.mem_filter] at hi₀
    obtain ⟨hi₀J, -, -, j₀, hj₀ne, hj₀R⟩ := hi₀
    have hi₀4 : i₀ ∈ J4 := hJ24 hi₀J
    have hj₀4 : j₀ ∈ J4 := hnear i₀ hi₀J j₀ (by linarith)
    have hne : ∀ i : J4, (Finset.univ.erase i).Nonempty := by
      intro i
      by_cases h : (i : Fin m) = i₀
      · exact ⟨⟨j₀, hj₀4⟩, Finset.mem_erase.2
          ⟨fun h' => hj₀ne ((congrArg Subtype.val h').trans h), Finset.mem_univ _⟩⟩
      · exact ⟨⟨i₀, hi₀4⟩, Finset.mem_erase.2
          ⟨fun h' => h (congrArg Subtype.val h').symm, Finset.mem_univ _⟩⟩
    choose nn hnn hnnmin using fun i : J4 =>
      Finset.exists_min_image (Finset.univ.erase i) (fun j : J4 => dist (x i) (x j)) (hne i)
    set s : J4 → ℝ := fun i => max (markAt g b Z x i) (-(20 * T)) with hs
    have hxJ : Function.Injective (fun i : J4 => x i) := fun i j h => Subtype.ext (hx h)
    have key := hpairs s (fun i : J4 => x i) hxJ nn (30 * T) (r g) (-(25 * T))
      (fun i => (Finset.mem_erase.1 (hnn i)).1)
      (fun i j hji => hnnmin i j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩))
      (by positivity) (LTFixedRank.Exps.r_pos hg).le
    have hPeq : P = ∫ z in Set.Ioi (-(25 * T)), Real.exp (r g * z) *
        Trace.traceGap (30 * T) s (fun i : J4 => x i) z := rfl
    rw [← hPeq] at key
    have hterm : ∀ i ∈ B2, ∀ hi4 : i ∈ J4,
        Real.exp (-(60 * A)) / (K * T ^ 3) ≤
          Real.exp (r g * (s ⟨i, hi4⟩ - 2)) *
              Real.exp (-(2 * (Real.exp (s ⟨i, hi4⟩) * dist (x i) (x (nn ⟨i, hi4⟩))))) /
            ((1 + Real.exp (s ⟨i, hi4⟩) * dist (x i) (x (nn ⟨i, hi4⟩))) ^ 2 *
              (1 + |s ⟨i, hi4⟩ - s (nn ⟨i, hi4⟩)|)) := by
      intro i hi hi4
      rw [hB2, Finset.mem_filter] at hi
      obtain ⟨hiJ, hσ, ⟨j, hji, hj⟩, ⟨j₁, hj₁i, hj₁⟩⟩ := hi
      set i' : J4 := ⟨i, hi4⟩ with hi'
      have hp : 0 < poleAt g b Z x i := H.cores.pole_pos i
      have hsi : s i' = markAt g b Z x i := max_eq_left (by linarith)
      have hexp : Real.exp (s i') = poleAt g b Z x i := by rw [hsi]; exact Real.exp_log hp
      set d := dist (x i) (x (nn i')) with hd
      have hj₁4 : j₁ ∈ J4 := hnear i hiJ j₁ (by linarith)
      have hd₁ : d ≤ R := (hnnmin i' ⟨j₁, hj₁4⟩ (Finset.mem_erase.2
        ⟨fun h => hj₁i (congrArg Subtype.val h), Finset.mem_univ _⟩)).trans hj₁
      have hdj : d ≤ dist (x i) (x j) := by
        by_cases hj4 : j ∈ J4
        · exact hnnmin i' ⟨j, hj4⟩ (Finset.mem_erase.2
            ⟨fun h => hji (congrArg Subtype.val h), Finset.mem_univ _⟩)
        · by_contra hcon
          push Not at hcon
          exact hj4 (hnear i hiJ j (by linarith))
      have hv : poleAt g b Z x i * d < 30 * A :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdj hp.le) hj
      have hv0 : 0 ≤ poleAt g b Z x i * d := mul_nonneg hp.le dist_nonneg
      rw [hexp]
      have hN1 : 1 / 2 ≤ Real.exp (r g * (s i' - 2)) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        have hr : r g = 2 * g := rfl
        have hs3 : -(3 * T) ≤ s i' := by rw [hsi]; exact hσ
        have h1 : g * (-(3 * T) - 2) ≤ g * (s i' - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hg.le
        have h2 : g ≤ g * T := le_mul_of_one_le_right hg.le hT1
        rw [pow_one] at hgT
        rw [hr]
        linarith
      have hN2 : Real.exp (-(60 * A)) ≤ Real.exp (-(2 * (poleAt g b Z x i * d))) :=
        Real.exp_le_exp.2 (by linarith)
      have hN : 1 / 2 * Real.exp (-(60 * A)) ≤
          Real.exp (r g * (s i' - 2)) * Real.exp (-(2 * (poleAt g b Z x i * d))) :=
        mul_le_mul hN1 hN2 (Real.exp_pos _).le (Real.exp_pos _).le
      have hD1 : (1 + poleAt g b Z x i * d) ^ 2 ≤ (31 * T) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hsn0 : s (nn i') ≤ 0 := H.raisedMark_nonpos hg (nn i').1
      have hsi0 : s i' ≤ 0 := H.raisedMark_nonpos hg i
      have hsn1 : -(20 * T) ≤ s (nn i') := le_max_right _ _
      have hsi1 : -(20 * T) ≤ s i' := le_max_right _ _
      have hD2 : 1 + |s i' - s (nn i')| ≤ 21 * T := by
        have := abs_sub_le_iff.2 ⟨(by linarith : s i' - s (nn i') ≤ 20 * T),
          (by linarith : s (nn i') - s i' ≤ 20 * T)⟩
        linarith
      have hDpos : 0 < (1 + poleAt g b Z x i * d) ^ 2 * (1 + |s i' - s (nn i')|) :=
        mul_pos (pow_pos (by linarith) 2) (by positivity)
      have hDle : (1 + poleAt g b Z x i * d) ^ 2 * (1 + |s i' - s (nn i')|) ≤
          961 * 21 * T ^ 3 :=
        calc _ ≤ (31 * T) ^ 2 * (21 * T) := mul_le_mul hD1 hD2 (by positivity) (by positivity)
          _ = 961 * 21 * T ^ 3 := by ring
      calc Real.exp (-(60 * A)) / (K * T ^ 3)
          = (1 / 2 * Real.exp (-(60 * A))) / (961 * 21 * T ^ 3) := by rw [hK]; ring
        _ ≤ _ := div_le_div₀ (by positivity) hN hDpos hDle
    set B2' : Finset J4 := B2.subtype (· ∈ J4) with hB2'
    have hcardB2' : B2'.card = B2.card := by
      rw [hB2', Finset.card_subtype, Finset.filter_true_of_mem]
      intro i hi
      rw [hB2, Finset.mem_filter] at hi
      exact hJ24 hi.1
    have hB2'sub : B2' ⊆ Finset.univ.filter (fun i : J4 => -(25 * T) + 2 ≤ s i) := by
      intro i hi
      rw [hB2', Finset.mem_subtype, hB2, Finset.mem_filter] at hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have : markAt g b Z x i ≤ s i := le_max_left _ _
      linarith [hi.2.1]
    have hsum : (B2.card : ℝ) * (Real.exp (-(60 * A)) / (K * T ^ 3)) ≤ Cp * P := by
      refine le_trans ?_ key
      rw [← hcardB2', ← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hB2'sub fun i _ _ => by positivity)
      exact hterm i (Finset.mem_subtype.1 hi) i.2
    have hpos : 0 < Real.exp (-(60 * A)) / (K * T ^ 3) := by positivity
    calc (B2.card : ℝ) ≤ Cp * P / (Real.exp (-(60 * A)) / (K * T ^ 3)) :=
          (le_div_iff₀ hpos).2 hsum
      _ = K * Cp * T ^ 3 * Real.exp (60 * A) * P := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]; ring
  have hcard : ((J2.filter fun i => ¬ IsGood g b Z x i).card : ℝ) ≤
      (B1.card : ℝ) + B2.card + B3.card := by
    have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h
  have hC1 : C₁ + 25 ≤ max (C₁ + 25) (K * Cp) := le_max_left _ _
  have hC2 : K * Cp ≤ max (C₁ + 25) (K * Cp) := le_max_right _ _
  have hE : 0 ≤ T ^ 3 * Real.exp (60 * A) * P := by positivity
  have h1 : (C₁ + 25) * (1 + D) ≤ max (C₁ + 25) (K * Cp) * (1 + D) :=
    mul_le_mul_of_nonneg_right hC1 (by linarith)
  have h2 : K * Cp * (T ^ 3 * Real.exp (60 * A) * P) ≤
      max (C₁ + 25) (K * Cp) * (T ^ 3 * Real.exp (60 * A) * P) :=
    mul_le_mul_of_nonneg_right hC2 hE
  have h25 : (25 : ℝ) ≤ 25 * (1 + D) := by linarith
  linarith

open Classical in
/-- `-E_J ≤ e^{-F₀/2} #{bad sites of J}`. -/
theorem neg_extraErr_le_card_bad (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (J : Finset (Fin m)) :
    -extraErr g b Z x J ≤
      Real.exp (-(Scales.F₀ g / 2)) * ((J.filter fun i => ¬ IsGood g b Z x i).card : ℝ) := by
  rw [extraErr]
  have : 0 ≤ Real.exp (-(3 * Scales.H₀ g)) * ((J.filter (IsGood g b Z x)).card : ℝ) := by
    positivity
  linarith

open Classical in
/-- The cost of the bad sites of `J ⊆ J(2R)`, from a bound `#bad(J(2R)) ≤ X`. -/
theorem neg_extraErr_le_of_card_bad {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {c : Plane}
    {R X : ℝ} {J : Finset (Fin m)} (hJ : J ⊆ sitesNear x c (2 * R))
    (hX : (((sitesNear x c (2 * R)).filter fun i => ¬ IsGood g b Z x i).card : ℝ) ≤ X) :
    -extraErr g b Z x J ≤ Real.exp (-(Scales.F₀ g / 2)) * X := by
  refine (neg_extraErr_le_card_bad g b Z x J).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ hX
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hJ)

/-- The bound of `card_bad_le` in terms of `Q_R`:
`C (1 + D(4R)) + C T³ e^{60A} P(4R) ≤ C (1 + T⁴ e^{60A}/g) (1 + Q_R)`. -/
theorem card_bad_bound_le_iterQ {g : ℝ} (hg : 0 < g) {C : ℝ} (hC : 0 < C) (b : ℝ)
    (Z : Plane → ℝ) (x : Fin m → Plane) (c : Plane) (R : ℝ) :
    C * (1 + staticNeg g b Z x (sitesNear x c (4 * R))) +
        C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) *
          excessInt g b Z x (sitesNear x c (4 * R)) ≤
      C * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) * (1 + iterQ g b Z x c R) := by
  have hT := Scales.T_pos hg
  have hD := staticNeg_le_iterQ hg b Z x c R
  have hP := excessInt_le_iterQ hg b Z x c R
  have hQ := iterQ_nonneg hg b Z x c R
  have hE : 0 ≤ C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) := by positivity
  have h1 : C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) *
        excessInt g b Z x (sitesNear x c (4 * R)) ≤
      C * (Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) * iterQ g b Z x c R := by
    calc C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) *
          excessInt g b Z x (sitesNear x c (4 * R))
        ≤ C * Scales.T g ^ 3 * Real.exp (60 * Scales.A g) *
            (Scales.T g / g * iterQ g b Z x c R) := mul_le_mul_of_nonneg_left hP hE
      _ = C * (Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) * iterQ g b Z x c R := by
          field_simp
  have h2 : 0 ≤ C * (Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) := by positivity
  nlinarith

/-- The cost of the bad sites in (extra) (line 741): for `1 ≤ R ≤ e^T` and `J ⊆ J(2R)`,
`-E_J ≤ η (1 + Q_R)`. -/
theorem neg_extraErr_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ ν η : ℝ, 0 < η →
    ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R : ℝ) (J : Finset (Fin m)), 1 ≤ R → R ≤ Real.exp (Scales.T g) →
          J ⊆ sitesNear x c (2 * R) → -extraErr g b Z x J ≤ η * (1 + iterQ g b Z x c R) := by
  intro b csep hb hcsep ν η hη
  obtain ⟨C, hC, hbad⟩ := card_bad_le b csep hb hcsep
  have hF₀ : ∀ᶠ g in 𝓝[>] 0, Real.exp (-(Scales.F₀ g / 3)) ≤ η := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Scales.tendsto_F₀.atTop_div_const (by norm_num : (0 : ℝ) < 3))
    filter_upwards [h.eventually (ge_mem_nhds hη)] with g hg
    simpa [Function.comp] using hg
  filter_upwards [hbad ν, eventually_bad_cost_le C, hF₀, self_mem_nhdsWithin]
    with g hbad' hcost hF₀' (hg : 0 < g) n Cs lam ε Z m x H c R J hR1 hR hJ
  have hQ := iterQ_nonneg hg b Z x c R
  calc -extraErr g b Z x J
      ≤ Real.exp (-(Scales.F₀ g / 2)) *
          (C * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) * (1 + iterQ g b Z x c R)) :=
        neg_extraErr_le_of_card_bad hJ
          ((hbad' n Cs lam ε Z m x H c R hR1 hR).trans (card_bad_bound_le_iterQ hg hC b Z x c R))
    _ = Real.exp (-(Scales.F₀ g / 2)) *
          (C * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g)) *
            (1 + iterQ g b Z x c R) := by
        ring
    _ ≤ Real.exp (-(Scales.F₀ g / 3)) * (1 + iterQ g b Z x c R) :=
        mul_le_mul_of_nonneg_right hcost (by linarith)
    _ ≤ η * (1 + iterQ g b Z x c R) := mul_le_mul_of_nonneg_right hF₀' (by linarith)

end LTSmallExp.Local
