import LTSmallExp.Local.Applications.Hole.Delete

/-!
# (hole): the classes of labels in the deletion claim (paper, lines 1086–1103)

Let `Y ≤ Z` be potentials, `E` a measurable set of finite measure, `σ = √δ`, and let
`N(T) = 2(4T + 1)²/(1 - 2^{-g})` be the count of `sum_rpow_le_count` for apertures `L_i ≤ T`.

* `sum_far_le`: labels on which `Y ≤ θ` on `V_i ∩ E` lose at most `L₁ N(T) θ^p |E|` when `Y` is
  removed on `E` (labels missing the deleted cores, line 1088).
* `sum_low_le`: labels with `t_i ≤ τ` within `L_i/t_i + d` of a centre `x_j`, `j ∈ J`, whose disk
  `B(x_j, d)` has price at least `3/4`: `Σ π_i(Y) ≤ 4στ^r N(T + 1) Σ_J L₁ ∫_{B(x_j, ρ)} (Z^p - Y^p)`
  (lines 1089–1091).
* `sum_high_le`: labels with `V_i^+ ⊆ E` and `𝒫(Z 1_{V_i^+}) > 4σ t_i^r`:
  `Σ π_i(Y) ≤ N(2T + 2) L₁ ∫_E (Z^p - Y^p)`, by greedily retained disjoint balls `V_k^+`
  (lines 1092–1095).
* `sum_bracket_le`: labels with `V_i ⊆ E` on which the bracket of `Z` vanishes or `Z ≤ θ` on
  `V_i`: `Σ π_i(Y) ≤ L₁ N(T) θ^p |E| + 2 L₁ g^{-C₂} N(T) ∫_E (Z^p - Y^p)` (lines 1096–1103).
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1)
open LTFixedRank.Exps (p r p_pos)

variable {g : ℝ}

theorem count_nonneg (hg : 0 < g) (T : ℝ) : 0 ≤ 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := by
  have hq1 : (2 : ℝ) ^ (-g) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
  exact div_nonneg (by positivity) (by linarith)

/-- Labels on which `Y ≤ θ` on `V_i ∩ E` lose at most `L₁ N θ^p |E|` when `Y` is removed on
`E`. -/
theorem sum_far_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {Y : Plane → ℝ} (hY : IsPot g Y) {E : Set Plane}
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (c₀ C₂ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Finset (Fin L.m))
    (h : ∀ i ∈ S, ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → y ∈ E → Y y ≤ θ) :
    ∑ i ∈ S, (Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y -
        Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) (Eᶜ.indicator Y)) ≤
      L1 g * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) * θ ^ p g * volume.real E) := by
  calc _ ≤ ∑ i ∈ S, L1 g * ∫ y in ball (L.x i) (L.a i / L.t i),
        E.indicator (fun y => Comparison.wgt g (L.t i) (Y y) * Y y ^ p g) y :=
        Finset.sum_le_sum fun i _ => holeScore_sub_indicator_le hg hY hE c₀ C₂ (ht i) _ _
    _ = L1 g * ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i),
        E.indicator (fun y => Comparison.wgt g (L.t i) (Y y) * Y y ^ p g) y := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_setIntegral_indicator_le hg ht hsep ha hY hE hEf hθ S h) (L1_nonneg g)

/-- Low labels: `t_i ≤ τ` and `|x_i - x_j| < L_i/t_i + d` for some `j ∈ J`. If `2dτ ≤ 1`, the
disk `B(x_j, d)` lies in `V_i^+`; a positive score forces `𝒫(Y 1_{V_i^+}) < 2στ^r ≤ 1/4`, so the
missing price on `B(x_j, ρ)` is at least `1/2`, and the scores related to `j` are at most
`2στ^r N(T + 1)`. -/
theorem sum_low_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {Y Z : Plane → ℝ} (hY : IsPot g Y) (hZ : IsPot g Z)
    (hYZ : ∀ y, Y y ≤ Z y) (c₀ C₂ : ℝ) {m : ℕ} (x : Fin m → Plane) (J : Finset (Fin m))
    {d ρ τ : ℝ} (hd0 : 0 ≤ d) (hdρ : d ≤ ρ) (hτ : 0 < τ) (hdτ : 2 * d * τ ≤ 1)
    (hστ : 2 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) ≤ 1 / 4)
    (hcore : ∀ j ∈ J, 3 / 4 ≤ priceOn g Z (ball (x j) d)) (S : Finset (Fin L.m))
    (hS : ∀ i ∈ S, L.t i ≤ τ ∧ ∃ j ∈ J, dist (L.x i) (x j) < L.a i / L.t i + d) :
    ∑ i ∈ S, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y ≤
      4 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) *
          (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) *
        ∑ j ∈ J, L1 g * ∫ y in ball (x j) ρ, (Z y ^ p g - Y y ^ p g) := by
  classical
  have hN0 := count_nonneg hg (T + 1)
  have hσ0 : 0 ≤ Real.sqrt (Scales.δ c₀ g) := Real.sqrt_nonneg _
  have iYp := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hpow : ∀ y, 0 ≤ Z y ^ p g - Y y ^ p g := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) (p_pos hg).le)
  have hdt : ∀ i ∈ S, 2 * d ≤ 1 / L.t i := fun i hi => by
    rw [le_div_iff₀ (ht i)]
    have h1 := mul_le_mul_of_nonneg_left (hS i hi).1 (by linarith : (0 : ℝ) ≤ 2 * d)
    linarith
  refine sum_le_of_charge S J (fun i j => dist (L.x i) (x j) < L.a i / L.t i + d)
    (fun i _ => holeScore_nonneg _ _ _ _ _ _ _) (fun i hi => (hS i hi).2)
    (U := fun _ => 2 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) *
      (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))))
    (by positivity) (fun j _ => mul_nonneg (L1_nonneg g)
      (setIntegral_nonneg measurableSet_ball fun y _ => hpow y)) ?_ ?_
  · intro j _
    have hS' : ∀ i ∈ S.filter (fun i => dist (L.x i) (x j) < L.a i / L.t i + d),
        i ∈ S ∧ dist (L.x i) (x j) < L.a i / L.t i + d := fun i hi => Finset.mem_filter.1 hi
    have hy : ∀ i ∈ S.filter (fun i => dist (L.x i) (x j) < L.a i / L.t i + d),
        dist (x j) (L.x i) < (L.a i + 1) / L.t i := fun i hi => by
      obtain ⟨hiS, hij⟩ := hS' i hi
      have h1 := hdt i hiS
      have h2 : 0 < 1 / L.t i := by have := ht i; positivity
      rw [dist_comm, add_div]
      linarith
    have hcount := sum_rpow_le_count (S.filter fun i => dist (L.x i) (x j) < L.a i / L.t i + d)
      L.x L.t (fun i => L.a i + 1) (x j) hg hτ (fun i _ => ht i)
      (fun i hi => (hS i (hS' i hi).1).1) (fun i _ k _ hik => hsep i k hik) hy
      (fun i _ => by linarith [ha i]) (T := T + 1)
    calc ∑ i ∈ S.filter (fun i => dist (L.x i) (x j) < L.a i / L.t i + d),
          Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y
        ≤ ∑ i ∈ S.filter (fun i => dist (L.x i) (x j) < L.a i / L.t i + d),
          2 * Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g :=
          Finset.sum_le_sum fun i _ => by
            rw [mul_assoc]; exact holeScore_le_two_mul hg hY c₀ C₂ (ht i) _
      _ = 2 * Real.sqrt (Scales.δ c₀ g) *
          ∑ i ∈ S.filter (fun i => dist (L.x i) (x j) < L.a i / L.t i + d), L.t i ^ r g := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.sqrt (Scales.δ c₀ g) *
          (τ ^ r g * (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g)))) :=
          mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = _ := by ring
  · rintro j hj ⟨i, hi, hij, hpos⟩
    have hd' : 0 < Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g :=
      mul_pos (Real.sqrt_pos.2 (Scales.δ_pos c₀ g)) (Real.rpow_pos_of_pos (ht i) _)
    have h1 := priceOn_lt_of_holeScore_pos hd' hpos
    have h2 : Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g ≤ Real.sqrt (Scales.δ c₀ g) * τ ^ r g :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ht i).le (hS i hi).1
        (by simp only [LTFixedRank.Exps.r]; linarith)) hσ0
    have hsub : ball (x j) d ⊆ ball (L.x i) ((L.a i + 1) / L.t i) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have h3 := dist_triangle y (x j) (L.x i)
      rw [dist_comm (x j) (L.x i)] at h3
      have h4 := hdt i hi
      rw [add_div]
      linarith
    have hYsub : priceOn g Y (ball (x j) d) ≤
        priceOn g Y (ball (L.x i) ((L.a i + 1) / L.t i)) := by
      rw [priceOn_eq, priceOn_eq]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set iYp.integrableOn
        (Eventually.of_forall fun y => Real.rpow_nonneg (hY.nonneg y) _)
        (Eventually.of_forall hsub)) (L1_nonneg g)
    have h5 : L1 g * ∫ y in ball (x j) d, (Z y ^ p g - Y y ^ p g) ≤
        L1 g * ∫ y in ball (x j) ρ, (Z y ^ p g - Y y ^ p g) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set (iZp.sub iYp).integrableOn
        (Eventually.of_forall hpow) (Eventually.of_forall (ball_subset_ball hdρ))) (L1_nonneg g)
    have h6 : L1 g * ∫ y in ball (x j) d, (Z y ^ p g - Y y ^ p g) =
        priceOn g Z (ball (x j) d) - priceOn g Y (ball (x j) d) := by
      rw [priceOn_eq, priceOn_eq, integral_sub iZp.integrableOn iYp.integrableOn, mul_sub]
    have h7 := hcore j hj
    have hDj : 1 / 2 ≤ L1 g * ∫ y in ball (x j) ρ, (Z y ^ p g - Y y ^ p g) := by linarith
    have h8 : 0 ≤ Real.sqrt (Scales.δ c₀ g) * τ ^ r g *
        (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) := by positivity
    show 2 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) *
        (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) ≤
      4 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) * (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) *
        (L1 g * ∫ y in ball (x j) ρ, (Z y ^ p g - Y y ^ p g))
    nlinarith

/-- High labels with a large price: `V_i^+ ⊆ E` and `𝒫(Z 1_{V_i^+}) > 4σ t_i^r`. A positive
score forces `𝒫(Y 1_{V_i^+}) < 2σ t_i^r`, so the missing price on `V_i^+` exceeds `2σ t_i^r`.
Greedily retained disjoint balls `V_k^+` carry the scores of the labels whose balls meet them. -/
theorem sum_high_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha0 : ∀ i, 0 ≤ L.a i) (ha : ∀ i, L.a i ≤ T) {Y Z : Plane → ℝ} (hY : IsPot g Y)
    (hZ : IsPot g Z) (hYZ : ∀ y, Y y ≤ Z y) (c₀ C₂ : ℝ) {E : Set Plane} (S : Finset (Fin L.m))
    (hS : ∀ i ∈ S, ball (L.x i) ((L.a i + 1) / L.t i) ⊆ E ∧
      4 * (Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g) <
        priceOn g Z (ball (L.x i) ((L.a i + 1) / L.t i))) :
    ∑ i ∈ S, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y ≤
      2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g)) *
        (L1 g * ∫ y in E, (Z y ^ p g - Y y ^ p g)) := by
  classical
  have hN0 := count_nonneg hg (2 * T + 2)
  have iYp := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hpow : ∀ y, 0 ≤ Z y ^ p g - Y y ^ p g := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) (p_pos hg).le)
  set S' := S.filter fun i =>
    0 < Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y with hS'def
  have e1 : ∑ i ∈ S, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y =
      ∑ i ∈ S', Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y := by
    rw [hS'def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.1 h) (holeScore_nonneg _ _ _ _ _ _ _)
  have hR : ∀ i, dist (L.x i) (L.x i) < (L.a i + 1) / L.t i + (L.a i + 1) / L.t i := fun i => by
    rw [dist_self]
    have := ha0 i; have := ht i
    positivity
  have hRs : ∀ i k, dist (L.x i) (L.x k) < (L.a i + 1) / L.t i + (L.a k + 1) / L.t k →
      dist (L.x k) (L.x i) < (L.a k + 1) / L.t k + (L.a i + 1) / L.t i := fun i k h => by
    rw [dist_comm]; linarith
  obtain ⟨S'', hS''S', hdisj, hcov⟩ := exists_disjoint_cover L.t
    (fun i k => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i + (L.a k + 1) / L.t k) hR hRs S'
  have hmain := sum_le_of_charge S' S''
    (fun i k => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i + (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k)
    (f := fun i => Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y)
    (fun i _ => holeScore_nonneg _ _ _ _ _ _ _) hcov
    (U := fun k => 2 * (Real.sqrt (Scales.δ c₀ g) * L.t k ^ r g) *
      (2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g))))
    (D := fun k => L1 g * ∫ y in ball (L.x k) ((L.a k + 1) / L.t k), (Z y ^ p g - Y y ^ p g))
    hN0 (fun k _ => mul_nonneg (L1_nonneg g)
      (setIntegral_nonneg measurableSet_ball fun y _ => hpow y)) ?_ ?_
  · have hdisj' : (S'' : Set (Fin L.m)).PairwiseDisjoint
        fun k => ball (L.x k) ((L.a k + 1) / L.t k) := fun k hk k' hk' hkk' => by
      have h := hdisj k hk k' hk' hkk'
      push Not at h
      exact ball_disjoint_ball h
    have hsum := sum_setIntegral_le_of_disjoint S''
      (fun k => ball (L.x k) ((L.a k + 1) / L.t k)) (iZp.sub iYp) hpow
      (fun k _ => measurableSet_ball) hdisj'
      (fun k hk => (hS k (Finset.mem_filter.1 (hS''S' hk)).1).1)
    rw [e1]
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (L1_nonneg g)
  · intro k _
    have hS3 : ∀ i ∈ S'.filter (fun i => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i +
        (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k),
        dist (L.x i) (L.x k) < (L.a i + 1) / L.t i + (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k :=
      fun i hi => (Finset.mem_filter.1 hi).2
    have hy : ∀ i ∈ S'.filter (fun i => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i +
        (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k),
        dist (L.x k) (L.x i) < (L.a i + L.a k + 2) / L.t i := fun i hi => by
      obtain ⟨h1, h2⟩ := hS3 i hi
      have h3 : (L.a k + 1) / L.t k ≤ (L.a k + 1) / L.t i :=
        div_le_div_of_nonneg_left (by linarith [ha0 k]) (ht i) h2
      have e : (L.a i + L.a k + 2) / L.t i = (L.a i + 1) / L.t i + (L.a k + 1) / L.t i := by
        rw [← add_div]; ring_nf
      rw [dist_comm, e]
      linarith
    have hcount := sum_rpow_le_count (S'.filter fun i => dist (L.x i) (L.x k) <
        (L.a i + 1) / L.t i + (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k)
      L.x L.t (fun i => L.a i + L.a k + 2) (L.x k) hg (ht k) (fun i _ => ht i)
      (fun i hi => (hS3 i hi).2) (fun i _ j _ hij => hsep i j hij) hy
      (fun i _ => by linarith [ha i, ha k]) (T := 2 * T + 2)
    calc ∑ i ∈ S'.filter (fun i => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i +
          (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k),
          Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y
        ≤ ∑ i ∈ S'.filter (fun i => dist (L.x i) (L.x k) < (L.a i + 1) / L.t i +
          (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k), 2 * Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g :=
          Finset.sum_le_sum fun i _ => by
            rw [mul_assoc]; exact holeScore_le_two_mul hg hY c₀ C₂ (ht i) _
      _ = 2 * Real.sqrt (Scales.δ c₀ g) * ∑ i ∈ S'.filter (fun i => dist (L.x i) (L.x k) <
          (L.a i + 1) / L.t i + (L.a k + 1) / L.t k ∧ L.t i ≤ L.t k), L.t i ^ r g := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.sqrt (Scales.δ c₀ g) *
          (L.t k ^ r g * (2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g)))) :=
          mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = _ := by ring
  · rintro k hk -
    have hkS' := hS''S' hk
    have hkS := (Finset.mem_filter.1 hkS').1
    have hpos := (Finset.mem_filter.1 hkS').2
    have hd' : 0 < Real.sqrt (Scales.δ c₀ g) * L.t k ^ r g :=
      mul_pos (Real.sqrt_pos.2 (Scales.δ_pos c₀ g)) (Real.rpow_pos_of_pos (ht k) _)
    have h1 := priceOn_lt_of_holeScore_pos hd' hpos
    have h2 := (hS k hkS).2
    have h6 : L1 g * ∫ y in ball (L.x k) ((L.a k + 1) / L.t k), (Z y ^ p g - Y y ^ p g) =
        priceOn g Z (ball (L.x k) ((L.a k + 1) / L.t k)) -
          priceOn g Y (ball (L.x k) ((L.a k + 1) / L.t k)) := by
      rw [priceOn_eq, priceOn_eq, integral_sub iZp.integrableOn iYp.integrableOn, mul_sub]
    show 2 * (Real.sqrt (Scales.δ c₀ g) * L.t k ^ r g) *
        (2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g))) ≤
      2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g)) *
        (L1 g * ∫ y in ball (L.x k) ((L.a k + 1) / L.t k), (Z y ^ p g - Y y ^ p g))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hN0

/-- Labels with `V_i ⊆ E` on which either the bracket of `Z` vanishes or `Z ≤ θ` on `V_i`:
replacing `Y` by `Z` in the bracket costs `L₁ g^{-C₂} ∫_{V_i} (w_i(Z) + w_i(Y))(Z^p - Y^p)`. -/
theorem sum_bracket_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {Y Z : Plane → ℝ} (hY : IsPot g Y) (hZ : IsPot g Z)
    (hYZ : ∀ y, Y y ≤ Z y) (c₀ C₂ : ℝ) {E : Set Plane} (hE : MeasurableSet E)
    (hEf : volume E ≠ ⊤) {θ : ℝ} (hθ : 0 ≤ θ) (S : Finset (Fin L.m))
    (hS : ∀ i ∈ S, ball (L.x i) (L.a i / L.t i) ⊆ E ∧ Scales.K g / L.t i ≤ L.a i / L.t i ∧
      ((∫ y in ball (L.x i) (L.a i / L.t i), Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) ≤
          g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g ∨
        ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ θ)) :
    ∑ i ∈ S, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y ≤
      L1 g * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) * θ ^ p g * volume.real E) +
        L1 g * (g ^ (-C₂) * (2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) *
          ∫ y in E, (Z y ^ p g - Y y ^ p g))) := by
  classical
  have hφ0 : ∀ i y, 0 ≤ Comparison.wgt g (L.t i) (Z y) * Z y ^ p g := fun i y =>
    mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hZ.nonneg y) _)
  have h2 : ∑ i ∈ S, max 0 ((∫ y in ball (L.x i) (L.a i / L.t i),
        Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) -
        g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
          Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) ≤
      ∑ i ∈ S.filter (fun i => ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ θ),
        ∫ y in ball (L.x i) (L.a i / L.t i),
          E.indicator (fun y => Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) y := by
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun i => ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ θ)]
    have h3 : ∑ i ∈ S.filter (fun i => ¬ ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ θ),
        max 0 ((∫ y in ball (L.x i) (L.a i / L.t i),
          Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) -
          g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_filter.1 hi
        rcases (hS i hi'.1).2.2 with h | h
        · exact max_eq_left (by linarith)
        · exact absurd h hi'.2
    rw [h3, add_zero]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_filter.1 hi
    have hVE := (hS i hi'.1).1
    have e : ∫ y in ball (L.x i) (L.a i / L.t i),
        E.indicator (fun y => Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) y =
        ∫ y in ball (L.x i) (L.a i / L.t i), Comparison.wgt g (L.t i) (Z y) * Z y ^ p g :=
      setIntegral_congr_fun measurableSet_ball fun y hy => Set.indicator_of_mem (hVE hy) _
    rw [e]
    have hU0 : 0 ≤ g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
        Comparison.wgt g (L.t i) (Z y) * Z y ^ p g :=
      mul_nonneg (Real.rpow_nonneg hg.le _)
        (setIntegral_nonneg measurableSet_ball fun y _ => hφ0 i y)
    exact max_le (setIntegral_nonneg measurableSet_ball fun y _ => hφ0 i y) (by linarith)
  have h4 := sum_setIntegral_indicator_le hg ht hsep ha hZ hE hEf hθ
    (S.filter (fun i => ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ θ)) (fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      filter_upwards [hi'.2] with y hy hyV _ using hy hyV)
  have h5 := sum_setIntegral_diff_le hg ht hsep ha hY hZ hYZ hE S (fun i hi => (hS i hi).1)
  calc ∑ i ∈ S, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y
      ≤ ∑ i ∈ S, (L1 g * max 0 ((∫ y in ball (L.x i) (L.a i / L.t i),
          Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) -
          g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) +
        L1 g * (g ^ (-C₂) * ∫ y in ball (L.x i) (L.a i / L.t i),
          (Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y)) *
            (Z y ^ p g - Y y ^ p g))) :=
        Finset.sum_le_sum fun i hi => holeScore_le_bracket hg hY hZ hYZ c₀ C₂ (hS i hi).2.1 _
    _ = L1 g * ∑ i ∈ S, max 0 ((∫ y in ball (L.x i) (L.a i / L.t i),
          Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) -
          g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) +
        L1 g * (g ^ (-C₂) * ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i),
          (Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y)) *
            (Z y ^ p g - Y y ^ p g)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h2.trans h4) (L1_nonneg g))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hg.le _))
          (L1_nonneg g))

end LTSmallExp.Local
