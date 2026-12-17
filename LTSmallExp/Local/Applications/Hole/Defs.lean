import LTSmallExp.Comparison.Setup

/-!
# The discount around empty disks: lists, scores and the functional `Π` (paper, lines 1059–1070)

* `HoleList`: a finite list of sites `x_i`, scales `t_i` and apertures `L_i`, indexed by `Fin m`.
  `HoleList.Valid g c`: `t_i > 0`, `max(t_i, t_j) |x_i - x_j| ≥ 1` for `i ≠ j`, and
  `cJ ≤ L_i ≤ T₀` (lines 1060–1062). `HoleList.dil k` is the list moved by `y ↦ k y`, joint
  with `X ↦ rescale k 0 X`: `x_i ↦ k x_i`, `t_i ↦ t_i / k`, apertures unchanged.
* `holeCutoff s = min(1, max(0, 2 - s))`: nonincreasing, `1` on `[0, 1]`, between `0` and `1`
  (the cutoff `χ` of line 1066).
* `holeScoreSum g c₀ C₂ L Y = Σ_i π_i(Y)` with the scores `π_i = holeScore` of lines 1067–1069,
  and `holePi g c₀ C₁ C₂ L B = Π(B) = sup_{0 ≤ Y ≤ B} (Σ_i π_i(Y) - g^{-C₁} 𝒟(B, Y))` (line
  1070), the supremum over potentials `Y ≤ B`.
* Since `π_i(Y) ≤ 𝒫(Y)`, the supremum is finite for a potential `B`: `le_holePi` (every
  competitor is below `Π(B)`), `holePi_le` (`Π(B) ≤ m 𝒫(B)`), `holePi_nonneg`, `holePi_zero`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos)

/-- A finite list of sites `x_i`, scales `t_i` and apertures `L_i = a_i`. -/
structure HoleList where
  m : ℕ
  x : Fin m → Plane
  t : Fin m → ℝ
  a : Fin m → ℝ

namespace HoleList

/-- The hypotheses of (hole) on the list (paper, lines 1060–1062). -/
structure Valid (g c : ℝ) (L : HoleList) : Prop where
  t_pos : ∀ i, 0 < L.t i
  sep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)
  aper_ge : ∀ i, c * Scales.J g ≤ L.a i
  aper_le : ∀ i, L.a i ≤ Scales.T₀ g

/-- The list moved by `y ↦ k y`: `x_i ↦ k x_i`, `t_i ↦ t_i / k`. -/
def dil (k : ℝ) (L : HoleList) : HoleList where
  m := L.m
  x i := k • L.x i
  t i := L.t i / k
  a := L.a

theorem Valid.dil {g c k : ℝ} {L : HoleList} (h : L.Valid g c) (hk : 0 < k) :
    (L.dil k).Valid g c where
  t_pos i := div_pos (h.t_pos i) hk
  sep i j hij := by
    have h1 := h.sep i j hij
    change 1 ≤ max (L.t i / k) (L.t j / k) * dist (k • L.x i) (k • L.x j)
    rw [dist_smul₀, Real.norm_of_nonneg hk.le, max_div_div_right hk.le]
    calc (1 : ℝ) ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j) := h1
      _ = max (L.t i) (L.t j) / k * (k * dist (L.x i) (L.x j)) := by field_simp
  aper_ge := h.aper_ge
  aper_le := h.aper_le

end HoleList

/-! ### The cutoff -/

/-- The cutoff `χ(s) = min(1, max(0, 2 - s))`. -/
def holeCutoff (s : ℝ) : ℝ := min 1 (max 0 (2 - s))

theorem holeCutoff_eq_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : holeCutoff s = 1 :=
  min_eq_left (le_max_of_le_right (by linarith [hs.2]))

theorem holeCutoff_nonneg (s : ℝ) : 0 ≤ holeCutoff s :=
  le_min zero_le_one (le_max_left _ _)

theorem holeCutoff_le_one (s : ℝ) : holeCutoff s ≤ 1 :=
  min_le_left _ _

theorem holeCutoff_antitone : Antitone holeCutoff := fun _ _ h =>
  min_le_min_left _ (max_le_max_left _ (by linarith))

/-! ### Scores -/

section Scores

variable {g : ℝ}

theorem wgt_nonneg (g t z : ℝ) : 0 ≤ Comparison.wgt g t z := by
  unfold Comparison.wgt
  split_ifs <;> positivity

theorem wgt_le_one (hg : 0 ≤ g) (t z : ℝ) : Comparison.wgt g t z ≤ 1 := by
  unfold Comparison.wgt
  split_ifs
  · exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.log (z / t ^ 2))])
  · exact zero_le_one

/-- `Σ_i π_i(Y)`, with the cutoff `holeCutoff`. -/
def holeScoreSum (g c₀ C₂ : ℝ) (L : HoleList) (Y : Plane → ℝ) : ℝ :=
  ∑ i, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y

theorem holeScore_nonneg (g c₀ C₂ t a : ℝ) (x : Plane) (Y : Plane → ℝ) :
    0 ≤ Comparison.holeScore holeCutoff g c₀ C₂ t a x Y :=
  mul_nonneg (holeCutoff_nonneg _) (mul_nonneg (L1_nonneg g) (le_max_left _ _))

/-- `π_i(Y) ≤ 𝒫(Y)`. -/
theorem holeScore_le_price (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) (c₀ C₂ t a : ℝ)
    (x : Plane) : Comparison.holeScore holeCutoff g c₀ C₂ t a x Y ≤ price g Y := by
  have hYi := integrable_rpow_p hg hY.nonneg hY.memLp
  have hp := (p_pos hg).le
  have hint : ∀ ρ : ℝ, 0 ≤ ∫ y in ball x ρ, Comparison.wgt g t (Y y) * Y y ^ p g :=
    fun ρ => setIntegral_nonneg measurableSet_ball fun y _ =>
      mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hY.nonneg y) _)
  have hV : (∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) ≤
      ∫ y, Y y ^ p g := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hY.nonneg y) _)) hYi.integrableOn
      (Eventually.of_forall fun y => ?_)).trans
      (setIntegral_le_integral hYi (Eventually.of_forall fun y =>
        Real.rpow_nonneg (hY.nonneg y) _))
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hY.nonneg y) _) (wgt_le_one hg.le _ _)
  have hU := mul_nonneg (Real.rpow_nonneg hg.le (-C₂)) (hint (Scales.K g / t))
  have hmax : max 0 ((∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) -
      g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g) ≤
      ∫ y, Y y ^ p g :=
    max_le (integral_nonneg fun y => Real.rpow_nonneg (hY.nonneg y) _) (by linarith)
  unfold Comparison.holeScore
  rw [price_eq]
  calc _ ≤ 1 * (L1 g * max 0 ((∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) -
        g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g)) :=
        mul_le_mul_of_nonneg_right (holeCutoff_le_one _)
          (mul_nonneg (L1_nonneg g) (le_max_left _ _))
    _ ≤ L1 g * ∫ y, Y y ^ p g := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hmax (L1_nonneg g)

theorem holeScoreSum_nonneg (g c₀ C₂ : ℝ) (L : HoleList) (Y : Plane → ℝ) :
    0 ≤ holeScoreSum g c₀ C₂ L Y :=
  Finset.sum_nonneg fun _ _ => holeScore_nonneg _ _ _ _ _ _ _

theorem holeScoreSum_le (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) (c₀ C₂ : ℝ)
    (L : HoleList) : holeScoreSum g c₀ C₂ L Y ≤ L.m * price g Y := by
  unfold holeScoreSum
  calc _ ≤ ∑ _i : Fin L.m, price g Y :=
        Finset.sum_le_sum fun i _ => holeScore_le_price hg hY _ _ _ _ _
    _ = L.m * price g Y := by simp

theorem holeScoreSum_zero (g c₀ C₂ : ℝ) (L : HoleList) : holeScoreSum g c₀ C₂ L 0 = 0 := by
  unfold holeScoreSum Comparison.holeScore Comparison.wgt
  simp

end Scores

/-! ### The functional `Π` -/

section Pi

variable {g c₀ C₁ C₂ : ℝ} {L : HoleList} {B : Plane → ℝ}

/-- `Π(B) = sup_{0 ≤ Y ≤ B} (Σ_i π_i(Y) - g^{-C₁} 𝒟(B, Y))` (paper, line 1070). -/
def holePi (g c₀ C₁ C₂ : ℝ) (L : HoleList) (B : Plane → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ Y : Plane → ℝ, IsPot g Y ∧ (∀ y, Y y ≤ B y) ∧
    s = holeScoreSum g c₀ C₂ L Y - g ^ (-C₁) * priceDist g B Y}

theorem holePi_nonempty (hB0 : ∀ y, 0 ≤ B y) :
    {s : ℝ | ∃ Y : Plane → ℝ, IsPot g Y ∧ (∀ y, Y y ≤ B y) ∧
      s = holeScoreSum g c₀ C₂ L Y - g ^ (-C₁) * priceDist g B Y}.Nonempty :=
  ⟨_, 0, isPot_zero, hB0, rfl⟩

theorem holePi_bddAbove (hg : 0 < g) (hB : IsPot g B) :
    BddAbove {s : ℝ | ∃ Y : Plane → ℝ, IsPot g Y ∧ (∀ y, Y y ≤ B y) ∧
      s = holeScoreSum g c₀ C₂ L Y - g ^ (-C₁) * priceDist g B Y} :=
  ⟨L.m * price g B, by
    rintro _ ⟨Y, hY, hYB, rfl⟩
    have h1 := holeScoreSum_le hg hY c₀ C₂ L
    have h2 := price_mono hg hY.nonneg hB.memLp hB.nonneg hYB hY.measurable.aestronglyMeasurable
    have h3 := mul_nonneg (Real.rpow_nonneg hg.le (-C₁)) (priceDist_nonneg g B Y)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) L.m)
    linarith⟩

/-- Every competitor `Y ≤ B` is below `Π(B)`. -/
theorem le_holePi (hg : 0 < g) (hB : IsPot g B) {Y : Plane → ℝ} (hY : IsPot g Y)
    (hYB : ∀ y, Y y ≤ B y) :
    holeScoreSum g c₀ C₂ L Y - g ^ (-C₁) * priceDist g B Y ≤ holePi g c₀ C₁ C₂ L B :=
  le_csSup (holePi_bddAbove hg hB) ⟨Y, hY, hYB, rfl⟩

theorem holePi_le_of_forall (hB0 : ∀ y, 0 ≤ B y) {c : ℝ}
    (h : ∀ Y : Plane → ℝ, IsPot g Y → (∀ y, Y y ≤ B y) →
      holeScoreSum g c₀ C₂ L Y - g ^ (-C₁) * priceDist g B Y ≤ c) :
    holePi g c₀ C₁ C₂ L B ≤ c :=
  csSup_le (holePi_nonempty hB0) (by
    rintro _ ⟨Y, hY, hYB, rfl⟩
    exact h Y hY hYB)

theorem holePi_nonneg (hg : 0 < g) (hB : IsPot g B) : 0 ≤ holePi g c₀ C₁ C₂ L B := by
  have h := le_holePi (c₀ := c₀) (C₁ := C₁) (C₂ := C₂) (L := L) hg hB hB fun _ => le_rfl
  rw [priceDist_self, mul_zero, sub_zero] at h
  exact (holeScoreSum_nonneg _ _ _ _ _).trans h

/-- `Π(B) ≤ m 𝒫(B)`. -/
theorem holePi_le (hg : 0 < g) (hB : IsPot g B) :
    holePi g c₀ C₁ C₂ L B ≤ L.m * price g B :=
  holePi_le_of_forall hB.nonneg fun Y hY hYB => by
    have h1 := holeScoreSum_le hg hY c₀ C₂ L
    have h2 := price_mono hg hY.nonneg hB.memLp hB.nonneg hYB hY.measurable.aestronglyMeasurable
    have h3 := mul_nonneg (Real.rpow_nonneg hg.le (-C₁)) (priceDist_nonneg g B Y)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) L.m)
    linarith

theorem holePi_zero (hg : 0 < g) : holePi g c₀ C₁ C₂ L 0 = 0 := by
  refine le_antisymm (holePi_le_of_forall (B := 0) (fun _ => le_rfl) fun Y hY hY0 => ?_)
    (holePi_nonneg hg isPot_zero)
  have hY : Y = 0 := funext fun y => le_antisymm (hY0 y) (hY.nonneg y)
  subst hY
  rw [holeScoreSum_zero, priceDist_self, mul_zero, sub_zero]

end Pi

end LTSmallExp.Local
