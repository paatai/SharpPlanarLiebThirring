import LTSmallExp.Selection.Structure

/-!
# Price estimates for one selection step (paper, lines 1984–1998)

* (P4) `F^p - min(F, R)^p ≤ X^p - R^p` for `0 ≤ F, R ≤ X`; hence for templates `F_i` with disjoint
  supports under `X`, `∑ 𝒟(F_i, min(F_i, R)) ≤ 𝒟(X, R)` (the discarded weight, line 1987).
* (P1) For pieces `E_i ≤ R` with disjoint supports, `∑ 𝒫(E_i) + 𝒫(R - ∑ E_i) ≤ 𝒫(R)`.
* Local prices on pairwise disjoint sets add up to at most the price.
-/

open MeasureTheory Metric Finset Filter

noncomputable section

namespace LTSmallExp.Selection.OneStep

open LTFixedRank.Exps (p)

variable {ι : Type*} {g : ℝ}

/-- (P4) `F^q - min(F, R)^q ≤ X^q - R^q` for `0 ≤ F ≤ X` and `0 ≤ R ≤ X`. -/
theorem rpow_sub_min_rpow_le {q a x r : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hr : 0 ≤ r) (hax : a ≤ x)
    (hrx : r ≤ x) : a ^ q - min a r ^ q ≤ x ^ q - r ^ q := by
  rcases le_total a r with h | h
  · rw [min_eq_left h, sub_self]
    exact sub_nonneg.2 (Real.rpow_le_rpow hr hrx hq)
  · rw [min_eq_right h]
    linarith [Real.rpow_le_rpow ha hax hq]

theorem isPot_min {X Y : Plane → ℝ} (hX : IsPot g X) (hY : IsPot g Y) :
    IsPot g (fun y => min (X y) (Y y)) :=
  hX.of_le (hX.measurable.min hY.measurable) (fun y => le_min (hX.nonneg y) (hY.nonneg y))
    (fun _ => min_le_left _ _)

theorem integrable_rpow (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X) :
    Integrable fun y => X y ^ p g :=
  integrable_rpow_p hg hX.nonneg hX.memLp

/-- **The discarded weight** (paper, line 1987): for templates `F_i` with disjoint supports under
`X` and `R ≤ X`, `∑ 𝒟(F_i, min(F_i, R)) ≤ 𝒟(X, R)`. -/
theorem sum_priceDist_min_le (hg : 0 < g) (S : Finset ι) {F : ι → Plane → ℝ} {X R : Plane → ℝ}
    (hF : ∀ i, IsPot g (F i)) (hX : IsPot g X) (hR : IsPot g R)
    (hFX : ∀ y, ∑ i ∈ S, F i y ≤ X y) (hdisj : ∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0)
    (hRX : ∀ y, R y ≤ X y) :
    ∑ i ∈ S, priceDist g (F i) (fun y => min (F i y) (R y)) ≤ priceDist g X R := by
  classical
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  have hint : ∀ i ∈ S, Integrable (fun y => |F i y ^ p g - min (F i y) (R y) ^ p g|) :=
    fun i _ => ((integrable_rpow hg (hF i)).sub (integrable_rpow hg (isPot_min (hF i) hR))).abs
  simp only [priceDist]
  rw [← Finset.mul_sum, ← integral_finsetSum S hint]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum S hint)
    ((integrable_rpow hg hX).sub (integrable_rpow hg hR)).abs fun y => ?_) (L1_nonneg g)
  have hzero : ∀ i, F i y = 0 → |F i y ^ p g - min (F i y) (R y) ^ p g| = 0 := fun i h => by
    rw [h, min_eq_left (hR.nonneg y), sub_self, abs_zero]
  by_cases hex : ∃ i ∈ S, F i y ≠ 0
  · obtain ⟨i₀, hi₀, hF₀⟩ := hex
    have hz : ∀ i ∈ S, i ≠ i₀ → F i y = 0 := fun i _ hne =>
      (hdisj i i₀ hne y).resolve_right hF₀
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => hzero i (hz i hi hne)]
    have hFX' : F i₀ y ≤ X y := by
      have := hFX y
      rwa [Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => hz i hi hne] at this
    rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (le_min ((hF i₀).nonneg y) (hR.nonneg y))
        (min_le_left _ _) hp.le)),
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (hR.nonneg y) (hRX y) hp.le))]
    exact rpow_sub_min_rpow_le hp.le ((hF i₀).nonneg y) (hR.nonneg y) hFX' (hRX y)
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi => hzero i (hex i hi)]
    exact abs_nonneg _

/-- Pieces with disjoint supports under `R` add up to at most `R`. -/
theorem sum_le_of_disj (S : Finset ι) {E : ι → Plane → ℝ} {R : Plane → ℝ} (hR0 : ∀ y, 0 ≤ R y)
    (hER : ∀ i y, E i y ≤ R y)
    (hdisj : ∀ i j, i ≠ j → ∀ y, E i y = 0 ∨ E j y = 0) (y : Plane) :
    ∑ i ∈ S, E i y ≤ R y := by
  classical
  by_cases hex : ∃ i ∈ S, E i y ≠ 0
  · obtain ⟨i₀, hi₀, hE₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem i₀ hi₀
      fun i _ hne => (hdisj i i₀ hne y).resolve_right hE₀]
    exact hER i₀ y
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact hR0 y

theorem isPot_sub_sum (S : Finset ι) {E : ι → Plane → ℝ} {R : Plane → ℝ}
    (hE : ∀ i, IsPot g (E i)) (hR : IsPot g R) (hER : ∀ i y, E i y ≤ R y)
    (hdisj : ∀ i j, i ≠ j → ∀ y, E i y = 0 ∨ E j y = 0) :
    IsPot g (fun y => R y - ∑ i ∈ S, E i y) := by
  refine hR.of_le (hR.measurable.sub (Finset.measurable_sum S fun i _ => (hE i).measurable))
    (fun y => sub_nonneg.2 (sum_le_of_disj S hR.nonneg hER hdisj y))
    (fun y => sub_le_self _ (Finset.sum_nonneg fun i _ => (hE i).nonneg y))

/-- **Removing disjoint pieces** (blueprint (P1)): for pieces `E_i ≤ R` with disjoint supports,
`∑ 𝒫(E_i) + 𝒫(R - ∑ E_i) ≤ 𝒫(R)`. -/
theorem sum_price_add_le (hg : 0 < g) (S : Finset ι) {E : ι → Plane → ℝ} {R : Plane → ℝ}
    (hE : ∀ i, IsPot g (E i)) (hR : IsPot g R) (hER : ∀ i y, E i y ≤ R y)
    (hdisj : ∀ i j, i ≠ j → ∀ y, E i y = 0 ∨ E j y = 0) :
    ∑ i ∈ S, price g (E i) + price g (fun y => R y - ∑ i ∈ S, E i y) ≤ price g R := by
  classical
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  have hp1 : 1 ≤ p g := by unfold LTFixedRank.Exps.p; linarith
  have hout := isPot_sub_sum S hE hR hER hdisj
  have hint : ∀ i ∈ S, Integrable (fun y => E i y ^ p g) := fun i _ => integrable_rpow hg (hE i)
  simp only [price_eq]
  rw [← Finset.mul_sum, ← integral_finsetSum S hint, ← mul_add,
    ← integral_add (integrable_finsetSum S hint) (integrable_rpow hg hout)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((integrable_finsetSum S hint).add
    (integrable_rpow hg hout)) (integrable_rpow hg hR) fun y => ?_) (L1_nonneg g)
  by_cases hex : ∃ i ∈ S, E i y ≠ 0
  · obtain ⟨i₀, hi₀, hE₀⟩ := hex
    have hz : ∀ i ∈ S, i ≠ i₀ → E i y = 0 := fun i _ hne =>
      (hdisj i i₀ hne y).resolve_right hE₀
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => by
        rw [hz i hi hne, Real.zero_rpow hp.ne'],
      Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => hz i hi hne]
    have := Real.add_rpow_le_rpow_add ((hE i₀).nonneg y) (sub_nonneg.2 (hER i₀ y)) hp1
    rwa [add_sub_cancel] at this
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [hex i hi, Real.zero_rpow hp.ne'],
      Finset.sum_eq_zero hex, sub_zero, zero_add]

/-- Local prices on pairwise disjoint measurable sets add up to at most the price. -/
theorem sum_priceOn_le (hg : 0 < g) (U : Finset ι) {Y : Plane → ℝ} (hY : IsPot g Y)
    {B : ι → Set Plane} (hB : ∀ i, MeasurableSet (B i)) (hdisj : (U : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ U, priceOn g Y (B i) ≤ price g Y := by
  have hi := integrable_rpow hg hY
  simp only [priceOn_eq, price_eq]
  rw [← Finset.mul_sum, ← integral_biUnion_finset U (fun i _ => hB i) hdisj
    (fun i _ => hi.integrableOn)]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (Eventually.of_forall fun y => Real.rpow_nonneg (hY.nonneg y) _)) (L1_nonneg g)

end LTSmallExp.Selection.OneStep
