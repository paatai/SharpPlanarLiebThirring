import LTSmallExp.Local.Matrix.Iteration.Quantities
import LTSmallExp.Local.Matrix.Pairs

/-!
# Nearest neighbours and the (pairs) sum (paper, lines 739–741 and 779–784)

Blueprint `local-iteration.md` §4 and §5, step 2. For the disks `J(u)` around `c`:

* `card_isolated_le`: at most `25` sites of `J(2R)` have no other site within distance `R` (they
  are `R`-separated in a disk of radius `2R`);
* `regSites`: the sites of `J(2R)` with `σ_i ≥ -20T` and another site within distance `R`;
* `exists_nnDist`: for these sites the distance `d_i` to the nearest other site is attained in
  `J(4R)`, and (pairs) (`pairs_main`, for the sites of `J(4R)` with the raised marks) gives
  `Σ_i e^{-2v_i}/(1 + v_i)² ≤ C T P(4R)` with `v_i = p_i d_i`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

variable {m : ℕ}

open Classical in
/-- At most `25` sites of `J(2R)` have no other site within distance `R`. -/
theorem card_isolated_le (x : Fin m → Plane) (c : Plane) {R : ℝ} (hR : 0 < R) :
    (((sitesNear x c (2 * R)).filter fun i => ∀ j, j ≠ i → R < dist (x i) (x j)).card : ℝ) ≤
      25 := by
  have h := Selection.card_le_of_separated
    ((sitesNear x c (2 * R)).filter fun i => ∀ j, j ≠ i → R < dist (x i) (x j)) x c
    (R := 2 * R) (ρ := R) hR
    (fun i hi => by
      have := (Finset.mem_filter.1 hi).1
      simpa [sitesNear] using this)
    (fun i hi j _ hij => ((Finset.mem_filter.1 hi).2 j (Ne.symm hij)).le)
  have h4 : 2 * (2 * R) / R = 4 := by rw [div_eq_iff hR.ne']; ring
  rw [h4] at h
  norm_num at h
  exact_mod_cast h

open Classical in
/-- The sites of `J(2R)` with `σ_i ≥ -20T` and another site within distance `R`. -/
def regSites (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (c : Plane) (R : ℝ) :
    Finset (Fin m) :=
  (sitesNear x c (2 * R)).filter fun i =>
    -(20 * Scales.T g) ≤ markAt g b Z x i ∧ ∃ j, j ≠ i ∧ dist (x i) (x j) ≤ R

theorem regSites_subset (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (c : Plane) (R : ℝ) :
    regSites g b Z x c R ⊆ sitesNear x c (2 * R) :=
  Finset.filter_subset _ _

theorem mem_regSites {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {c : Plane} {R : ℝ}
    {i : Fin m} : i ∈ regSites g b Z x c R ↔ i ∈ sitesNear x c (2 * R) ∧
      -(20 * Scales.T g) ≤ markAt g b Z x i ∧ ∃ j, j ≠ i ∧ dist (x i) (x j) ≤ R := by
  unfold regSites
  rw [Finset.mem_filter]

/-- A site within distance `2R` of a site of `J(2R)` lies in `J(4R)`. -/
theorem mem_sitesNear_four_of_dist_le {x : Fin m → Plane} {c : Plane} {R : ℝ} {i j : Fin m}
    (hi : i ∈ sitesNear x c (2 * R)) (hij : dist (x i) (x j) ≤ 2 * R) :
    j ∈ sitesNear x c (4 * R) := by
  simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have h := dist_triangle (x j) (x i) c
  rw [dist_comm (x j) (x i)] at h
  linarith

/-- **Nearest neighbours of the regular sites and (pairs)** (lines 739–741, 779–784). -/
theorem exists_nnDist : ∃ C : ℝ, 0 < C ∧
    ∀ (g b : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), Function.Injective x → 0 < g →
      1 ≤ Scales.T g → g * Scales.T g ≤ 1 / 100 → (∀ i, 0 < poleAt g b Z x i) →
      (∀ i, markAt g b Z x i ≤ 0) → ∀ (c : Plane) (R : ℝ), 0 < R →
      ∃ d : Fin m → ℝ,
        (∀ i ∈ regSites g b Z x c R,
          0 ≤ d i ∧ d i ≤ R ∧ ∀ j, j ≠ i → d i ≤ dist (x i) (x j)) ∧
        ∑ i ∈ regSites g b Z x c R,
            Real.exp (-(2 * (poleAt g b Z x i * d i))) / (1 + poleAt g b Z x i * d i) ^ 2 ≤
          C * Scales.T g * excessInt g b Z x (sitesNear x c (4 * R)) := by
  obtain ⟨Cp, hCp, hpairs⟩ := pairs_main
  refine ⟨42 * Cp, by positivity, ?_⟩
  intro g b Z m x hx hg hT1 hgT hp hσ c R hR
  set T := Scales.T g with hT
  set J2 := sitesNear x c (2 * R) with hJ2
  set J4 := sitesNear x c (4 * R) with hJ4
  set G := regSites g b Z x c R with hG
  have hJ24 : J2 ⊆ J4 := sitesNear_mono x c (by linarith)
  have hP0 : 0 ≤ excessInt g b Z x J4 := excessInt_nonneg _ _ _ _ _
  rcases G.eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
  · refine ⟨fun _ => 0, by simp [h0], ?_⟩
    rw [h0, Finset.sum_empty]
    positivity
  obtain ⟨hi₀J, -, j₀, hj₀ne, hj₀R⟩ := mem_regSites.1 hi₀
  have hi₀4 : i₀ ∈ J4 := hJ24 hi₀J
  have hj₀4 : j₀ ∈ J4 := mem_sitesNear_four_of_dist_le hi₀J (by linarith)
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
  have hPeq : excessInt g b Z x J4 = ∫ z in Set.Ioi (-(25 * T)), Real.exp (r g * z) *
      Trace.traceGap (30 * T) s (fun i : J4 => x i) z := rfl
  rw [← hPeq] at key
  set d : Fin m → ℝ := fun i => if hi : i ∈ J4 then dist (x i) (x (nn ⟨i, hi⟩)) else 0 with hd
  have hdJ : ∀ i' : J4, d i' = dist (x i') (x (nn i')) := fun i' => dif_pos i'.2
  -- the nearest neighbour of a regular site is a nearest neighbour among all sites
  have hdprop : ∀ i ∈ G, 0 ≤ d i ∧ d i ≤ R ∧ ∀ j, j ≠ i → d i ≤ dist (x i) (x j) := by
    intro i hi
    obtain ⟨hiJ, -, j₁, hj₁i, hj₁⟩ := mem_regSites.1 hi
    have hi4 : i ∈ J4 := hJ24 hiJ
    have hdi : d i = dist (x i) (x (nn ⟨i, hi4⟩)) := hdJ ⟨i, hi4⟩
    have hj₁4 : j₁ ∈ J4 := mem_sitesNear_four_of_dist_le hiJ (by linarith)
    have hd₁ : d i ≤ R := by
      rw [hdi]
      exact (hnnmin ⟨i, hi4⟩ ⟨j₁, hj₁4⟩ (Finset.mem_erase.2
        ⟨fun h => hj₁i (congrArg Subtype.val h), Finset.mem_univ _⟩)).trans hj₁
    refine ⟨by rw [hdi]; exact dist_nonneg, hd₁, fun j hji => ?_⟩
    by_cases hj4 : j ∈ J4
    · rw [hdi]
      exact hnnmin ⟨i, hi4⟩ ⟨j, hj4⟩ (Finset.mem_erase.2
        ⟨fun h => hji (congrArg Subtype.val h), Finset.mem_univ _⟩)
    · by_contra hcon
      push Not at hcon
      exact hj4 (mem_sitesNear_four_of_dist_le hiJ (by linarith))
  refine ⟨d, hdprop, ?_⟩
  -- each term of (pairs) dominates `e^{-2v}/(1 + v)²` up to the factor `42 T`
  have hterm : ∀ i' : J4, (i' : Fin m) ∈ G →
      Real.exp (-(2 * (poleAt g b Z x i' * d i'))) / (1 + poleAt g b Z x i' * d i') ^ 2 ≤
        42 * T * (Real.exp (r g * (s i' - 2)) *
            Real.exp (-(2 * (Real.exp (s i') * dist (x i') (x (nn i'))))) /
          ((1 + Real.exp (s i') * dist (x i') (x (nn i'))) ^ 2 *
            (1 + |s i' - s (nn i')|))) := by
    intro i' hi'
    obtain ⟨-, hσi, -⟩ := mem_regSites.1 hi'
    have hpi := hp i'
    have hsi : s i' = markAt g b Z x i' := max_eq_left hσi
    have hexp : Real.exp (s i') = poleAt g b Z x i' := by rw [hsi]; exact Real.exp_log hpi
    rw [hexp, ← hdJ i']
    set v := poleAt g b Z x i' * d i' with hv
    have hv0 : 0 ≤ v := mul_nonneg hpi.le (hdprop i' hi').1
    have hF : 1 / 2 ≤ Real.exp (r g * (s i' - 2)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hr : r g = 2 * g := rfl
      have h1 : g * (-(20 * T) - 2) ≤ g * (s i' - 2) :=
        mul_le_mul_of_nonneg_left (by rw [hsi]; linarith) hg.le
      have h2 : g ≤ g * T := le_mul_of_one_le_right hg.le hT1
      rw [hr]
      linarith
    have hsn0 : s (nn i') ≤ 0 := max_le (hσ _) (by linarith)
    have hsi0 : s i' ≤ 0 := max_le (hσ _) (by linarith)
    have hsn1 : -(20 * T) ≤ s (nn i') := le_max_right _ _
    have hsi1 : -(20 * T) ≤ s i' := le_max_right _ _
    have hDl : 1 + |s i' - s (nn i')| ≤ 21 * T := by
      have := abs_sub_le_iff.2 ⟨(by linarith : s i' - s (nn i') ≤ 20 * T),
        (by linarith : s (nn i') - s i' ≤ 20 * T)⟩
      linarith
    have hDl0 : 0 < 1 + |s i' - s (nn i')| := by positivity
    have hY0 : 0 < (1 + v) ^ 2 := by positivity
    have h1 : 1 ≤ 42 * T * Real.exp (r g * (s i' - 2)) / (1 + |s i' - s (nn i')|) := by
      rw [le_div_iff₀ hDl0]
      have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ 42 * T)
      linarith
    have hE0 : 0 ≤ Real.exp (-(2 * v)) / (1 + v) ^ 2 := by positivity
    calc Real.exp (-(2 * v)) / (1 + v) ^ 2
        = 1 * (Real.exp (-(2 * v)) / (1 + v) ^ 2) := (one_mul _).symm
      _ ≤ 42 * T * Real.exp (r g * (s i' - 2)) / (1 + |s i' - s (nn i')|) *
            (Real.exp (-(2 * v)) / (1 + v) ^ 2) := mul_le_mul_of_nonneg_right h1 hE0
      _ = 42 * T * (Real.exp (r g * (s i' - 2)) * Real.exp (-(2 * v)) /
            ((1 + v) ^ 2 * (1 + |s i' - s (nn i')|))) := by
          field_simp
  set G' : Finset J4 := G.subtype (· ∈ J4) with hG'
  have hG'sub : G' ⊆ Finset.univ.filter (fun i : J4 => -(25 * T) + 2 ≤ s i) := by
    intro i hi
    rw [hG', Finset.mem_subtype] at hi
    obtain ⟨-, hσi, -⟩ := mem_regSites.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : markAt g b Z x i ≤ s i := le_max_left _ _
    linarith
  rw [← Finset.sum_subtype_of_mem _ fun i hi => hJ24 (regSites_subset g b Z x c R hi)]
  calc ∑ i ∈ G', Real.exp (-(2 * (poleAt g b Z x i * d i))) / (1 + poleAt g b Z x i * d i) ^ 2
      ≤ ∑ i ∈ G', 42 * T * (Real.exp (r g * (s i - 2)) *
            Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x (nn i))))) /
          ((1 + Real.exp (s i) * dist (x i) (x (nn i))) ^ 2 * (1 + |s i - s (nn i)|))) :=
        Finset.sum_le_sum fun i hi => hterm i (Finset.mem_subtype.1 hi)
    _ = 42 * T * ∑ i ∈ G', Real.exp (r g * (s i - 2)) *
            Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x (nn i))))) /
          ((1 + Real.exp (s i) * dist (x i) (x (nn i))) ^ 2 * (1 + |s i - s (nn i)|)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * T * (Cp * excessInt g b Z x J4) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by linarith)
        exact Finset.sum_le_sum_of_subset_of_nonneg hG'sub fun i _ _ => by positivity
    _ = 42 * Cp * T * excessInt g b Z x J4 := by ring

end LTSmallExp.Local
