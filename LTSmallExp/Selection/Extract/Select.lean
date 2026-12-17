import LTSmallExp.Selection.Defs
import LTSmallExp.Selection.Structure
import LTSmallExp.Selection.Mass
import LTSmallExp.Local.Outputs
import LTSmallExp.Variation.LocalProblem

/-!
# The selection in `(extract)` (blueprint `selection.md`, §2.2 (E1), (E7), (E8))

Given a packed list `(Y_i, c_i, t_i)` under `X` with points `x_i` in the supports, the candidates
`i` having a faster neighbour `j` with `t_i |x_i - x_j| ≤ 5B₀ = J/2000` form `badSet`. For the
other candidates:

* the disks `D_i = B(c_i, B₀/(2t_i))` contain the support of `Y_i`, miss the supports of all
  other `Y_j` and are pairwise disjoint, and the centres satisfy `min(t_i, t_j)|c_i - c_j| ≥ 3B₀`;
* on `D_i` the sum `W = ∑ Y_j` equals `Y_i`, so `𝒟(X 1_{D_i}, Y_i) = L₁ ∫_{D_i} (X^p - W^p)`, and
  these sum to at most `𝒫(X) - 𝒫(W)`.

`extract_select` discards `badSet` and the candidates with `𝒟(X 1_{D_i}, Y_i) > ε_J t_i^r`, given
bounds for the weight `∑ t_i^r` of `badSet` and for `𝒫(X) - ∑ t_i^r`.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Selection.Extract

open LTFixedRank.Exps (p r)
open LTSmallExp.Local (Packed PackedList)

/-! ### Finite sums of potentials -/

theorem isPot_sum {g : ℝ} {ι : Type*} (s : Finset ι) {Y : ι → Plane → ℝ}
    (hY : ∀ i, IsPot g (Y i)) : IsPot g (fun y => ∑ i ∈ s, Y i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isPot_zero
  | insert i s hi ih =>
    have h := (hY i).add ih
    have e : (fun y => ∑ j ∈ insert i s, Y j y) = Y i + fun y => ∑ j ∈ s, Y j y := by
      funext y
      rw [Finset.sum_insert hi, Pi.add_apply]
    rw [e]
    exact h

/-- Superadditivity of the price. -/
theorem sum_price_le {g : ℝ} (hg : 0 < g) {ι : Type*} (s : Finset ι) {Y : ι → Plane → ℝ}
    (hY : ∀ i, IsPot g (Y i)) : ∑ i ∈ s, price g (Y i) ≤ price g (fun y => ∑ i ∈ s, Y i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact price_nonneg fun _ => le_rfl
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, Y j y) = Y i + fun y => ∑ j ∈ s, Y j y := by
      funext y
      rw [Finset.sum_insert hi, Pi.add_apply]
    rw [Finset.sum_insert hi, e]
    have h := price_add_le hg (hY i) (isPot_sum s hY)
    linarith

/-! ### The bad candidates and the geometry of the good ones -/

open Classical in
/-- The candidates with a faster neighbour within `5B₀ = J/2000` in slow units. -/
def badSet {m : ℕ} (g : ℝ) (t : Fin m → ℝ) (x : Fin m → Plane) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ j, j ≠ i ∧ t i ≤ t j ∧ t i * dist (x i) (x j) ≤ 5 * B₀ g

theorem far_of_not_bad {m : ℕ} {g : ℝ} {t : Fin m → ℝ} {x : Fin m → Plane} {i : Fin m}
    (hi : i ∉ badSet g t x) {j : Fin m} (hji : j ≠ i) (htij : t i ≤ t j) :
    5 * B₀ g < t i * dist (x i) (x j) := by
  classical
  by_contra h
  apply hi
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hji, htij, not_lt.1 h⟩

section Geometry

variable {m : ℕ} {g e : ℝ} {t : Fin m → ℝ} {Y : Fin m → Plane → ℝ} {c x : Fin m → Plane}

/-- A good disk misses the supports of the other templates. -/
theorem vanish_of_not_bad (ht : ∀ i, 0 < t i) (hpack : Packed g t Y)
    (hsupp : ∀ i y, Y i y ≠ 0 → dist y (c i) ≤ e / t i) (hx : ∀ i, Y i (x i) ≠ 0)
    (he : e < B₀ g / 2) (hBA : B₀ g ≤ Scales.A g) {i : Fin m} (hi : i ∉ badSet g t x)
    {j : Fin m} (hji : j ≠ i) {y : Plane} (hy : y ∈ ball (c i) (B₀ g / (2 * t i))) :
    Y j y = 0 := by
  by_contra hYj
  have hti := ht i
  have htj := ht j
  rw [mem_ball] at hy
  have hxi := hsupp i (x i) (hx i)
  have hyi : t i * dist y (c i) < B₀ g / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hy
    linarith
  have hxi' : t i * dist (x i) (c i) ≤ e := by
    rw [le_div_iff₀ hti] at hxi
    linarith
  rcases le_or_gt (t i) (t j) with htij | htij
  · have h5 := far_of_not_bad hi hji htij
    have hyj := hsupp j y hYj
    have hxj := hsupp j (x j) (hx j)
    have hyj' : t i * dist y (c j) ≤ e := by
      calc t i * dist y (c j) ≤ t j * dist y (c j) :=
            mul_le_mul_of_nonneg_right htij dist_nonneg
        _ ≤ e := by rw [le_div_iff₀ htj] at hyj; linarith
    have hxj' : t i * dist (x j) (c j) ≤ e := by
      calc t i * dist (x j) (c j) ≤ t j * dist (x j) (c j) :=
            mul_le_mul_of_nonneg_right htij dist_nonneg
        _ ≤ e := by rw [le_div_iff₀ htj] at hxj; linarith
    have htri : dist (x i) (x j) ≤
        dist (x i) (c i) + dist y (c i) + dist y (c j) + dist (x j) (c j) := by
      have h1 := dist_triangle (x i) (c i) (x j)
      have h2 := dist_triangle (c i) y (x j)
      have h3 := dist_triangle y (c j) (x j)
      rw [dist_comm (c i) y] at h2
      rw [dist_comm (c j) (x j)] at h3
      linarith
    have := mul_le_mul_of_nonneg_left htri hti.le
    rw [mul_add, mul_add, mul_add] at this
    have h0 : 0 ≤ t i * dist (x i) (c i) := mul_nonneg hti.le dist_nonneg
    linarith
  · obtain ⟨h1, -⟩ := hpack i j (Ne.symm hji) (x i) y (hx i) hYj
    rw [max_eq_left htij.le] at h1
    have htri : dist (x i) y ≤ dist (x i) (c i) + dist y (c i) := dist_triangle_right _ _ _
    have := mul_le_mul_of_nonneg_left htri hti.le
    rw [mul_add] at this
    linarith

/-- Good disks are pairwise disjoint. -/
theorem disjoint_of_not_bad (ht : ∀ i, 0 < t i)
    (hsupp : ∀ i y, Y i y ≠ 0 → dist y (c i) ≤ e / t i) (hx : ∀ i, Y i (x i) ≠ 0)
    (he : e < B₀ g / 2) {i j : Fin m} (hi : i ∉ badSet g t x) (hj : j ∉ badSet g t x)
    (hij : i ≠ j) :
    Disjoint (ball (c i) (B₀ g / (2 * t i))) (ball (c j) (B₀ g / (2 * t j))) := by
  wlog htij : t i ≤ t j generalizing i j
  · exact (this hj hi (Ne.symm hij) (not_le.1 htij).le).symm
  rw [Set.disjoint_left]
  intro y hyi hyj
  have hti := ht i
  have htj := ht j
  have h5 := far_of_not_bad hi (Ne.symm hij) htij
  rw [mem_ball] at hyi hyj
  have hxi := hsupp i (x i) (hx i)
  have hxj := hsupp j (x j) (hx j)
  have a1 : t i * dist (x i) (c i) ≤ e := by rw [le_div_iff₀ hti] at hxi; linarith
  have a2 : t i * dist y (c i) < B₀ g / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hyi; linarith
  have a3 : t i * dist y (c j) < B₀ g / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hyj
    calc t i * dist y (c j) ≤ t j * dist y (c j) :=
          mul_le_mul_of_nonneg_right htij dist_nonneg
      _ < B₀ g / 2 := by linarith
  have a4 : t i * dist (x j) (c j) ≤ e := by
    calc t i * dist (x j) (c j) ≤ t j * dist (x j) (c j) :=
          mul_le_mul_of_nonneg_right htij dist_nonneg
      _ ≤ e := by rw [le_div_iff₀ htj] at hxj; linarith
  have htri : dist (x i) (x j) ≤
      dist (x i) (c i) + dist y (c i) + dist y (c j) + dist (x j) (c j) := by
    have h1 := dist_triangle (x i) (c i) (x j)
    have h2 := dist_triangle (c i) y (x j)
    have h3 := dist_triangle y (c j) (x j)
    rw [dist_comm (c i) y] at h2
    rw [dist_comm (c j) (x j)] at h3
    linarith
  have := mul_le_mul_of_nonneg_left htri hti.le
  rw [mul_add, mul_add, mul_add] at this
  have h0 : 0 ≤ t i * dist (x i) (c i) := mul_nonneg hti.le dist_nonneg
  linarith

/-- Good centres are `3B₀`-separated in slow units. -/
theorem sep_of_not_bad (ht : ∀ i, 0 < t i)
    (hsupp : ∀ i y, Y i y ≠ 0 → dist y (c i) ≤ e / t i) (hx : ∀ i, Y i (x i) ≠ 0)
    (he : e < B₀ g / 2) {i j : Fin m} (hi : i ∉ badSet g t x) (hj : j ∉ badSet g t x)
    (hij : i ≠ j) : 3 * B₀ g ≤ min (t i) (t j) * dist (c i) (c j) := by
  wlog htij : t i ≤ t j generalizing i j
  · rw [min_comm, dist_comm]
    exact this hj hi (Ne.symm hij) (not_le.1 htij).le
  rw [min_eq_left htij]
  have hti := ht i
  have htj := ht j
  have h5 := far_of_not_bad hi (Ne.symm hij) htij
  have hxi := hsupp i (x i) (hx i)
  have hxj := hsupp j (x j) (hx j)
  have a1 : t i * dist (x i) (c i) ≤ e := by rw [le_div_iff₀ hti] at hxi; linarith
  have a4 : t i * dist (x j) (c j) ≤ e := by
    calc t i * dist (x j) (c j) ≤ t j * dist (x j) (c j) :=
          mul_le_mul_of_nonneg_right htij dist_nonneg
      _ ≤ e := by rw [le_div_iff₀ htj] at hxj; linarith
  have htri : dist (x i) (x j) ≤ dist (x i) (c i) + dist (c i) (c j) + dist (x j) (c j) := by
    have h1 := dist_triangle (x i) (c i) (x j)
    have h2 := dist_triangle (c i) (c j) (x j)
    rw [dist_comm (c j) (x j)] at h2
    linarith
  have := mul_le_mul_of_nonneg_left htri hti.le
  rw [mul_add, mul_add] at this
  have h0 : 0 ≤ t i * dist (x i) (c i) := mul_nonneg hti.le dist_nonneg
  linarith

end Geometry

/-! ### Price on the good disks -/

section PriceDisks

variable {m : ℕ} {g : ℝ} {X : Plane → ℝ} {Y : Fin m → Plane → ℝ}

/-- On a disk `D ⊇ supp Y_i` where the other `Y_j` vanish, `𝒟(X 1_D, Y_i) = L₁ ∫_D (X^p - W^p)`. -/
theorem priceDist_indicator_eq (hg : 0 < g) (hY0 : ∀ i y, 0 ≤ Y i y)
    (hWX : ∀ y, ∑ j, Y j y ≤ X y) {i : Fin m} {D : Set Plane}
    (hsuppD : ∀ y, Y i y ≠ 0 → y ∈ D) (hvan : ∀ j, j ≠ i → ∀ y ∈ D, Y j y = 0) :
    priceDist g (D.indicator X) (Y i) =
      LTFixedRank.L1 g * ∫ y, D.indicator (fun y => X y ^ p g - (∑ j, Y j y) ^ p g) y := by
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  unfold priceDist
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ D
  · have hW : ∑ j, Y j y = Y i y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [Finset.sum_eq_zero fun j hj => hvan j (Finset.ne_of_mem_erase hj) y hy, add_zero]
    simp only [Set.indicator_of_mem hy]
    rw [hW]
    have hle : Y i y ^ p g ≤ X y ^ p g :=
      Real.rpow_le_rpow (hY0 i y) (hW ▸ hWX y) hp.le
    exact abs_of_nonneg (by linarith)
  · have hYi : Y i y = 0 := by
      by_contra h
      exact hy (hsuppD y h)
    simp only [Set.indicator_of_notMem hy, hYi, Real.zero_rpow hp.ne', sub_zero, abs_zero]

/-- The distances on pairwise disjoint good disks sum to at most `𝒫(X) - 𝒫(W)`. -/
theorem sum_integral_indicator_le (hg : 0 < g) (hX : IsPot g X) (hY : ∀ i, IsPot g (Y i))
    (hWX : ∀ y, ∑ j, Y j y ≤ X y) (S : Finset (Fin m)) (D : Fin m → Set Plane)
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : (S : Set (Fin m)).PairwiseDisjoint D) :
    ∑ i ∈ S, LTFixedRank.L1 g * ∫ y, (D i).indicator
        (fun y => X y ^ p g - (∑ j, Y j y) ^ p g) y ≤
      price g X - price g (fun y => ∑ j, Y j y) := by
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  have hW := isPot_sum Finset.univ hY
  set f : Plane → ℝ := fun y => X y ^ p g - (∑ j, Y j y) ^ p g with hf_def
  have hXi := integrable_rpow_p hg hX.nonneg hX.memLp
  have hWi := integrable_rpow_p hg hW.nonneg hW.memLp
  have hfi : Integrable f := hXi.sub hWi
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hW.nonneg y) (hWX y) hp.le)
  rw [← Finset.mul_sum, ← integral_finsetSum S fun i _ => hfi.indicator (hD i)]
  have h1 : ∀ y, ∑ i ∈ S, (D i).indicator f y ≤ f y := by
    intro y
    rw [← Finset.indicator_biUnion_apply S D hdisj (f := f) y]
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => hf0 y)
  have h2 : ∫ y, ∑ i ∈ S, (D i).indicator f y ≤ ∫ y, f y :=
    integral_mono (integrable_finsetSum S fun i _ => hfi.indicator (hD i)) hfi h1
  have h3 : price g X - price g (fun y => ∑ j, Y j y) = LTFixedRank.L1 g * ∫ y, f y := by
    rw [price_eq, price_eq, hf_def, integral_sub hXi hWi, mul_sub]
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (L1_nonneg g)

end PriceDisks

/-! ### The selection -/

/-- **(E1), (E7), (E8)**: dropping `badSet` and the candidates with `𝒟(X 1_{D_i}, Y_i) > ε_J t_i^r`
leaves a family with all conclusions of `(extract)`, given the bounds `δ₁ 𝒫(X)` for
`𝒫(X) - ∑ t_i^r` and `δ₂ 𝒫(X)` for the weight of `badSet`. -/
theorem extract_select {g ν b δ₁ δ₂ : ℝ} (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X)
    {m : ℕ} {Y : Fin m → Plane → ℝ} {c : Fin m → Plane} {t : Fin m → ℝ}
    (hPL : PackedList g ν b X m Y c t) {x : Fin m → Plane} (hx : ∀ i, Y i (x i) ≠ 0)
    (he : Real.exp (-b / g) < B₀ g / 2) (hBA : B₀ g ≤ Scales.A g)
    (hfirst : price g X - ∑ i, t i ^ r g ≤ δ₁ * price g X)
    (hYp : ∀ i, price g (Y i) ≤ (1 + εJ g) * t i ^ r g)
    (hbad : ∑ i ∈ badSet g t x, t i ^ r g ≤ δ₂ * price g X)
    (hδ : δ₁ + δ₂ + δ₁ / εJ g ≤ εJ g) :
    ∃ (n : ℕ) (F : Fin n → Plane → ℝ) (c' : Fin n → Plane) (t' : Fin n → ℝ),
      (∀ i, 0 < t' i) ∧ (∀ i, IsTemplateAt g ν b 2 (t' i) (c' i) (F i)) ∧
      (∀ y, ∑ i, F i y ≤ X y) ∧ (∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0) ∧
      (∀ i j, i ≠ j → 3 * B₀ g ≤ min (t' i) (t' j) * dist (c' i) (c' j)) ∧
      (1 - εJ g) * price g X ≤ ∑ i, t' i ^ r g ∧
      (∀ i, price g (F i) ≤ (1 + εJ g) * t' i ^ r g) ∧
      (∀ i, priceDist g ((ball (c' i) (B₀ g / (2 * t' i))).indicator X) (F i) ≤
        εJ g * t' i ^ r g) := by
  classical
  have ht := hPL.t_pos
  have hT := hPL.template
  have hY : ∀ i, IsPot g (Y i) := fun i => (admissible_of_isTemplateAt hg (ht i) (hT i)).isPot
  have hY0 : ∀ i y, 0 ≤ Y i y := fun i => (hY i).nonneg
  have hWX := hPL.sum_le
  have hP : 0 ≤ price g X := price_nonneg hX.nonneg
  have hεJ : 0 < εJ g := Real.exp_pos _
  have hsupp : ∀ i y, Y i y ≠ 0 → dist y (c i) ≤ Real.exp (-b / g) / t i :=
    fun i y hy => dist_le_of_isTemplateAt (ht i) (hT i) hy
  set D : Fin m → Set Plane := fun i => ball (c i) (B₀ g / (2 * t i)) with hD_def
  have hsuppD : ∀ i y, Y i y ≠ 0 → y ∈ D i := by
    intro i y hy
    have hti := ht i
    simp only [hD_def, mem_ball]
    calc dist y (c i) ≤ Real.exp (-b / g) / t i := hsupp i y hy
      _ < B₀ g / (2 * t i) := by
        rw [div_lt_div_iff₀ hti (by positivity)]
        have h1 := mul_lt_mul_of_pos_right he (by positivity : (0 : ℝ) < 2 * t i)
        have h2 : B₀ g / 2 * (2 * t i) = B₀ g * t i := by ring
        linarith
  set I : Finset (Fin m) := (badSet g t x)ᶜ.filter fun i =>
    priceDist g ((D i).indicator X) (Y i) ≤ εJ g * t i ^ r g with hI
  set S₂ : Finset (Fin m) := (badSet g t x)ᶜ.filter fun i =>
    ¬ priceDist g ((D i).indicator X) (Y i) ≤ εJ g * t i ^ r g with hS₂
  have hgoodI : ∀ i ∈ I, i ∉ badSet g t x := fun i hi =>
    Finset.mem_compl.1 (Finset.mem_filter.1 hi).1
  have hgoodS : ∀ i ∈ S₂, i ∉ badSet g t x := fun i hi =>
    Finset.mem_compl.1 (Finset.mem_filter.1 hi).1
  -- the weight of the discarded good candidates
  have hsumt : ∑ i, t i ^ r g ≤ price g (fun y => ∑ i, Y i y) := by
    calc ∑ i, t i ^ r g = ∑ i, pole (Y i) ^ r g :=
          Finset.sum_congr rfl fun i _ => by rw [(hT i).pole_eq (ht i)]
      _ ≤ ∑ i, price g (Y i) := Finset.sum_le_sum fun i _ =>
          pole_rpow_le_price hg (admissible_of_isTemplateAt hg (ht i) (hT i))
      _ ≤ _ := sum_price_le hg Finset.univ hY
  have hS₂le : εJ g * ∑ i ∈ S₂, t i ^ r g ≤ price g X - price g (fun y => ∑ j, Y j y) := by
    calc εJ g * ∑ i ∈ S₂, t i ^ r g = ∑ i ∈ S₂, εJ g * t i ^ r g := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S₂, priceDist g ((D i).indicator X) (Y i) :=
          Finset.sum_le_sum fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le
      _ = ∑ i ∈ S₂, LTFixedRank.L1 g *
            ∫ y, (D i).indicator (fun y => X y ^ p g - (∑ j, Y j y) ^ p g) y :=
          Finset.sum_congr rfl fun i hi =>
            priceDist_indicator_eq hg hY0 hWX (hsuppD i) fun j hji y hy =>
              vanish_of_not_bad ht hPL.packed hsupp hx he hBA (hgoodS i hi) hji hy
      _ ≤ _ := sum_integral_indicator_le hg hX hY hWX S₂ D (fun i => isOpen_ball.measurableSet)
          fun i hi j hj hij => disjoint_of_not_bad ht hsupp hx he
            (hgoodS i (Finset.mem_coe.1 hi)) (hgoodS j (Finset.mem_coe.1 hj)) hij
  have hS₂le' : ∑ i ∈ S₂, t i ^ r g ≤ δ₁ / εJ g * price g X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hεJ]
    linarith
  have hsplit : ∑ i ∈ badSet g t x, t i ^ r g + (∑ i ∈ I, t i ^ r g + ∑ i ∈ S₂, t i ^ r g) =
      ∑ i, t i ^ r g := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_add_sum_compl]
  have hweight : (1 - εJ g) * price g X ≤ ∑ i ∈ I, t i ^ r g := by
    have h1 := mul_le_mul_of_nonneg_right hδ hP
    rw [add_mul, add_mul] at h1
    rw [sub_mul, one_mul]
    linarith
  -- reindexing the selected family
  have hre : ∀ f : Fin m → ℝ, ∑ k, f (I.equivFin.symm k) = ∑ i ∈ I, f i := fun f =>
    (Equiv.sum_comp I.equivFin.symm (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
  have hne : ∀ k l : Fin I.card, k ≠ l →
      (I.equivFin.symm k : Fin m) ≠ (I.equivFin.symm l : Fin m) := fun k l hkl h =>
    hkl (I.equivFin.symm.injective (Subtype.ext h))
  have hgood : ∀ k, (I.equivFin.symm k : Fin m) ∉ badSet g t x := fun k =>
    hgoodI _ (I.equivFin.symm k).2
  refine ⟨I.card, fun k => Y (I.equivFin.symm k), fun k => c (I.equivFin.symm k),
    fun k => t (I.equivFin.symm k), fun k => ht _, fun k => hT _, ?_, ?_, ?_, ?_,
    fun k => hYp _, fun k => (Finset.mem_filter.1 (I.equivFin.symm k).2).2⟩
  · intro y
    rw [hre fun i => Y i y]
    calc ∑ i ∈ I, Y i y ≤ ∑ i, Y i y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hY0 i y
      _ ≤ X y := hWX y
  · intro k l hkl y
    by_contra hcon
    obtain ⟨h1, -⟩ := hPL.packed _ _ (hne k l hkl) y y (not_or.1 hcon).1 (not_or.1 hcon).2
    rw [dist_self, mul_zero] at h1
    exact absurd h1 (not_le.2 (Scales.A_pos hg))
  · intro k l hkl
    exact sep_of_not_bad ht hsupp hx he (hgood k) (hgood l) (hne k l hkl)
  · rw [hre fun i => t i ^ r g]
    exact hweight

end LTSmallExp.Selection.Extract
