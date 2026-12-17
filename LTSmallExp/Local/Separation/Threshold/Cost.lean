import LTSmallExp.Local.Separation.Threshold.Tail
import LTSmallExp.Local.Separation.Threshold.CostScales
import LTSmallExp.Local.Separation.Rough
import LTSmallExp.Local.Separation.Static

/-!
# The cost of the strip rows (paper, lines 945–951)

Plan: `docs/blueprint/local-separation.md` §2, step 1. A row `i` of the strip is removed first
and paid by (strip) with `v = v_i = p_i D_i`, `D_i = min_{j ≠ i} |x_i - x_j|`, at the price
`C g (T + (1 + v_i)²) e^{-2v_i}`; if `i` is not good it also costs `e^{-F₀/2}` in (extra).

* `nnPole g b Z x i = v_i` (zero when there is no other site);
* `stripCost C g b Z x i`: the sum of the two costs;
* `stripCost_sum_le`: around any site the costs of all candidates, the sites of `J(2R)` other
  than the centre, sum to at most `e^{T'/50}`. The candidates have `σ_i ≥ -2T'` ((static) against
  the centre) and their nearest neighbours lie in `J(e^{.8T'})`; (rough) applies to them. By
  (pairs) and (hlocal) the pair bounds `e^{-2v_i}/((1 + v_i)²(1 + 20T))` sum to `O(T/g)`; rows with
  `v_i ≤ 2T'` cost a polynomial in `T'` times their pair bound, bad rows (`v_i < 30A`) cost
  `e^{O(A)}` times it, and the rows with `v_i > 2T'` cost `O(g T e^{-2T'})` each, with
  `O(e^{1.2T'})` of them by packing.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

variable {m : ℕ}

/-- `v_i = p_i D_i` with `D_i = min_{j ≠ i} |x_i - x_j|`. -/
def nnPole (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : ℝ :=
  ⨅ j : {j : Fin m // j ≠ i}, poleAt g b Z x i * dist (x i) (x j)

open Classical in
/-- The cost of removing the strip row `i`: the error of (strip) with `v = v_i`, and `e^{-F₀/2}`
if `i` is not good. -/
def stripCost (C g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : ℝ :=
  C * g * (Scales.T g + (1 + nnPole g b Z x i) ^ 2) * Real.exp (-(2 * nnPole g b Z x i)) +
    if IsGood g b Z x i then 0 else Real.exp (-(Scales.F₀ g / 2))

open LTFixedRank.Exps (r)

namespace StripCost

/-- The pair bound `e^{-2v}/((1 + v)²(1 + 20T))` of a row with `v_i = v`. -/
def candPair (g v : ℝ) : ℝ := Real.exp (-(2 * v)) / ((1 + v) ^ 2 * (1 + 20 * Scales.T g))

theorem candPair_nonneg {g v : ℝ} (hg : 0 < g) (hv : 0 ≤ v) : 0 ≤ candPair g v := by
  have := Scales.T_pos hg
  unfold candPair
  positivity

theorem mem_sitesNear {x : Fin m → Plane} {c : Plane} {u : ℝ} {i : Fin m} :
    i ∈ sitesNear x c u ↔ dist (x i) c ≤ u := by
  simp [sitesNear]

/-! ### Nearest neighbours -/

/-- In a finite set containing a point other than `i`, some such point is nearest to `x i`. -/
theorem exists_nearest {ι : Type*} (x : ι → Plane) (S : Finset ι) (i : ι) (h : ∃ j ∈ S, j ≠ i) :
    ∃ j ∈ S, j ≠ i ∧ ∀ l ∈ S, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l) := by
  classical
  obtain ⟨j₀, hj₀, hj₀i⟩ := h
  obtain ⟨j, hj, hmin⟩ := (S.erase i).exists_min_image (fun l => dist (x i) (x l))
    ⟨j₀, Finset.mem_erase.2 ⟨hj₀i, hj₀⟩⟩
  exact ⟨j, (Finset.mem_erase.1 hj).2, (Finset.mem_erase.1 hj).1,
    fun l hl hli => hmin l (Finset.mem_erase.2 ⟨hli, hl⟩)⟩

theorem nnPole_nonneg {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i : Fin m}
    (hp : 0 ≤ poleAt g b Z x i) : 0 ≤ nnPole g b Z x i :=
  Real.iInf_nonneg fun _ => mul_nonneg hp dist_nonneg

theorem nnPole_le {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j : Fin m}
    (hp : 0 ≤ poleAt g b Z x i) (hji : j ≠ i) :
    nnPole g b Z x i ≤ poleAt g b Z x i * dist (x i) (x j) :=
  ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact mul_nonneg hp dist_nonneg⟩
    (⟨j, hji⟩ : {j : Fin m // j ≠ i})

/-- With `j` a nearest neighbour of `i`, `v_i = p_i |x_i - x_j|`. -/
theorem nnPole_eq {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j : Fin m}
    (hp : 0 ≤ poleAt g b Z x i) (hji : j ≠ i)
    (hj : ∀ l, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l)) :
    nnPole g b Z x i = poleAt g b Z x i * dist (x i) (x j) := by
  refine le_antisymm (nnPole_le hp hji) ?_
  have : Nonempty {l : Fin m // l ≠ i} := ⟨⟨j, hji⟩⟩
  exact le_ciInf fun l => mul_le_mul_of_nonneg_left (hj l l.2) hp

/-! ### The pair bounds of the candidates -/

/-- **The pair bounds of the candidates** ((pairs)): let all marks be `≤ 0`, let every site of `K`
have another site of `K`, and let the sites of `S ⊆ K` have their nearest neighbours in `K` and
marks `σ_i ≥ max(-20T, -25T + 2)` with `e^{r(σ_i - 2)} ≥ 1/2`. Then the pair bounds of the sites
of `S` sum to at most `2C P(K)`, with `C` the constant of (pairs). -/
theorem sum_candPair_le : ∃ Cp > 0, ∀ (g b : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane)
    (K S : Finset (Fin m)), Function.Injective x → 0 < g →
    (∀ i, 0 < poleAt g b Z x i) → (∀ i, markAt g b Z x i ≤ 0) → S ⊆ K →
    (∀ i ∈ K, ∃ j ∈ K, j ≠ i) →
    (∀ i ∈ S, ∃ j ∈ K, j ≠ i ∧ ∀ l, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l)) →
    (∀ i ∈ S, -(20 * Scales.T g) ≤ markAt g b Z x i) →
    (∀ i ∈ S, -(25 * Scales.T g) + 2 ≤ markAt g b Z x i) →
    (∀ i ∈ S, 1 / 2 ≤ Real.exp (r g * (markAt g b Z x i - 2))) →
    ∑ i ∈ S, candPair g (nnPole g b Z x i) ≤ 2 * Cp * excessInt g b Z x K := by
  obtain ⟨Cp, hCp, hpairs⟩ := pairs
  refine ⟨Cp, hCp, ?_⟩
  intro g b Z m x K S hx hg hp hσ hSK hK hnear h20 h25 hhalf
  have hT := Scales.T_pos hg
  have hex : ∀ i : K, ∃ j : K, j ≠ i ∧
      ∀ l : K, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l) := by
    intro i
    obtain ⟨j₀, hj₀, hj₀i⟩ := hK i i.2
    obtain ⟨j, -, hji, hj⟩ := exists_nearest (fun l : K => x l) Finset.univ i
      ⟨⟨j₀, hj₀⟩, Finset.mem_univ _, fun h => hj₀i (congrArg Subtype.val h)⟩
    exact ⟨j, hji, fun l hl => hj l (Finset.mem_univ _) hl⟩
  choose nn hnn_ne hnn using hex
  set s : K → ℝ := fun i => max (markAt g b Z x i) (-(20 * Scales.T g))
  set y : K → Plane := fun i => x i
  set F : K → ℝ := fun i => Real.exp (r g * (s i - 2)) *
      Real.exp (-(2 * (Real.exp (s i) * dist (y i) (y (nn i))))) /
        ((1 + Real.exp (s i) * dist (y i) (y (nn i))) ^ 2 * (1 + |s i - s (nn i)|)) with hF
  have h : ∑ i ∈ Finset.univ.filter (fun i : K => -(25 * Scales.T g) + 2 ≤ s i), F i ≤
      Cp * excessInt g b Z x K :=
    hpairs s y (hx.comp Subtype.val_injective) nn (30 * Scales.T g) (r g)
      (-(25 * Scales.T g)) hnn_ne (fun i j hji => hnn i j hji) (by positivity)
      (LTFixedRank.Exps.r_pos hg).le
  have hs_le : ∀ i, s i ≤ 0 := fun i => max_le (hσ i) (by linarith)
  have hs_ge : ∀ i, -(20 * Scales.T g) ≤ s i := fun i => le_max_right _ _
  have hF0 : ∀ i, 0 ≤ F i := fun i => by
    simp only [hF]
    have : 0 ≤ Real.exp (s i) * dist (y i) (y (nn i)) := by positivity
    positivity
  -- the term of a candidate in (pairs) is at least half its pair bound
  have hterm : ∀ i ∈ S.subtype (· ∈ K), candPair g (nnPole g b Z x i) ≤ 2 * F i := by
    intro i hi
    have hiS : (i : Fin m) ∈ S := Finset.mem_subtype.1 hi
    obtain ⟨j, hjK, hji, hj⟩ := hnear i hiS
    have hsi : s i = markAt g b Z x i := max_eq_left (h20 i hiS)
    have hd : dist (y i) (y (nn i)) = dist (x i) (x j) := by
      refine le_antisymm (hnn i ⟨j, hjK⟩ fun h => hji (congrArg Subtype.val h)) ?_
      exact hj _ fun h => hnn_ne i (Subtype.ext h)
    have hv : Real.exp (s i) * dist (y i) (y (nn i)) = nnPole g b Z x i := by
      rw [hd, hsi, nnPole_eq (hp i).le hji hj, markAt, Real.exp_log (hp i)]
    have hab : |s i - s (nn i)| ≤ 20 * Scales.T g := by
      rw [abs_le]
      constructor <;> linarith [hs_le i, hs_ge i, hs_le (nn i), hs_ge (nn i)]
    have hE : 1 / 2 ≤ Real.exp (r g * (s i - 2)) := by rw [hsi]; exact hhalf i hiS
    have hv0 : 0 ≤ nnPole g b Z x i := nnPole_nonneg (hp i).le
    simp only [hF]
    rw [hv]
    unfold candPair
    calc Real.exp (-(2 * nnPole g b Z x i)) /
          ((1 + nnPole g b Z x i) ^ 2 * (1 + 20 * Scales.T g))
        ≤ Real.exp (-(2 * nnPole g b Z x i)) /
          ((1 + nnPole g b Z x i) ^ 2 * (1 + |s i - s (nn i)|)) := by gcongr
      _ ≤ (2 * Real.exp (r g * (s i - 2))) * (Real.exp (-(2 * nnPole g b Z x i)) /
          ((1 + nnPole g b Z x i) ^ 2 * (1 + |s i - s (nn i)|))) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hsub : S.subtype (· ∈ K) ⊆
      Finset.univ.filter (fun i : K => -(25 * Scales.T g) + 2 ≤ s i) := by
    intro i hi
    have hiS : (i : Fin m) ∈ S := Finset.mem_subtype.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [show s i = markAt g b Z x i from max_eq_left (h20 i hiS)]
    exact h25 i hiS
  calc ∑ i ∈ S, candPair g (nnPole g b Z x i)
      = ∑ i ∈ S.subtype (· ∈ K), candPair g (nnPole g b Z x i) :=
        (Finset.sum_subtype_of_mem (fun j => candPair g (nnPole g b Z x j))
          fun i hi => hSK hi).symm
    _ ≤ ∑ i ∈ S.subtype (· ∈ K), 2 * F i := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : K => -(25 * Scales.T g) + 2 ≤ s i), 2 * F i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by linarith [hF0 i]
    _ = 2 * ∑ i ∈ Finset.univ.filter (fun i : K => -(25 * Scales.T g) + 2 ≤ s i), F i := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (Cp * excessInt g b Z x K) := by gcongr
    _ = 2 * Cp * excessInt g b Z x K := by ring

/-! ### The cost of one row -/

/-- `(1 + v)² ≤ e^v` for `v ≥ 4`. -/
theorem one_add_sq_le_exp {v : ℝ} (hv : 4 ≤ v) : (1 + v) ^ 2 ≤ Real.exp v := by
  have h := Real.quadratic_le_exp_of_nonneg (x := v / 2) (by linarith)
  have h1 : 1 + v ≤ Real.exp (v / 2) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v - 4) (by linarith : (0 : ℝ) ≤ v)]
  calc (1 + v) ^ 2 ≤ Real.exp (v / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    _ = Real.exp v := by rw [← Real.exp_nat_mul]; ring_nf

/-- The error of (strip): a polynomial in `T'` times the pair bound if `v ≤ 2T'`, and at most
`C g (T + 1) e^{-2T'}` if `v > 2T'`. -/
theorem strip_term_le {C g v : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (ht : 2 ≤ sepT g) (hv : 0 ≤ v) :
    C * g * (Scales.T g + (1 + v) ^ 2) * Real.exp (-(2 * v)) ≤
      C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
          (1 + 20 * Scales.T g) * candPair g v +
        C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by
  have hT := Scales.T_pos hg
  have hcp : 0 ≤ candPair g v := candPair_nonneg hg hv
  have hpair : candPair g v * ((1 + v) ^ 2 * (1 + 20 * Scales.T g)) = Real.exp (-(2 * v)) := by
    unfold candPair
    field_simp
  have hE : 0 ≤ C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by positivity
  rcases le_or_gt v (2 * sepT g) with hv2 | hv2
  · have h1 : (1 + v) ^ 2 ≤ (1 + 2 * sepT g) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc C * g * (Scales.T g + (1 + v) ^ 2) * Real.exp (-(2 * v))
        = C * g * ((Scales.T g + (1 + v) ^ 2) * (1 + v) ^ 2) * (1 + 20 * Scales.T g) *
            candPair g v := by
          rw [← hpair]; ring
      _ ≤ C * g * ((Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2) *
            (1 + 20 * Scales.T g) * candPair g v := by gcongr
      _ = C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) * candPair g v := by ring
      _ ≤ _ := le_add_of_nonneg_right hE
  · have hsq := one_add_sq_le_exp (by linarith : (4 : ℝ) ≤ v)
    have ha : 1 ≤ (1 + v) ^ 2 := by nlinarith
    have h1 : Scales.T g + (1 + v) ^ 2 ≤ (Scales.T g + 1) * (1 + v) ^ 2 := by
      nlinarith [mul_nonneg hT.le (sub_nonneg.2 ha)]
    have h2 : (1 + v) ^ 2 * Real.exp (-(2 * v)) ≤ Real.exp (-(2 * sepT g)) := by
      calc (1 + v) ^ 2 * Real.exp (-(2 * v)) ≤ Real.exp v * Real.exp (-(2 * v)) := by gcongr
        _ = Real.exp (-v) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(2 * sepT g)) := Real.exp_le_exp.2 (by linarith)
    have hF : 0 ≤ C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
        (1 + 20 * Scales.T g) * candPair g v := by positivity
    calc C * g * (Scales.T g + (1 + v) ^ 2) * Real.exp (-(2 * v))
        ≤ C * g * ((Scales.T g + 1) * (1 + v) ^ 2) * Real.exp (-(2 * v)) := by gcongr
      _ = C * g * (Scales.T g + 1) * ((1 + v) ^ 2 * Real.exp (-(2 * v))) := by ring
      _ ≤ C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hF

/-- A bad row (`v < 30A`) pays `e^{-F₀/2} ≤ e^{60A} (1 + 30A)² (1 + 20T)` times its pair bound. -/
theorem bad_term_le {g v : ℝ} (hg : 0 < g) (hv : 0 ≤ v) (hvA : v ≤ 30 * Scales.A g) :
    Real.exp (-(Scales.F₀ g / 2)) ≤
      Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g) *
        candPair g v := by
  have hT := Scales.T_pos hg
  have hF := Scales.F₀_pos hg
  have h1 : Real.exp (-(Scales.F₀ g / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g) *
      candPair g v = (Real.exp (60 * Scales.A g) * Real.exp (-(2 * v))) *
        ((1 + 30 * Scales.A g) ^ 2 / (1 + v) ^ 2) := by
    unfold candPair
    field_simp
  rw [h2]
  have h3 : 1 ≤ Real.exp (60 * Scales.A g) * Real.exp (-(2 * v)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have h4 : 1 ≤ (1 + 30 * Scales.A g) ^ 2 / (1 + v) ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact h1.trans (one_le_mul_of_one_le_of_one_le h3 h4)

/-- The cost of one candidate row against its pair bound. -/
theorem stripCost_le_of {C g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i : Fin m}
    (hC : 0 ≤ C) (hg : 0 < g) (ht : 2 ≤ sepT g) (hv : 0 ≤ nnPole g b Z x i)
    (hbad : ¬ IsGood g b Z x i → nnPole g b Z x i ≤ 30 * Scales.A g) :
    stripCost C g b Z x i ≤
      (C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          candPair g (nnPole g b Z x i) +
        C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by
  have hT := Scales.T_pos hg
  have hA := Scales.A_pos hg
  have hcp := candPair_nonneg hg hv
  have h1 := strip_term_le hC hg ht hv
  unfold stripCost
  rw [add_mul]
  split_ifs with hgood
  · have h3 : 0 ≤ Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 *
        (1 + 20 * Scales.T g) * candPair g (nnPole g b Z x i) := by positivity
    linarith
  · have h2 := bad_term_le hg hv (hbad hgood)
    linarith

end StripCost

/-! ### The sum of the costs -/

open StripCost in
/-- **The candidates are cheap on the whole** (lines 947–950): around any site the strip costs of
the sites of `J(2R)` other than the centre sum to at most `e^{T'/50}`. -/
theorem stripCost_sum_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ C : ℝ, 0 < C → ∃ ν₀ > 0,
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i₀ : Fin m,
          ∑ i ∈ (sitesNear x (x i₀) (2 * thrR g)).erase i₀, stripCost C g b Z x i ≤
            Real.exp (sepT g / 50) := by
  intro b csep hb hcsep C hC
  obtain ⟨Cp, hCp, hpair⟩ := sum_candPair_le
  obtain ⟨ν₁, Ch, hν₁, hCh, hloc⟩ := hlocal b csep hb hcsep
  obtain ⟨ν₂, hν₂, hst⟩ := pair_static b csep hb hcsep
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, fun ν hν hνle => ?_⟩
  filter_upwards [hloc ν hν (hνle.trans (min_le_left _ _)),
    hst ν hν (hνle.trans (min_le_right _ _)), self_mem_nhdsWithin, eventually_le_sepT 2,
    eventually_two_thrR_le, eventually_four_thrR_le, eventually_log_cB_div_ge,
    eventually_half_le_exp_r, eventually_cost_total_le C Cp Ch csep hC hCp hCh hcsep]
    with g hloc' hst' hg ht h2R h4R hlog hhalf htot
  have hg : 0 < g := hg
  intro n Cs lam ε Z m x hH i₀
  have hT : Scales.T g = 1000 * sepT g := T_eq_sepT g
  have hR0 : 0 < thrR g := Real.exp_pos _
  have hx : Function.Injective x := injective_of_localCores hcsep hH.cores
  have hp : ∀ i, 0 < poleAt g b Z x i := hH.cores.pole_pos
  have hσ0 : ∀ i, markAt g b Z x i ≤ 0 := fun i =>
    Real.log_nonpos (hp i).le (hH.cores.pole_le_one i)
  set Cand := (sitesNear x (x i₀) (2 * thrR g)).erase i₀
  set Kbig := sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000))
  have hcand : ∀ i ∈ Cand, i ≠ i₀ ∧ dist (x i) (x i₀) ≤ 2 * thrR g := fun i hi =>
    ⟨(Finset.mem_erase.1 hi).1, mem_sitesNear.1 (Finset.mem_erase.1 hi).2⟩
  -- (static) against the centre: the marks of the candidates are at least `-2T'`
  have hmk : ∀ i ∈ Cand, -(2 * sepT g) ≤ markAt g b Z x i := by
    intro i hi
    obtain ⟨hii₀, hd⟩ := hcand i hi
    have hdpos : 0 < dist (x i) (x i₀) := lt_of_lt_of_le hcsep (hH.cores.sep i i₀ hii₀)
    have h1 := hst' n Cs lam ε Z m x hH i i₀ hii₀ (hd.trans h2R)
    have h2 := hlog _ hdpos hd
    linarith [hσ0 i₀]
  have hCandK : Cand ⊆ Kbig := fun i hi =>
    mem_sitesNear.2 (by linarith [(hcand i hi).2])
  -- the nearest neighbours of the candidates lie in `J(e^{.8T'})`
  have hnear : ∀ i ∈ Cand, ∃ j ∈ Kbig, j ≠ i ∧
      ∀ l, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l) := by
    intro i hi
    obtain ⟨hii₀, hd⟩ := hcand i hi
    obtain ⟨j, -, hji, hj⟩ := exists_nearest x Finset.univ i
      ⟨i₀, Finset.mem_univ _, Ne.symm hii₀⟩
    refine ⟨j, mem_sitesNear.2 ?_, hji, fun l hl => hj l (Finset.mem_univ _) hl⟩
    have h1 := hj i₀ (Finset.mem_univ _) (Ne.symm hii₀)
    have h2 := dist_triangle (x j) (x i) (x i₀)
    rw [dist_comm (x j) (x i)] at h2
    linarith
  rcases Cand.eq_empty_or_nonempty with hC0 | ⟨c, hc⟩
  · rw [hC0, Finset.sum_empty]
    exact (Real.exp_pos _).le
  have hK2 : ∀ i ∈ Kbig, ∃ j ∈ Kbig, j ≠ i := by
    intro i _
    by_cases hii₀ : i = i₀
    · exact ⟨c, hCandK hc, hii₀ ▸ (hcand c hc).1⟩
    · exact ⟨i₀, mem_sitesNear.2 (by simp; positivity), Ne.symm hii₀⟩
  -- (pairs) and (hlocal)
  have hQ : ∑ i ∈ Cand, candPair g (nnPole g b Z x i) ≤ 2 * Cp * (Ch * Scales.T g / g) := by
    have h := hpair g b Z m x Kbig Cand hx hg hp hσ0 hCandK hK2 hnear
      (fun i hi => by linarith [hmk i hi]) (fun i hi => by linarith [hmk i hi])
      (fun i hi => hhalf.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by linarith [hmk i hi]) (LTFixedRank.Exps.r_pos hg).le)))
    have h' := (hloc' n Cs lam ε Z m x hH i₀).1
    calc _ ≤ 2 * Cp * excessInt g b Z x Kbig := h
      _ ≤ 2 * Cp * (Ch * Scales.T g / g) := by gcongr
  -- the cost of each row
  have hrow : ∀ i ∈ Cand, stripCost C g b Z x i ≤
      (C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          candPair g (nnPole g b Z x i) +
        C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by
    intro i hi
    refine stripCost_le_of hC.le hg ht (nnPole_nonneg (hp i).le) fun hbad => ?_
    have hgood1 : -(3 * Scales.T g) ≤ markAt g b Z x i := by linarith [hmk i hi]
    have : ¬ ∀ j, j ≠ i → 30 * Scales.A g ≤ poleAt g b Z x i * dist (x i) (x j) :=
      fun h => hbad ⟨hgood1, h⟩
    push Not at this
    obtain ⟨j, hji, hj⟩ := this
    exact (nnPole_le (hp i).le hji).trans hj.le
  -- packing
  have hcard : (Cand.card : ℝ) ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 := by
    have h := Selection.card_le_of_separated (sitesNear x (x i₀) (2 * thrR g)) x (x i₀) hcsep
      (fun i hi => mem_sitesNear.1 hi) (fun i _ j _ hij => hH.cores.sep i j hij)
    exact le_trans (by exact_mod_cast Finset.card_erase_le) h
  have hE : 0 ≤ C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)) := by
    have := Scales.T_pos hg
    positivity
  have hP : 0 ≤ C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g) := by
    have := Scales.T_pos hg
    have := Scales.A_pos hg
    positivity
  calc ∑ i ∈ Cand, stripCost C g b Z x i
      ≤ ∑ i ∈ Cand, ((C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          candPair g (nnPole g b Z x i) +
        C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g))) := Finset.sum_le_sum hrow
    _ = (C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          ∑ i ∈ Cand, candPair g (nnPole g b Z x i) +
        Cand.card * (C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          (2 * Cp * (Ch * Scales.T g / g)) +
        (2 * (2 * thrR g) / csep + 1) ^ 2 *
          (C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g))) := by
      gcongr
    _ ≤ Real.exp (sepT g / 50) := htot

end LTSmallExp.Local
