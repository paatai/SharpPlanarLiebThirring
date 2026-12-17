import LTFixedRank.Cut.NextExterior.Cells
import LTFixedRank.Cut.NextExterior.StepCells.Patch

/-!
# Cells of the next stage from a partition of the next cut

`cells_of_partition`: if at the valid indices the next cut `(Ω' n)ᶜ` is the disjoint union of the
old cut `(Ω₀ n)ᶜ`, seed sets of the new sites and addition sets of all sites (both inside `Ω₀ n`),
and `Ω' n = univ` elsewhere, then the old cells, the seeds `V 𝟙_{seed}` and the additions
`V 𝟙_{add}` form the cells of `V 𝟙_{Ω'ᶜ}` (via `poleCells_extend`, patched to `0` off the valid
indices). The analytic seed and addition fields are hypotheses on the indicator pieces.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace StepCells

theorem indicator_iUnion_eq_sum {ι : Type*} [Fintype ι] {A : ι → Set Plane}
    (hA : Pairwise fun i i' => Disjoint (A i) (A i')) (f : Plane → ℝ) (x : Plane) :
    (⋃ i, A i).indicator f x = ∑ i, (A i).indicator f x := by
  classical
  by_cases hx : x ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single i (fun i' _ hne =>
      Set.indicator_of_notMem (fun h => Set.disjoint_left.1 (hA hne) h hi) _)
      (fun h => absurd (Finset.mem_univ i) h), Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hx]
    refine (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem
      (fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)) _).symm

theorem support_indicator_sub {A : Set Plane} (f : Plane → ℝ) :
    Function.support (A.indicator f) ⊆ A := fun x hx => by
  by_contra h; exact hx (Set.indicator_of_notMem h _)

variable {γ : ℕ → ℝ} {V : ℕ → Plane → ℝ} {Ω₀ Ω' : ℕ → Set Plane} {npole d : ℕ}
  {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}

/-- The old cells are supported in the old cut. -/
theorem support_old_sub (P0 : PoleCells γ (fun n => (Ω₀ n)ᶜ.indicator (V n)) npole X s)
    (n : ℕ) (l : Fin npole) :
    Function.support (P0.seed n l + P0.add n l) ⊆ (Ω₀ n)ᶜ := by
  intro x hx hxΩ
  apply hx
  have hsum := congrFun (P0.sum n) x
  simp only [Set.indicator_of_notMem (show x ∉ (Ω₀ n)ᶜ from fun h => h hxΩ),
    Finset.sum_apply, Pi.add_apply] at hsum
  have hnn : ∀ l' ∈ Finset.univ, 0 ≤ P0.seed n l' x + P0.add n l' x := fun l' _ =>
    add_nonneg (P0.seed_nonneg n l' x) (P0.add_nonneg n l' x)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum.symm l (Finset.mem_univ l)

open Classical in
/-- **Cells from a partition of the next cut.** -/
theorem cells_of_partition (hγ : ∀ n, 0 < γ n) (hVm : ∀ n, Measurable (V n))
    (hV0 : ∀ n x, 0 ≤ V n x) (hVp : ∀ n, MemLp (V n) (ENNReal.ofReal (1 + γ n)))
    (P0 : PoleCells γ (fun n => (Ω₀ n)ᶜ.indicator (V n)) npole X s)
    (Xn : ℕ → Fin d → Plane) (sn : ℕ → Fin d → ℝ) (hsn : ∀ n l, 0 < sn n l)
    (P : ℕ → Prop) (hP : ∀ᶠ n in (𝔘 : Filter ℕ), P n) (hbad : ∀ n, ¬ P n → Ω' n = Set.univ)
    (seedS : ℕ → Fin d → Set Plane) (Zset : ℕ → Fin (npole + d) → Set Plane)
    (hseedm : ∀ n l, MeasurableSet (seedS n l)) (hZm : ∀ n i, MeasurableSet (Zset n i))
    (hpart : ∀ n, P n → (Ω' n)ᶜ = (Ω₀ n)ᶜ ∪ (⋃ l, seedS n l) ∪ ⋃ i, Zset n i)
    (hseedΩ : ∀ n, P n → ∀ l, seedS n l ⊆ Ω₀ n) (hZΩ : ∀ n, P n → ∀ i, Zset n i ⊆ Ω₀ n)
    (hseed_disj : ∀ n, P n → Pairwise fun l l' => Disjoint (seedS n l) (seedS n l'))
    (hZ_disj : ∀ n, P n → Pairwise fun i i' => Disjoint (Zset n i) (Zset n i'))
    (hseedZ : ∀ n, P n → ∀ l i, Disjoint (seedS n l) (Zset n i))
    (ρn : ℕ → Fin d → ℝ) (hρn : ∀ n l, 0 < ρn n l)
    (hYi : ∀ n l, Integrable ((seedS n l).indicator (V n)))
    (hYmass : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      ENNReal.ofReal (c * γ n) ≤ ∫⁻ x, ENNReal.ofReal ((seedS n l).indicator (V n) x) ∧
      ∫⁻ x, ENNReal.ofReal ((seedS n l).indicator (V n) x) ≤ ENNReal.ofReal (C * γ n))
    (hYprice : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      price (γ n) (rescale (sn n l) (Xn n l) ((seedS n l).indicator (V n))) Set.univ ≤ C)
    (hYsupp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, (seedS n l).indicator (V n) x ≠ 0 →
      γ n * Real.log (2 + sn n l * ‖x - Xn n l‖) ≤ C)
    (hYpair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal ((seedS n l).indicator (V n) x * (seedS n l).indicator (V n) y *
        Real.log (sn n l * ‖x - y‖ / ρn n l) ^ 2) ≤ ENNReal.ofReal ε)
    (hρlog : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, γ n * |Real.log (ρn n l)| ≤ C)
    (hZi : ∀ n i, Integrable ((Zset n i).indicator (V n)))
    (hZlp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, lpNorm (γ n)
      (rescale (Fin.append (s n) (sn n) i) (Fin.append (X n) (Xn n) i)
        ((Zset n i).indicator (V n))) ≤ ε * γ n)
    (hZlog : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫⁻ x,
      ENNReal.ofReal ((Zset n i).indicator (V n) x * (1 + γ n * Real.log (2 +
        Fin.append (s n) (sn n) i * ‖x - Fin.append (X n) (Xn n) i‖)) ^ 2) ≤
        ENNReal.ofReal (ε * γ n)) :
    ∃ Pc : PoleCells γ (fun n => (Ω' n)ᶜ.indicator (V n)) (npole + d)
        (fun n => Fin.append (X n) (Xn n)) (fun n => Fin.append (s n) (sn n)),
      (∀ n, P n → ∀ i, Pc.seed n i =
        Fin.append (P0.seed n) (fun l => (seedS n l).indicator (V n)) i) ∧
      (∀ n, P n → ∀ i, Pc.add n i = Fin.append (P0.add n) (fun _ => 0) i +
        (Zset n i).indicator (V n)) ∧
      (∀ n, ¬ P n → ∀ i, Pc.seed n i = 0 ∧ Pc.add n i = 0) := by
  set P0' := P0.patch P hP
  set Y : ℕ → Fin d → Plane → ℝ := fun n l => if P n then (seedS n l).indicator (V n) else 0
  set Z : ℕ → Fin (npole + d) → Plane → ℝ := fun n i =>
    if P n then (Zset n i).indicator (V n) else 0
  have hYeq : ∀ n, P n → Y n = fun l => (seedS n l).indicator (V n) := fun n h => by
    funext l; simp [Y, h]
  have hZeq : ∀ n, P n → Z n = fun i => (Zset n i).indicator (V n) := fun n h => by
    funext i; simp [Z, h]
  have hYbad : ∀ n, ¬ P n → ∀ l, Y n l = 0 := fun n h l => by simp [Y, h]
  have hZbad : ∀ n, ¬ P n → ∀ i, Z n i = 0 := fun n h i => by simp [Z, h]
  have hYm : ∀ n l, Measurable (Y n l) := fun n l => by
    by_cases h : P n
    · rw [hYeq n h]; exact (hVm n).indicator (hseedm n l)
    · rw [hYbad n h]; exact measurable_const
  have hZm' : ∀ n i, Measurable (Z n i) := fun n i => by
    by_cases h : P n
    · rw [hZeq n h]; exact (hVm n).indicator (hZm n i)
    · rw [hZbad n h]; exact measurable_const
  have hY0 : ∀ n l x, 0 ≤ Y n l x := fun n l x => by
    by_cases h : P n
    · rw [hYeq n h]; exact Set.indicator_nonneg (fun x _ => hV0 n x) x
    · rw [hYbad n h]; exact le_rfl
  have hZ0 : ∀ n i x, 0 ≤ Z n i x := fun n i x => by
    by_cases h : P n
    · rw [hZeq n h]; exact Set.indicator_nonneg (fun x _ => hV0 n x) x
    · rw [hZbad n h]; exact le_rfl
  have hYp : ∀ n l, MemLp (Y n l) (ENNReal.ofReal (1 + γ n)) := fun n l => by
    by_cases h : P n
    · rw [hYeq n h]; exact (hVp n).indicator (hseedm n l).nullMeasurableSet
    · rw [hYbad n h]; exact MemLp.zero
  have hZp : ∀ n i, MemLp (Z n i) (ENNReal.ofReal (1 + γ n)) := fun n i => by
    by_cases h : P n
    · rw [hZeq n h]; exact (hVp n).indicator (hZm n i).nullMeasurableSet
    · rw [hZbad n h]; exact MemLp.zero
  have hYi' : ∀ n l, Integrable (Y n l) := fun n l => by
    by_cases h : P n
    · rw [hYeq n h]; exact hYi n l
    · rw [hYbad n h]; exact integrable_zero _ _ _
  have hZi' : ∀ n i, Integrable (Z n i) := fun n i => by
    by_cases h : P n
    · rw [hZeq n h]; exact hZi n i
    · rw [hZbad n h]; exact integrable_zero _ _ _
  obtain ⟨c₁, C₁, hc₁, hm₁⟩ := hYmass
  obtain ⟨Cp, hp₁⟩ := hYprice
  obtain ⟨Cs, hs₁⟩ := hYsupp
  have hext := poleCells_extend hγ P0' Xn sn hsn Y ρn hρn hYm hY0 hYp hYi'
    ⟨c₁, C₁, hc₁, by filter_upwards [hm₁, hP] with n hn h; simpa [hYeq n h] using hn⟩
    ⟨Cp, by filter_upwards [hp₁, hP] with n hn h; simpa [hYeq n h] using hn⟩
    ⟨Cs, by filter_upwards [hs₁, hP] with n hn h; simpa [hYeq n h] using hn⟩
    (fun ε hε => by filter_upwards [hYpair ε hε, hP] with n hn h; simpa [hYeq n h] using hn)
    hρlog Z hZm' hZ0 hZp hZi'
    (fun ε hε => by filter_upwards [hZlp ε hε, hP] with n hn h; simpa [hZeq n h] using hn)
    (fun ε hε => by filter_upwards [hZlog ε hε, hP] with n hn h; simpa [hZeq n h] using hn)
    (W := fun n => (Ω' n)ᶜ.indicator (V n)) ?_ ?_ ?_
  · obtain ⟨Pc, hseed, hadd⟩ := hext
    refine ⟨Pc, fun n h i => ?_, fun n h i => ?_, fun n h i => ?_⟩
    · rw [hseed, PoleCells.patch_seed _ _ _ h, hYeq n h]
    · rw [hadd, PoleCells.patch_add _ _ _ h, hZeq n h]
    · rw [hseed, hadd, PoleCells.patch_seed_bad _ _ _ h, PoleCells.patch_add_bad _ _ _ h,
        hZbad n h]
      refine ⟨?_, ?_⟩
      · induction i using Fin.addCases with
        | left l => simp
        | right l => simp [hYbad n h]
      · induction i using Fin.addCases with
        | left l => simp
        | right l => simp
  · -- the sum
    intro n
    by_cases h : P n
    · funext x
      simp only [h, ite_true, Pi.add_apply, Finset.sum_apply, hYeq n h, hZeq n h]
      rw [hpart n h]
      have hd1 : Disjoint (Ω₀ n)ᶜ (⋃ l, seedS n l) :=
        Set.disjoint_left.2 fun x hx hx' => by
          obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx'; exact hx (hseedΩ n h l hl)
      have hd2 : Disjoint ((Ω₀ n)ᶜ ∪ ⋃ l, seedS n l) (⋃ i, Zset n i) := by
        rw [Set.disjoint_union_left]
        refine ⟨Set.disjoint_left.2 fun x hx hx' => ?_, Set.disjoint_iUnion_left.2 fun l =>
          Set.disjoint_iUnion_right.2 fun i => hseedZ n h l i⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'; exact hx (hZΩ n h i hi)
      rw [Set.indicator_union_of_disjoint hd2, Set.indicator_union_of_disjoint hd1]
      simp only
      rw [indicator_iUnion_eq_sum (hseed_disj n h), indicator_iUnion_eq_sum (hZ_disj n h)]
    · funext x
      simp only [h, ite_false, Pi.add_apply, Finset.sum_apply, hbad n h, hYbad n h, hZbad n h]
      simp
  · -- disjointness across sites
    intro n i i' hii'
    by_cases h : P n
    swap
    · have hs0 : P0'.seed n = 0 := PoleCells.patch_seed_bad _ _ _ h
      have ha0 : P0'.add n = 0 := PoleCells.patch_add_bad _ _ _ h
      have hz : ∀ k, Fin.append (fun l => P0'.seed n l + P0'.add n l) (Y n) k + Z n k = 0 := by
        intro k
        rw [hZbad n h k]
        induction k using Fin.addCases with
        | left l => rw [Fin.append_left, hs0, ha0]; simp
        | right l => rw [Fin.append_right, hYbad n h]; simp
      simp [hz]
    have hs1 : P0'.seed n = P0.seed n := PoleCells.patch_seed _ _ _ h
    have ha1 : P0'.add n = P0.add n := PoleCells.patch_add _ _ _ h
    have hsubZ : ∀ k, Function.support (Z n k) ⊆ Zset n k := fun k => by
      rw [hZeq n h]; exact support_indicator_sub _
    have hsubF : ∀ k, Function.support (Fin.append (fun l => P0'.seed n l + P0'.add n l) (Y n) k)
        ⊆ Fin.append (fun l => Function.support (P0.seed n l + P0.add n l)) (seedS n) k := by
      intro k
      induction k using Fin.addCases with
      | left l => rw [Fin.append_left, Fin.append_left, hs1, ha1]
      | right l =>
        rw [Fin.append_right, Fin.append_right, hYeq n h]; exact support_indicator_sub _
    have hsub : ∀ k, Function.support
        (Fin.append (fun l => P0'.seed n l + P0'.add n l) (Y n) k + Z n k) ⊆
        Fin.append (fun l => Function.support (P0.seed n l + P0.add n l)) (seedS n) k ∪
          Zset n k := fun k =>
      (Function.support_add _ _).trans (Set.union_subset_union (hsubF k) (hsubZ k))
    refine Disjoint.mono (hsub i) (hsub i') ?_
    have hold : ∀ l, Function.support (P0.seed n l + P0.add n l) ⊆ (Ω₀ n)ᶜ :=
      support_old_sub P0 n
    have hdZ : ∀ l k, Disjoint (Function.support (P0.seed n l + P0.add n l)) (Zset n k) :=
      fun l k => Set.disjoint_left.2 fun x hx hx' => hold l hx (hZΩ n h k hx')
    have hdS : ∀ l l', Disjoint (Function.support (P0.seed n l + P0.add n l)) (seedS n l') :=
      fun l l' => Set.disjoint_left.2 fun x hx hx' => hold l hx (hseedΩ n h l' hx')
    have hFF : Disjoint
        (Fin.append (fun l => Function.support (P0.seed n l + P0.add n l)) (seedS n) i)
        (Fin.append (fun l => Function.support (P0.seed n l + P0.add n l)) (seedS n) i') := by
      induction i using Fin.addCases with
      | left l =>
        induction i' using Fin.addCases with
        | left l' =>
          rw [Fin.append_left, Fin.append_left]
          exact P0.disjoint n (fun he => hii' (by rw [he]))
        | right l' => rw [Fin.append_left, Fin.append_right]; exact hdS l l'
      | right l =>
        induction i' using Fin.addCases with
        | left l' => rw [Fin.append_right, Fin.append_left]; exact (hdS l' l).symm
        | right l' =>
          rw [Fin.append_right, Fin.append_right]
          exact hseed_disj n h (fun he => hii' (by rw [he]))
    have hFZ : ∀ k k', Disjoint
        (Fin.append (fun l => Function.support (P0.seed n l + P0.add n l)) (seedS n) k)
        (Zset n k') := by
      intro k k'
      induction k using Fin.addCases with
      | left l => rw [Fin.append_left]; exact hdZ l k'
      | right l => rw [Fin.append_right]; exact hseedZ n h l k'
    exact Disjoint.union_left (Disjoint.union_right hFF (hFZ i i'))
      (Disjoint.union_right (hFZ i' i).symm (hZ_disj n h hii'))
  · -- seed and addition of one site
    intro n i
    by_cases h : P n
    swap
    · have hs0 : P0'.seed n = 0 := PoleCells.patch_seed_bad _ _ _ h
      rw [hZbad n h i]
      induction i using Fin.addCases with
      | left l => rw [Fin.append_left, hs0]; simp
      | right l => rw [Fin.append_right, hYbad n h]; simp
    have hs1 : P0'.seed n = P0.seed n := PoleCells.patch_seed _ _ _ h
    have ha1 : P0'.add n = P0.add n := PoleCells.patch_add _ _ _ h
    rw [hZeq n h]
    induction i using Fin.addCases with
    | left l =>
      rw [Fin.append_left, Fin.append_left, hs1, ha1]
      refine Disjoint.mono_right (Function.support_add _ _) ?_
      refine Disjoint.union_right (P0.seed_add_disjoint n l) ?_
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      have hx1 : x ∈ Function.support (P0.seed n l + P0.add n l) := by
        simp only [Function.mem_support, Pi.add_apply] at hx ⊢
        have := P0.seed_nonneg n l x; have := P0.add_nonneg n l x
        intro h0; exact hx (by linarith)
      exact support_old_sub P0 n l hx1 (hZΩ n h _ (support_indicator_sub _ hx'))
    | right l =>
      rw [Fin.append_right, Fin.append_right, hYeq n h, zero_add]
      exact Disjoint.mono (support_indicator_sub _) (support_indicator_sub _) (hseedZ n h l _)

end StepCells

end LTFixedRank
