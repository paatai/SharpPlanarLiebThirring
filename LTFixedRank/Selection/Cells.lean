import LTFixedRank.Selection.DropLemma
import LTFixedRank.Selection.Concentration
import LTFixedRank.Selection.Cells.Sequence

/-!
# Selecting the charge cells

Paper, Section 2.1, "At step `j` boost the unused potential" up to "unused price `o(1)`".
Units `1 ≥ a_1 ≥ ⋯ ≥ a_d` with `a_d^r ≥ c > 0`; a potential `Y` with
`𝒫(Y) ≤ Σ a_i^r + o(1)` and `λ_i(B_Y(a_i)) ≥ 1 - o(1)` contains disjoint cells `E_i` with native
momenta `P_i` (`P_i^r = a_i^r + o(1)`), centres `x_i`, prices `a_i^r + o(1)`, rows
`∫ G_{P_i}(x_i - y) Y(y) dy ≥ 1 - o(1)` over `E_i`, unused price `o(1)`, and each rescaled cell
concentrates at one scale.

The proof iterates `seq_step` (one boost, centre, shell and interlacing step, in
`Selection/Cells/Step.lean` and `Selection/Cells/Core.lean`) `d` times, removing each new cell
from the unused potential; the price comparison then forces every selected price to
`a_j^r + o(1)`, and `one_scale` applies to every rescaled cell.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

/-- Output of the selection: cells, centres and native momenta along the sequence. -/
structure Selection (γ : ℕ → ℝ) (d : ℕ) (a : ℕ → Fin d → ℝ) (Y : ℕ → Plane → ℝ) where
  E : ℕ → Fin d → Set Plane
  x : ℕ → Fin d → Plane
  P : ℕ → Fin d → ℝ
  v : ℕ → Fin d → ℝ
  measurable : ∀ n i, MeasurableSet (E n i)
  disjoint : ∀ n, Pairwise fun i j => Disjoint (E n i) (E n j)
  P_pos : ∀ n i, 0 < P n i
  momentum : ∀ i, IsO1 fun n => P n i ^ Exps.r (γ n) - a n i ^ Exps.r (γ n)
  price_cell : ∀ i, IsO1 fun n => price (γ n) (Y n) (E n i) - a n i ^ Exps.r (γ n)
  price_unused : IsO1 fun n => price (γ n) (Y n) (⋃ i, E n i)ᶜ
  row : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    1 - ε ≤ ∫ y in E n i, freeKernel (P n i) (x n i - y) * Y n y
  one_scale : ∀ i, OneScale γ (fun n => rescale (P n i) (x n i) ((E n i).indicator (Y n)))
    (fun n => v n i)

namespace Cells

/-! ### Bookkeeping -/

/-- The unused potential after `k` steps. -/
def unusedPot (Y : ℕ → Plane → ℝ) (k : ℕ) (E : ℕ → ℕ → Set Plane) (n : ℕ) : Plane → ℝ :=
  (⋃ i ∈ Finset.range k, E i n)ᶜ.indicator (Y n)

theorem potInt_mono {γ : ℝ} (hγ : 0 < γ) {V W : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVW : ∀ x, V x ≤ W x) (hWi : Integrable fun x => W x ^ Exps.p γ) (A : Set Plane) :
    potInt γ V A ≤ potInt γ W A :=
  integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hV0 x) _)
    hWi.integrableOn (Eventually.of_forall fun x =>
      Real.rpow_le_rpow (hV0 x) (hVW x) (Exps.p_pos hγ).le)

theorem price_mono {γ : ℝ} (hγ : 0 < γ) {V W : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVW : ∀ x, V x ≤ W x) (hWi : Integrable fun x => W x ^ Exps.p γ) (A : Set Plane) :
    price γ V A ≤ price γ W A :=
  mul_le_mul_of_nonneg_left (potInt_mono hγ hV0 hVW hWi A) ENNReal.toReal_nonneg

theorem setIntegral_indicator_mul (A B : Set Plane) (hB : MeasurableSet B) (g V : Plane → ℝ) :
    ∫ x in A, g x * B.indicator V x = ∫ x in A ∩ B, g x * V x := by
  rw [← setIntegral_indicator hB]
  congr 1; ext x; by_cases hx : x ∈ B <;> simp [hx]

theorem potInt_indicator' {γ : ℝ} (hγ : 0 < γ) (A : Set Plane) {B : Set Plane}
    (hB : MeasurableSet B) (V : Plane → ℝ) :
    potInt γ (B.indicator V) A = potInt γ V (A ∩ B) := by
  rw [potInt, potInt, ← setIntegral_indicator hB]
  congr 1; ext x
  by_cases hx : x ∈ B
  · simp [hx]
  · simp [hx, Real.zero_rpow (Exps.p_pos hγ).ne']

/-- The elementary price comparison at the end of the selection. -/
theorem price_compare {d : ℕ} (A π Pr : Fin d → ℝ) (u S ε B : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) (hPA : ∀ i, A i ≤ Pr i) (hPB : ∀ i, Pr i ≤ B)
    (hπ : ∀ i, (1 - ε) * Pr i ≤ π i) (hS : S = ∑ i, π i + u) (hu : 0 ≤ u)
    (hSle : S ≤ ∑ i, A i + ε) :
    u ≤ ε * (1 + d) ∧ ∀ i, |π i - A i| ≤ ε * (1 + d) ∧ |Pr i - A i| ≤ ε * (1 + d + B) := by
  have hsumA : ∑ i, A i ≤ d := by
    calc ∑ i, A i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hA1 i
      _ = d := by simp
  have hsumA0 : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  have hπA : ∀ i, (1 - ε) * A i ≤ π i := fun i =>
    (mul_le_mul_of_nonneg_left (hPA i) (by linarith)).trans (hπ i)
  have hsumπ : (1 - ε) * ∑ i, A i ≤ ∑ i, π i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hπA i
  have hεA : ε * ∑ i, A i ≤ ε * d := mul_le_mul_of_nonneg_left hsumA hε
  have hu' : u ≤ ε * (1 + d) := by nlinarith
  refine ⟨hu', fun i => ?_⟩
  have hsplit : ∑ k, π k = π i + ∑ k ∈ Finset.univ.erase i, π k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hsplitA : ∑ k, A k = A i + ∑ k ∈ Finset.univ.erase i, A k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have herase : (1 - ε) * ∑ k ∈ Finset.univ.erase i, A k ≤ ∑ k ∈ Finset.univ.erase i, π k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hπA k
  have hrest0 : 0 ≤ ∑ k ∈ Finset.univ.erase i, A k := Finset.sum_nonneg fun k _ => hA k
  have hεe : ε * ∑ k ∈ Finset.univ.erase i, A k ≤ ε * ∑ k, A k :=
    mul_le_mul_of_nonneg_left (by linarith [hA i]) hε
  have hπup : π i ≤ A i + ε * (1 + d) := by nlinarith
  have hπlo : A i - ε ≤ π i := by nlinarith [hπA i, hA1 i, hA i]
  have hPr0 : 0 ≤ Pr i := (hA i).trans (hPA i)
  have hPrup : Pr i ≤ A i + ε * (1 + d + B) := by nlinarith [hπ i, hPB i]
  refine ⟨abs_le.2 ⟨by nlinarith, by linarith⟩, abs_le.2 ⟨by nlinarith [hPA i], by linarith⟩⟩

theorem oneScale_congr {γ : ℕ → ℝ} {Z Z' : ℕ → Plane → ℝ} {v : ℕ → ℝ}
    (h : ∀ᶠ n in (𝔘 : Filter ℕ), Z' n = Z n)
    (hint : ∀ n, IntegrableOn (Z n) (cellAnnulus (γ n) (v n) 0)) (hOS : OneScale γ Z' v) :
    OneScale γ Z v where
  v_pos := hOS.v_pos
  v_lim := hOS.v_lim
  int_ann := hint
  price_out := hOS.price_out.congr' (h.mono fun n hn => by simp only [hn])
  mass_ann := hOS.mass_ann.congr' (h.mono fun n hn => by simp only [hn])
  small_disc := by
    obtain ⟨C, hC⟩ := hOS.small_disc
    exact ⟨C, by filter_upwards [hC, h] with n h1 h2; rwa [h2] at h1⟩
  log_moment := fun ε hε => by
    filter_upwards [hOS.log_moment ε hε, h] with n h1 h2; rwa [h2] at h1
  log_pair := fun ε hε => by
    filter_upwards [hOS.log_pair ε hε, h] with n h1 h2; rwa [h2] at h1
  hs := fun ε hε => by
    filter_upwards [hOS.hs ε hε, h] with n h1 h2; rwa [h2] at h1

theorem memLp_rescale {γ : ℝ} (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (hVp : MemLp V (ENNReal.ofReal (1 + γ))) :
    MemLp (rescale s x₀ V) (ENNReal.ofReal (1 + γ)) := by
  by_cases h : V =ᵐ[volume] 0
  · exact (MemLp.zero (ε := ℝ)).ae_eq (rescale_ae_zero hs x₀ hVm hV0 h).symm
  · exact (admissible_rescale hγ hs x₀ ⟨hVm, hV0, hVp, h⟩).2.2.1

theorem integrableOn_cellAnnulus {γ' v : ℝ} {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ}
    (hZ : MemLp Z (ENNReal.ofReal (1 + γ))) : IntegrableOn Z (cellAnnulus γ' v 0) := by
  have hsub : cellAnnulus γ' v 0 ⊆ closedBall 0 (refRadius γ' * Real.exp (v / γ')) := by
    intro x hx
    simpa [mem_closedBall, dist_eq_norm] using hx.2
  have hfin : volume (cellAnnulus γ' v 0) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict (cellAnnulus γ' v 0)) :=
    isFiniteMeasure_restrict.2 hfin
  exact (hZ.restrict _).integrable (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))

/-! ### The iteration -/

section Iteration

variable {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ} {Y : ℕ → Plane → ℝ} {C1 : ℝ}

/-- The invariant after `k` selection steps. -/
def StageProp (γ : ℕ → ℝ) (d : ℕ) (a : ℕ → Fin d → ℝ) (Y : ℕ → Plane → ℝ) (C1 : ℝ) (k : ℕ)
    (E : ℕ → ℕ → Set Plane) (x : ℕ → ℕ → Plane) (P : ℕ → ℕ → ℝ) : Prop :=
  (∀ i n, MeasurableSet (E i n)) ∧ (∀ i n, 0 < P i n) ∧
  (∀ n i i', i < k → i' < k → i ≠ i' → Disjoint (E i n) (E i' n)) ∧
  (∀ i (hi : i < d), i < k → ∀ᶠ n in (𝔘 : Filter ℕ), a n ⟨i, hi⟩ ≤ P i n) ∧
  (∀ i < k, ∀ᶠ n in (𝔘 : Filter ℕ), P i n ^ Exps.r (γ n) ≤ 4 * C1) ∧
  (∀ i < k, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    1 - ε ≤ ∫ y in E i n, freeKernel (P i n) (x i n - y) * Y n y) ∧
  (∀ i < k, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    (1 - ε) * P i n ^ Exps.r (γ n) ≤ price (γ n) (Y n) (E i n)) ∧
  (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d, k ≤ i →
    1 - ε ≤ eig (bsMul (unusedPot Y k E n) (a n i)) ((i : ℕ) - k + 1))

theorem measurableSet_biUnion_range {E : ℕ → ℕ → Set Plane} (hE : ∀ i n, MeasurableSet (E i n))
    (k n : ℕ) : MeasurableSet (⋃ i ∈ Finset.range k, E i n) :=
  Finset.measurableSet_biUnion _ fun i _ => hE i n

theorem exists_stage (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (ha : ∀ n i, 0 < a n i) (hanti : ∀ n, Antitone (a n))
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ n i, c ≤ a n i ^ Exps.r (γ n)) (hC1 : 0 < C1)
    (hY : ∀ n, Admissible (γ n) (Y n))
    (hYC : ∀ᶠ n in (𝔘 : Filter ℕ), price (γ n) (Y n) Set.univ ≤ C1)
    (heig : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      1 - ε ≤ eig (bsMul (Y n) (a n i)) ((i : ℕ) + 1)) :
    ∀ k ≤ d, ∃ E x P, StageProp γ d a Y C1 k E x P := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ _ => ∅, fun _ _ => 0, fun _ _ => 1, fun _ _ => MeasurableSet.empty,
      fun _ _ => one_pos, fun _ i _ hi => absurd hi (Nat.not_lt_zero _),
      fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    intro ε hε
    filter_upwards [heig ε hε] with n hn i _
    have : unusedPot Y 0 (fun _ _ => ∅) n = Y n := by
      simp [unusedPot]
    rw [this, Nat.sub_zero]
    exact hn i
  | succ k ih =>
    intro hk
    obtain ⟨E, x, P, hEm, hP, hdisj, hge, hbdd, hrow, hprice, hcount⟩ := ih (by omega)
    set A : ℕ → Set Plane := fun n => ⋃ i ∈ Finset.range k, E i n with hAdef
    have hAm : ∀ n, MeasurableSet (A n) := measurableSet_biUnion_range hEm k
    set U := unusedPot Y k E with hUdef
    have hUeq : ∀ n, U n = (A n)ᶜ.indicator (Y n) := fun n => rfl
    have hUm : ∀ n, Measurable (U n) := fun n => (hY n).1.indicator (hAm n).compl
    have hU0 : ∀ n x, 0 ≤ U n x := fun n x =>
      Set.indicator_nonneg (fun y _ => (hY n).2.1 y) x
    have hUp : ∀ n, MemLp (U n) (ENNReal.ofReal (1 + γ n)) := fun n =>
      (hY n).2.2.1.indicator (hAm n).compl.nullMeasurableSet
    have hUY : ∀ n x, U n x ≤ Y n x := fun n x =>
      Set.indicator_le_self' (fun y _ => (hY n).2.1 y) x
    have hUC : ∀ᶠ n in (𝔘 : Filter ℕ), price (γ n) (U n) Set.univ ≤ C1 := by
      filter_upwards [hYC] with n hn
      exact (price_mono (hγ n) (hU0 n) (hUY n)
        (integrable_rpow_p (hγ n) (hY n).2.1 (hY n).2.2.1) _).trans hn
    set j : Fin d := ⟨k, by omega⟩
    obtain ⟨E', x', P', hE'm, hP', hge', hbdd', hrow', hprice', hcount'⟩ :=
      seq_step hγ hγ0 ha hanti hc0 hc hC1 j U hUm hU0 hUp hUC (by
        intro ε hε
        filter_upwards [hcount ε hε] with n hn i hi
        exact hn i hi)
    refine ⟨fun i n => if i = k then E' n ∩ (A n)ᶜ else E i n,
      fun i n => if i = k then x' n else x i n, fun i n => if i = k then P' n else P i n,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i n
      dsimp only
      split_ifs
      · exact (hE'm n).inter (hAm n).compl
      · exact hEm i n
    · intro i n
      dsimp only
      split_ifs
      · exact hP' n
      · exact hP i n
    · intro n i i' hi hi' hii'
      have hsub : ∀ l < k, E l n ⊆ A n := fun l hl =>
        Set.subset_biUnion_of_mem (u := fun l => E l n) (Finset.mem_range.2 hl)
      by_cases h1 : i = k
      · have h2 : i' ≠ k := fun h => hii' (h1.trans h.symm)
        simp only [h1, h2, if_true, if_false]
        exact Disjoint.mono_right (hsub i' (by omega))
          (Disjoint.mono_left Set.inter_subset_right disjoint_compl_left)
      · by_cases h2 : i' = k
        · simp only [h1, h2, if_true, if_false]
          exact Disjoint.mono_left (hsub i (by omega))
            (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
        · simp only [h1, h2, if_false]
          exact hdisj n i i' (by omega) (by omega) hii'
    · intro i hi hik
      by_cases h : i = k
      · subst h; simpa using hge'
      · simpa [h] using hge i hi (by omega)
    · intro i hik
      by_cases h : i = k
      · subst h; simpa using hbdd'
      · simpa [h] using hbdd i (by omega)
    · intro i hik ε hε
      by_cases h : i = k
      · subst h
        filter_upwards [hrow' ε hε] with n hn
        simp only [if_true]
        rw [hUeq, setIntegral_indicator_mul _ _ (hAm n).compl] at hn
        exact hn
      · simpa [h] using hrow i (by omega) ε hε
    · intro i hik ε hε
      by_cases h : i = k
      · subst h
        filter_upwards [hprice' ε hε] with n hn
        simp only [if_true]
        rw [hUeq, price, potInt_indicator' (hγ n) _ (hAm n).compl] at hn
        exact hn
      · simpa [h] using hprice i (by omega) ε hε
    · intro ε hε
      filter_upwards [hcount' ε hε] with n hn i hi
      have hU' : unusedPot Y (k + 1) (fun i n => if i = k then E' n ∩ (A n)ᶜ else E i n) n =
          (E' n)ᶜ.indicator (U n) := by
        have hA' : ∀ z, z ∈ A n ↔ ∃ i < k, z ∈ E i n := fun z => by simp [hAdef]
        have hmem : ∀ z, z ∈ (⋃ i ∈ Finset.range (k + 1),
            (if i = k then E' n ∩ (A n)ᶜ else E i n)) ↔ z ∈ A n ∨ z ∈ E' n := by
          intro z
          rw [hA' z]
          simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
          constructor
          · rintro ⟨i, hi, hz⟩
            by_cases h : i = k
            · simp only [h, if_true] at hz; exact Or.inr hz.1
            · simp only [h, if_false] at hz; exact Or.inl ⟨i, by omega, hz⟩
          · rintro (⟨i, hi, hz⟩ | hz)
            · exact ⟨i, by omega, by simp only [show i ≠ k by omega, if_false]; exact hz⟩
            · by_cases hzA : z ∈ A n
              · obtain ⟨i, hi, hz'⟩ := (hA' z).1 hzA
                exact ⟨i, by omega, by simp only [show i ≠ k by omega, if_false]; exact hz'⟩
              · exact ⟨k, by omega, by simp only [if_true]; exact ⟨hz, hzA⟩⟩
        ext z
        simp only [unusedPot, hUeq]
        set S := ⋃ i ∈ Finset.range (k + 1), (if i = k then E' n ∩ (A n)ᶜ else E i n) with hSdef
        by_cases h1 : z ∈ A n
        · have hS : z ∈ S := (hmem z).2 (Or.inl h1)
          rw [Set.indicator_of_notMem (show z ∉ Sᶜ from fun h => h hS)]
          by_cases h2 : z ∈ E' n
          · rw [Set.indicator_of_notMem (show z ∉ (E' n)ᶜ from fun h => h h2)]
          · rw [Set.indicator_of_mem (show z ∈ (E' n)ᶜ from h2),
              Set.indicator_of_notMem (show z ∉ (A n)ᶜ from fun h => h h1)]
        · by_cases h2 : z ∈ E' n
          · rw [Set.indicator_of_notMem (show z ∉ Sᶜ from fun h => h ((hmem z).2 (Or.inr h2))),
              Set.indicator_of_notMem (show z ∉ (E' n)ᶜ from fun h => h h2)]
          · have hS : z ∈ Sᶜ := fun h => ((hmem z).1 h).elim h1 h2
            rw [Set.indicator_of_mem hS, Set.indicator_of_mem (show z ∈ (E' n)ᶜ from h2),
              Set.indicator_of_mem (show z ∈ (A n)ᶜ from h1)]
      rw [hU']
      have hki : (k : ℕ) < i := by
        have : k + 1 ≤ (i : ℕ) := hi
        omega
      have := hn i hki
      rwa [show (i : ℕ) - (k + 1) + 1 = (i : ℕ) - k by omega]

end Iteration

/-! ### The selection -/

theorem selection_aux (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (d : ℕ) (a : ℕ → Fin d → ℝ) (ha : ∀ n i, 0 < a n i ∧ a n i ≤ 1)
    (hanti : ∀ n, Antitone (a n)) (hc : ∃ c > 0, ∀ n i, c ≤ a n i ^ Exps.r (γ n))
    (Y : ℕ → Plane → ℝ) (hY : ∀ n, Admissible (γ n) (Y n))
    (hprice : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Y n) Set.univ ≤ ∑ i, a n i ^ Exps.r (γ n) + ε)
    (heig : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      1 - ε ≤ eig (bsMul (Y n) (a n i)) ((i : ℕ) + 1)) :
    Nonempty (Selection γ d a Y) := by
  obtain ⟨c, hc0, hc⟩ := hc
  have hA1 : ∀ n i, a n i ^ Exps.r (γ n) ≤ 1 := fun n i =>
    Real.rpow_le_one (ha n i).1.le (ha n i).2 (Exps.r_pos (hγ n)).le
  have hA0 : ∀ n i, 0 ≤ a n i ^ Exps.r (γ n) := fun n i => Real.rpow_nonneg (ha n i).1.le _
  set C1 : ℝ := d + 1 with hC1def
  have hC1 : 0 < C1 := by positivity
  have hYC : ∀ᶠ n in (𝔘 : Filter ℕ), price (γ n) (Y n) Set.univ ≤ C1 := by
    filter_upwards [hprice 1 one_pos] with n hn
    have : ∑ i, a n i ^ Exps.r (γ n) ≤ d := by
      calc ∑ i, a n i ^ Exps.r (γ n) ≤ ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hA1 n i
        _ = d := by simp
    linarith
  obtain ⟨E, x, P, hEm, hP, hdisj, hge, hbdd, hrow, hpr, -⟩ :=
    exists_stage hγ hγ0 (fun n i => (ha n i).1) hanti hc0 hc hC1 hY hYC heig d le_rfl
  -- cells indexed by `Fin d`
  set E' : ℕ → Fin d → Set Plane := fun n i => E i n with hE'def
  set x' : ℕ → Fin d → Plane := fun n i => x i n
  set P' : ℕ → Fin d → ℝ := fun n i => P i n with hP'def
  have hE'm : ∀ n i, MeasurableSet (E' n i) := fun n i => hEm i n
  have hdisj' : ∀ n, Pairwise fun i j => Disjoint (E' n i) (E' n j) := fun n i j hij =>
    hdisj n i j i.2 j.2 (fun h => hij (Fin.ext h))
  have hge' : ∀ i : Fin d, ∀ᶠ n in (𝔘 : Filter ℕ), a n i ≤ P' n i := fun i => by
    simpa using hge i i.2 i.2
  have hbdd' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d, P' n i ^ Exps.r (γ n) ≤ 4 * C1 :=
    eventually_all.2 fun i => hbdd i i.2
  have hge'' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d, a n i ≤ P' n i := eventually_all.2 hge'
  have hpr' : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      (1 - ε) * P' n i ^ Exps.r (γ n) ≤ price (γ n) (Y n) (E' n i) := fun ε hε =>
    eventually_all.2 fun i => hpr i i.2 ε hε
  -- the price decomposition
  have hdecomp : ∀ n, price (γ n) (Y n) Set.univ =
      ∑ i, price (γ n) (Y n) (E' n i) + price (γ n) (Y n) (⋃ i, E' n i)ᶜ := by
    intro n
    have hYi := integrable_rpow_p (hγ n) (hY n).2.1 (hY n).2.2.1
    have hU : MeasurableSet (⋃ i, E' n i) := MeasurableSet.iUnion fun i => hE'm n i
    simp only [price, potInt, setIntegral_univ]
    rw [← integral_add_compl hU hYi, integral_iUnion_fintype (hE'm n) (hdisj' n)
      (fun i => hYi.integrableOn), mul_add, Finset.mul_sum]
  have hcmp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Y n) (⋃ i, E' n i)ᶜ ≤ ε * (1 + d) ∧ ∀ i : Fin d,
        |price (γ n) (Y n) (E' n i) - a n i ^ Exps.r (γ n)| ≤ ε * (1 + d) ∧
        |P' n i ^ Exps.r (γ n) - a n i ^ Exps.r (γ n)| ≤ ε * (1 + d + 4 * C1) := by
    intro ε hε
    set ε' := min ε 1
    have hε'0 : 0 < ε' := lt_min hε one_pos
    filter_upwards [hprice ε' hε'0, hpr' ε' hε'0, hge'', hbdd'] with n h1 h2 h3 h4
    have hu0 : 0 ≤ price (γ n) (Y n) (⋃ i, E' n i)ᶜ := price_nonneg _ (hY n).2.1 _
    obtain ⟨hu, hi⟩ := price_compare (fun i => a n i ^ Exps.r (γ n))
      (fun i => price (γ n) (Y n) (E' n i)) (fun i => P' n i ^ Exps.r (γ n)) _ _ ε' (4 * C1)
      hε'0.le (min_le_right _ _) (hA0 n) (hA1 n)
      (fun i => Real.rpow_le_rpow (ha n i).1.le (h3 i) (Exps.r_pos (hγ n)).le) h4 h2
      (hdecomp n) hu0 h1
    have hε'ε : ε' ≤ ε := min_le_left _ _
    refine ⟨hu.trans (by gcongr), fun i => ⟨(hi i).1.trans (by gcongr),
      (hi i).2.trans (by gcongr)⟩⟩
  have hO1 : ∀ (f : ℕ → ℝ) (K : ℝ), 0 < K → (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), |f n| ≤ ε * K) →
      IsO1 f := by
    intro f K hK h
    rw [isO1_iff]
    intro ε hε
    filter_upwards [h (ε / (2 * K)) (by positivity)] with n hn
    calc |f n| ≤ ε / (2 * K) * K := hn
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hmom : ∀ i, IsO1 fun n => P' n i ^ Exps.r (γ n) - a n i ^ Exps.r (γ n) := fun i =>
    hO1 _ (1 + d + 4 * C1) (by positivity) fun ε hε => by
      filter_upwards [hcmp ε hε] with n hn using (hn.2 i).2
  have hpcell : ∀ i, IsO1 fun n => price (γ n) (Y n) (E' n i) - a n i ^ Exps.r (γ n) := fun i =>
    hO1 _ (1 + d) (by positivity) fun ε hε => by
      filter_upwards [hcmp ε hε] with n hn using (hn.2 i).1
  have hpun : IsO1 fun n => price (γ n) (Y n) (⋃ i, E' n i)ᶜ :=
    hO1 _ (1 + d) (by positivity) fun ε hε => by
      filter_upwards [hcmp ε hε] with n hn
      rw [abs_of_nonneg (price_nonneg _ (hY n).2.1 _)]
      exact hn.1
  have hrow' : ∀ i : Fin d, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      1 - ε ≤ ∫ y in E' n i, freeKernel (P' n i) (x' n i - y) * Y n y := fun i =>
    hrow i i.2
  -- one scale for every cell
  have hos : ∀ i : Fin d, ∃ v : ℕ → ℝ,
      OneScale γ (fun n => rescale (P' n i) (x' n i) ((E' n i).indicator (Y n))) v := by
    intro i
    set Zs : ℕ → Plane → ℝ := fun n => rescale (P' n i) (x' n i) ((E' n i).indicator (Y n))
      with hZsdef
    have hIm : ∀ n, Measurable ((E' n i).indicator (Y n)) := fun n =>
      (hY n).1.indicator (hE'm n i)
    have hI0 : ∀ n x, 0 ≤ (E' n i).indicator (Y n) x := fun n x =>
      Set.indicator_nonneg (fun y _ => (hY n).2.1 y) x
    have hIp : ∀ n, MemLp ((E' n i).indicator (Y n)) (ENNReal.ofReal (1 + γ n)) := fun n =>
      (hY n).2.2.1.indicator (hE'm n i).nullMeasurableSet
    have hpriceZs : ∀ n, price (γ n) (Zs n) Set.univ =
        P' n i ^ (-Exps.r (γ n)) * price (γ n) (Y n) (E' n i) := fun n => by
      rw [hZsdef, price_rescale (hP i n) _ (hI0 n), price_indicator (hγ n) (hE'm n i)]
    -- eventually the cell is nonzero
    have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < price (γ n) (Y n) (E' n i) := by
      filter_upwards [hpr' (1 / 2) (by norm_num), hge''] with n h1 h2
      have : c ≤ P' n i ^ Exps.r (γ n) :=
        (hc n i).trans (Real.rpow_le_rpow (ha n i).1.le (h2 i) (Exps.r_pos (hγ n)).le)
      nlinarith [h1 i]
    have hadm : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (Zs n) := by
      filter_upwards [hpos] with n hn
      refine admissible_rescale (hγ n) (hP i n) _ ⟨hIm n, hI0 n, hIp n, fun h0 => ?_⟩
      have : price (γ n) ((E' n i).indicator (Y n)) Set.univ = 0 := by
        rw [price, potInt, setIntegral_univ, integral_congr_ae (g := fun _ => (0 : ℝ))
          (h0.mono fun x hx => by
            simp only [hx, Pi.zero_apply, Real.zero_rpow (Exps.p_pos (hγ n)).ne'])]
        simp
      rw [price_indicator (hγ n) (hE'm n i)] at this
      linarith
    classical
    set Z' : ℕ → Plane → ℝ := fun n => if Admissible (γ n) (Zs n) then Zs n else Y n
    have hZ'eq : ∀ᶠ n in (𝔘 : Filter ℕ), Z' n = Zs n := by
      filter_upwards [hadm] with n hn
      simp [Z', hn]
    have hZ' : ∀ n, Admissible (γ n) (Z' n) := fun n => by
      by_cases h : Admissible (γ n) (Zs n)
      · simpa [Z', h] using h
      · simpa [Z', h] using hY n
    have hpriceZ' : IsO1 fun n => price (γ n) (Z' n) Set.univ - 1 := by
      rw [isO1_iff]
      intro ε hε
      have h1 := isO1_iff.1 (hpcell i) (c * ε / 2) (by positivity)
      have h2 := isO1_iff.1 (hmom i) (c * ε / 2) (by positivity)
      filter_upwards [h1, h2, hZ'eq, hge''] with n hn1 hn2 hn3 hn4
      rw [hn3, hpriceZs]
      have hPr : c ≤ P' n i ^ Exps.r (γ n) :=
        (hc n i).trans (Real.rpow_le_rpow (ha n i).1.le (hn4 i) (Exps.r_pos (hγ n)).le)
      have hPr0 : 0 < P' n i ^ Exps.r (γ n) := lt_of_lt_of_le hc0 hPr
      rw [Real.rpow_neg (hP i n).le]
      have : (P' n i ^ Exps.r (γ n))⁻¹ * price (γ n) (Y n) (E' n i) - 1 =
          (price (γ n) (Y n) (E' n i) - P' n i ^ Exps.r (γ n)) / P' n i ^ Exps.r (γ n) := by
        field_simp
      rw [this, abs_div, abs_of_pos hPr0, div_lt_iff₀ hPr0]
      have hsum : |price (γ n) (Y n) (E' n i) - P' n i ^ Exps.r (γ n)| < c * ε := by
        calc _ ≤ |price (γ n) (Y n) (E' n i) - a n i ^ Exps.r (γ n)| +
              |P' n i ^ Exps.r (γ n) - a n i ^ Exps.r (γ n)| := by
              rw [← abs_neg (P' n i ^ Exps.r (γ n) - _)]
              exact (abs_add_le _ _).trans_eq' (by ring_nf)
          _ < c * ε / 2 + c * ε / 2 := add_lt_add hn1 hn2
          _ = c * ε := by ring
      nlinarith
    have hrowZ' : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 1 - ε ≤ ∫ x, freeKernel 1 x * Z' n x := by
      intro ε hε
      filter_upwards [hrow' i ε hε, hZ'eq] with n hn hn'
      rw [hn', hZsdef, row_rescale (hP i n), ← setIntegral_mul_eq_integral_indicator _ (hE'm n i)]
      exact hn
    obtain ⟨v, hv⟩ := one_scale γ hγ hγ0 Z' hZ' hpriceZ' hrowZ'
    refine ⟨v, oneScale_congr hZ'eq (fun n => integrableOn_cellAnnulus (hγ n)
      (memLp_rescale (hγ n) (hP i n) _ (hIm n) (hI0 n) (hIp n))) hv⟩
  choose v hv using hos
  exact ⟨⟨E', x', P', fun n i => v i n, hE'm, hdisj', fun n i => hP i n, hmom, hpcell, hpun,
    hrow', hv⟩⟩

end Cells

namespace Cells

/-- The indicator of the unit disc is admissible for every `γ > 0`. -/
theorem admissible_ballIndicator {γ : ℝ} (hγ : 0 < γ) :
    Admissible γ ((Metric.closedBall (0 : Plane) 1).indicator fun _ => 1) := by
  have hvol : volume (Metric.closedBall (0 : Plane) 1) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨measurable_const.indicator Metric.isClosed_closedBall.measurableSet, fun x => ?_,
    memLp_indicator_const _ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet _
      (Or.inr hvol), fun h0 => ?_⟩
  · by_cases hx : x ∈ Metric.closedBall (0 : Plane) 1 <;> simp [hx]
  · have hpos : 0 < volume (Metric.closedBall (0 : Plane) 1) :=
      Metric.measure_closedBall_pos _ _ one_pos
    have : volume {x | (Metric.closedBall (0 : Plane) 1).indicator (fun _ => (1 : ℝ)) x ≠ 0} = 0 :=
      ae_iff.1 h0
    have hsub : Metric.closedBall (0 : Plane) 1 ⊆
        {x | (Metric.closedBall (0 : Plane) 1).indicator (fun _ => (1 : ℝ)) x ≠ 0} := by
      intro x hx
      simp only [Set.mem_setOf_eq, Set.indicator_of_mem hx]
      norm_num
    exact absurd (measure_mono_null hsub this) hpos.ne'

theorem rescale_zero (s : ℝ) (x₀ : Plane) : rescale s x₀ 0 = 0 := by
  funext x; simp [rescale]

/-- `selection_aux` with the lower momentum bound and admissibility only `𝔘`-eventually. -/
theorem selection_aux_eventually (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (d : ℕ) (a : ℕ → Fin d → ℝ) (ha : ∀ n i, 0 < a n i ∧ a n i ≤ 1)
    (hanti : ∀ n, Antitone (a n))
    (hc : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c ≤ a n i ^ Exps.r (γ n))
    (Y : ℕ → Plane → ℝ) (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (Y n))
    (hprice : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Y n) Set.univ ≤ ∑ i, a n i ^ Exps.r (γ n) + ε)
    (heig : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      1 - ε ≤ eig (bsMul (Y n) (a n i)) ((i : ℕ) + 1)) :
    Nonempty (Selection γ d a Y) := by
  classical
  obtain ⟨c, hc0, hc⟩ := hc
  set G : Set ℕ := {n | (∀ i, c ≤ a n i ^ Exps.r (γ n)) ∧ Admissible (γ n) (Y n)}
  have hG : ∀ᶠ n in (𝔘 : Filter ℕ), n ∈ G := hc.and hY
  set B : Plane → ℝ := (Metric.closedBall (0 : Plane) 1).indicator fun _ => 1
  set a' : ℕ → Fin d → ℝ := fun n => if n ∈ G then a n else fun _ => 1
  set Y' : ℕ → Plane → ℝ := fun n => if n ∈ G then Y n else B
  have ha'G : ∀ n ∈ G, a' n = a n := fun n hn => if_pos hn
  have hY'G : ∀ n ∈ G, Y' n = Y n := fun n hn => if_pos hn
  have ha' : ∀ n i, 0 < a' n i ∧ a' n i ≤ 1 := fun n i => by
    by_cases hn : n ∈ G
    · rw [ha'G n hn]; exact ha n i
    · simp only [a', if_neg hn]; norm_num
  have hanti' : ∀ n, Antitone (a' n) := fun n => by
    by_cases hn : n ∈ G
    · rw [ha'G n hn]; exact hanti n
    · simp only [a', if_neg hn]; exact antitone_const
  have hc' : ∃ c > 0, ∀ n i, c ≤ a' n i ^ Exps.r (γ n) := ⟨min c 1, lt_min hc0 one_pos,
    fun n i => by
      by_cases hn : n ∈ G
      · rw [ha'G n hn]; exact (min_le_left _ _).trans (hn.1 i)
      · simp only [a', if_neg hn, Real.one_rpow]; exact min_le_right _ _⟩
  have hY' : ∀ n, Admissible (γ n) (Y' n) := fun n => by
    by_cases hn : n ∈ G
    · rw [hY'G n hn]; exact hn.2
    · simp only [Y', if_neg hn]; exact admissible_ballIndicator (hγ n)
  have hprice' : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Y' n) Set.univ ≤ ∑ i, a' n i ^ Exps.r (γ n) + ε := fun ε hε => by
    filter_upwards [hprice ε hε, hG] with n hn hnG
    rw [ha'G n hnG, hY'G n hnG]; exact hn
  have heig' : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      1 - ε ≤ eig (bsMul (Y' n) (a' n i)) ((i : ℕ) + 1) := fun ε hε => by
    filter_upwards [heig ε hε, hG] with n hn hnG
    rw [ha'G n hnG, hY'G n hnG]; exact hn
  obtain ⟨S⟩ := selection_aux γ hγ hγ0 d a' ha' hanti' hc' Y' hY' hprice' heig'
  set E : ℕ → Fin d → Set Plane := fun n i => if n ∈ G then S.E n i else ∅
  have hEG : ∀ n ∈ G, E n = S.E n := fun n hn => by funext i; exact if_pos hn
  refine ⟨⟨E, S.x, S.P, S.v, ?_, ?_, S.P_pos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n i
    by_cases hn : n ∈ G
    · rw [hEG n hn]; exact S.measurable n i
    · simp only [E, if_neg hn]; exact MeasurableSet.empty
  · intro n
    by_cases hn : n ∈ G
    · rw [hEG n hn]; exact S.disjoint n
    · intro i j _; simp only [E, if_neg hn]; exact disjoint_bot_left
  · intro i
    exact (S.momentum i).congr' (by filter_upwards [hG] with n hn; rw [ha'G n hn])
  · intro i
    exact (S.price_cell i).congr' (by
      filter_upwards [hG] with n hn; rw [ha'G n hn, hY'G n hn, hEG n hn])
  · exact S.price_unused.congr' (by filter_upwards [hG] with n hn; rw [hY'G n hn, hEG n hn])
  · intro i ε hε
    filter_upwards [S.row i ε hε, hG] with n h hn
    rw [hEG n hn, ← hY'G n hn]; exact h
  · intro i
    refine oneScale_congr (by filter_upwards [hG] with n hn; rw [hEG n hn, hY'G n hn])
      (fun n => ?_) (S.one_scale i)
    by_cases hn : n ∈ G
    · have := (S.one_scale i).int_ann n
      rw [hEG n hn, ← hY'G n hn]; exact this
    · simp only [E, if_neg hn, Set.indicator_empty]
      rw [show (fun _ : Plane => (0 : ℝ)) = 0 from rfl, rescale_zero]
      exact integrableOn_zero

end Cells

theorem selection (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (d : ℕ) (a : ℕ → Fin d → ℝ) (ha : ∀ n i, 0 < a n i ∧ a n i ≤ 1)
    (hanti : ∀ n, Antitone (a n))
    (hc : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c ≤ a n i ^ Exps.r (γ n))
    (Y : ℕ → Plane → ℝ) (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (Y n))
    (hprice : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Y n) Set.univ ≤ ∑ i, a n i ^ Exps.r (γ n) + ε)
    (heig : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      1 - ε ≤ eig (bsMul (Y n) (a n i)) ((i : ℕ) + 1)) :
    Nonempty (Selection γ d a Y) :=
  Cells.selection_aux_eventually γ hγ hγ0 d a ha hanti hc Y hY hprice heig

end LTFixedRank
