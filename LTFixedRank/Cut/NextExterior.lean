import LTFixedRank.Cut.NextExterior.Step
import LTFixedRank.Cut.NextExterior.Final

/-!
# The final stage of the cut construction: the induction over groups

`initial_stage`: the empty cut is a `GroupStage` at `a = 1`. `exists_finalStage`: starting from it,
apply `stage_step` across each zero gap and `stage_final` at the last group (induction on `j - a`).
The records and step statements are in `Cut/NextExterior/Defs.lean`, `stage_step` in
`Cut/NextExterior/Step.lean`, `stage_final` (the last group) in `Cut/NextExterior/Final.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

/-- The empty cut is a stage at `a = 1`. -/
theorem initial_stage (hj : 2 ≤ j) (T : OptSeq j) : ∃ S : GroupStage T, S.a = 1 := by
  have hV0 : ∀ n, ((Set.univ : Set Plane))ᶜ.indicator (T.V n) = 0 := fun n => by
    ext x; simp
  have hk1 : ∀ n, T.k n 1 = 1 := fun n => T.normalized n
  refine ⟨⟨1, le_rfl, by omega, Or.inl rfl, fun _ => Set.univ, fun _ => MeasurableSet.univ,
    fun _ => by simp, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ l => Fin.elim0 l, rfl,
    fun _ l => Fin.elim0 l, fun l => Fin.elim0 l,
    fun l => Fin.elim0 l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro Cw
    refine Eventually.of_forall fun n => ⟨?_, fun _ _ h2 => absurd h2 (by norm_num)⟩
    rw [hV0 n]
    exact kSq_zero_one
  · refine ⟨1, 1, one_pos, fun Cw => Eventually.of_forall fun n u hu => ?_⟩
    have hu0 : 0 < u := by
      have := hu.1
      rw [hk1] at this
      exact lt_of_lt_of_le (by positivity) this
    rw [hV0 n]
    filter_upwards [resolventKernel_zero hu0] with p hp
    intro _ _
    simp only [hp, poleSum, Finset.univ_eq_empty, Finset.sum_empty, freeKernel, mul_zero,
      one_mul, and_self]
    have : 2 * Real.pi * ((2 * Real.pi)⁻¹ * besselK0 (u * ‖p.1 - p.2‖)) =
        besselK0 (u * ‖p.1 - p.2‖) := by
      field_simp
    rw [this]
    simp
  · intro ε hε
    refine Eventually.of_forall fun n => ?_
    have hb := (T.el n).budget
    have hpot : potInt (T.γ n) (T.V n) Set.univ = potInt (T.γ n) (T.V n) Set.univ := rfl
    have hsum : ∑ i ∈ Finset.range j, momentum (T.opt n).V (i + 1) ^ Exps.r (T.γ n) =
        ∑ i ∈ Finset.Icc 1 j, T.k n i ^ Exps.r (T.γ n) := by
      rw [Finset.range_eq_Ico]
      have := Finset.sum_Ico_add' (fun i => T.k n i ^ Exps.r (T.γ n)) 0 j 1
      simp only [zero_add] at this
      rw [show Finset.Icc 1 j = Finset.Ico 1 (j + 1) from rfl, ← this]
      rfl
    have hnn : 0 ≤ ε * T.k n 1 ^ Exps.r (T.γ n) := by
      rw [hk1]; simp [hε.le]
    calc (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) Set.univ
        = ∑ i ∈ Finset.Icc 1 j, T.k n i ^ Exps.r (T.γ n) := by rw [← hsum]; exact hb
      _ ≤ _ := le_add_of_nonneg_right hnn
  · exact ⟨0, Eventually.of_forall fun n i hi => absurd hi (by omega)⟩
  · exact
      { seed := fun _ l => Fin.elim0 l
        add := fun _ l => Fin.elim0 l
        ρ := fun _ l => Fin.elim0 l
        ρ_pos := fun _ l => Fin.elim0 l
        seed_measurable := fun _ l => Fin.elim0 l
        add_measurable := fun _ l => Fin.elim0 l
        seed_nonneg := fun _ l => Fin.elim0 l
        add_nonneg := fun _ l => Fin.elim0 l
        seed_memLp := fun _ l => Fin.elim0 l
        add_memLp := fun _ l => Fin.elim0 l
        seed_integrable := fun _ l => Fin.elim0 l
        add_integrable := fun _ l => Fin.elim0 l
        sum := fun n => by simpa using hV0 n
        seed_add_disjoint := fun _ l => Fin.elim0 l
        disjoint := fun _ l => Fin.elim0 l
        seed_mass := ⟨1, 1, one_pos, Filter.Eventually.of_forall fun _ l => Fin.elim0 l⟩
        seed_price := ⟨0, Filter.Eventually.of_forall fun _ l => Fin.elim0 l⟩
        seed_support := ⟨0, Filter.Eventually.of_forall fun _ l => Fin.elim0 l⟩
        seed_pair := fun _ _ => Eventually.of_forall fun _ l => Fin.elim0 l
        ρ_log := ⟨0, Filter.Eventually.of_forall fun _ l => Fin.elim0 l⟩
        add_lp := fun _ _ => Eventually.of_forall fun _ l => Fin.elim0 l
        add_log := fun _ _ => Eventually.of_forall fun _ l => Fin.elim0 l }
  · refine ⟨1 / 8, by norm_num, by simp, Eventually.of_forall fun n => ?_,
      Eventually.of_forall fun n l => Fin.elim0 l⟩
    simp
  · exact
      { nc := 0
        centre := fun _ c => Fin.elim0 c
        A := fun _ c => Fin.elim0 c
        A_pos := fun _ c => Fin.elim0 c
        sC := fun _ c => Fin.elim0 c
        sC_pos := fun _ c => Fin.elim0 c
        comp := fun l => Fin.elim0 l
        sC_le := fun _ l => Fin.elim0 l
        sC_eq := fun _ c => Fin.elim0 c
        pole_in := fun _ l => Fin.elim0 l
        cut_sub := fun n => by simp
        disc_sub := Filter.Eventually.of_forall fun _ c => Fin.elim0 c
        sep := fun c => Fin.elim0 c
        sA_large := fun c => Fin.elim0 c
        wf := fun c => Fin.elim0 c
        cell_in := fun _ l => Fin.elim0 l
        count := fun c => Fin.elim0 c }
  · exact ⟨1, one_pos, Eventually.of_forall fun n c => Fin.elim0 c⟩
  · exact ⟨1, one_pos, Eventually.of_forall fun n l => Fin.elim0 l⟩

theorem exists_finalStage_of_stage (hj : 2 ≤ j) {T : OptSeq j} :
    ∀ d : ℕ, ∀ S : GroupStage T, j - S.a = d → Nonempty (FinalStage T) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hd
    classical
    by_cases h : ∃ b, S.a ≤ b ∧ b < j ∧ T.ZeroGap b
    · let b := Nat.find h
      have hb : S.a ≤ b ∧ b < j ∧ T.ZeroGap b := Nat.find_spec h
      have hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b' := fun b' h1 h2 h3 =>
        Nat.find_min h h2 ⟨h1, lt_trans h2 hb.2.1, h3⟩
      obtain ⟨S', hS'⟩ := stage_step hj S b hb.1 hb.2.1 hb.2.2 hmin
      exact ih (j - S'.a) (by omega) S' rfl
    · push_neg at h
      exact stage_final hj S fun b h1 h2 => h b h1 h2

theorem exists_finalStage (hj : 2 ≤ j) (T : OptSeq j) : Nonempty (FinalStage T) := by
  obtain ⟨S, -⟩ := initial_stage hj T
  exact exists_finalStage_of_stage hj (j - S.a) S rfl

end LTFixedRank
