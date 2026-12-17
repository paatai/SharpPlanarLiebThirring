import LTSmallExp.Comparison.TraceExp.AssemblyDefs

/-!
# Section 10: the excess columns of a band of a configuration

(paper, lines 1617–1625.) The excess columns of the band data of a configuration are the excess
sites of (exc), and `A'_i` are its weights, through the enumeration of the active sites and
`Config.bandExt_siteMass`: `n_exc + Σ |A'_i| ≤ excCost`.
-/

open MeasureTheory Finset

noncomputable section

namespace LTSmallExp.Comparison.BandExc

open LTSmallExp.Comparison

/-- **`n_exc + Σ |A'_i|` of a band of a configuration** (lines 1617–1625). -/
theorem bandData_excCost_le_aux {ι : Type} [Fintype ι] (cfg : Config ι) {g c₀ CZ β M : ℝ}
    (κc : BandConsts) (P : ElimChoice) (n : ℤ) (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ P.C₁) :
    ((cfg.bandData g c₀ CZ β M κc n).exc P).card +
        ∑ k, |(cfg.bandData g c₀ CZ β M κc n).excA P k| ≤
      cfg.excCost g CZ P.C₁ P.c₁ P.ε' n := by
  classical
  set S := cfg.bandSites g c₀ CZ β n
  set D := cfg.bandData g c₀ CZ β M κc n
  have hK : D.K = Scales.K g := rfl
  have hmass : ∀ k, D.siteMass k = cfg.siteMoment g CZ n (S.site k) := fun k =>
    Config.bandExt_siteMass cfg g c₀ CZ n (S.enum k)
  have hm0 : ∀ i, 0 ≤ cfg.siteMoment g CZ n i := fun i =>
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y)
      (Real.exp_pos _).le
  have hcard : (D.exc P).card = (cfg.excSet g CZ P.ε' n).card := by
    refine Finset.card_bij (fun k _ => S.site k) ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_filter.2 ⟨(S.enum k).2, ?_⟩
      rw [← hmass, ← hK]
      exact (Finset.mem_filter.1 hk).2
    · intro k₁ _ k₂ _ h
      exact S.enum.injective (Subtype.ext h)
    · intro i hi
      obtain ⟨hia, hix⟩ := Finset.mem_filter.1 hi
      refine ⟨S.enum.symm ⟨i, hia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hmass, hK]
        show Real.exp (P.ε' * Scales.K g) <
          cfg.siteMoment g CZ n (S.enum (S.enum.symm ⟨i, hia⟩)).1
        rw [Equiv.apply_symm_apply]
        exact hix
      · show (S.enum (S.enum.symm ⟨i, hia⟩)).1 = i
        rw [Equiv.apply_symm_apply]
  have hsum : ∑ k, |D.excA P k| = ∑ i ∈ (cfg.active g (bandMom g n)).filter
        (fun i => cfg.siteMoment g CZ n i ≤ Real.exp (P.ε' * Scales.K g)),
      P.C₁ * Real.exp (-(P.c₁ * Scales.K g)) * cfg.siteMoment g CZ n i := by
    set f : ι → ℝ := fun i => if cfg.siteMoment g CZ n i ≤ Real.exp (P.ε' * Scales.K g) then
      P.C₁ * Real.exp (-(P.c₁ * Scales.K g)) * cfg.siteMoment g CZ n i else 0 with hf
    have h1 : ∀ k, |D.excA P k| = f (S.enum k).1 := by
      intro k
      have h : D.excA P k = f (S.enum k).1 := by
        simp only [RealFormData.excA, hmass, hK, hf]
        rfl
      rw [h, abs_of_nonneg]
      rw [hf]
      dsimp only
      split_ifs
      · exact mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (hm0 _)
      · exact le_rfl
    rw [Finset.sum_congr rfl fun k _ => h1 k, Equiv.sum_comp S.enum (fun i => f i.1),
      Finset.sum_coe_sort S.active f, Finset.sum_filter]
    rfl
  rw [hcard, hsum]
  exact le_rfl

end LTSmallExp.Comparison.BandExc
