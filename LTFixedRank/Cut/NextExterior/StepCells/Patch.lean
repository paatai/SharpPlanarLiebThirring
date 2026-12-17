import LTFixedRank.Cut.NextExterior.Defs

/-!
# Patching pole cells on a null set of indices

`PoleCells.patch`: cells of `W` restricted to the indices where `P n` holds (zero elsewhere) are
cells of `n ↦ if P n then W n else 0`, provided `P` holds eventually along `𝔘` (all asymptotic
fields are eventual).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace PoleCells

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {npole : ℕ} {X : ℕ → Fin npole → Plane}
  {s : ℕ → Fin npole → ℝ}

open Classical in
/-- The cells restricted to the indices where `P` holds. -/
def patch (C : PoleCells γ W npole X s) (P : ℕ → Prop) (hP : ∀ᶠ n in (𝔘 : Filter ℕ), P n) :
    PoleCells γ (fun n => if P n then W n else 0) npole X s where
  seed n := if P n then C.seed n else 0
  add n := if P n then C.add n else 0
  ρ := C.ρ
  ρ_pos := C.ρ_pos
  seed_measurable n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.seed_measurable n l
    · simp only [h, if_false]; exact measurable_const
  add_measurable n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.add_measurable n l
    · simp only [h, if_false]; exact measurable_const
  seed_nonneg n l x := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.seed_nonneg n l x
    · simp [h]
  add_nonneg n l x := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.add_nonneg n l x
    · simp [h]
  seed_memLp n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.seed_memLp n l
    · simp only [h, if_false]; exact MemLp.zero
  add_memLp n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.add_memLp n l
    · simp only [h, if_false]; exact MemLp.zero
  seed_integrable n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.seed_integrable n l
    · simp only [h, if_false]; exact integrable_zero _ _ _
  add_integrable n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.add_integrable n l
    · simp only [h, if_false]; exact integrable_zero _ _ _
  sum n := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.sum n
    · simp [h]
  seed_add_disjoint n l := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.seed_add_disjoint n l
    · simp [h]
  disjoint n := by
    by_cases h : P n
    · simp only [h, if_true]; exact C.disjoint n
    · intro l l' _; simp [h]
  seed_mass := by
    obtain ⟨c, C', hc, hm⟩ := C.seed_mass
    exact ⟨c, C', hc, by filter_upwards [hm, hP] with n hn h; simpa [h] using hn⟩
  seed_price := by
    obtain ⟨C', hm⟩ := C.seed_price
    exact ⟨C', by filter_upwards [hm, hP] with n hn h; simpa [h] using hn⟩
  seed_support := by
    obtain ⟨C', hm⟩ := C.seed_support
    exact ⟨C', by filter_upwards [hm, hP] with n hn h; simpa [h] using hn⟩
  seed_pair ε hε := by
    filter_upwards [C.seed_pair ε hε, hP] with n hn h; simpa [h] using hn
  ρ_log := C.ρ_log
  add_lp ε hε := by
    filter_upwards [C.add_lp ε hε, hP] with n hn h; simpa [h] using hn
  add_log ε hε := by
    filter_upwards [C.add_log ε hε, hP] with n hn h; simpa [h] using hn

theorem patch_seed (C : PoleCells γ W npole X s) (P : ℕ → Prop) (hP) {n : ℕ} (h : P n) :
    (C.patch P hP).seed n = C.seed n := by
  classical
  simp [patch, h]

theorem patch_add (C : PoleCells γ W npole X s) (P : ℕ → Prop) (hP) {n : ℕ} (h : P n) :
    (C.patch P hP).add n = C.add n := by
  classical
  simp [patch, h]

theorem patch_seed_bad (C : PoleCells γ W npole X s) (P : ℕ → Prop) (hP) {n : ℕ} (h : ¬ P n) :
    (C.patch P hP).seed n = 0 := by
  classical
  simp [patch, h]

theorem patch_add_bad (C : PoleCells γ W npole X s) (P : ℕ → Prop) (hP) {n : ℕ} (h : ¬ P n) :
    (C.patch P hP).add n = 0 := by
  classical
  simp [patch, h]

end PoleCells

end LTFixedRank
