import LTFixedRank.Tree.Termination.Separation
import LTFixedRank.Tree.Termination.Match
import LTFixedRank.Tree.Completions
import LTFixedRank.Tree.Completions.SepRoot

/-!
# The separation `X ≥ c/γ`

Paper, Section 6.5, last paragraph. Every pair supplies a gain at a mark at most
`A min(v_i, v_k)`, `c r J(A min(v_i, v_k) D_{ik}) ≤ (1 + B) 𝒮` (`TreeCore.S_lower`), and
`𝒮 ≤ 2 Q_top ≤ 2 K r e^{-b/γ}/h²` by `(total)` and `(tinybudget)`; the large-argument lower
bound of `K₀` gives `min(v_i, v_k) D_{ik} ≥ c/γ`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem ShallowCells.rad_pos (C : ShallowCells F) (n : ℕ) : 0 < C.rad n := by
  obtain ⟨ε, -, h⟩ := C.rad_eq
  rw [h n]; exact Real.exp_pos _

theorem ShallowCells.x_injective (C : ShallowCells F) (n : ℕ) : Function.Injective (C.x n) := by
  intro i i' h
  by_contra hne
  have hd := C.disjoint n hne
  have hm : C.x n i ∈ closedBall (C.x n i) (2 * C.rad n) :=
    mem_closedBall_self (by linarith [C.rad_pos n])
  exact Set.disjoint_left.1 hd hm (h ▸ mem_closedBall_self (by linarith [C.rad_pos n]))

/-- Separation `X ≥ c/γ`: every pair supplies a gain `c r J(A min(v_i, v_k) D_{ik}) ≤ (1 + B) 𝒮`,
and `𝒮 ≤ 2 Q_top ≤ 2 K r e^{-b/γ} / h²` by `(total)` and `(tinybudget)`. -/
theorem TreeCore.sep {C : ShallowCells F} (M : TreeCore C) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
      c / T.γ n ≤ min (M.v n i) (M.v n k) * C.D n i k := by
  obtain ⟨c, hc, A, hA, hlow⟩ := M.S_lower
  obtain ⟨K₀, b, hb, htiny⟩ := tiny_budget C
  set K := max K₀ 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpos : ∀ n i, 0 < M.v n i := fun n i => (F.h_pos n).trans_le (M.v_le n i).1
  have hsep := eventually_le_of_besselK0_sq_le
    (S := fun _ => {p : Fin F.q × Fin F.q | p.1 ≠ p.2})
    (z := fun n p => A * (min (M.v n p.1) (M.v n p.2) * C.D n p.1 p.2))
    (K := 2 * K / c) (by positivity) hb T.γ_pos T.γ_lim F.gamma_log_inv_h
    (Eventually.of_forall fun n => by
      have h1 := F.h_pos n; have h2 := F.h_le_one n
      have : 1 ≤ 1 / F.h n := by rw [le_div_iff₀ h1]; linarith
      exact Real.log_nonneg this)
    (by
      filter_upwards [hlow, M.total, htiny] with n hn htot ht p hp
      have hD : 0 < C.D n p.1 p.2 :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (C.x_injective n h))
      have hm := lt_min (hpos n p.1) (hpos n p.2)
      refine ⟨by positivity, ?_⟩
      have hr := r_pos (T := T) n
      have hh := F.h_pos n
      have hB0 : 0 ≤ Real.log (1 / F.h n) := by
        have : 1 ≤ 1 / F.h n := by rw [le_div_iff₀ hh]; linarith [F.h_le_one n]
        exact Real.log_nonneg this
      have ehB : Real.exp (2 * Real.log (1 / F.h n)) = 1 / F.h n ^ 2 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]; norm_cast; ring
      have h1 := hn p.1 p.2 hp
      have hS : M.S n ≤ 2 * (K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2) := by
        have : K₀ ≤ K := le_max_left _ _
        have : K₀ * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 ≤
            K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := by
          gcongr
        linarith [htot.1]
      have hJ : besselJ (A * (min (M.v n p.1) (M.v n p.2) * C.D n p.1 p.2)) ≤
          (1 + F.B n) * M.S n / (c * Exps.r (T.γ n)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      unfold besselJ at hJ
      refine hJ.trans ?_
      rw [div_le_iff₀ (by positivity), ehB]
      simp only [FinalStage.B] at *
      have h1B : 0 ≤ 1 + Real.log (1 / F.h n) := by linarith
      calc (1 + Real.log (1 / F.h n)) * M.S n
          ≤ (1 + Real.log (1 / F.h n)) *
              (2 * (K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2)) :=
            mul_le_mul_of_nonneg_left hS h1B
        _ = 2 * K / c * (1 + Real.log (1 / F.h n)) * Real.exp (-(b / T.γ n)) * (1 / F.h n ^ 2) *
              (c * Exps.r (T.γ n)) := by field_simp)
  refine ⟨b / (8 * A), by positivity, ?_⟩
  filter_upwards [hsep] with n hn i k hik
  have h := hn (i, k) hik
  have hγ := T.γ_pos n
  have e : b / (8 * A) / T.γ n = b / (8 * T.γ n) / A := by field_simp
  rw [e, div_le_iff₀ hA]
  simp only at h
  linarith

end LTFixedRank
