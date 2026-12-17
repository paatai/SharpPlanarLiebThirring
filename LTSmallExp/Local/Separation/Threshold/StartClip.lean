import LTSmallExp.Trace.Gap

/-!
# Changing the clipping level of the trace excess

For a configuration `(x, s)` and clipping levels `0 < U ≤ V`, the matrices `M^c_U(z)` and
`M^c_V(z)` differ only in the diagonal entries of the rows with `s_i - z < -2U`, where
`M^c_U(z) = M^c_V(z) + δ_i` with `0 ≤ δ_i ≤ 2V`, and the sums `Σ_i (b_i(z))₊` agree. With `J` the
positive spectral projection of `M^c_U(z)`,
`tr(M^c_U)₊ = tr(J M^c_U) = tr(J M^c_V) + Σ_i J_ii δ_i ≤ tr(M^c_V)₊ + Σ_i J_ii δ_i`.
On a clipped row `(M^c_U J)_ii ≥ 0` (it is a diagonal entry of `(M^c_U)₊`) and `J² = J` give
`2U J_ii ≤ Σ_{k ≠ i} M_ik J_ki ≤ ε_i √J_ii`, `ε_i² = Σ_{k ≠ i} K₀(e^z |x_i - x_k|)²`, so
`J_ii ≤ ε_i²/(4U²)` and

    `H_U(z) ≤ H_V(z) + (V/(2U²)) Σ_{s_i - z < -2U} Σ_{k ≠ i} K₀(e^z |x_i - x_k|)²`

(`traceGap_le_add_of_clip_le`). For at most one site the excess vanishes
(`traceGap_eq_zero_of_subsingleton`).
-/

open Matrix

noncomputable section

namespace LTSmallExp.Local.TailStart

open LTSmallExp.Trace
open LTFixedRank (besselK0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Changing the clipping level** from `U` to `V ≥ U` costs at most
`(V/(2U²)) Σ_{s_i - z < -2U} Σ_{k ≠ i} K₀(e^z |x_i - x_k|)²`. -/
theorem traceGap_le_add_of_clip_le {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) (s : ι → ℝ)
    (x : ι → Plane) (z : ℝ) :
    traceGap U s x z ≤ traceGap V s x z +
      V / (2 * U ^ 2) * ∑ i ∈ Finset.univ.filter (fun i => s i - z < -(2 * U)),
        ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 := by
  rw [traceGap, traceGap]
  have hV : 0 < V := hU.trans_le hUV
  have hmax : ∀ W, 0 ≤ W → ∀ i, max (clipDiag W s z i) 0 = max (s i - z) 0 := fun W hW i => by
    rw [clipDiag, max_assoc, max_eq_right (by linarith : -(2 * W) ≤ 0)]
  have hsum : ∑ i, max (clipDiag U s z i) 0 = ∑ i, max (clipDiag V s z i) 0 := by
    simp only [hmax U hU.le, hmax V hV.le]
  have hA : (clipMatrix U s x z).IsHermitian := clipMatrix_isHermitian U s x z
  have hB : (clipMatrix V s x z).IsHermitian := clipMatrix_isHermitian V s x z
  set A := clipMatrix U s x z with hAdef
  set B := clipMatrix V s x z with hBdef
  set δ : ι → ℝ := fun i => clipDiag U s z i - clipDiag V s z i with hδ
  have hAB : A = B + diagonal δ := by
    ext i k
    by_cases h : i = k
    · subst h
      simp only [hAdef, hBdef, clipMatrix, Matrix.add_apply, yukawaMatrix_apply_self,
        diagonal_apply_eq, hδ]
      ring
    · simp only [hAdef, hBdef, clipMatrix, Matrix.add_apply, yukawaMatrix_apply_of_ne _ _ _ h,
        diagonal_apply_ne _ h, add_zero]
  have htr : posTrace A = (posProj A * B).trace + ∑ i, posProj A i i * δ i := by
    have h1 : posProj A * A = posProj A * B + posProj A * diagonal δ := by
      rw [← Matrix.mul_add, ← hAB]
    rw [← trace_posProj_mul hA, h1, trace_add]
    congr 1
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hJB : (posProj A * B).trace ≤ posTrace B :=
    trace_mul_le_posTrace hB (posProj_posSemidef hA) (one_sub_posProj_posSemidef hA)
  have hrow : ∀ i, posProj A i i * δ i ≤ if s i - z < -(2 * U) then
      V / (2 * U ^ 2) * ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2
      else 0 := by
    intro i
    have hJ0 : 0 ≤ posProj A i i := posProj_diag_nonneg hA i
    split_ifs with hi
    · have hAii : A i i = -(2 * U) := by
        simp only [hAdef, clipMatrix, yukawaMatrix_apply_self, clipDiag, max_eq_right hi.le]
      have hδV : δ i ≤ 2 * V := by
        have h1 : -(2 * V) ≤ clipDiag V s z i := le_max_right _ _
        have h2 : clipDiag U s z i = -(2 * U) := max_eq_right hi.le
        simp only [hδ, h2]
        linarith
      have hAJ : 0 ≤ (A * posProj A) i i := (posPartM_posSemidef hA).diag_nonneg
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hAii] at hAJ
      have hCS : (∑ k ∈ Finset.univ.erase i, A i k * posProj A k i) ^ 2 ≤
          (∑ k ∈ Finset.univ.erase i, A i k ^ 2) *
            ∑ k ∈ Finset.univ.erase i, posProj A k i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hAoff : ∑ k ∈ Finset.univ.erase i, A i k ^ 2 =
          ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hAdef, clipMatrix, yukawaMatrix_apply_of_ne _ _ _ (Finset.ne_of_mem_erase hk).symm]
      have hJJ : ∑ k ∈ Finset.univ.erase i, posProj A k i ^ 2 ≤ posProj A i i := by
        have h1 : (posProj A * posProj A) i i = posProj A i i := by rw [posProj_mul_self hA]
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
        have h3 : ∑ k ∈ Finset.univ.erase i, posProj A i k * posProj A k i =
            ∑ k ∈ Finset.univ.erase i, posProj A k i ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [posProj_symm hA i k]
          ring
        rw [h3] at h1
        nlinarith [mul_self_nonneg (posProj A i i)]
      set ε := ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 with hε
      have hε0 : 0 ≤ ε := Finset.sum_nonneg fun k _ => sq_nonneg _
      have key : 4 * U ^ 2 * posProj A i i ≤ ε := by
        set S := ∑ k ∈ Finset.univ.erase i, A i k * posProj A k i with hS
        have h1 : 2 * U * posProj A i i ≤ S := by linarith
        have h3 : (2 * U * posProj A i i) ^ 2 ≤ ε * posProj A i i :=
          calc (2 * U * posProj A i i) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ ≤ (∑ k ∈ Finset.univ.erase i, A i k ^ 2) *
                ∑ k ∈ Finset.univ.erase i, posProj A k i ^ 2 := hCS
            _ ≤ ε * posProj A i i := by
                rw [hAoff]
                exact mul_le_mul_of_nonneg_left hJJ hε0
        rcases hJ0.eq_or_lt with h | h
        · rw [← h, mul_zero]
          exact hε0
        · have h4 : 4 * U ^ 2 * posProj A i i * posProj A i i ≤ ε * posProj A i i := by
            nlinarith
          exact le_of_mul_le_mul_right h4 h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hδV (mul_nonneg hJ0 (sq_nonneg U)),
        mul_le_mul_of_nonneg_left key hV.le]
    · have hi' : -(2 * U) ≤ s i - z := not_lt.1 hi
      have h0 : δ i = 0 := by
        simp only [hδ, clipDiag]
        rw [max_eq_left hi', max_eq_left (by linarith)]
        ring
      rw [h0, mul_zero]
  have hsumrow : ∑ i, posProj A i i * δ i ≤ V / (2 * U ^ 2) *
      ∑ i ∈ Finset.univ.filter (fun i => s i - z < -(2 * U)),
        ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_le_sum fun i _ => hrow i
  rw [htr, hsum]
  linarith

/-- For at most one site the trace excess vanishes. -/
theorem traceGap_eq_zero_of_subsingleton [Subsingleton ι] (U : ℝ) (s : ι → ℝ) (x : ι → Plane)
    (z : ℝ) : traceGap U s x z = 0 := by
  refine le_antisymm ?_ (traceGap_nonneg U s x z)
  have hA := clipMatrix_isHermitian U s x z
  rw [traceGap, ← trace_posProj_mul hA, sub_nonpos]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i (fun k _ hk => absurd (Subsingleton.elim k i) hk)
    (fun h => absurd (Finset.mem_univ i) h)]
  have hdiag : clipMatrix U s x z i i = clipDiag U s z i := yukawaMatrix_apply_self _ _ _ _
  rw [hdiag]
  have h0 := posProj_diag_nonneg hA i
  have h1 := posProj_diag_le_one hA i
  rcases le_total (clipDiag U s z i) 0 with h | h
  · rw [max_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos h0 h
  · rw [max_eq_left h]
    exact mul_le_of_le_one_left h h1

end LTSmallExp.Local.TailStart
