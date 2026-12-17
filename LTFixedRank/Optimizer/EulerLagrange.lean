import LTFixedRank.Optimizer.Defs
import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Optimizer.Existence
import LTFixedRank.Optimizer.ELDerivation

/-!
# The Euler–Lagrange equation for optimizers (interface)

Prop. `opt`, equation `(EL)`, in the weighted form required when the `j`-th level is
degenerate beyond index `j` (see `docs/paper-gaps.md`, item A1):
`V^γ = (γ / (p L_j)) Σ_i w_i κ_i^{2γ-2} e_i²` with `L²`-orthonormal eigenfunctions `e_i` of
levels `-κ_i²`, weights `0 ≤ w_i ≤ 1`, `w_i = 1` for the levels strictly below `-k_j²`, and
`Σ w_i = j`; moreover `L_j ∫ V^p = Σ_{i ≤ j} k_i^r`. Proof owned by milestone P02.
(FGL's Theorem 3 also gives the gap `λ_N < λ_{N+1}`; the weighted form with all weights `1`
covers that case.)

`exists_elData` proves the unweighted equation (`M = j`, all `wᵢ = 1`) for the eigenfunctions
given by `minmax_attained`; the derivation (`Optimizer/FirstVariation.lean`,
`Optimizer/ELDerivation.lean`) works for every orthonormal choice of eigenfunctions of the first
`j` levels, so no gap condition is needed.

`exists_optimizer` packages `exists_maximizer` (milestone P01) as an `Optimizer`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Prop. `opt`, existence part, as an `Optimizer`. -/
theorem exists_optimizer {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ) (h : L (N - 1) γ < L N γ) :
    Nonempty (Optimizer N γ) := by
  obtain ⟨V, hV, hmom, hpos⟩ := exists_maximizer hN hγ h
  have htop := potentialNorm_ne_top hγ hV
  have hne : potentialNorm γ V ≠ 0 := fun h0 =>
    hV.2.2.2 (ae_eq_zero_of_potentialNorm_eq_zero hV.1 hV.2.1 h0)
  exact ⟨⟨V, hV, by rw [hmom, ENNReal.mul_div_cancel_right hne htop], hpos⟩⟩

/-- Euler–Lagrange data of an optimizer: `M` eigenfunctions with weights. -/
structure ELData {j : ℕ} {γ : ℝ} (O : Optimizer j γ) where
  M : ℕ
  j_le_M : j ≤ M
  κ : Fin M → ℝ
  e : Fin M → H1
  w : Fin M → ℝ
  κ_pos : ∀ i, 0 < κ i
  orthonormal : Orthonormal ℝ fun i => toL2 (e i)
  eigen : ∀ i, IsEigenfunction O.V (κ i) (e i)
  /-- the first `j` levels are the min–max values -/
  κ_eq : ∀ i : Fin M, (i : ℕ) < j → κ i = momentum O.V ((i : ℕ) + 1)
  /-- the remaining levels belong to the top level `k_j` -/
  κ_top : ∀ i : Fin M, j ≤ (i : ℕ) → κ i = momentum O.V j
  w_mem : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  w_one : ∀ i, momentum O.V j < κ i → w i = 1
  w_sum : ∑ i, w i = j
  el : (fun x => O.V x ^ γ) =ᵐ[volume] fun x =>
    γ / (Exps.p γ * (L j γ).toReal) * ∑ i, w i * κ i ^ (2 * γ - 2) * (toL2 (e i) x) ^ 2
  budget : (L j γ).toReal * potInt γ O.V Set.univ = ∑ i ∈ Finset.range j,
    momentum O.V (i + 1) ^ Exps.r γ

/-- (EL) in the unweighted form of the paper: `M = j` and all weights `1`. -/
theorem exists_elData_unweighted {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hj : 1 ≤ j) (O : Optimizer j γ) :
    ∃ D : ELData O, D.M = j ∧ ∀ i, D.w i = 1 := by
  set V := O.V
  have hV := O.admissible
  obtain ⟨e, he, heig⟩ := minmax_attained hγ hV O.top_pos
  set κ : Fin j → ℝ := fun i => momentum V ((i : ℕ) + 1)
  have hk : ∀ i : Fin j, 0 < kSq V ((i : ℕ) + 1) := fun i =>
    lt_of_lt_of_le O.top_pos (kSq_antitone V (by omega))
  have hfin : ∀ i : Fin j, kSq V ((i : ℕ) + 1) ≠ ⊤ := fun i => kSq_ne_top hγ hV (by omega)
  have hκpos : ∀ i, 0 < κ i := fun i =>
    Real.sqrt_pos.2 (ENNReal.toReal_pos (hk i).ne' (hfin i))
  have hκsq : ∀ i, κ i ^ 2 = (kSq V ((i : ℕ) + 1)).toReal := fun i =>
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hpot := potentialNorm_ne_top hγ hV
  have hpot0 := potentialNorm_ne_zero hV
  have hmom : momentSum j γ V = L j γ * potentialNorm γ V := by
    rw [← O.attains, ENNReal.div_mul_cancel hpot0 hpot]
  have hsum : ∑ i : Fin j, (κ i ^ 2) ^ γ = (momentSum j γ V).toReal := by
    rw [momentSum, ENNReal.toReal_sum fun m _ => ENNReal.rpow_ne_top_of_nonneg hγ.le
      (kSq_ne_top hγ hV (by omega)), ← Fin.sum_univ_eq_sum_range
      (fun m => (kSq V (m + 1) ^ γ).toReal) j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hκsq, ENNReal.toReal_rpow]
  have hbudget : ∑ i, (κ i ^ 2) ^ γ = (L j γ).toReal * (potentialNorm γ V).toReal := by
    rw [hsum, hmom, ENNReal.toReal_mul]
  have hL : 0 < (L j γ).toReal := by
    have hpos : 0 < ∑ i, (κ i ^ 2) ^ γ := by
      have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
      exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (pow_pos (hκpos i) 2) _)
        Finset.univ_nonempty
    rw [hbudget] at hpos
    exact lt_of_le_of_ne ENNReal.toReal_nonneg fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hEL := ae_rpow_eq_elDensity hγ hV he heig hκpos hbudget hL
  refine ⟨⟨j, le_rfl, κ, e, fun _ => 1, hκpos, he, heig, fun i _ => rfl,
    fun i hi => absurd i.2 (by omega), fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl,
    by simp, ?_, ?_⟩, rfl, fun _ => rfl⟩
  · filter_upwards [hEL] with x hx
    rw [hx]
    congr 1
    unfold elDensity
    refine Finset.sum_congr rfl fun i _ => ?_
    show (κ i ^ 2) ^ (γ - 1) * (toL2 (e i) x * toL2 (e i) x) =
      1 * κ i ^ (2 * γ - 2) * toL2 (e i) x ^ 2
    rw [← Real.rpow_natCast (κ i) 2, ← Real.rpow_mul (hκpos i).le, one_mul, sq]
    congr 2
    push_cast; ring
  · have hpI : potInt γ V Set.univ = (potentialNorm γ V).toReal := by
      rw [potInt, Measure.restrict_univ, toReal_potentialNorm hV.2.1 hV.1]; rfl
    rw [hpI, ← hbudget, ← Fin.sum_univ_eq_sum_range (fun m => momentum V (m + 1) ^ Exps.r γ) j]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (κ i ^ 2) ^ γ = κ i ^ Exps.r γ
    rw [← Real.rpow_natCast (κ i) 2, ← Real.rpow_mul (hκpos i).le, Exps.r]
    push_cast; ring_nf
theorem exists_elData {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hj : 1 ≤ j) (O : Optimizer j γ) :
    Nonempty (ELData O) :=
  ⟨(exists_elData_unweighted hγ hj O).choose⟩

end LTFixedRank
