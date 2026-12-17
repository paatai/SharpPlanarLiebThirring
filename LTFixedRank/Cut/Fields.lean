import LTFixedRank.Final.Stages
import LTFixedRank.Cut.Fields.Compression

/-!
# Fields of an optimizer and the retained-space compression (interfaces)

Paper, Section 4.2 ("Fields and price on the unprotected region").

* `elField D i = √(w_i γ / (p L_j)) κ_i^{γ-1} e_i`, so that `V^γ = Σ_i (elField D i)²` a.e.
  (`sum_sq_elField`, from `(EL)`).
* `compression_loss`: compressing `-Δ - (V - X)` to retained eigenfunctions `u_1, …, u_m` of `V`
  with mass matrix `M_{jl} = ∫ X u_j u_l ≤ D/2`, `D = diag(k_j²)`, loses at most
  `2γ Σ_j k_j^{r-2} M_{jj}` in `Σ_{j ≤ m} k_j^r` (the operator inequality
  `(D - τM)^{γ-1} ≤ 2^{1-γ} D^{γ-1}` and the trace derivative). Used for `(deepfar)` and for the
  budget `(physicalbudget)`.

The weighted field bound `(retainF)` and the far price bound `(deepfar)` are fields of the stage
records (`Cut/NextExterior.lean`). Proofs owned by milestone P12.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The field `F_i = √(w_i γ / (p L_j)) κ_i^{γ-1} e_i` of Euler–Lagrange data. -/
def elField {j : ℕ} {γ : ℝ} {O : Optimizer j γ} (D : ELData O) (i : Fin D.M) : Plane → ℝ :=
  fun x => Real.sqrt (D.w i * γ / (Exps.p γ * (L j γ).toReal)) * D.κ i ^ (γ - 1) * toL2 (D.e i) x

theorem sum_sq_elField {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ} (D : ELData O) :
    (fun x => O.V x ^ γ) =ᵐ[volume] fun x => ∑ i, elField D i x ^ 2 := by
  filter_upwards [D.el] with x hx
  rw [hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : 0 ≤ D.w i * γ / (Exps.p γ * (L j γ).toReal) := by
    have := (D.w_mem i).1
    have : 0 < Exps.p γ := by unfold Exps.p; linarith
    positivity
  have hκ : (D.κ i ^ (γ - 1)) ^ 2 = D.κ i ^ (2 * γ - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (D.κ_pos i).le]
    congr 1; push_cast; ring
  rw [elField, mul_pow, mul_pow, Real.sq_sqrt hc, hκ]
  ring

/-- Retained-space compression: removing a nonnegative `X ≤ V` whose mass matrix on `m`
orthonormal eigenfunctions is at most half the diagonal of squared momenta costs at most
`2γ Σ_j k_j^{r-2} ∫ X u_j²` in the first `m` moments. -/
theorem compression_loss {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {V X : Plane → ℝ}
    (hV : Admissible γ V) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (hXV : ∀ x, X x ≤ V x)
    {m : ℕ} (e : Fin m → H1) (κ : Fin m → ℝ) (hκ : ∀ i, 0 < κ i)
    (he : Orthonormal ℝ fun i => toL2 (e i)) (heig : ∀ i, IsEigenfunction V (κ i) (e i))
    (hM : ∀ c : Fin m → ℝ, ∫ x, X x * (∑ i, c i * toL2 (e i) x) ^ 2 ≤
      (1 / 2) * ∑ i, κ i ^ 2 * c i ^ 2) :
    ∑ i, (κ i ^ 2) ^ γ - 2 * γ * ∑ i, κ i ^ (Exps.r γ - 2) * ∫ x, X x * toL2 (e i) x ^ 2 ≤
      ∑ i : Fin m, (kSq (V - X) ((i : ℕ) + 1)).toReal ^ γ := by
  have h := compression_loss' he hγ hγ1 hV hX hX0 hXV κ hκ heig hM
  have e : ∀ i, κ i ^ (Exps.r γ - 2) = (κ i ^ 2) ^ (γ - 1) := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hκ i).le, Exps.r]
    congr 1; push_cast; ring
  simp only [e]
  exact h

end LTFixedRank
