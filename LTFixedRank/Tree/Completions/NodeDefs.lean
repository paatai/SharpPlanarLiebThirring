import LTFixedRank.Tree.Completions.TopBlocks
import LTFixedRank.Tree.Completions.TopNode.StrictAnti
import LTFixedRank.Tree.Completions.TopCrossing
import LTFixedRank.Tree.Completions.TopNode.Strip
import LTFixedRank.Tree.Completions.TopNode.DiagDeriv
import LTFixedRank.Shallow.Blocks.BaseHyp

/-!
# Completions on a node: definitions

Paper, Section 6.1. For a node `P` (blocks `A_{ik}(t)`, `t = log u`, unit charge vectors `w_i`,
masses `μ_i`, `m_{ik} = √(μ_i μ_k)/2π`) and a restriction `S ⊆ P.sites`:

* the completed charge vector `ζ_i = w_i + [Q_i(1 - A_ii)Q_i]⁻¹ Q_i A_ii w_i` (`compVec`; the
  neutral inverse is `Ring.inverse` of `Q(1 - A)Q + |w⟩⟨w|`, block diagonal for `span w ⊕ ran Q`);
* `f_i = m_ii⁻¹ ⟨ζ_i, (1 - A_ii) ζ_i⟩`, `c_ik = m_ik⁻¹ ⟨ζ_i, A_ik ζ_k⟩` (`i ≠ k`);
* the joint neutral block `N = Π(1 - A_S)Π + (1 - Π)` on the site space, `Π = ⊕_{k ∈ S} Q_k`,
  the columns `X_{ki} = Q_k A_{ki} ζ_i` (`k ∈ S`, `k ≠ i`), and
  `E_{ik} = m_ii^{-1/2} m_kk^{-1/2} ⟨X_{·i}, N⁻¹ X_{·k}⟩`;
* the charge matrix `M_S = -diag f + [c_ik] + E` indexed by `S`, the normalized Schur complement
  of `A_S - 1` onto the charge directions.

Mixed entries and `E ≥ 0` with its column bound are in `Tree/Completions/Columns.lean`; the
inertia identification and the strict crossing direction in `Tree/Completions/Inertia.lean`; the
analytic strip extension in `Tree/Completions/Strip.lean`; the top node in
`Tree/Completions/Node.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

/-! ### Completion of one site -/

/-- `Q(1 - B)Q + |w⟩⟨w|`: the neutral block of `1 - B`, completed by the identity on `span w`. -/
def neutralOp (w : L2) (B : L2 →L[ℝ] L2) : L2 →L[ℝ] L2 :=
  neutralProj w ∘L (1 - B) ∘L neutralProj w + rankOneOp w w

/-- The completed charge vector `ζ = w + [Q(1 - B)Q]⁻¹ Q B w`. -/
def compVec (w : L2) (B : L2 →L[ℝ] L2) : L2 :=
  w + Ring.inverse (neutralOp w B) (neutralProj w (B w))

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ShallowCells

variable (C)

/-- The distance `D_{ik} = |x_i - x_k|` of two cores. -/
def dist (n : ℕ) (i k : Fin F.q) : ℝ := ‖C.x n i - C.x n k‖

/-- The real column weight `W_i^S(t) = Σ_{k ∈ S, k ≠ i} K(e^t D_ik)`. -/
def colWeight (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) (t : ℝ) : ℝ :=
  ∑ k ∈ S.erase i, besselK0 (Real.exp t * C.dist n i k)

/-- The complex column weight `Σ_{k ∈ S, k ≠ i} K(e^{re z} D_ik) e^{K(1 + e^{re z} D_ik)|im z|}`. -/
def colWeightC (n : ℕ) (S : Finset (Fin F.q)) (K : ℝ) (i : Fin F.q) (z : ℂ) : ℝ :=
  ∑ k ∈ S.erase i, besselK0 (Real.exp z.re * C.dist n i k) *
    Real.exp (K * (1 + Real.exp z.re * C.dist n i k) * |z.im|)

end ShallowCells

namespace TreeNode

variable (P : TreeNode C)

/-- `ζ_i(t)`. -/
def zeta (n : ℕ) (i : Fin F.q) (t : ℝ) : L2 := compVec (P.hyp.w n i) (P.hyp.A n i i t)

/-- `f_i(t) = m_ii⁻¹ ⟨ζ_i, (1 - A_ii) ζ_i⟩`. -/
def compF (n : ℕ) (i : Fin F.q) (t : ℝ) : ℝ :=
  (chargeWeight (P.hyp.μ n) i i)⁻¹ *
    ⟪P.zeta n i t, P.zeta n i t - P.hyp.A n i i t (P.zeta n i t)⟫_ℝ

/-- `c_ik(t) = m_ik⁻¹ ⟨ζ_i, A_ik ζ_k⟩` for `i ≠ k`, `0` on the diagonal. -/
def compC (n : ℕ) (i k : Fin F.q) (t : ℝ) : ℝ :=
  if i = k then 0 else
    (chargeWeight (P.hyp.μ n) i k)⁻¹ * ⟪P.zeta n i t, P.hyp.A n i k t (P.zeta n k t)⟫_ℝ

/-- The neutral projection `Π = ⊕_{k ∈ S} Q_k` of the site space. -/
def siteNeutral (n : ℕ) (S : Finset (Fin F.q)) : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  blockOp (fun i k => if i = k then neutralProj (P.hyp.w n i) else 0) S

/-- The joint neutral block `N = Π(1 - A_S)Π + (1 - Π)`. -/
def jointNeutral (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  P.siteNeutral n S ∘L (1 - blockOp (fun i k => P.hyp.A n i k t) S) ∘L P.siteNeutral n S +
    (1 - P.siteNeutral n S)

/-- The column `X_{·i} = (Q_k A_{ki} ζ_i)_{k ∈ S, k ≠ i}`. -/
def column (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) (t : ℝ) : SiteSpace F.q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin F.q => L2)).symm fun k =>
    if k ∈ S ∧ k ≠ i then neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t)) else 0

/-- `E_{ik} = m_ii^{-1/2} m_kk^{-1/2} ⟨X_{·i}, N⁻¹ X_{·k}⟩`. -/
def compE (n : ℕ) (S : Finset (Fin F.q)) (i k : Fin F.q) (t : ℝ) : ℝ :=
  (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹ * (Real.sqrt (chargeWeight (P.hyp.μ n) k k))⁻¹ *
    ⟪P.column n S i t, Ring.inverse (P.jointNeutral n S t) (P.column n S k t)⟫_ℝ

/-- The charge matrix `M_S(t) = -diag f + [c_ik] + E` of the restriction `S`. -/
def chargeMat (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i k =>
    (if i = k then -P.compF n i t else P.compC n i k t) + P.compE n S i k t

/-- The strip `lo < re z < hi`, `|im z| < β` over the node window. -/
def strip (n : ℕ) (β : ℝ) : Set ℂ :=
  {z | P.hyp.lo n < z.re ∧ z.re < P.hyp.hi n ∧ |z.im| < β}

/-- Crossings of the restricted block operator at `t`: the dimension of the space of
`S`-supported `x` with `A_S(t) x = x`. -/
def crossDim (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) : ℕ :=
  Module.finrank ℝ ↥(LinearMap.ker
      ((1 - blockOp (fun i k => P.hyp.A n i k t) S : SiteSpace F.q →L[ℝ] SiteSpace F.q) :
        SiteSpace F.q →ₗ[ℝ] SiteSpace F.q) ⊓
    ⨅ k ∈ Sᶜ, LinearMap.ker ((PiLp.proj 2 (fun _ : Fin F.q => L2) k :
      SiteSpace F.q →L[ℝ] L2) : SiteSpace F.q →ₗ[ℝ] L2))

/-! The slope `compF_deriv` and the separate roots `compF_sep` of the diagonal completion are in
`Tree/Completions/CompF.lean`. -/

end TreeNode

end LTFixedRank
