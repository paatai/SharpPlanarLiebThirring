import LTFixedRank.Tree.Completions.NodeDefs

/-!
# Completions on a core node: definitions

The definitions of `NodeDefs` (`ζ_i`, `f_i`, `c_ik`, `E_ik`, the charge matrix, crossings) for a
`CoreNode` (a node without separate roots), with the same names in the namespace `CoreNode`.
They agree with the `TreeNode` ones on `N.core`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace CoreNode

variable (P : CoreNode C)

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


/-- The logarithmic width `L = log(H_1 / H_{|G|})`. -/
def width (n : ℕ) : ℝ :=
  Real.log (P.root n 1 / P.root n P.sites.card)

end CoreNode

end LTFixedRank
