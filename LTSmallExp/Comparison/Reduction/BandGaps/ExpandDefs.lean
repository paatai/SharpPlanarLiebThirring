import LTSmallExp.Comparison.Reduction.BandGaps.GapHyp

/-!
# The gaps of the band form: the variables of the expansion

At a band `S` and a real point `x`, `k = e^x`, a source `f` splits into the active scalars
`c_i = actCoef κc x i f`, the neutral parts `e_i = f_i − c_i a_i` of the active well inputs
(`neut`), the slow well inputs, the `D_m` input and the residual input `f_R`. With
`φ_k = √Ŷ_{i_k} a_{i_k}` (`phiK`) and `u_k = G_k φ_k` (`uK`) the main source is
`Φ + ν + s_R`: `Φ = Σ c_k φ_k` (`phiSrc`),
`ν = Σ_{active} √Ŷ_i e_i + Σ_{slow} √Ŷ_j f_j + √D_m f_M` (`nuSrc`) and `s_R = √R f_R`. The
pairing of `ν` with `G_k Φ` is carried by the column vectors `N_j c = Σ_k c_k N_{j i_k}`
(`nVec`) at the active sites, `P_j c = Σ_k c_k P_{j i_k}` (`pVec`) at the slow sites and
`√D_m G_k Φ` (`scalCoup`).
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2)

variable {ι : Type*} [Fintype ι] (S : BandSites ι) (κc : BandConsts) (x : ℝ)

omit [Fintype ι] in
/-- The neutral part `e_i = f_i − c_i a_i` of the well input of the site `i`. -/
def neut (f : BandSrc ι) (i : ι) : L2 := BandSrc.pW f i - S.actCoef κc x i f • S.actIn κc x i

omit [Fintype ι] in
/-- The active source `φ_k = √Ŷ_i a_i` of the active site `i = i_k`. -/
def phiK (k : Fin S.nAct) : L2 := mulSqrt (S.bs (S.Y (S.site k))) (S.actIn κc x (S.site k))

omit [Fintype ι] in
/-- The active field `u_k = G_k φ_k`. -/
def uK (k : Fin S.nAct) : L2 := resolventL x (phiK S κc x k)

/-- The source `Φ = Σ_k c_k φ_k` of the active scalars. -/
def phiSrc (f : BandSrc ι) : L2 := ∑ k, S.Φc κc x f k • phiK S κc x k

/-- The source `ν` of the complementary variables. -/
def nuSrc (f : BandSrc ι) : L2 :=
  ∑ i ∈ S.active, mulSqrt (S.bs (S.Y i)) (neut S κc x f i) +
    ∑ j ∈ S.slow, mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j) + mulSqrt S.midPiece (BandSrc.pM f)

/-- The neutral column vector `N_j c = Σ_k c_k N_{j i_k}` at an active site `j`. -/
def nVec (f : BandSrc ι) (j : ι) : L2 :=
  ∑ k, S.Φc κc x f k • nColR S j (S.site k) (uK S κc x k)

/-- The slow column vector `P_j c = Σ_k c_k P_{j i_k}` at a slow site `j`. -/
def pVec (f : BandSrc ι) (j : ι) : L2 := ∑ k, S.Φc κc x f k • pColR S j (uK S κc x k)

/-- The couplings `2⟪ν, G_k Φ⟫ − 2Σ_i c_i⟪e_i, a_i⟫` of the complementary variables to the active
scalars: `2Σ_{active}(√m̂_i/2π)⟪N_i c, e_i⟫ + 2Σ_{slow}(√m̂_j/2π)⟪P_j c, f_j⟫` plus
`2⟪√D_m G_k Φ, f_M⟫`. -/
def scalCoup (f : BandSrc ι) : ℝ :=
  2 * ∑ i ∈ S.active, Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
      ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ +
    2 * ∑ j ∈ S.slow, Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) *
      ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ +
    2 * ⟪mulSqrt S.midPiece (resolventL x (phiSrc S κc x f)), BandSrc.pM f⟫_ℝ

/-- The diagonal `cᵀ D c = Σ_k c_k² (z_k − x)` of the active scalars. -/
def diagQ (f : BandSrc ι) : ℝ :=
  ∑ k, S.Φc κc x f k ^ 2 * (Real.log (S.pl (S.site k) / S.κ) - x)

/-- The off-diagonal part `cᵀ Q c` of the active scalars. -/
def offQ (f : BandSrc ι) : ℝ :=
  ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l * (S.Qm κc x k l).re

end LTSmallExp.Comparison.BandGaps
