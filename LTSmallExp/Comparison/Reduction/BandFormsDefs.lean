import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.Inertia

/-!
# Section 9: definitions for the steps of (realform)

The source tuples, the band form `bandSrcForm`, the reduced form `fastRedForm`, the screened
functional `screenForm`, the map `Φ` and the statements `RealformSquaresStatement`,
`RealformInnerStatement`, `RealformGapsStatement` of `Reduction/BandForms.lean`, which proves the
steps. See there for the design notes.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 toL2Fun negCount formIndex)
open LTFixedRank.Exps (r)

/-- The source tuples of a band (lines 1531–1546): the `L²` inputs of the well pieces, of the
tails of the fast sites, of the very fast inner pieces, of `D_m` and of `R`. -/
abbrev BandSrc (ι : Type*) : Type _ := (ι → L2) × (ι → L2) × (ι → L2) × L2 × L2

namespace BandSrc

variable {ι : Type*}

/-- The rest after the well inputs. -/
def s₁ : BandSrc ι →ₗ[ℝ] (ι → L2) × (ι → L2) × L2 × L2 :=
  LinearMap.snd ℝ (ι → L2) ((ι → L2) × (ι → L2) × L2 × L2)

/-- The rest after the tail inputs. -/
def s₂ : BandSrc ι →ₗ[ℝ] (ι → L2) × L2 × L2 :=
  LinearMap.snd ℝ (ι → L2) ((ι → L2) × L2 × L2) ∘ₗ s₁

/-- The `D_m` and residual inputs. -/
def s₃ : BandSrc ι →ₗ[ℝ] L2 × L2 := LinearMap.snd ℝ (ι → L2) (L2 × L2) ∘ₗ s₂

/-- The well inputs. -/
def pW : BandSrc ι →ₗ[ℝ] ι → L2 := LinearMap.fst ℝ (ι → L2) ((ι → L2) × (ι → L2) × L2 × L2)

/-- The tail inputs. -/
def pT : BandSrc ι →ₗ[ℝ] ι → L2 := LinearMap.fst ℝ (ι → L2) ((ι → L2) × L2 × L2) ∘ₗ s₁

/-- The very fast inner inputs. -/
def pI : BandSrc ι →ₗ[ℝ] ι → L2 := LinearMap.fst ℝ (ι → L2) (L2 × L2) ∘ₗ s₂

/-- The `D_m` input. -/
def pM : BandSrc ι →ₗ[ℝ] L2 := LinearMap.fst ℝ L2 L2 ∘ₗ s₃

/-- The residual input `f_R`. -/
def pR : BandSrc ι →ₗ[ℝ] L2 := LinearMap.snd ℝ L2 L2 ∘ₗ s₃

/-- A well input at the site `j`. -/
def inW [DecidableEq ι] (j : ι) : L2 →ₗ[ℝ] BandSrc ι :=
  LinearMap.inl ℝ (ι → L2) ((ι → L2) × (ι → L2) × L2 × L2) ∘ₗ
    LinearMap.single ℝ (fun _ : ι => L2) j

/-- The penalty `‖f‖²` of a source tuple, as a bilinear form. -/
def pen [Fintype ι] : LinearMap.BilinForm ℝ (BandSrc ι) :=
  let ip : LinearMap.BilinForm ℝ L2 := innerₗ L2
  (∑ i, ip.compl₁₂ ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pW)
      ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pW)) +
    (∑ i, ip.compl₁₂ ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pT)
      ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pT)) +
    (∑ i, ip.compl₁₂ ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pI)
      ((LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ pI)) +
    ip.compl₁₂ pM pM + ip.compl₁₂ pR pR

end BandSrc

/-- Multiplication by `√W` on `L²` (`bddMulL2`). -/
def mulSqrt (W : Plane → ℝ) : L2 →ₗ[ℝ] L2 := (bddMulL2 fun y => Real.sqrt (W y)).toLinearMap

/-- The real resolvent `(−Δ + e^{2x})⁻¹` on `L²`. -/
def resolventL (x : ℝ) : L2 →ₗ[ℝ] L2 := (LTFixedRank.resolvent 0 (Real.exp x)).toLinearMap

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-! ### The band form -/

open Classical in
/-- The well piece of `i` in band units: the core of a fast site, the whole well otherwise. -/
def wellPiece (i : ι) : Plane → ℝ := if i ∈ S.fast then S.bs (S.C i) else S.bs (S.Y i)

open Classical in
/-- The tail piece of a fast site in band units (zero otherwise). -/
def tailPiece (i : ι) : Plane → ℝ := if i ∈ S.fast then S.bs (S.σ i) else 0

open Classical in
/-- The very fast inner piece `D_j`, `a_j > 100K`, in band units (zero otherwise). -/
def vfPiece (j : ι) : Plane → ℝ := if j ∈ S.veryFast then S.bs (S.Din j) else 0

open Classical in
/-- `D_m = Σ_{a_j ≤ 100K} D_j` in band units (line 1418). -/
def midPiece : Plane → ℝ :=
  S.bs fun y => ∑ j ∈ Finset.univ.filter (fun j => j ∉ S.veryFast), S.Din j y

/-- The residual in band units. -/
def resPiece : Plane → ℝ := S.bs S.R

/-- The sum of the pieces, `Σ Y_i + Σ D_j + R` in band units. -/
def pieceSum (y : Plane) : ℝ :=
  ∑ i, S.wellPiece i y + ∑ i, S.tailPiece i y + ∑ j, S.vfPiece j y + S.midPiece y +
    S.resPiece y

/-- The pieces are measurable, nonnegative and bounded, and their sum dominates the band
potential. -/
structure PiecesOK : Prop where
  meas_well : ∀ i, Measurable (S.wellPiece i)
  meas_tail : ∀ i, Measurable (S.tailPiece i)
  meas_vf : ∀ j, Measurable (S.vfPiece j)
  meas_mid : Measurable S.midPiece
  meas_res : Measurable S.resPiece
  nonneg_well : ∀ i y, 0 ≤ S.wellPiece i y
  nonneg_tail : ∀ i y, 0 ≤ S.tailPiece i y
  nonneg_vf : ∀ j y, 0 ≤ S.vfPiece j y
  nonneg_mid : ∀ y, 0 ≤ S.midPiece y
  nonneg_res : ∀ y, 0 ≤ S.resPiece y
  bdd : ∃ B : ℝ, ∀ y, S.pieceSum y ≤ B
  le : ∀ y, S.bs S.V y ≤ S.pieceSum y

/-- The source map `f ↦ Σ √P f_P`. -/
def srcMap : BandSrc ι →ₗ[ℝ] L2 :=
  (∑ i, mulSqrt (S.wellPiece i) ∘ₗ (LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ BandSrc.pW) +
    (∑ i, mulSqrt (S.tailPiece i) ∘ₗ (LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ BandSrc.pT) +
    (∑ j, mulSqrt (S.vfPiece j) ∘ₗ (LinearMap.proj j : (ι → L2) →ₗ[ℝ] L2) ∘ₗ BandSrc.pI) +
    mulSqrt S.midPiece ∘ₗ BandSrc.pM + mulSqrt S.resPiece ∘ₗ BandSrc.pR

/-- The band form `2π(⟪Sf, G_k Sf⟫ − ‖f‖²)`, `k = e^x` (line 1531). -/
def bandSrcForm (x : ℝ) : LinearMap.BilinForm ℝ (BandSrc ι) :=
  (2 * Real.pi) • ((innerₗ L2).compl₁₂ S.srcMap (resolventL x ∘ₗ S.srcMap) - BandSrc.pen)

/-! ### One restriction per fast site -/

/-- `√C_j` in band units, as an element of `L²`. -/
def coreDir (j : ι) : L2 := toL2Fun fun y => Real.sqrt (S.bs (S.C j) y)

/-- `μ_j⁰ = C_j/∫C_j` in band units, as an element of `L²`. -/
def coreDens (j : ι) : L2 := toL2Fun (dens (S.bs (S.C j)))

/-- The scalar `b_j/m_j = ⟪f_j, √C_j⟫/m_j` of the core input of `j`. -/
def coreCoef (j : ι) : BandSrc ι →ₗ[ℝ] ℝ :=
  (mass (S.bs (S.C j)))⁻¹ • (innerₗ L2 (S.coreDir j) ∘ₗ
    (LinearMap.proj j : (ι → L2) →ₗ[ℝ] L2) ∘ₗ BandSrc.pW)

open Classical in
/-- The projection of the fast core inputs onto the complement of `√C_j` (the neutral parts). -/
def fastProj : BandSrc ι →ₗ[ℝ] BandSrc ι :=
  LinearMap.id - ∑ j ∈ S.fast, (S.coreCoef j).smulRight (BandSrc.inW j (S.coreDir j))

/-- `a_j = ⟪μ_j⁰, G_k S f⟫` over the fast sites. -/
def fastA (x : ℝ) : BandSrc ι →ₗ[ℝ] ↥S.fast → ℝ :=
  LinearMap.pi fun j => innerₗ L2 (S.coreDens j.1) ∘ₗ resolventL x ∘ₗ S.srcMap

open Classical in
/-- `Γ = g⁻¹ + (⟪μ_j⁰, G_k μ_l⁰⟫)` over the fast sites. -/
def fastGram (x : ℝ) : Matrix ↥S.fast ↥S.fast ℝ :=
  S.g⁻¹ • (1 : Matrix ↥S.fast ↥S.fast ℝ) +
    Matrix.of fun j l => ⟪S.coreDens j.1, resolventL x (S.coreDens l.1)⟫_ℝ

open Classical in
/-- The band form after one restriction per fast site (lines 1531–1535):
`2π(⟪Sf', G_k Sf'⟫ − aᵀΓ⁻¹a − ‖f'‖²)` at `f' = fastProj f`. -/
def fastRedForm (x : ℝ) : LinearMap.BilinForm ℝ (BandSrc ι) :=
  ((2 * Real.pi) • ((innerₗ L2).compl₁₂ S.srcMap (resolventL x ∘ₗ S.srcMap) -
    (Matrix.toBilin' (S.fastGram x)⁻¹).compl₁₂ (S.fastA x) (S.fastA x) -
      BandSrc.pen)).compl₁₂ S.fastProj S.fastProj

/-! ### The screened functional and the map to (realform) -/

/-- `√Y_i` in band units, as an element of `L²`. -/
def wellDir (i : ι) : L2 := toL2Fun fun y => Real.sqrt (S.bs (S.Y i) y)

/-- `∫ ξ_i(x) dμ_i` in band units. -/
def xiMean (κc : BandConsts) (x : ℝ) (i : ι) : ℝ :=
  ∫ y, (S.xi κc i x y).re ∂siteMeasure (S.bs (S.Y i))

/-- The active scalar `c_i = ⟪f_i, √Y_i⟫/∫ξ_i dμ_i` of the well input of `i`: the source
`√Y_i f_i = hμ_i` splits as `c_i ξ_i μ_i` plus a neutral source. -/
def actCoef (κc : BandConsts) (x : ℝ) (i : ι) : BandSrc ι →ₗ[ℝ] ℝ :=
  (S.xiMean κc x i)⁻¹ • (innerₗ L2 (S.wellDir i) ∘ₗ
    (LinearMap.proj i : (ι → L2) →ₗ[ℝ] L2) ∘ₗ BandSrc.pW)

/-- The input `ξ_i √Y_i/∫Y_i` of the source `ξ_i μ_i`. -/
def actIn (κc : BandConsts) (x : ℝ) (i : ι) : L2 :=
  toL2Fun fun y => (S.xi κc i x y).re * Real.sqrt (S.bs (S.Y i) y) / mass (S.bs (S.Y i))

/-- The active scalars `c = (c_i)`, indexed by `Fin N`. -/
def Φc (κc : BandConsts) (x : ℝ) : BandSrc ι →ₗ[ℝ] Fin S.nAct → ℝ :=
  LinearMap.pi fun k => S.actCoef κc x (S.site k)

/-- The map `Φ f = (c(f), f_R)` to the tests of (realform). -/
def Φ (κc : BandConsts) (x : ℝ) : BandSrc ι →ₗ[ℝ] (Fin S.nAct → ℝ) × L2 :=
  (S.Φc κc x).prod BandSrc.pR

open Classical in
/-- The squared norm of the complementary variables (line 1446): the active neutral inputs,
the slow inputs and the `D_m` input. -/
def compNorm (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : ℝ :=
  ∑ i ∈ S.active, ‖BandSrc.pW f i - S.actCoef κc x i f • S.actIn κc x i‖ ^ 2 +
    ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2

open Classical in
/-- The source of the main variables: active and slow wells, `D_m` and `R`. -/
def mainSrc (f : BandSrc ι) : L2 :=
  ∑ i ∈ S.active ∪ S.slow, mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i) +
    mulSqrt S.midPiece (BandSrc.pM f) + mulSqrt S.resPiece (BandSrc.pR f)

open Classical in
/-- The penalty of the main variables. -/
def mainPen (f : BandSrc ι) : ℝ :=
  ∑ i ∈ S.active ∪ S.slow, ‖BandSrc.pW f i‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2 + ‖BandSrc.pR f‖ ^ 2

/-- The energy `2π(⟪s, G_k s⟫ − ‖f‖²)` of the main variables. -/
def mainEnergy (x : ℝ) (f : BandSrc ι) : ℝ :=
  2 * Real.pi * (⟪S.mainSrc f, resolventL x (S.mainSrc f)⟫_ℝ - S.mainPen f)

/-- `U = Σ c_i u_i(x)`, the field of the active scalars. -/
def actU (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : L2 :=
  ∑ k, S.Φc κc x f k • reL2 (S.actField κc (S.site k) x)

/-- `u = G_k √R f_R`, the field of the residual. -/
def resU (x : ℝ) (f : BandSrc ι) : L2 := resolventL x (mulSqrt S.resPiece (BandSrc.pR f))

/-- `‖𝒰c‖² = cᵀ(𝒰ᵀ𝒰)c` at real `x`. -/
def uGram (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : ℝ :=
  ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l * (S.UtU κc x k l).re

/-- `‖u‖_k² = ⟪s_R, u⟫`. -/
def resNormSq (x : ℝ) (f : BandSrc ι) : ℝ :=
  ⟪mulSqrt S.resPiece (BandSrc.pR f), S.resU x f⟫_ℝ

/-- **The screened functional** (lines 1536–1559): the main energy, minus `2πλE_{k,q}(U + u)`,
plus `2π` times the costs `Cs e^{−cs K}(‖𝒰c‖² + ‖f‖²) + e^{−cs/g}‖u‖_k² + g∫θ|f_R|² +
¼∫Z_κ u²` (line 1546) and the remainder `λ(Cs g^{−Cs}‖f‖² + e^{−cs/g}(‖𝒰c‖² + ‖u‖_k²))` of
the retained response energy (line 1550). -/
def screenForm (lam : ℝ) (κc : BandConsts) (Cs cs x : ℝ) (f : BandSrc ι) : ℝ :=
  S.mainEnergy x f - 2 * Real.pi * lam *
      respEnergy (Real.exp x) S.qb (S.actU κc x f + S.resU x f : L2) +
    2 * Real.pi * (Cs * Real.exp (-(cs * Scales.K S.g)) * (S.uGram κc x f + S.compNorm κc x f) +
      Real.exp (-(cs / S.g)) * S.resNormSq x f +
      S.g * (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
      (1 / 4) * (∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2) +
      lam * (Cs * S.g ^ (-Cs) * S.compNorm κc x f +
        Real.exp (-(cs / S.g)) * (S.uGram κc x f + S.resNormSq x f)))

end BandSites

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- Site vectors with the constants of `κc` exist for all native wells of the configuration
(`exists_siteVector`, `SiteHyp.rescale_self`). -/
def SiteVecs (κc : BandConsts) : Prop :=
  ∀ i, Nonempty (SiteVector g (nativeWell (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) κc.ρ
    κc.cξ κc.Cξ)

end Config

/-- **Completing the squares** (lines 1536–1559): `fastRedForm ≤ screenForm`. In the Woodbury
form put `w = U + u + V' − v`; the pairings of the fast neutrals, fast tails and very fast inner
sources with `w`, with their penalties, cost `Σ m_j Var_{μ_j⁰} w + Σ ∫σ_j w² + Σ_{a_j>100K}
∫D_j w²` (`m_j ≤ 4πg(1 + ν)`), at most half of `P_v = ‖v‖_k² + gΣ|A_j w|²` plus the costs of
line 1546 by (variance) (nonfast cores on the homogeneous side, the small remainder of `V'` with
`v`), (tails) and (very) (`h₀ = U + V' − v`, `C_Z ≥ 4C_very`); with `v − V'` as competitor
(variance) gives `E_{k,q}(U + u) ≤ CP_v + Cg^{−C}‖f‖² + e^{−c/g}(‖𝒰c‖² + ‖u‖_k²)`, and
`−½P_v ≤ −λE_{k,q}(U + u) + …` for `λ = g^M` small. -/
def RealformSquaresStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∃ CZ₀ : ℝ, ∀ CZ : ℝ, CZ₀ ≤ CZ → ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ Cs cs : ℝ, 0 < Cs ∧ 0 < cs ∧ ∀ c₀ M : ℝ, 0 < c₀ → 0 < M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
          x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) → ∀ f : BandSrc ι,
            (cfg.bandSites g c₀ CZ β n).fastRedForm x f f ≤
              (cfg.bandSites g c₀ CZ β n).screenForm (g ^ M) κc Cs cs x f

/-- **The (inner) coupling** (lines 1453–1460): `∫ D_m U² ≤ A(1 + C_ξ)² Σ_i I_i c_i²` for
`U = Σ c_i u_i(x)`, by Cauchy–Schwarz with the weights `e^{−t/4}`, the field bound
`C_ξ C log(1/g) e^{−t/2}` at `t > g^{10}` and `C_ξ C(1 + β/g)` closer (`|ξ_i| ≤ C_ξ`); in band
units, the integral being invariant under the dilation. The constant `A` depends on `c` only,
the dependence on the site vectors is through their bound `C_ξ`. -/
def RealformInnerStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 < A ∧ ∀ β ν c₀ CZ : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    0 < c₀ → ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
          x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) → ∀ cc : ι → ℝ,
            ∫ y, (cfg.bandSites g c₀ CZ β n).midPiece y *
                ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                  cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) :
                    Plane → ℝ) y ^ 2 ≤
              A * (1 + κc.Cξ) ^ 2 * ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                (cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2

/-- **The gaps** (lines 1438–1449 and 1561–1573): `screenForm f ≤ realForm (Φ f)`. Split the main
energy along `c`, the complementary variables `f` and `f_R`: the active scalar block is
`cᵀ(D + Q)c` (`form_self`, `form_neutral`); the complementary blocks have gaps `c/g` (active
neutrals), `cd` (slow sites), `c` (`D_m`, `innerMid_form`), off-site interactions `O(e^{−cK})`;
the scalar couplings give `C NᵀN + (C/d) PᵀP` and, under the (inner) coupling with a constant
`≤ A_g C_I` (`A_g` the inverse of the `D_m` gap), `C_I diag(I_i)`; the exterior couplings of `f`
are completed against half of each gap with (res); `−2πλE_{k,q}(U + u)` gives `−2πF` and turns
`u_i` into `u_i^λ` in the coupling with `s_R` (`respEnergy_formSolve`), after discarding
`−2πλ⟨s_R, (G_k − G_{k,q})s_R⟩ ≤ 0`; the costs are absorbed by the gaps, by `C e^{−cK}𝒰ᵀ𝒰` in
`J₀`, by `α² = 1 + τ/10`, by `θ` and by `Z_κ`, for `λ = g^M` with `M ≥ M₁`. -/
def RealformGapsStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ag : ℝ, 0 < Ag ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ CZ : ℝ, 0 < CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.CI →
    ∀ Cs cs : ℝ, 0 < Cs → 0 < cs →
    ∃ CJ cJ M₁ : ℝ, 0 < CJ ∧ 0 < cJ ∧ ∀ c₀ M : ℝ, 0 < c₀ → M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
          x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
          (∃ C' : ℝ, C' ≤ Ag * κc.CI ∧ ∀ cc : ι → ℝ,
            ∫ y, (cfg.bandSites g c₀ CZ β n).midPiece y *
                ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                  cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) :
                    Plane → ℝ) y ^ 2 ≤
              C' * ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                (cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2) → ∀ f : BandSrc ι,
            (cfg.bandSites g c₀ CZ β n).screenForm (g ^ M) κc Cs cs x f ≤
              ((cfg.bandSites g c₀ CZ β n).bandData (g ^ M)
                  { κc with CJ := CJ, cJ := cJ }).realForm
                Finset.univ x ((cfg.bandSites g c₀ CZ β n).Φ κc x f)
                ((cfg.bandSites g c₀ CZ β n).Φ κc x f)

end LTSmallExp.Comparison
