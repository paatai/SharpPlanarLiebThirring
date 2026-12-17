import LTSmallExp.Comparison.TraceExp.Elimination
import LTSmallExp.Comparison.Fields.Response
import LTSmallExp.Comparison.Fields.Variance
import LTSmallExp.Comparison.Reduction.VeryFast
import LTSmallExp.Comparison.Reduction.Inner

/-!
# Section 9: the band data

(paper, lines 1417–1601 and 1707–1725.) The construction of the output of (realform) on one band,
the `RealFormData` of `TraceExp/ElimDefs.lean`, for a configuration and for a compact
configuration. The statements about the construction are in `Reduction/BandForms.lean` (the
steps of (realform)) and `Reduction/BandDataHyp.lean`; the assembly of the trace expansion and
the summation over the bands are in `TraceExp/Assembly.lean`.

## Design notes

### Representation
* *One builder.* `BandSites ι` collects what the construction reads from a configuration in the
  band `κ`: the potential and its pieces `C_i, σ_i, D_i, R` in physical units, the nominal
  momenta, poles and centers, the active, fast and slow sets, the inner weights `I_i` and the
  exterior data of the band in band units. `Config.bandSites` and `CompactConfig.bandSites` fill
  it in; for compact configurations `σ = D = R = 0`, `p_i = t_i`, `I_i = 0`, and the exterior
  data vanish with `α = 1` (`D' = 0`, line 1712). `BandSites.bandData` builds the
  `RealFormData`, with `toExtData` the given exterior data reindexed by an enumeration
  `Fin N ≃ active` (`BandSites.enum`).
* *Site vectors in native units.* For each site one site vector is chosen, by choice and zero if
  none exists, for the well in its own units `rescale t_i x_i C_i + rescale t_i x_i σ_i`
  (nominal momentum one, center zero: `SiteHyp.rescale_self`), and transported to every band:
  in band units `ξ̂_i(z)(y) = ξ̃_i(z + log(κ/t_i))((t_i/κ)y − t_i x_i)`. All bands thus use one
  physical site vector per site. Consequently the pole field `u_i^*` of `e_{iℓ}` and of `e_i` is
  the same function, as (gain) requires; `SiteVector.poleField_bounds` applies in native units
  (`|log 1| ≤ 1`) and `PoleFieldBounds.comp_affine` carries it to physical units; and the
  coupling `Q_ij` of the band `n` at `x` is the value at the physical log-momentum `dn + x` of
  one function of the pair, as `hasSum_divDiff_band` requires.
* *Complex momentum.* As in Section 10, `G(e^{2z}) = freeResC (e^{2z})` on `L²(ℝ²; ℂ)`.
  `G_{k,q} = (−Δ + k² + q)⁻¹` is `fastResC q (e^{2z}) = G − G√q(1 + √qG√q)⁻¹√qG` with
  `Ring.inverse`; on the band rectangle it equals `G_{1,q}(1 + (k² − 1)G_{1,q})⁻¹`
  (`‖G_{1,q}‖ ≤ 1`, `|k² − 1| ≤ 2d`), the continuation of line 1585.
* *`X^#` pairings.* Bilinear matrices are written `⟪X_i(z̄), T(z) Y_j(z)⟫_ℂ` as in Section 10;
  at real `x` the columns are real and these are the real pairings of the paper.
* *Columns of `N`, `P`, `𝒰`.* The squared couplings enter `J₀` through the transposes-bilinear
  Gram matrices `NᵀN`, `PᵀP`, `𝒰ᵀ𝒰` of explicit columns in `L²(ℝ²; ℂ)`: the `L²(μ_j)` norm of a
  field `u` is the `L²` norm of `√μ_j u`, so `N_{ji} = 2π(u_i − ∫u_i dμ_j)√μ_j` (zero for
  `j = i`), `P_{ji} = 2πu_i√μ_j` over slow `j`, and `𝒰` collects `∂_m u_i` on `Ω_*` and on
  `Ω_l` with weights `e^{−9000l}`, and the diagonal `𝒯_i = ∫_{Ω₀} e^{−80|y−x_i|} dy` of
  (variance) (lines 1255, 1267–1269).

### Formal readings
* `λ = g^M` is a parameter of `bandData` (the final assembly takes `λ = g^M`, line 1882).
* The omitted fast sites are those with band-unit centers within ten of a square of `ℬ₀ =
  farBad` of the exterior data (line 1577); `q` is the band-unit fast weight
  `g Σ μ_j⁰` over the other fast sites.
* The active scalar of an `L²` input `f` of the well `Ŷ_i` is `c_i = ⟪f, √Ŷ_i⟫ / ∫ ξ_i dμ_i`;
  this is used in `Reduction/BandForms.lean`.
-/

open MeasureTheory Matrix Set Metric
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 rescale)
open LTFixedRank.Exps (r)

/-! ### Operators and vectors -/

/-- `G_{k,q} = (−Δ + s + q)⁻¹`, `s = k²`, in Birman–Schwinger form
`G − G√q(1 + √qG√q)⁻¹√qG` with `Ring.inverse` (line 1356). -/
def fastResC (q : Plane → ℝ) (s : ℂ) : L2C →L[ℂ] L2C :=
  freeResC s - freeResC s ∘L sqrtMulC q ∘L Ring.inverse (1 + bsOpC q s) ∘L sqrtMulC q ∘L
    freeResC s

open Classical in
/-- A complex function as an element of `L²(ℝ²; ℂ)` (`0` if it is not square integrable). -/
def toL2CFun (f : Plane → ℂ) : L2C := if h : MemLp f 2 volume then h.toLp f else 0

/-- `√μ_W = √(W/∫W)` as an element of `L²(ℝ²; ℂ)`. -/
def sqrtDensC (W : Plane → ℝ) : L2C := toL2CFun fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ)

/-- The `μ_W`-mean `∫ u dμ_W` of a complex `L²` field. -/
def siteMeanC (W : Plane → ℝ) (u : L2C) : ℂ := ∫ y, (u : Plane → ℂ) y ∂siteMeasure W

/-- Multiplication by the indicator of a set on `L²(ℝ²; ℂ)`. -/
def indMulC (A : Set Plane) : L2C →L[ℂ] L2C := mulL2C (A.indicator fun _ => (1 : ℂ))

/-! ### Site vectors in native units -/

/-- The well `C + σ` of a site with nominal momentum `t` about `x`, in its own units
(`SiteHyp.rescale_self`). -/
def nativeWell (t : ℝ) (x : Plane) (C σ : Plane → ℝ) : Plane → ℝ :=
  rescale t x C + rescale t x σ

open Classical in
/-- The coordinate `ξ̃(z)` of the site vector chosen for the native well, with radius `ρ` and
constants `c, C` (`exists_siteVector`); zero if there is none. -/
def nativeXi (g ρ c C t : ℝ) (x : Plane) (Cc σ : Plane → ℝ) : ℂ → Plane → ℂ :=
  if h : Nonempty (SiteVector g (nativeWell t x Cc σ) ρ c C) then h.some.ξ else 0

open Classical in
/-- The pole field of the site vector chosen for the native well (line 1247); zero if there is
none. -/
def nativePoleField (g ρ c C t : ℝ) (x : Plane) (Cc σ : Plane → ℝ) : Plane → ℝ :=
  if h : Nonempty (SiteVector g (nativeWell t x Cc σ) ρ c C) then h.some.poleField else 0

/-- The pole field `u_i^*` of a site in physical units: the native pole field at `t(y − x)`
(lines 1247, 1361–1363). -/
def sitePoleField (g ρ c C t : ℝ) (x : Plane) (Cc σ : Plane → ℝ) (y : Plane) : ℝ :=
  nativePoleField g ρ c C t x Cc σ (t • (y - x))

/-! ### The data of a band -/

/-- The constants of the construction: `C, c` of `J₀` (line 1565), the coefficient `C_I` of
`diag(I_i)` in `J₀`, and the radius `ρ` and the constants `c, C` of the site vectors
(`exists_siteVector`). The coefficient `C_I` is kept apart from `C`: the final summation needs
`C_I β²` small (lines 1864–1865, 1881), so `C_I` may depend on `c` and on the site vector bound
only, while `C` may depend on all constants chosen before `M`. -/
structure BandConsts where
  /-- The constant `C` of `J₀`. -/
  CJ : ℝ
  /-- The rate `c` of `C e^{−cK} 𝒰ᵀ𝒰` in `J₀`. -/
  cJ : ℝ
  /-- The coefficient `C_I` of `diag(I_i)` in `J₀`. -/
  CI : ℝ
  /-- The radius of the site vectors. -/
  ρ : ℝ
  /-- The rate `c` of the site vectors. -/
  cξ : ℝ
  /-- The bound `C` of the site vectors. -/
  Cξ : ℝ

/-- What the construction reads from a configuration in the band `κ` (lines 1201–1207,
1417–1419): the coupling, the band momentum, the potential with its cores `C_i`, tails `σ_i`,
inner pieces `D_i` and residual `R` (physical units), the nominal momenta, poles and centers,
the active, fast and slow sets, the inner weights `I_i` (line 1458) and the exterior data of the
band in band units. -/
structure BandSites (ι : Type*) where
  /-- The coupling `g = γ`. -/
  g : ℝ
  /-- The band momentum `κ`. -/
  κ : ℝ
  /-- The potential. -/
  V : Plane → ℝ
  /-- The cores `C_i`. -/
  C : ι → Plane → ℝ
  /-- The tails `σ_i`. -/
  σ : ι → Plane → ℝ
  /-- The inner pieces `D_i`. -/
  Din : ι → Plane → ℝ
  /-- The residual `R`. -/
  R : Plane → ℝ
  /-- The nominal momenta `t_i`. -/
  t : ι → ℝ
  /-- The poles `p_i`. -/
  pl : ι → ℝ
  /-- The centers `x_i`. -/
  x : ι → Plane
  /-- The active sites. -/
  active : Finset ι
  /-- The fast sites. -/
  fast : Finset ι
  /-- The slow sites. -/
  slow : Finset ι
  /-- The inner weights `I_i`. -/
  innerW : ι → ℝ
  /-- The exterior data of the band, in band units. -/
  ext : ExtData ↥active

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The well `Y_i = C_i + σ_i` (line 1119). -/
def Y (i : ι) : Plane → ℝ := S.C i + S.σ i

/-- The band-unit momentum `a_i = p_i/κ`. -/
def a (i : ι) : ℝ := S.pl i / S.κ

/-- The band-unit center `κ x_i`. -/
def xb (i : ι) : Plane := S.κ • S.x i

/-- A potential in band units. -/
def bs (W : Plane → ℝ) : Plane → ℝ := Config.bandScale S.κ W

/-- The number `N` of active sites. -/
def nAct : ℕ := S.active.card

/-- The enumeration `Fin N ≃ active` of the active sites. -/
def enum : Fin S.nAct ≃ ↥S.active := (Fintype.equivFinOfCardEq (Fintype.card_coe S.active)).symm

/-- The site of the index `k : Fin N`. -/
def site (k : Fin S.nAct) : ι := (S.enum k).1

open Classical in
/-- The very fast sites, `a_j > 100K` (line 1508). -/
def veryFast : Finset ι := Finset.univ.filter fun j => 100 * Scales.K S.g < S.a j

open Classical in
/-- The fast sites omitted in `q`: band-unit centers within ten of a square of `ℬ₀` (line
1577). -/
def omitted : Finset ι :=
  S.fast.filter fun j => ∃ m ∈ S.ext.farBad, infDist (S.xb j) (unitSquare m) < 10

open Classical in
/-- The band-unit weight `q = g Σ μ_j⁰` over the retained fast sites (lines 1356, 1577). -/
def qb : Plane → ℝ := S.bs (fastWeight S.g S.C (S.fast \ S.omitted))

/-- The band-unit region `Ω_l = ⋃_{fast} B(x_j, 10(l + 2)/a_j)` (line 1255). -/
def Ωl (l : ℕ) : Set Plane := siteDisks S.fast S.xb S.a (10 * (l + 2))

/-- The band-unit region `Ω_* = ⋃_{a_j > 100K} B(x_j, 30K/a_j)` (line 1255). -/
def Ωs : Set Plane := siteDisks S.veryFast S.xb S.a (30 * Scales.K S.g)

/-! ### Active sources and fields -/

/-- The band-unit coordinate `ξ̂_i(z)(y) = ξ̃_i(z + log(κ/t_i))((t_i/κ)y − t_i x_i)` of the
site vector of `i`, transported from native units. -/
def xi (κc : BandConsts) (i : ι) (z : ℂ) (y : Plane) : ℂ :=
  nativeXi S.g κc.ρ κc.cξ κc.Cξ (S.t i) (S.x i) (S.C i) (S.σ i)
    (z + (Real.log (S.κ / S.t i) : ℂ)) ((S.t i / S.κ) • y - S.t i • S.x i)

/-- The pole field `u_i^*` of the site `i` in physical units, the same in every band. -/
def poleField (κc : BandConsts) (i : ι) : Plane → ℝ :=
  sitePoleField S.g κc.ρ κc.cξ κc.Cξ (S.t i) (S.x i) (S.C i) (S.σ i)

/-- The active source `f_i(z) = ξ̂_i(z) μ̂_i`, `μ̂_i = dens Ŷ_i`, in band units (line 1241). -/
def actSrc (κc : BandConsts) (i : ι) (z : ℂ) : L2C :=
  toL2CFun fun y => S.xi κc i z y * (dens (S.bs (S.Y i)) y : ℂ)

/-- The active field `u_i(z) = G(e^{2z}) f_i(z)` (line 1241). -/
def actField (κc : BandConsts) (i : ι) (z : ℂ) : L2C :=
  freeResC (Complex.exp (2 * z)) (S.actSrc κc i z)

/-- The source `s_i^λ = f_i − λ q G_{k,q} f_i`, so that `G_k s_i^λ = (1 − λ)u_i + λ G_{k,q} f_i
= u_i^λ` (lines 1559–1560); `s_i^λ = f_i` where `q = 0`. -/
def lamSrc (lam : ℝ) (κc : BandConsts) (i : ι) (z : ℂ) : L2C :=
  S.actSrc κc i z - (lam : ℂ) • mulL2C (fun y => (S.qb y : ℂ))
    (fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z))

/-! ### The internal matrix -/

/-- The off-diagonal active scalar matrix `Q_ij = 2π⟨f_i, G_k f_j⟩`, `Q_ii = 0` (line 1450). -/
def Qm (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  Matrix.of fun k l => if k = l then 0 else
    ((2 * Real.pi : ℝ) : ℂ) * ⟪S.actSrc κc (S.site k) (starRingEnd ℂ z),
      freeResC (Complex.exp (2 * z)) (S.actSrc κc (S.site l) z)⟫_ℂ

/-- `F_ij = λ⟨f_i, (G_k − G_{k,q}) f_j⟩` (line 1559). -/
def Fm (lam : ℝ) (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  Matrix.of fun k l => (lam : ℂ) * ⟪S.actSrc κc (S.site k) (starRingEnd ℂ z),
    (freeResC (Complex.exp (2 * z)) - fastResC S.qb (Complex.exp (2 * z)))
      (S.actSrc κc (S.site l) z)⟫_ℂ

open Classical in
/-- The column `N_{ji}(z) = 2π(u_i − ∫u_i dμ_j)√μ_j` of the neutral projection at the active
site `j` of the field of `i ≠ j` (line 1451); zero for `j = i`. -/
def nCol (κc : BandConsts) (j i : ι) (z : ℂ) : L2C :=
  if j = i then 0 else ((2 * Real.pi : ℝ) : ℂ) •
    (sqrtMulC (dens (S.bs (S.Y j))) (S.actField κc i z) -
      siteMeanC (S.bs (S.Y j)) (S.actField κc i z) • sqrtDensC (S.bs (S.Y j)))

/-- `NᵀN` (transposes bilinear), summed over the receiving active sites (line 1565). -/
def NtN (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  Matrix.of fun k l => ∑ j ∈ S.active,
    ⟪S.nCol κc j (S.site k) (starRingEnd ℂ z), S.nCol κc j (S.site l) z⟫_ℂ

/-- The column `P_{ji}(z) = 2π u_i √μ_j` at the slow site `j` (line 1452). -/
def pCol (κc : BandConsts) (j i : ι) (z : ℂ) : L2C :=
  ((2 * Real.pi : ℝ) : ℂ) • sqrtMulC (dens (S.bs (S.Y j))) (S.actField κc i z)

/-- `PᵀP` (transposes bilinear), summed over the slow sites (line 1565). -/
def PtP (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  Matrix.of fun k l => ∑ j ∈ S.slow,
    ⟪S.pCol κc j (S.site k) (starRingEnd ℂ z), S.pCol κc j (S.site l) z⟫_ℂ

/-- The gradient column `∂_m u_i(z)`. -/
def gradCol (κc : BandConsts) (m : Fin 2) (i : ι) (z : ℂ) : L2C :=
  freeGradC m (Complex.exp (2 * z)) (S.actSrc κc i z)

/-- The source error `𝒯_i = ∫_{Ω₀} e^{−80|y − x_i|} dy` of (variance) in band units (lines
1267–1269). -/
def srcErr (i : ι) : ℝ := ∫ y in S.Ωl 0, Real.exp (-(80 * dist y (S.xb i)))

/-- `𝒰ᵀ𝒰` (transposes bilinear): `∫_{Ω_*} ∇u_i·∇u_l + Σ_l e^{−9000l} ∫_{Ω_l} ∇u_i·∇u_l +
δ_{il} 𝒯_i`, the coefficient matrix of `‖𝒰c‖²` (lines 1543–1546). -/
def UtU (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  Matrix.of fun k l => (∑ m : Fin 2,
      (⟪S.gradCol κc m (S.site k) (starRingEnd ℂ z),
          indMulC S.Ωs (S.gradCol κc m (S.site l) z)⟫_ℂ +
        ∑' j : ℕ, ((Real.exp (-(9000 * j)) : ℝ) : ℂ) *
          ⟪S.gradCol κc m (S.site k) (starRingEnd ℂ z),
            indMulC (S.Ωl j) (S.gradCol κc m (S.site l) z)⟫_ℂ)) +
    if k = l then (S.srcErr (S.site k) : ℂ) else 0

/-- `J₀ = −2πF + C e^{−cK} 𝒰ᵀ𝒰 + C NᵀN + (C/d) PᵀP + C_I diag(I_i)` (line 1565). -/
def J₀m (lam : ℝ) (κc : BandConsts) (z : ℂ) : Matrix (Fin S.nAct) (Fin S.nAct) ℂ :=
  -((2 * Real.pi : ℝ) : ℂ) • S.Fm lam κc z +
    ((κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) : ℝ) : ℂ) • S.UtU κc z +
    (κc.CJ : ℂ) • S.NtN κc z + ((κc.CJ / Scales.d₀' S.g : ℝ) : ℂ) • S.PtP κc z +
    (κc.CI : ℂ) • diagonal fun k => (S.innerW (S.site k) : ℂ)

/-- **The band data** (lines 1531–1601): the output of (realform) on the band, with
`λ = lam`: the exterior data, `T = T₀`, `d = d₀'`, the marks `z_i = log(p_i/κ)`, the band-unit
potential, the number of fast sites, `Q`, `J₀` and the sources `s_i^λ`. -/
def bandData (lam : ℝ) (κc : BandConsts) : RealFormData S.nAct where
  g := S.ext.g
  K := S.ext.K
  R := S.ext.R
  Z := S.ext.Z
  θ := S.ext.θ
  α := S.ext.α
  x := fun k => S.ext.x (S.enum k)
  T := Scales.T₀ S.g
  d := Scales.d₀' S.g
  zm := fun k => Real.log (S.pl (S.site k) / S.κ)
  V := S.bs S.V
  nFast := S.fast.card
  Q := S.Qm κc
  J₀ := S.J₀m lam κc
  src := fun k z => S.lamSrc lam κc (S.site k) z

/-! ### Energies -/

/-- `e_{iℓ} = E_κ(u_i^*)` against all fast cores of the band (line 1361). -/
def eBand (κc : BandConsts) (i : ι) : ℝ :=
  respEnergy S.κ (fastWeight S.g S.C S.fast) (S.poleField κc i)

end BandSites

/-! ### Configurations -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

open Classical in
/-- The data of the band `n` of a configuration (lines 1201–1207, 1417–1419, 1458). -/
def bandSites (c₀ CZ β : ℝ) (n : ℤ) : BandSites ι where
  g := g
  κ := bandMom g n
  V := cfg.V
  C := cfg.C g
  σ := cfg.tail g
  Din := cfg.D g
  R := cfg.R g
  t := cfg.t
  pl := cfg.pl g
  x := cfg.x
  active := cfg.active g (bandMom g n)
  fast := cfg.fast g (bandMom g n)
  slow := Finset.univ.filter fun i => cfg.IsSlow g (bandMom g n) i
  innerW := cfg.innerWeight g β n
  ext := cfg.bandExt g c₀ CZ n

/-- The band data of the band `n` of a configuration with `λ = g^M` (lines 1531–1601). -/
def bandData (c₀ CZ β M : ℝ) (κc : BandConsts) (n : ℤ) :
    RealFormData (cfg.bandSites g c₀ CZ β n).nAct :=
  (cfg.bandSites g c₀ CZ β n).bandData (g ^ M) κc

/-- The pole field `u_i^*` of the site `i` in physical units (lines 1247, 1361–1363). -/
def poleField (κc : BandConsts) (i : ι) : Plane → ℝ :=
  sitePoleField g κc.ρ κc.cξ κc.Cξ (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)

/-- `e_i = E_{p_i}(u_i^*)` (lines 1362–1363). -/
def eSelf (κc : BandConsts) (i : ι) : ℝ := cfg.respSelf g i (cfg.poleField g κc i)

open Classical in
/-- `G = Σ_i p_i^r e_i + Σ_{i<j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²` (line 1711); the
symmetric sum is half the sum over ordered pairs. -/
def offG (κc : BandConsts) : ℝ :=
  ∑ i, cfg.pl g i ^ r g * cfg.eSelf g κc i +
    (1 / 2) * ∑ i, ∑ j, if i ≠ j ∧ sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g then
      min (cfg.pl g i) (cfg.pl g j) ^ r g * Lfun (vdist (cfg.pl g) cfg.x i j) ^ 2 else 0

/-- `D' = S + Σ d_i` (line 1712). -/
def Dprime : ℝ := cfg.surplus g + ∑ i, cfg.dfc g i

end Config

/-! ### Compact configurations -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) (g : ℝ)

open Classical in
/-- Active sites of the band `κ`: `|log(t_i/κ)| ≤ 2d`. -/
def active (κ : ℝ) : Finset ι :=
  Finset.univ.filter fun i => |Real.log (cc.t i / κ)| ≤ 2 * Scales.d₀' g

open Classical in
/-- Fast sites of the band `κ`: `log(t_i/κ) > 2d`. -/
def fast (κ : ℝ) : Finset ι :=
  Finset.univ.filter fun i => 2 * Scales.d₀' g < Real.log (cc.t i / κ)

open Classical in
/-- Slow sites of the band `κ`: `log(t_i/κ) < −2d`. -/
def slow (κ : ℝ) : Finset ι :=
  Finset.univ.filter fun i => Real.log (cc.t i / κ) < -(2 * Scales.d₀' g)

/-- The exterior data of a band of a compact configuration: no residual, `Z_κ = 0`, `θ = 0`,
`α = 1`. -/
def bandExt (n : ℤ) : ExtData ↥(cc.active g (bandMom g n)) where
  g := g
  K := Scales.K g
  R := 0
  Z := 0
  θ := 0
  α := 1
  x := fun i => bandMom g n • cc.x i.1

/-- The data of the band `n` of a compact configuration: wells `C_i`, no tails, inner pieces
or residual, `p_i = t_i`, `I_i = 0` (line 1712). -/
def bandSites (n : ℤ) : BandSites ι where
  g := g
  κ := bandMom g n
  V := cc.V
  C := cc.C
  σ := 0
  Din := 0
  R := 0
  t := cc.t
  pl := cc.t
  x := cc.x
  active := cc.active g (bandMom g n)
  fast := cc.fast g (bandMom g n)
  slow := cc.slow g (bandMom g n)
  innerW := 0
  ext := cc.bandExt g n

/-- The band data of the band `n` of a compact configuration with `λ = g^M`. -/
def bandData (M : ℝ) (κc : BandConsts) (n : ℤ) : RealFormData (cc.bandSites g n).nAct :=
  (cc.bandSites g n).bandData (g ^ M) κc

end CompactConfig

end LTSmallExp.Comparison
