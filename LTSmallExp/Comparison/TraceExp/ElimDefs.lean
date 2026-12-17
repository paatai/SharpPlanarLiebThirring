import LTSmallExp.Comparison.TraceExp.ElimOps
import LTSmallExp.Comparison.TraceExp.Embedding
import LTFixedRank.Spectral.BirmanSchwinger
import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Matrix.Inertia

/-!
# Section 10: the objects of the elimination of the exterior

(paper, lines 1560–1573, 1594–1600, 1602–1706, 1780.) Definitions only; the statements and the
design notes are in `TraceExp/Elimination.lean`. Band units (`κ = 1`) throughout.

## Exterior data of a band (`ExtData`)
The coupling `g`, the scale `K`, the residual `R`, the smeared potential `Z_κ`, the gap `θ`, `α`
(`α² = 1 + τ/10`) and the active centers `x_i`, with:
* `bad`: the unit lattice squares on which `R` or `Z_κ` has `L^{1+g/2}` norm `> g^{20}`
  (line 1603); `badSet` their union; `farBad = ℬ₀`, those at distance `≥ K/16` from every
  active center (lines 1577, 1604);
* `Xκ = α²R/(1 − θ) + 4Z_κ`, `Y₀ = X_κ 1_{good}` (line 1606);
* `siteMass i = m_i = ∫ Z_κ e^{−|y−x_i|/4}` (line 1617);
* `colBound i z`, the right side of (col) (lines 1669–1672), and `bSum a i = b_i`
  (line 1583), both independent of the fields.

## The output of (realform) (`RealFormData`, `RealFormData.Hyp`)
See the design notes of `TraceExp/Elimination.lean`.

## The objects of Section 10 (for `D : RealFormData N` and choices `P : ElimChoice`)
* `exc` (`n_exc` = its cardinality), `excA i = A'_i` (lines 1618–1625);
* `col i z = w_i(z) = ψ u_i^λ(z)/α` on retained columns, `0` on excess ones (line 1621);
* `srcCol i z = h_i(z) = (−Δ + e^{2z}) w_i(z)` (line 1632), as the `G(e^{2z})`-preimage of `w_i`;
* `GA z = G_A`, `GA₀ z = G_{A₀}` (line 1607);
* `W₀ i z = √Y₀ w_i`, `S₀ z = 2π W₀^#(1 + √Y₀ G_{A₀} √Y₀) W₀` (line 1646);
* `Bcol i z = B_i(z) = √(2π)(A₀ + e^{2z}) χ G_{A₀} h_i`, as the `G_{A₀}`-preimage of
  `√(2π) χ G_{A₀} h_i` (line 1647);
* `extS z = S′ = B^#(G_A − G_{A₀})B` and `Jp z = J′ = J₀ + 8π diag(A′_i) + S₀` (line 1780);
* `colSup i = B_i⁺ = sup ‖B_i(z)‖` over `ℛ_i` (line 1678), `gramB z = B(z)^*B(z)` (so that
  `‖B(z)‖²_{𝔖₃} = ‖gramB z‖_{𝔖_{3/2}}`);
* `realForm S x`: the form (realform) at real `x` with mixed columns `i ∈ S` (line 1570);
  `embForm x`: the embedded form `c^T M c + 2π[−‖v − wc‖_k² + ∫X_κ v²]` on `ℝ^N × H¹`
  (line 1634), with `colH1 i x` the `H¹` element of the real column `w_i(x)`.
Here `B^#(z) = B(z̄)^*`: the entries are `⟪B_i(z̄), T B_j(z)⟫_ℂ`.

## Config level
`Config.bandScale κ X = κ^{−2} X(·/κ)` and `Config.bandExt n`, the exterior data of the band
`κ_n = bandMom g n` in band units (lines 1201, 1419, 1603–1606), used by (oneside).
-/

open MeasureTheory Matrix Set Metric
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 innerU formV)

/-! ### Exterior data of a band -/

/-- The `L^q` norm `(∫_{Q_n} |f|^q)^{1/q}` of `f` on the unit square `Q_n`. -/
def sqLpNorm (q : ℝ) (f : Plane → ℝ) (n : Fin 2 → ℤ) : ℝ :=
  (∫ y in unitSquare n, |f y| ^ q) ^ (1 / q)

/-- `ρ = √(Re k²)` at the momentum `k = e^z` (line 1594). -/
def bandRho (z : ℂ) : ℝ := Real.sqrt (Complex.exp (2 * z)).re

/-- The half rectangle `ℛ_i = {z ∈ band rectangle : Re z ≥ z_i − 2/T}` of the mark `z_i`
(lines 1678–1680). -/
def halfRect (d T zi : ℝ) : Set ℂ := {z | z ∈ bandRect d ∧ zi - 2 / T ≤ z.re}

/-- The exterior data of one band in band units (lines 1419, 1603–1606). -/
structure ExtData (ι : Type*) where
  /-- The coupling `g = γ`. -/
  g : ℝ
  /-- The scale `K`. -/
  K : ℝ
  /-- The residual `R`. -/
  R : Plane → ℝ
  /-- The smeared potential `Z_κ = Σ_{a_j ≥ g³} Z_j`. -/
  Z : Plane → ℝ
  /-- The gap `θ`. -/
  θ : Plane → ℝ
  /-- `α`, with `α² = 1 + τ/10`. -/
  α : ℝ
  /-- The centers of the active sites. -/
  x : ι → Plane

namespace ExtData

variable {ι : Type*} (E : ExtData ι)

/-- The bad squares (line 1603): `R` or `Z_κ` has `L^{1+g/2}` norm above `g^{20}` on `Q_n`. -/
def bad : Set (Fin 2 → ℤ) :=
  {n | E.g ^ 20 < sqLpNorm (1 + E.g / 2) E.R n ∨ E.g ^ 20 < sqLpNorm (1 + E.g / 2) E.Z n}

/-- The union of the bad squares. -/
def badSet : Set Plane := ⋃ n ∈ E.bad, unitSquare n

/-- `ℬ₀`: the bad squares at distance at least `K/16` from every active center (lines 1577,
1604). -/
def farBad : Set (Fin 2 → ℤ) :=
  {n | n ∈ E.bad ∧ ∀ i, E.K / 16 ≤ infDist (E.x i) (unitSquare n)}

/-- `X_κ = α²R/(1 − θ) + 4Z_κ` (line 1606). -/
def Xκ (y : Plane) : ℝ := E.α ^ 2 * E.R y / (1 - E.θ y) + 4 * E.Z y

/-- `Y₀ = X_κ 1_{good}` (line 1606). -/
def Y₀ : Plane → ℝ := E.badSetᶜ.indicator E.Xκ

/-- `m_i = ∫ Z_κ e^{−|y−x_i|/4} dy` (line 1617). -/
def siteMass (i : ι) : ℝ := ∫ y, E.Z y * Real.exp (-(dist y (E.x i) / 4))

/-- The right side of (col) (lines 1669–1672), without the constant:
`∫_{|y−x_i| ≥ K/8} Y₀ L(ρ|y−x_i|)² dy + Σ_{Q bad, D_{iQ} ≥ K/16} L(ρ D_{iQ})²`, `ρ = √(Re e^{2z})`,
`D_{iQ} = dist(x_i, Q)`. -/
def colBound (i : ι) (z : ℂ) : ℝ :=
  (∫ y in {y | E.K / 8 ≤ dist y (E.x i)}, E.Y₀ y * Lfun (bandRho z * dist y (E.x i)) ^ 2) +
    ∑' n : {n : Fin 2 → ℤ // n ∈ E.bad ∧ E.K / 16 ≤ infDist (E.x i) (unitSquare n)},
      Lfun (bandRho z * infDist (E.x i) (unitSquare n.1)) ^ 2

/-- `b_i = Σ_{Q₀ ∈ ℬ₀} L(a_i dist(x_i, Q₀))²` (line 1583), for the momenta `a_i`. -/
def bSum (a : ι → ℝ) (i : ι) : ℝ :=
  ∑' n : {n : Fin 2 → ℤ // n ∈ E.farBad}, Lfun (a i * infDist (E.x i) (unitSquare n.1)) ^ 2

end ExtData

/-! ### The output of (realform) -/

/-- The output of (realform) on one band, in band units (paper, lines 1560–1600): the input of
Section 10. Besides the exterior data: the scale `T`, the half-width `d` of the band, the marks
`z_i` of the active sites `Fin N`, the band potential `V` and the number of fast sites, the
internal matrix `M₀ = D + Q + J₀` (`Q` the off-diagonal active scalar matrix, `J₀` the analytic
corrections) and the sources `s_i^λ(z) = (−Δ + e^{2z}) u_i^λ(z) ∈ L²(ℝ²; ℂ)` of the active fields
`u_i^λ(z) = G(e^{2z}) s_i^λ(z)` (line 1560). -/
structure RealFormData (N : ℕ) extends ExtData (Fin N) where
  /-- The scale `T`. -/
  T : ℝ
  /-- The half-width `d` of the band (`d = d₀'`). -/
  d : ℝ
  /-- The marks `z_i = log a_i`. -/
  zm : Fin N → ℝ
  /-- The band potential. -/
  V : Plane → ℝ
  /-- The number of fast sites. -/
  nFast : ℕ
  /-- The off-diagonal active scalar matrix `Q` (line 1450). -/
  Q : ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- The analytic corrections `J₀` (line 1565). -/
  J₀ : ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- The sources `s_i^λ(z) = (−Δ + e^{2z}) u_i^λ(z)`. -/
  src : Fin N → ℂ → L2C

namespace RealFormData

variable {N : ℕ} (D : RealFormData N)

/-- The internal matrix `M₀ = D + Q + J₀` (line 1564). -/
def M₀ (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := markDiag D.zm z + D.Q z + D.J₀ z

/-- The field `u_i^λ(z) = G_k s_i^λ(z)`, `k = e^z`, in `L²(ℝ²; ℂ)`. -/
def field (i : Fin N) (z : ℂ) : L2C := freeResC (Complex.exp (2 * z)) (D.src i z)

/-- The form (realform) at real `x`, `k = e^x` (line 1570), with the mixed columns `i ∈ S`, on
real tests `(c, f_R) ∈ ℝ^N × L²(ℝ²)`: with `s_R = √R f_R` and `u = G_k s_R`,
`c^T M₀ c + 2π(2⟪s_R, Σ_{i∈S} c_i u_i^λ⟫ + α²⟪s_R, u⟫ − ‖√(1−θ) f_R‖² + ∫ Z_κ u²)`
(`⟪s_R, u⟫ = ‖u‖_k²`). Only the values on the diagonal matter. -/
def realForm (S : Finset (Fin N)) (x : ℝ) : LinearMap.BilinForm ℝ ((Fin N → ℝ) × L2) :=
  let fst : (Fin N → ℝ) × L2 →ₗ[ℝ] Fin N → ℝ := LinearMap.fst ℝ (Fin N → ℝ) L2
  let snd : (Fin N → ℝ) × L2 →ₗ[ℝ] L2 := LinearMap.snd ℝ (Fin N → ℝ) L2
  let G : L2 →ₗ[ℝ] L2 := (LTFixedRank.resolvent 0 (Real.exp x)).toLinearMap
  let sR : (Fin N → ℝ) × L2 →ₗ[ℝ] L2 :=
    (bddMulL2 fun y => Real.sqrt (D.R y)).toLinearMap ∘ₗ snd
  let U : (Fin N → ℝ) × L2 →ₗ[ℝ] L2 :=
    ∑ i ∈ S, ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) ∘ₗ fst).smulRight (reL2 (D.field i x))
  let ip : LinearMap.BilinForm ℝ L2 := innerₗ L2
  (Matrix.toBilin' ((D.M₀ x).map Complex.re)).compl₁₂ fst fst +
    (2 * Real.pi) • ((2 : ℝ) • ip.compl₁₂ sR U + D.α ^ 2 • ip.compl₁₂ sR (G ∘ₗ sR) -
      ip.compl₁₂ ((bddMulL2 fun y => 1 - D.θ y).toLinearMap ∘ₗ snd) snd +
      ip.compl₁₂ ((bddMulL2 D.Z).toLinearMap ∘ₗ G ∘ₗ sR) (G ∘ₗ sR))

/-- The hypotheses on the output of (realform) used in Section 10 (lines 1560–1600), with the
constant `Cu` of the field bounds. -/
structure Hyp (Cu : ℝ) : Prop where
  g_pos : 0 < D.g
  g_le : D.g ≤ 1
  d_pos : 0 < D.d
  d_le : D.d ≤ 1
  T_ge : 10 / D.d ≤ D.T
  K_ge : 1 ≤ D.K
  α_ge : 1 ≤ D.α
  α_le : D.α ≤ 2
  Cu_pos : 0 < Cu
  /-- Active centers are `K/2`-separated (band units, (i) of Section 7). -/
  sep : Pairwise fun i j => D.K / 2 ≤ dist (D.x i) (D.x j)
  /-- `R = 0` within `K/2` of the active centers ((ii) of Section 7: `R = 0` on `U_i`). -/
  R_zero : ∀ i y, dist y (D.x i) < D.K / 2 → D.R y = 0
  R_meas : Measurable D.R
  R_nonneg : ∀ y, 0 ≤ D.R y
  R_bdd : BddAbove (range D.R)
  R_compact : HasCompactSupport D.R
  Z_meas : Measurable D.Z
  Z_nonneg : ∀ y, 0 ≤ D.Z y
  Z_bdd : BddAbove (range D.Z)
  Z_compact : HasCompactSupport D.Z
  θ_meas : Measurable D.θ
  θ_nonneg : ∀ y, 0 ≤ D.θ y
  θ_le : ∀ y, D.θ y ≤ 1 / 2
  /-- The internal matrix is analytic, complex symmetric ("transposes bilinear", line 1563) and
  real on the real axis, and `Q_ii = 0`. -/
  Q_holo : DifferentiableOn ℂ D.Q (bandRect D.d)
  J₀_holo : DifferentiableOn ℂ D.J₀ (bandRect D.d)
  Q_symm : ∀ z ∈ bandRect D.d, (D.Q z)ᵀ = D.Q z
  J₀_symm : ∀ z ∈ bandRect D.d, (D.J₀ z)ᵀ = D.J₀ z
  Q_conj : ∀ z ∈ bandRect D.d, D.Q (starRingEnd ℂ z) = (D.Q z)ᴴ
  J₀_conj : ∀ z ∈ bandRect D.d, D.J₀ (starRingEnd ℂ z) = (D.J₀ z)ᴴ
  Q_diag : ∀ z i, D.Q z i i = 0
  /-- The sources are holomorphic `L²`-valued and real on the real axis. -/
  src_holo : ∀ i, DifferentiableOn ℂ (D.src i) (bandRect D.d)
  src_conj : ∀ i, ∀ z ∈ bandRect D.d, D.src i (starRingEnd ℂ z) = conjL2 (D.src i z)
  /-- Decay (lines 1594–1597): `‖u_i^λ‖_∞ + ‖∇u_i^λ‖₂ ≤ C L(ρD')` on unit squares at distance
  `D' ≥ 5` from `x_i`. -/
  decay : ∀ i, ∀ z ∈ bandRect D.d, ∀ n : Fin 2 → ℤ, 5 ≤ infDist (D.x i) (unitSquare n) →
    (∀ᵐ y, y ∈ unitSquare n → ‖(D.field i z : Plane → ℂ) y‖ ≤
      Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n))) ∧
    ∫ y in unitSquare n, ∑ j : Fin 2,
        ‖(freeGradC j (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖ ^ 2 ≤
      (Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n))) ^ 2
  /-- Near `ℬ₀` and away from the active centers the sources are small (lines 1577–1578, 1600,
  1666): the fast sites within ten of `ℬ₀` are omitted from `q`, so there the source is the
  active source `f_i`, whose core lies within `K/8` of `x_i`; only its tail remains. -/
  src_small : ∀ i, ∀ z ∈ bandRect D.d, ∀ᵐ y, (∀ j, D.K / 8 ≤ dist y (D.x j)) →
    (∃ n ∈ D.farBad, infDist y (unitSquare n) < 3) →
    ‖(D.src i z : Plane → ℂ) y‖ ≤ Cu * Lfun (bandRho z * dist y (D.x i))
  /-- (realform) (lines 1531–1573): every subspace on which the band form is positive maps
  injectively, after one restriction per fast site, to one on which (realform) is
  nonnegative. -/
  realform : ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
    LTFixedRank.negCount D.V (Real.exp x) ≤
      D.nFast + LTFixedRank.formIndex (Ici 0) (D.realForm Finset.univ x)

/-- Admissible cutoffs with derivative bound `C` (lines 1616–1618, 1643–1644): `ψ` vanishes
within `K/8` of the active centers and is one beyond `K/4`; `χ` is one near the bad squares and
vanishes at distance `≥ 2` from them. -/
structure Cutoffs (C : ℝ) (ψ χ : Plane → ℝ) : Prop where
  ψ_smooth : ContDiff ℝ 2 ψ
  χ_smooth : ContDiff ℝ 2 χ
  ψ_mem : ∀ y, ψ y ∈ Icc (0 : ℝ) 1
  χ_mem : ∀ y, χ y ∈ Icc (0 : ℝ) 1
  ψ_zero : ∀ i y, dist y (D.x i) ≤ D.K / 8 → ψ y = 0
  ψ_one : ∀ y, (∀ i, D.K / 4 ≤ dist y (D.x i)) → ψ y = 1
  χ_one : ∀ n ∈ D.bad, ∀ y, infDist y (unitSquare n) < 1 / 2 → χ y = 1
  χ_zero : ∀ y, (∀ n ∈ D.bad, 2 ≤ infDist y (unitSquare n)) → χ y = 0
  ψ_deriv : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C
  χ_deriv : ∀ y, ‖fderiv ℝ χ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 χ y‖ ≤ C

/-- The smallness assumptions with constants `g₀, Kc, Cs`: `g ≤ g₀`, `K ≥ Kc(1 + log(1/d))`, and
`‖Q‖, ‖J₀‖ ≤ d/Cs` on the band rectangle (the "norms `o(d)`" of line 1794). -/
structure Small (g₀ Kc Cs : ℝ) : Prop where
  g_le : D.g ≤ g₀
  K_ge : Kc * (1 + Real.log (1 / D.d)) ≤ D.K
  Q_le : ∀ z ∈ bandRect D.d, specNorm (D.Q z) ≤ D.d / Cs
  J₀_le : ∀ z ∈ bandRect D.d, specNorm (D.J₀ z) ≤ D.d / Cs

end RealFormData

/-- The choices of Section 10: the cutoffs `ψ, χ`, the excess threshold `ε'` and the constants
`C₁, c₁` of `A'_i = C₁ e^{−c₁K} m_i 1_{m_i ≤ e^{ε'K}}` (lines 1616–1625, 1643). -/
structure ElimChoice where
  /-- The cutoff `ψ` of the embedding. -/
  ψ : Plane → ℝ
  /-- The cutoff `χ` near the bad squares. -/
  χ : Plane → ℝ
  /-- The excess threshold. -/
  ε' : ℝ
  /-- The constant `C₁` of `A'`. -/
  C₁ : ℝ
  /-- The rate `c₁` of `A'`. -/
  c₁ : ℝ

namespace RealFormData

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice)

open Classical in
/-- The excess columns, `m_i > e^{ε'K}` (line 1619); `n_exc` is their number. -/
def exc : Finset (Fin N) :=
  Finset.univ.filter fun i => Real.exp (P.ε' * D.K) < D.siteMass i

open Classical in
/-- `A'_i = C₁ e^{−c₁K} m_i 1_{m_i ≤ e^{ε'K}}` (line 1625). -/
def excA (i : Fin N) : ℝ :=
  if D.siteMass i ≤ Real.exp (P.ε' * D.K) then
    P.C₁ * Real.exp (-(P.c₁ * D.K)) * D.siteMass i
  else 0

open Classical in
/-- The column `w_i(z) = ψ u_i^λ(z)/α`, zero on the excess columns (line 1621). -/
def col (i : Fin N) (z : ℂ) : L2C :=
  if i ∈ D.exc P then 0
  else ((D.α : ℂ)⁻¹) • mulL2C (fun y => (P.ψ y : ℂ)) (D.field i z)

/-- `h_i(z) = (−Δ + e^{2z}) w_i(z)` (line 1632), the `G(e^{2z})`-preimage of `w_i(z)`. -/
def srcCol (i : Fin N) (z : ℂ) : L2C := preimC (freeResC (Complex.exp (2 * z))) (D.col P i z)

/-- `G_A = (A + e^{2z})⁻¹`, `A = −Δ − X_κ` (line 1607). -/
def GA (z : ℂ) : L2C →L[ℂ] L2C := potResC D.Xκ (Complex.exp (2 * z))

/-- `G_{A₀} = (A₀ + e^{2z})⁻¹`, `A₀ = −Δ − Y₀` (line 1607). -/
def GA₀ (z : ℂ) : L2C →L[ℂ] L2C := potResC D.Y₀ (Complex.exp (2 * z))

/-- `W₀ = √Y₀ w` (line 1646), column by column. -/
def W₀ (i : Fin N) (z : ℂ) : L2C := sqrtMulC D.Y₀ (D.col P i z)

/-- `S₀ = 2π W₀^#(1 + √Y₀ G_{A₀} √Y₀) W₀` (line 1646). -/
def S₀ (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ((2 * Real.pi : ℝ) : ℂ) *
    ⟪D.W₀ P i (starRingEnd ℂ z),
      (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (D.W₀ P j z)⟫_ℂ

/-- `B_i(z) = √(2π)(A₀ + e^{2z}) χ G_{A₀} h_i` (line 1647), the `G_{A₀}`-preimage of
`√(2π) χ G_{A₀} h_i`. -/
def Bcol (i : Fin N) (z : ℂ) : L2C :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    preimC (D.GA₀ z) (mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ z (D.srcCol P i z)))

/-- The exterior matrix `S′ = B^#(G_A − G_{A₀})B` (line 1780), `B^#(z) = B(z̄)^*`. -/
def extS (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟪D.Bcol P i (starRingEnd ℂ z), (D.GA z - D.GA₀ z) (D.Bcol P j z)⟫_ℂ

/-- `J′ = J₀ + 8π diag(A′_i) + S₀` (line 1780). -/
def Jp (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  D.J₀ z + ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) + D.S₀ P z

/-- `B_i⁺ = sup_{ℛ_i} ‖B_i(z)‖` (line 1678), zero for an empty set. -/
def colSup (i : Fin N) : ℝ := ⨆ z : halfRect D.d D.T (D.zm i), ‖D.Bcol P i z.1‖

/-- The Gram matrix `B(z)^*B(z)` of the columns `B_i(z)`. -/
def gramB (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟪D.Bcol P i z, D.Bcol P j z⟫_ℂ

open Classical in
/-- The real column `w_i(x)` as an element of `H¹` (zero if it is not in `H¹`). -/
def colH1 (i : Fin N) (x : ℝ) : H1 :=
  if h : ∃ w : H1, toL2 w = reL2 (D.col P i x) then h.choose else 0

/-- The embedded form at real `x`, `k = e^x` (line 1634):
`(c, v) ↦ c^T M c + 2π[−‖v − wc‖_k² + ∫ X_κ v²]` on `ℝ^N × H¹`, `M = M₀ + 8π diag(A′_i)`. -/
def embForm (x : ℝ) : LinearMap.BilinForm ℝ ((Fin N → ℝ) × H1) :=
  let fst : (Fin N → ℝ) × H1 →ₗ[ℝ] Fin N → ℝ := LinearMap.fst ℝ (Fin N → ℝ) H1
  let snd : (Fin N → ℝ) × H1 →ₗ[ℝ] H1 := LinearMap.snd ℝ (Fin N → ℝ) H1
  let w : (Fin N → ℝ) × H1 →ₗ[ℝ] H1 :=
    ∑ i, ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) ∘ₗ fst).smulRight (D.colH1 P i x)
  (Matrix.toBilin' ((D.M₀ x + ((8 * Real.pi : ℝ) : ℂ) •
      diagonal (fun i => (D.excA P i : ℂ))).map Complex.re)).compl₁₂ fst fst +
    (2 * Real.pi) •
      (-(ContinuousLinearMap.toLinearMap₁₂ (innerU (Real.exp x))).compl₁₂ (snd - w) (snd - w) +
        (ContinuousLinearMap.toLinearMap₁₂ (formV D.Xκ)).compl₁₂ snd snd)

end RealFormData

/-! ### Config level: the exterior data of a band -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- A potential in the units of the band `κ`: `κ^{−2} X(·/κ)` (line 1201). -/
def bandScale (κ : ℝ) (X : Plane → ℝ) (y : Plane) : ℝ := (κ ^ 2)⁻¹ * X (κ⁻¹ • y)

/-- The exterior data of the band `κ_n = bandMom g n` in band units (lines 1201, 1419,
1603–1606): `R`, `Z_κ = Σ_{a_j ≥ g³} Z_j`, `θ`, `α = √(1 + τ/10)` and the active centers. -/
def bandExt (c₀ CZ : ℝ) (n : ℤ) : ExtData ↥(cfg.active g (bandMom g n)) where
  g := g
  K := Scales.K g
  R := bandScale (bandMom g n) (cfg.R g)
  Z := bandScale (bandMom g n) fun y =>
    ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y
  θ := fun y => cfg.θ g c₀ ((bandMom g n)⁻¹ • y)
  α := Real.sqrt (αsq g)
  x := fun i => bandMom g n • cfg.x i.1

end Config

end LTSmallExp.Comparison
