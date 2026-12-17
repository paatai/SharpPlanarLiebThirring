import LTSmallExp.Basic.Defs

/-!
# The spectral comparison: configurations and statements (paper, Section 7)

Section 7 of the paper (lines 1110–1199) compares the moment of a bounded compactly supported
potential `V` with the poles of finitely many selected wells and the moment of an exterior
potential `X`. This file fixes the configuration, its hypotheses and the statements; the proofs
are in the other files of `LTSmallExp/Comparison/` (plan: `docs/blueprint/comparison.md`).

## Configuration (lines 1111–1121, 1060–1065)
`Config ι`: a potential `V`, sites `x_i` with nominal momenta `t_i` and apertures `L_i`
(`aper`), the tie-breaking sets of the assignment of `V - W` and the core and inner sets of the
partition of `W`. Derived (all depending on `g`): the profiles `H_i = profile g t_i x_i`,
`W = (V - max H_i)_+`, the assigned tails `σ_i = tail i`, the restrictions `C_i`, `D_i`, `R`,
`Y_i = C_i + σ_i`, the poles `p_i = pl i`, the deficits `d_i = dfc i`, `P_in = Pin`,
`S = surplus`, `D_* = Dstar`, the disks `U_i, V_i, V_i⁺` (`U`, `Vd`, `Vp`), `W_R = WR`,
`ℋ = HH`, the exterior densities `Z_j`, `Z`, the weight `θ`, `α² = αsq` and the exterior
potential `X`, and the gain `G_*` (`Gstar`).

## Hypotheses (lines 1124–1143)
`Config.Basic`: measurability, `0 ≤ V` bounded with compact support, `t_i > 0`, the assignment
is to maximizing labels, the sets are measurable and disjoint. `Config.Hyp g c β ν c₀`:
hypotheses (i)–(iii) with constant `c`, radius exponent `β`, template tolerance `ν` and
`δ = e^{-c₀K}`. `BoundaryBound`: `𝔅 ≥ e^{-20} Σ_{L_i<T} t_i^r e^{-2L_i}`.
The compact case (lines 1144–1149) is the separate `CompactConfig` (it is not a special case:
with profiles the tails never vanish).

## Statements
As propositions: `ZCostStatement`, `DistXStatement`, `PriceXStatement` (lines 1160–1176), the
interface `HoleStatement` for (hole) of Section 6 (lines 1060–1077), and Lemma `spectral`
(lines 1188–1196) as `SpectralStatement` and `SpectralCompactStatement`. The theorems are in
`LTSmallExp/Comparison/Main.lean`.

Scales: `T = T₀ = g^{-.058}` and `d = d₀' = g^{.030}` (line 985), i.e. `Scales.T₀`, `Scales.d₀'`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r)

/-! ### Profiles, weights, the functions `L` and `min(v, 1/s)` -/

/-- The profile `H(y) = e^{-1/g} t² e^{-10⁵ t |y - x|}` of a site of momentum `t` at `x`
(line 1113). -/
def profile (g t : ℝ) (x y : Plane) : ℝ :=
  Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))

/-- The weight `w(z) = exp(-(g/2)|log(z/t²)|)` for `z > 0` and `w(z) = 0` otherwise
(line 1063). -/
def wgt (g t z : ℝ) : ℝ :=
  if 0 < z then Real.exp (-(g / 2) * |Real.log (z / t ^ 2)|) else 0

/-- `L(v) = e^{-v}/√(1+v)` (line 1180). -/
def Lfun (v : ℝ) : ℝ := Real.exp (-v) / Real.sqrt (1 + v)

/-- `min(v, 1/s)`, read as `v` for `s = 0`, the limit `s → 0` (line 1184). -/
def minInv (v s : ℝ) : ℝ := if s = 0 then v else min v (1 / s)

/-- `α² = 1 + τ/10` (line 1157). -/
def αsq (g : ℝ) : ℝ := 1 + Scales.τ g / 10

/-! ### The gain `G_*` (lines 1179–1186) -/

section Gain

variable {ι : Type*} [Fintype ι]

/-- `v_ij = min(p_i, p_j) |x_i - x_j|`. -/
def vdist (pl : ι → ℝ) (x : ι → Plane) (i j : ι) : ℝ := min (pl i) (pl j) * dist (x i) (x j)

/-- `s_ij = |log(p_i/p_j)|`. -/
def sgap (pl : ι → ℝ) (i j : ι) : ℝ := |Real.log (pl i / pl j)|

open Classical in
/-- The gain `G_* = Σ_{i<j, s_ij ≤ d} min(p_i,p_j)^r L(v_ij)² min(v_ij, 1/s_ij)
+ gλ Σ_i p_i^r max_{j : p_j > e^d p_i} L(v_ij)²/(1 + s_ij)` (lines 1182–1185), with zero for
empty maxima. The symmetric first sum is written as half the sum over ordered pairs `i ≠ j`. -/
def Gstar (g d lam : ℝ) (pl : ι → ℝ) (x : ι → Plane) : ℝ :=
  (1 / 2) * ∑ i, ∑ j,
      (if i ≠ j ∧ sgap pl i j ≤ d then
        min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
          minInv (vdist pl x i j) (sgap pl i j)
      else 0) +
    g * lam * ∑ i, pl i ^ r g *
      ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)

end Gain

/-! ### Configurations (lines 1111–1121) -/

/-- The data of Section 7 (lines 1111–1117 and 1060–1062): a potential `V`, sites `x_i` with
nominal momenta `t_i` and apertures `L_i`, the tie-breaking sets `A_i` on which `V - W` is
assigned to `i`, and the core sets `K_i` and inner sets `E_i` with `C_i = W 1_{K_i}`,
`D_i = W 1_{E_i}`. -/
structure Config (ι : Type*) where
  /-- The potential. -/
  V : Plane → ℝ
  /-- The centers `x_i`. -/
  x : ι → Plane
  /-- The nominal momenta `t_i`. -/
  t : ι → ℝ
  /-- The apertures `L_i`. -/
  aper : ι → ℝ
  /-- The tie-breaking sets of the assignment. -/
  assign : ι → Set Plane
  /-- The core sets. -/
  core : ι → Set Plane
  /-- The inner sets. -/
  inner : ι → Set Plane

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- `max_i H_i(y)`, zero without sites. -/
def Hmax (y : Plane) : ℝ := ⨆ i, profile g (cfg.t i) (cfg.x i) y

/-- `W = (V - max_i H_i)_+` (line 1114). -/
def W (y : Plane) : ℝ := max (cfg.V y - cfg.Hmax g y) 0

/-- The assigned tail `σ_i = (V - W) 1_{A_i}` (line 1116). -/
def tail (i : ι) : Plane → ℝ := (cfg.assign i).indicator fun y => cfg.V y - cfg.W g y

/-- The core restriction `C_i = W 1_{K_i}` (line 1117). -/
def C (i : ι) : Plane → ℝ := (cfg.core i).indicator (cfg.W g)

/-- The inner restriction `D_i = W 1_{E_i}` (line 1117). -/
def D (i : ι) : Plane → ℝ := (cfg.inner i).indicator (cfg.W g)

/-- The residual `R`, the rest of `W` (line 1117). -/
def R : Plane → ℝ := (⋃ i, cfg.core i ∪ cfg.inner i)ᶜ.indicator (cfg.W g)

/-- The well `Y_i = C_i + σ_i` (line 1119). -/
def Y (i : ι) : Plane → ℝ := cfg.C g i + cfg.tail g i

/-- The actual pole `p_i = k₁(Y_i)` (line 1119). -/
def pl (i : ι) : ℝ := pole (cfg.Y g i)

/-- The deficit `d_i = 𝒫(Y_i) - p_i^r` (line 1119). -/
def dfc (i : ι) : ℝ := price g (cfg.Y g i) - cfg.pl g i ^ r g

/-- The inner price `P_in = Σ 𝒫(D_i)` (line 1120). -/
def Pin : ℝ := ∑ i, price g (cfg.D g i)

/-- The surplus `S = 𝒫(V) - Σ 𝒫(Y_i) - P_in - 𝒫(R)` (line 1121). -/
def surplus : ℝ := price g cfg.V - ∑ i, price g (cfg.Y g i) - cfg.Pin g - price g (cfg.R g)

/-- `D_* = Σ d_i + P_in + S` (line 1121). -/
def Dstar : ℝ := ∑ i, cfg.dfc g i + cfg.Pin g + cfg.surplus g

/-- `U_i = B(x_i, K/t_i)` (line 1061). -/
def U (i : ι) : Set Plane := ball (cfg.x i) (Scales.K g / cfg.t i)

/-- `V_i = B(x_i, L_i/t_i)` (line 1061). -/
def Vd (i : ι) : Set Plane := ball (cfg.x i) (cfg.aper i / cfg.t i)

/-- `V_i⁺ = B(x_i, (L_i + 1)/t_i)` (line 1062). -/
def Vp (i : ι) : Set Plane := ball (cfg.x i) ((cfg.aper i + 1) / cfg.t i)

/-- `W_R = Σ_i 1_{V_i} w_i(R)` (line 1064). -/
def WR (y : Plane) : ℝ := ∑ i, (cfg.Vd i).indicator (fun y => wgt g (cfg.t i) (cfg.R g y)) y

/-- `ℋ = L₁ ∫ W_R R^p` (line 1064). -/
def HH : ℝ := L1 g * ∫ y, cfg.WR g y * cfg.R g y ^ p g

/-- `m'_j = ∫ D_j` (line 1151). -/
def mp (j : ι) : ℝ := mass (cfg.D g j)

/-- `Z_j = C_Z (K/L_j)² m'_j 1_{V_j}/|V_j| + 1_{L_j<T} t_j² e^{-2(1+d/4)L_j} 1_{V_j}`
(line 1153), `|V_j| = π (L_j/t_j)²`. -/
def Zj (CZ : ℝ) (j : ι) : Plane → ℝ :=
  (cfg.Vd j).indicator fun _ =>
    CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j / (Real.pi * (cfg.aper j / cfg.t j) ^ 2) +
      if cfg.aper j < Scales.T₀ g then
        cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))
      else 0

/-- `Z = Σ Z_j` (line 1153). -/
def Z (CZ : ℝ) (y : Plane) : ℝ := ∑ j, cfg.Zj g CZ j y

/-- `θ = τ + δ^{1/8} (W_R + 1_{R > 0, V^g > 2R^g})` (line 1157). -/
def θ (c₀ : ℝ) (y : Plane) : ℝ :=
  Scales.τ g + Scales.δ c₀ g ^ (1 / 8 : ℝ) *
    (cfg.WR g y + if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0)

/-- The exterior potential `X = α² R/(1 - θ) + 4Z` (line 1158). -/
def X (c₀ CZ : ℝ) (y : Plane) : ℝ :=
  αsq g * cfg.R g y / (1 - cfg.θ g c₀ y) + 4 * cfg.Z g CZ y

/-- The gain `G_*` of the configuration with `d = d₀'` and `λ = g^M` (line 1180). -/
def Gs (M : ℝ) : ℝ := Gstar g (Scales.d₀' g) (g ^ M) (cfg.pl g) cfg.x

/-- Standing assumptions on the data (lines 1111–1117): `V` is measurable, nonnegative, bounded
and compactly supported, the nominal momenta are positive, `V - W` is assigned to maximizing
labels with measurable tie breaking, and the core and inner sets are measurable and pairwise
disjoint. -/
structure Basic : Prop where
  V_meas : Measurable cfg.V
  V_nonneg : ∀ y, 0 ≤ cfg.V y
  V_bdd : BddAbove (Set.range cfg.V)
  V_compact : HasCompactSupport cfg.V
  t_pos : ∀ i, 0 < cfg.t i
  assign_meas : ∀ i, MeasurableSet (cfg.assign i)
  assign_disj : Pairwise fun i j => Disjoint (cfg.assign i) (cfg.assign j)
  assign_max : ∀ i, ∀ y ∈ cfg.assign i, ∀ j,
    profile g (cfg.t j) (cfg.x j) y ≤ profile g (cfg.t i) (cfg.x i) y
  assign_cover : ∀ y, cfg.W g y < cfg.V y → ∃ i, y ∈ cfg.assign i
  core_meas : ∀ i, MeasurableSet (cfg.core i)
  inner_meas : ∀ i, MeasurableSet (cfg.inner i)
  core_disj : Pairwise fun i j => Disjoint (cfg.core i) (cfg.core j)
  inner_disj : Pairwise fun i j => Disjoint (cfg.inner i) (cfg.inner j)
  core_inner_disj : ∀ i j, Disjoint (cfg.core i) (cfg.inner j)

/-- Hypotheses (i)–(iii) of Section 7 (lines 1124–1141) with constant `c > 0`, radius exponent
`β`, template tolerance `ν` and `δ = e^{-c₀ K}`. Balls are open. The siblings of a site are not
sites of the configuration (in Section 11 they are unselected candidates, line 2000), so they
are an arbitrary finite family of centers and momenta. When `L_i = T` the sibling distance is
required only up to `T/t_i` (line 1140). -/
structure Hyp (c β ν c₀ : ℝ) : Prop where
  /-- (i) In native units `C_i` has the template bounds with tolerance `ν`, price up to three
  and radius `e^{-β/g}`. -/
  template : ∀ i, TemplateBounds g ν β 3 (rescale (cfg.t i) (cfg.x i) (cfg.C g i))
  /-- (i) The price of `C_i` outside radius `e^{-3β/g}` (native) is at most `δ` (native). -/
  outer_price : ∀ i, priceOn g (cfg.C g i)
      {y | Real.exp (-(3 * β) / g) / cfg.t i < dist y (cfg.x i)} ≤ Scales.δ c₀ g * cfg.t i ^ r g
  /-- (i) `|log(p_i/t_i)| ≤ e^{-cJ}`. -/
  pole_close : ∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ Real.exp (-(c * Scales.J g))
  /-- (i) For `t_j ≥ t_i`, `i ≠ j`, the center `x_i` has distance `≥ K/t_j` from `x_j`. -/
  sep_center : ∀ i j, i ≠ j → cfg.t i ≤ cfg.t j → Scales.K g / cfg.t j ≤ dist (cfg.x i) (cfg.x j)
  /-- (i) For `t_j ≥ t_i`, `i ≠ j`, the support of `C_i` has distance `≥ K/t_j` from `x_j`. -/
  sep_core : ∀ i j, i ≠ j → cfg.t i ≤ cfg.t j → ∀ y, cfg.C g i y ≠ 0 →
    Scales.K g / cfg.t j ≤ dist y (cfg.x j)
  /-- (ii) `D_j` is supported in `2U_j`. -/
  inner_support : ∀ j y, cfg.D g j y ≠ 0 → dist y (cfg.x j) < 2 * Scales.K g / cfg.t j
  /-- (ii) `𝒫(D_j) ≤ e^{-cJ} t_j^r`. -/
  inner_price : ∀ j, price g (cfg.D g j) ≤ Real.exp (-(c * Scales.J g)) * cfg.t j ^ r g
  /-- (ii) `R = 0` on `U_i`. -/
  R_zero : ∀ i, ∀ y ∈ cfg.U g i, cfg.R g y = 0
  /-- (ii) On `U_i` only `D_j` with `t_j ≥ t_i` occur. -/
  inner_owner : ∀ i, ∀ y ∈ cfg.U g i, ∀ j, cfg.D g j y ≠ 0 → cfg.t i ≤ cfg.t j
  /-- (ii) Within `e^{-2β/g}/t_i` of `x_i` only `D_j` with `t_j > g^{-5} t_i` occur. -/
  inner_center : ∀ i j y, dist y (cfg.x i) < Real.exp (-(2 * β) / g) / cfg.t i →
    cfg.D g j y ≠ 0 → g ^ (-5 : ℝ) * cfg.t i < cfg.t j
  /-- (iii) `cJ ≤ L_i`. -/
  aper_ge : ∀ i, c * Scales.J g ≤ cfg.aper i
  /-- (iii) `L_i ≤ T`. -/
  aper_le : ∀ i, cfg.aper i ≤ Scales.T₀ g
  /-- (iii) `𝒫(R 1_{V_i⁺}) ≤ δ t_i^r`. -/
  R_aperture : ∀ i, priceOn g (cfg.R g) (cfg.Vp i) ≤ Scales.δ c₀ g * cfg.t i ^ r g
  /-- (iii) In `B(x_i, 2T/t_i)` the residual is bounded by a diffuse part of price
  `≤ δ t_i^r` outside the disks `B(y_s, e^{-4β/g}/τ_s)` of the siblings `(y_s, τ_s)`, with
  `cJ t_i/T ≤ τ_s ≤ e^{1/(5T)} t_i`, centers mutually separated by `cJ/t_i` and at distance
  `≥ (L_i + 10)/t_i` from `x_i` (`≥ T/t_i` if `L_i = T`). -/
  siblings : ∀ i, ∃ sib : Finset (Plane × ℝ), ∃ Rd : Plane → ℝ,
    IsPot g Rd ∧ price g Rd ≤ Scales.δ c₀ g * cfg.t i ^ r g ∧
    (∀ y, dist y (cfg.x i) < 2 * Scales.T₀ g / cfg.t i →
      (∀ s ∈ sib, Real.exp (-(4 * β) / g) / s.2 ≤ dist y s.1) → cfg.R g y ≤ Rd y) ∧
    (∀ s ∈ sib, c * Scales.J g * cfg.t i / Scales.T₀ g ≤ s.2 ∧
      s.2 ≤ Real.exp (1 / (5 * Scales.T₀ g)) * cfg.t i) ∧
    (∀ s ∈ sib, ∀ s' ∈ sib, s ≠ s' → c * Scales.J g / cfg.t i ≤ dist s.1 s'.1) ∧
    (∀ s ∈ sib, (if cfg.aper i < Scales.T₀ g then cfg.aper i + 10 else Scales.T₀ g) / cfg.t i ≤
      dist s.1 (cfg.x i))

/-- `𝔅` dominates `e^{-20} Σ_{L_i<T} t_i^r e^{-2L_i}` (lines 1141–1142). -/
def BoundaryBound (B : ℝ) : Prop :=
  Real.exp (-20) * ∑ i, (if cfg.aper i < Scales.T₀ g then
    cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ B

end Config

/-! ### The compact case (lines 1144–1149) -/

/-- The compact case: templates `C_i` with centers `x_i` in their supports and `V = Σ C_i`;
there are no profiles, tails, inner pieces or residual, and `p_i = t_i = k₁(C_i)`. -/
structure CompactConfig (ι : Type*) where
  /-- The templates. -/
  C : ι → Plane → ℝ
  /-- The centers. -/
  x : ι → Plane

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι)

/-- `V = Σ C_i`. -/
def V (y : Plane) : ℝ := ∑ i, cc.C i y

/-- `t_i = p_i = k₁(C_i)`. -/
def t (i : ι) : ℝ := pole (cc.C i)

/-- Hypotheses of the compact case (lines 1145–1148): the template bounds (price up to three,
radius `e^{-β/g}`, tolerance `ν`) in native units, centers in the supports, the separation
(pack) (line 1015) of the actual supports with `A/2` and `2J/g` in place of `A` and `J/g`, and
`V` bounded, as throughout the section (line 1111). -/
structure Hyp (g β ν : ℝ) : Prop where
  t_pos : ∀ i, 0 < cc.t i
  template : ∀ i, TemplateBounds g ν β 3 (rescale (cc.t i) (cc.x i) (cc.C i))
  center_mem : ∀ i, cc.x i ∈ tsupport (cc.C i)
  pack : ∀ i j, i ≠ j → ∀ y y', cc.C i y ≠ 0 → cc.C j y' ≠ 0 →
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y' ∧
      (2 * Scales.J g / g ≤ |Real.log (cc.t i / cc.t j)| →
        Scales.A g / 2 ≤ min (cc.t i) (cc.t j) * dist y y')
  V_bdd : BddAbove (Set.range cc.V)

end CompactConfig

/-! ### The interface (hole) of Section 6 -/

/-- The score `π_i(Y) = χ(𝒫(Y 1_{V_i⁺})/(√δ t_i^r)) L₁[∫_{V_i} w_i(Y) Y^p -
g^{-C₂} ∫_{U_i} w_i(Y) Y^p]_+` of a site `(x, t)` with aperture `a` (lines 1067–1069). -/
def holeScore (χ : ℝ → ℝ) (g c₀ C₂ t a : ℝ) (x : Plane) (Y : Plane → ℝ) : ℝ :=
  χ (priceOn g Y (ball x ((a + 1) / t)) / (Real.sqrt (Scales.δ c₀ g) * t ^ r g)) *
    (L1 g * max 0 ((∫ y in ball x (a / t), wgt g t (Y y) * Y y ^ p g) -
      g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), wgt g t (Y y) * Y y ^ p g))

/-- **(hole)** (paper, lines 1060–1077) in the tested form used for (priceX) (lines 1173–1176):
for a finite list with `max(t_i, t_j)|x_i - x_j| ≥ 1` and `cJ ≤ L_i ≤ T`, every bounded
compactly supported potential `B` and every measurable `0 ≤ Y ≤ B`,
`M_∞(B) ≤ (1 + τ²)(𝒫(B) - η(Σ π_i(Y) - g^{-C₁} 𝒟(B, Y)))`.
Taking the supremum over `Y` gives (hole) with `Π(B)`; only cutoffs equal to one on `[0, 1]`
matter here. Owned by the local-contradiction workstream (Section 6). -/
def HoleStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ χ : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, χ s = 1) ∧
    ∃ C₁ C₂ c₀s : ℝ, 0 < c₀s ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (t a : ι → ℝ) (B Y : Plane → ℝ),
        (∀ i, 0 < t i) → (∀ i j, i ≠ j → 1 ≤ max (t i) (t j) * dist (x i) (x j)) →
        (∀ i, c * Scales.J g ≤ a i ∧ a i ≤ Scales.T₀ g) →
        IsPot g B → BddAbove (Set.range B) → HasCompactSupport B →
        Measurable Y → (∀ y, 0 ≤ Y y) → (∀ y, Y y ≤ B y) →
        momentSum ⊤ g B ≤ ENNReal.ofReal ((1 + Scales.τ g ^ 2) *
          (price g B - Scales.η c₀ g *
            (∑ i, holeScore χ g c₀ C₂ (t i) (a i) (x i) Y - g ^ (-C₁) * priceDist g B Y)))

/-! ### The exterior estimates (lines 1160–1176) -/

/-- **(zcost)** (paper, line 1162): `𝒫(4Z) ≤ C (K/J)^{2p} P_in + o(g^m) 𝔅` for every fixed `m`,
with `C` depending on `c` and `C_Z`. -/
def ZCostStatement : Prop := ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ → ∃ C : ℝ, 0 < C ∧
    ∀ β ν c₀ : ℝ, 0 < c₀ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        price g (fun y => 4 * cfg.Z g CZ y) ≤
          C * (Scales.K g / Scales.J g) ^ (2 * p g) * cfg.Pin g + ε * g ^ m * B

/-- **(distX)** (paper, line 1163): `𝒟(X, R) ≤ Cτ 𝒫(R) + 2𝒫(4Z) + C δ^{1/8} (S + ℋ)`, with an
absolute `C`. -/
def DistXStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι),
      cfg.Basic g → cfg.Hyp g c β ν c₀ →
      priceDist g (cfg.X g c₀ CZ) (cfg.R g) ≤
        C * Scales.τ g * price g (cfg.R g) + 2 * price g (fun y => 4 * cfg.Z g CZ y) +
          C * Scales.δ c₀ g ^ (1 / 8 : ℝ) * (cfg.surplus g + cfg.HH g)

/-- **(priceX)** (paper, line 1164): `M_∞(X) ≤ (1 + Cτ) 𝒫(R) + 3𝒫(4Z) + C δ^{1/8} S - η ℋ/4`,
with an absolute `C`, stated in `[0, ∞]` (in particular `M_∞(X) < ∞`). -/
def PriceXStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c →
    ∃ c₀s : ℝ, 0 < c₀s ∧ ∀ β ν c₀ CZ : ℝ, 0 < c₀ → c₀ ≤ c₀s → 0 ≤ CZ →
      ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι),
        cfg.Basic g → cfg.Hyp g c β ν c₀ →
        momentSum ⊤ g (cfg.X g c₀ CZ) + ENNReal.ofReal (Scales.η c₀ g * cfg.HH g / 4) ≤
          ENNReal.ofReal ((1 + C * Scales.τ g) * price g (cfg.R g) +
            3 * price g (fun y => 4 * cfg.Z g CZ y) +
            C * Scales.δ c₀ g ^ (1 / 8 : ℝ) * cfg.surplus g)

/-! ### Lemma `spectral` (lines 1188–1196) -/

/-- **Lemma `spectral`**, inequality (target) (paper, lines 1188–1193): for the hypothesis
constant `c`, sufficiently small `β`, sufficiently small tolerance `ν`, sufficiently large `C_Z`
and `M`, and sufficiently small `c₀`, there are `c', C > 0` such that for every `ε > 0` and all
small `g`,
`M_∞(V) ≤ Σ p_i^r + M_∞(X) + D_*/4 + εηℋ + ετ𝒫(R) - c' r G_* + C r (T/J)² 𝔅`,
stated in `[0, ∞]` without subtraction. -/
def SpectralStatement : Prop := ∀ c : ℝ, 0 < c → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ CZ₀ : ℝ, ∀ CZ : ℝ, CZ₀ ≤ CZ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∃ c₀s : ℝ, 0 < c₀s ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s →
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        momentSum ⊤ g cfg.V + ENNReal.ofReal (c' * r g * cfg.Gs g M) ≤
          ENNReal.ofReal (∑ i, cfg.pl g i ^ r g + cfg.Dstar g / 4 +
              ε * Scales.η c₀ g * cfg.HH g + ε * Scales.τ g * price g (cfg.R g) +
              C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B) +
            momentSum ⊤ g (cfg.X g c₀ CZ)

/-- **Lemma `spectral`, compact case** (paper, line 1193): `M_∞(Σ C_i) ≤ Σ t_i^r - c' r G_*`
with `p_i = t_i`, stated in `[0, ∞]`. -/
def SpectralCompactStatement : Prop := ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
        momentSum ⊤ g cc.V +
            ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cc.t cc.x) ≤
          ENNReal.ofReal (∑ i, cc.t i ^ r g)

end LTSmallExp.Comparison
