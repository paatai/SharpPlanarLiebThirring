import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# Section 9: definitions for the hypotheses of the band data

The groups of fields of `RealFormData.Hyp` (with `RealFormData.hyp_of_fields`), the site vectors
(`Config.siteVecs_exist`), the band quantities `zmk`, `eSum`, `offTerm`, the columns `bqCol` of
`c ↦ B_q U` and the statements `SiteVecUniformStatement`, `FastFStatement`, `FDiagStatement`,
`CubesStatement`, `CubesBqStatement`, `OffsumStatement`, `CouplingStatement` of
`Reduction/BandDataHyp.lean`, which proves them; for compact configurations the pole fields, the
energies `e_i` and `G` of (offsum) (`CompactConfig.poleField`, `CompactConfig.eSelf`,
`CompactConfig.offG`) and the compact forms `CompactFastFStatement`, `CompactFDiagStatement`,
`CompactCubesStatement`, `CompactCubesBqStatement`, `CompactOffsumStatement`,
`CompactCouplingStatement` (line 1712: `D' = 0`, `p_i = t_i`).
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 negCount formIndex rescale besselK0 besselK1)
open LTFixedRank.Exps (r)

/-! ### The fields of `RealFormData.Hyp` in groups -/

namespace RealFormData

variable {N : ℕ} (D : RealFormData N)

/-- The scale, geometry and potential fields of `RealFormData.Hyp` (lines 1560–1606). -/
structure BasicFields : Prop where
  g_pos : 0 < D.g
  g_le : D.g ≤ 1
  d_pos : 0 < D.d
  d_le : D.d ≤ 1
  T_ge : 10 / D.d ≤ D.T
  K_ge : 1 ≤ D.K
  α_ge : 1 ≤ D.α
  α_le : D.α ≤ 2
  sep : Pairwise fun i j => D.K / 2 ≤ dist (D.x i) (D.x j)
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

/-- The analytic fields of `RealFormData.Hyp` (lines 1560–1563). -/
structure AnalyticFields : Prop where
  Q_holo : DifferentiableOn ℂ D.Q (bandRect D.d)
  J₀_holo : DifferentiableOn ℂ D.J₀ (bandRect D.d)
  Q_symm : ∀ z ∈ bandRect D.d, (D.Q z)ᵀ = D.Q z
  J₀_symm : ∀ z ∈ bandRect D.d, (D.J₀ z)ᵀ = D.J₀ z
  Q_conj : ∀ z ∈ bandRect D.d, D.Q (starRingEnd ℂ z) = (D.Q z)ᴴ
  J₀_conj : ∀ z ∈ bandRect D.d, D.J₀ (starRingEnd ℂ z) = (D.J₀ z)ᴴ
  Q_diag : ∀ z i, D.Q z i i = 0
  src_holo : ∀ i, DifferentiableOn ℂ (D.src i) (bandRect D.d)
  src_conj : ∀ i, ∀ z ∈ bandRect D.d, D.src i (starRingEnd ℂ z) = conjL2 (D.src i z)

/-- The field bounds of `RealFormData.Hyp` with the constant `Cu` (lines 1577–1578,
1594–1600). -/
structure DecayFields (Cu : ℝ) : Prop where
  Cu_pos : 0 < Cu
  decay : ∀ i, ∀ z ∈ bandRect D.d, ∀ n : Fin 2 → ℤ, 5 ≤ infDist (D.x i) (unitSquare n) →
    (∀ᵐ y, y ∈ unitSquare n → ‖(D.field i z : Plane → ℂ) y‖ ≤
      Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n))) ∧
    ∫ y in unitSquare n, ∑ j : Fin 2,
        ‖(freeGradC j (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖ ^ 2 ≤
      (Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n))) ^ 2
  src_small : ∀ i, ∀ z ∈ bandRect D.d, ∀ᵐ y, (∀ j, D.K / 8 ≤ dist y (D.x j)) →
    (∃ n ∈ D.farBad, infDist y (unitSquare n) < 3) →
    ‖(D.src i z : Plane → ℂ) y‖ ≤ Cu * Lfun (bandRho z * dist y (D.x i))

/-- `RealFormData.Hyp` from its groups of fields and (realform). -/
theorem hyp_of_fields {Cu : ℝ} (h₁ : D.BasicFields) (h₂ : D.AnalyticFields)
    (h₃ : D.DecayFields Cu)
    (h₄ : ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      negCount D.V (Real.exp x) ≤ D.nFast + formIndex (Ici 0) (D.realForm Finset.univ x)) :
    D.Hyp Cu :=
  ⟨h₁.g_pos, h₁.g_le, h₁.d_pos, h₁.d_le, h₁.T_ge, h₁.K_ge, h₁.α_ge, h₁.α_le, h₃.Cu_pos, h₁.sep,
    h₁.R_zero, h₁.R_meas, h₁.R_nonneg, h₁.R_bdd, h₁.R_compact, h₁.Z_meas, h₁.Z_nonneg, h₁.Z_bdd,
    h₁.Z_compact, h₁.θ_meas, h₁.θ_nonneg, h₁.θ_le, h₂.Q_holo, h₂.J₀_holo, h₂.Q_symm, h₂.J₀_symm,
    h₂.Q_conj, h₂.J₀_conj, h₂.Q_diag, h₂.src_holo, h₂.src_conj, h₃.decay, h₃.src_small, h₄⟩

end RealFormData

/-! ### Site vectors -/

/-- A site vector restricted to a smaller radius. -/
def SiteVector.restrict {g : ℝ} {Y : Plane → ℝ} {ρ c C : ℝ} (sv : SiteVector g Y ρ c C)
    {ρ' : ℝ} (h : ρ' ≤ ρ) : SiteVector g Y ρ' c C where
  ξ := sv.ξ
  measurable := sv.measurable
  holo y := (sv.holo y).mono (ball_subset_ball h)
  bound z hz := sv.bound z (ball_subset_ball h hz)
  deriv_bound z hz := sv.deriv_bound z (ball_subset_ball (by linarith) hz)
  conj_eq z hz := sv.conj_eq z (ball_subset_ball h hz)
  form_self z hz := sv.form_self z (ball_subset_ball h hz)
  form_neutral z hz := sv.form_neutral z (ball_subset_ball h hz)
  mean_close z hz := sv.mean_close z (ball_subset_ball (by linarith) hz)
  deriv_small z hz := sv.deriv_small z (ball_subset_ball (by linarith) hz)
  nonneg_pole := sv.nonneg_pole

/-- **Site vectors for the native wells** (lines 1222–1237): with an absolute radius `ρ ≤ 1` and
constants `c_ξ, C_ξ` depending on `β`, every native well of a configuration has a site vector,
for `ν` small and `g` small (`exists_siteVector`, `Config.siteHyp`, `SiteHyp.rescale_self`). -/
theorem Config.siteVecs_exist : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ β : ℝ, 0 < β →
    ∃ cξ Cξ ν₀ : ℝ, 0 < cξ ∧ 0 < Cξ ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ c c₀ : ℝ, 0 < c → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ κc : BandConsts, κc.ρ = ρ → κc.cξ = cξ → κc.Cξ = Cξ → cfg.SiteVecs g κc := by
  obtain ⟨ρ, hρ, h⟩ := exists_siteVector
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun β hβ => ?_⟩
  obtain ⟨cξ, Cξ, ν₀, hcξ, hCξ, hν₀, h'⟩ := h β hβ
  refine ⟨cξ, Cξ, ν₀, hcξ, hCξ, hν₀, fun ν hν hνν c c₀ hc => ?_⟩
  filter_upwards [h' ν hν hνν, Config.siteHyp c β ν c₀ hc] with g hsv hsh
  intro ι _ cfg hb hh κc hρc hcc hCc i
  obtain ⟨sv⟩ := hsv 1 0 _ _ (hsh ι cfg hb hh i).rescale_self
  rw [hρc, hcc, hCc]
  exact ⟨sv.restrict (min_le_left _ _)⟩

/-- **Site vectors with a `β`-uniform bound** (line 1234: "both `ξ_i` and its derivative are
uniformly bounded pointwise"): `ρ` and the bound `C_ξ` do not depend on `β ≤ 1`. This is the
form of `exists_siteVector` the final summation needs, since the coefficient `C_I` of
`diag(I_i)` grows with `C_ξ` and the inner cost `C_I(g log²(1/g) + β²)` must be small for `β`
small (lines 1864–1865, 1881). -/
def SiteVecUniformStatement : Prop :=
  ∃ ρ Cξ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < Cξ ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ cξ ν₀ : ℝ, 0 < cξ ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ c c₀ : ℝ, 0 < c → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ κc : BandConsts, κc.ρ = ρ → κc.cξ = cξ → κc.Cξ = Cξ → cfg.SiteVecs g κc

/-! ### Analytic estimates in the consumed form -/

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The mark `z_k = log a_k` of the index `k`. -/
def zmk (k : Fin S.nAct) : ℝ := Real.log (S.a (S.site k))

/-- `Σ_{i active} e_{iℓ}`. -/
def eSum (κc : BandConsts) : ℝ := ∑ i ∈ S.active, S.eBand κc i

/-- The band term of (offsum): `sup_z(‖Q‖³_{𝔖₃} + ‖NᵀN‖^{3/2}_{𝔖_{3/2}} +
‖PᵀP‖^{3/2}_{𝔖_{3/2}}) + Σ_{active} |(NᵀN)_ii(z_i)| + Σ_{active, |z_i| ≤ 11d/20} |(PᵀP)_ii(z_i)|`
over the band rectangle (line 1715; `‖NᵀN‖^{3/2}_{3/2} ≤ ‖N‖³_{𝔖₃}`,
`‖PᵀP‖^{3/2}_{3/2} ≤ ‖P‖³_{𝔖₃}`, `(NᵀN)_ii = N_i^♯ N_i`, `(PᵀP)_ii = P_i^♯ P_i`). The diagonal
of `(C/d)PᵀP` at the marks and its `𝔖_{3/2}` norm enter the trace remainder of the band
(lines 1857–1860), at the marks where the weight `w(z_i)` is nonzero (line 1789); at the other
active marks `(PᵀP)_ii(z_i)` can be as large as `L(v)²` without any gain in `d K`. -/
def offTerm (κc : BandConsts) : ℝ≥0∞ :=
  (⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow 3 (S.Qm κc z) +
    schattenPow (3 / 2) (S.NtN κc z) + schattenPow (3 / 2) (S.PtP κc z))) +
  ∑ k, (ENNReal.ofReal ‖S.NtN κc (S.zmk k) k k‖ +
    if |S.zmk k| ≤ 11 / 20 * Scales.d₀' S.g then ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖ else 0)

/-- `√q(u_i − v_i) = (1 + √q G₁ √q)⁻¹ √q u_i(z)` for the minimizer `v_i = G_{1,q}(q u_i(z))` of
`E_{1,q}(u_i(z))`, with the retained fast weight `q` in band units (lines 1356–1358, 1376). -/
def bqRes (κc : BandConsts) (i : ι) (z : ℂ) : L2C :=
  Ring.inverse (1 + bsOpC S.qb 1) (sqrtMulC S.qb (S.actField κc i z))

/-- The minimizer `v_i = G_{1,q}(q u_i(z)) = G₁(q(u_i − v_i))` (line 1358). -/
def bqMin (κc : BandConsts) (i : ι) (z : ℂ) : L2C :=
  freeResC 1 (sqrtMulC S.qb (S.bqRes κc i z))

/-- The column `B_q u_k(z) = (v, ∂₀v, ∂₁v, √q(u − v))` of the map `c ↦ B_q U` at `k = 1`
(line 1377), `u = u_k(z)`, `v = G_{1,q}(qu)`: its squared norm is
`‖v‖²_{H¹} + ‖√q(u − v)‖² = E_{1,q}(u)`, and its Gram matrix is
`⟪√q u_k(z), (1 + √q G₁ √q)⁻¹ √q u_l(z)⟫`. -/
def bqCol (κc : BandConsts) (k : Fin S.nAct) (z : ℂ) : PiLp 2 (fun _ : Fin 4 => L2C) :=
  WithLp.toLp 2 ![S.bqMin κc (S.site k) z,
    freeGradC 0 1 (sqrtMulC S.qb (S.bqRes κc (S.site k) z)),
    freeGradC 1 1 (sqrtMulC S.qb (S.bqRes κc (S.site k) z)), S.bqRes κc (S.site k) z]

end BandSites

/-- **(fastF), norms** (lines 1576–1590): `‖F‖ ≤ Cg^{−C}λ` and
`‖F‖^{3/2}_{𝔖_{3/2}} ≤ Cg^{−C}λ^{3/2} Σ e_{iℓ}` on the band rectangle (the polarization of
`E_{k,q}` is that of `E_{1,q}` plus a bounded perturbation, and (cubes) for `c ↦ B_q U`). -/
def FastFStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν c₀ CZ M : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ → 1 ≤ M →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ, ∀ z ∈ bandRect (Scales.d₀' g),
        specNorm ((cfg.bandSites g c₀ CZ β n).Fm (g ^ M) κc z) ≤ C * g ^ (-C) * g ^ M ∧
        schattenPow (3 / 2) ((cfg.bandSites g c₀ CZ β n).Fm (g ^ M) κc z) ≤
          C * g ^ (-C) * (g ^ M) ^ (3 / 2 : ℝ) * (cfg.bandSites g c₀ CZ β n).eSum κc

/-- **(fastF), the diagonal** (lines 1583, 1591–1593): `F_ii(z_i) ≥ cλe_{iℓ} − Cλb_i`,
`b_i = Σ_{Q₀ ⊂ ℬ₀} L(a_i dist(x_i, Q₀))²` (test `E_1(u_i^*)` with the minimizer for `E_{a_i,q}`
replaced by `u_i^*` within eleven of `ℬ₀`), for the marks in the support of the band weight. -/
def FDiagStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ ν c₀ CZ M : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    1 ≤ M → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ (n : ℤ) (k : Fin (cfg.bandSites g c₀ CZ β n).nAct),
        |(cfg.bandSites g c₀ CZ β n).zmk k| ≤ 11 / 20 * Scales.d₀' g →
        c₁ * g ^ M * (cfg.bandSites g c₀ CZ β n).eBand κc ((cfg.bandSites g c₀ CZ β n).site k) -
            C * g ^ M * (cfg.bandExt g c₀ CZ n).bSum (fun j => cfg.pl g j.1 / bandMom g n)
              ((cfg.bandSites g c₀ CZ β n).enum k) ≤
          ((cfg.bandSites g c₀ CZ β n).Fm (g ^ M) κc ((cfg.bandSites g c₀ CZ β n).zmk k) k k).re

/-- **(cubes) for `𝒰`** (lines 1374–1384), for the Gram matrix `𝒰ᵀ𝒰` of `J₀`:
`‖𝒰ᵀ𝒰‖ ≤ Cg^{−C}`, `‖𝒰ᵀ𝒰‖^{3/2}_{𝔖_{3/2}} ≤ ‖𝒰‖³_{𝔖₃} ≤ Cg^{−C} Σ e_{iℓ}` on the band rectangle,
and `|(𝒰ᵀ𝒰)_ii(z_i)| = ‖𝒰_i(z_i)‖² ≤ Cg^{−C} e_{iℓ}`. -/
def CubesStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ,
        (∀ z ∈ bandRect (Scales.d₀' g),
          specNorm ((cfg.bandSites g c₀ CZ β n).UtU κc z) ≤ C * g ^ (-C) ∧
          schattenPow (3 / 2) ((cfg.bandSites g c₀ CZ β n).UtU κc z) ≤
            C * g ^ (-C) * (cfg.bandSites g c₀ CZ β n).eSum κc) ∧
        ∀ k : Fin (cfg.bandSites g c₀ CZ β n).nAct,
          ‖(cfg.bandSites g c₀ CZ β n).UtU κc ((cfg.bandSites g c₀ CZ β n).zmk k) k k‖ ≤
            C * g ^ (-C) *
              (cfg.bandSites g c₀ CZ β n).eBand κc ((cfg.bandSites g c₀ CZ β n).site k)

/-- **(cubes) for `c ↦ B_q U`** (lines 1376–1416), the form consumed by (fastF): the map
`ℒ : c ↦ B_q U`, `U = Σ c_k u_k(z)`, with the columns `BandSites.bqCol` (Gram matrix
`⟪√q u_k, (1 + √q G₁ √q)⁻¹ √q u_l⟫`, the polarization of `E_{1,q}`), has `‖ℒ‖ ≤ Cg^{−C}` and
`‖ℒ‖³_{𝔖₃} ≤ Cg^{−C} Σ e_{iℓ}` on the band rectangle. -/
def CubesBqStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ, ∀ z ∈ bandRect (Scales.d₀' g),
        famSingularValue ℂ (fun k => (cfg.bandSites g c₀ CZ β n).bqCol κc k z) 0 ≤
          C * g ^ (-C) ∧
        famSchattenPow ℂ 3 (fun k => (cfg.bandSites g c₀ CZ β n).bqCol κc k z) ≤
          C * g ^ (-C) * (cfg.bandSites g c₀ CZ β n).eSum κc

/-- **(offsum)** (lines 1707–1775), with the band matrices of `J₀`:
`Σ_ℓ κ^r offTerm ≤ ε_d(G + D')`, `ε_d = e^{−cdK}`, `G = Config.offG`, `D' = Config.Dprime`. -/
def OffsumStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            (cfg.bandSites g c₀ CZ β n).offTerm κc ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) *
            (cfg.offG g κc + cfg.Dprime g))

/-- **The coupling of a pair** (lines 1716–1725, 1866–1870): `Q_ij` of the band `n` at `x` is
the value at the physical log-momentum `dn + x` of one real function `Q_ij(y)` of the pair (the
site vectors are transported from native units), symmetric in `i, j`; and on the segment between
the log-poles of a pair with `s_ij ≤ 4d`,
`Q_ij = (1 + O(e^{−c/g}))K₀(e^y D_ij)`, `Q_ij' = −(1 + O(e^{−c/g}))e^y D_ij K₁(e^y D_ij)`,
`D_ij = |x_i − x_j|`: the hypotheses of `pairSaving_perturbed_min` with `ε = e^{−c/g}`. -/
def CouplingStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∃ Qp Qp' : ι → ι → ℝ → ℝ,
        (∀ (n : ℤ) (k l : Fin (cfg.bandSites g c₀ CZ β n).nAct), k ≠ l → ∀ x : ℝ,
          |x| < 7 / 10 * Scales.d₀' g →
          (cfg.bandSites g c₀ CZ β n).Qm κc x k l =
            (Qp ((cfg.bandSites g c₀ CZ β n).site k) ((cfg.bandSites g c₀ CZ β n).site l)
              (Scales.d₀' g * n + x) : ℂ)) ∧
        (∀ i j y, Qp i j y = Qp j i y) ∧
        ∀ i j, i ≠ j → sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g →
          ∀ y ∈ uIcc (Real.log (cfg.pl g i)) (Real.log (cfg.pl g j)),
            HasDerivAt (Qp i j) (Qp' i j y) y ∧
            |Qp i j y - besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j))| ≤
              Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j)) ∧
            |Qp' i j y + Real.exp y * dist (cfg.x i) (cfg.x j) *
                besselK1 (Real.exp y * dist (cfg.x i) (cfg.x j))| ≤
              Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j)) +
                Real.exp y * dist (cfg.x i) (cfg.x j) *
                  besselK1 (Real.exp y * dist (cfg.x i) (cfg.x j)))

/-! ### Compact configurations -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) (g : ℝ)

/-- Site vectors with the constants of `κc` exist for all native wells (no tails). -/
def SiteVecs (κc : BandConsts) : Prop :=
  ∀ i, Nonempty (SiteVector g (nativeWell (cc.t i) (cc.x i) (cc.C i) 0) κc.ρ κc.cξ κc.Cξ)

/-- The pole field `u_i^*` of the site `i` in physical units (no tails; lines 1247, 1361–1363),
the pole field of the sites of every band (`BandSites.poleField` of `CompactConfig.bandSites`). -/
def poleField (κc : BandConsts) (i : ι) : Plane → ℝ :=
  sitePoleField g κc.ρ κc.cξ κc.Cξ (cc.t i) (cc.x i) (cc.C i) 0

/-- `e_i = E_{t_i}(u_i^*)` against the cores of the sites with `t_j > e^{4d} t_i` (lines
1362–1363, `p_i = t_i`). -/
def eSelf (κc : BandConsts) (i : ι) : ℝ :=
  respEnergy (cc.t i) (fastWeight g cc.C (selfFastSet (Scales.d₀' g) cc.t i))
    (cc.poleField g κc i)

open Classical in
/-- `G = Σ_i t_i^r e_i + Σ_{i<j, s_ij ≤ 4d} min(t_i, t_j)^r L(v_ij)²` of (offsum) for a compact
configuration (lines 1711–1712); the symmetric sum is half the sum over ordered pairs. -/
def offG (κc : BandConsts) : ℝ :=
  ∑ i, cc.t i ^ r g * cc.eSelf g κc i +
    (1 / 2) * ∑ i, ∑ j, if i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g then
      min (cc.t i) (cc.t j) ^ r g * Lfun (vdist cc.t cc.x i j) ^ 2 else 0

end CompactConfig

/-- **(fastF), norms, compact case** (lines 1576–1590, 1712): `FastFStatement` for the bands of
a compact configuration. -/
def CompactFastFStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν M : ℝ, 0 < ν → ν ≤ 1 / 2 → 1 ≤ M →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ n : ℤ, ∀ z ∈ bandRect (Scales.d₀' g),
        specNorm ((cc.bandSites g n).Fm (g ^ M) κc z) ≤ C * g ^ (-C) * g ^ M ∧
        schattenPow (3 / 2) ((cc.bandSites g n).Fm (g ^ M) κc z) ≤
          C * g ^ (-C) * (g ^ M) ^ (3 / 2 : ℝ) * (cc.bandSites g n).eSum κc

/-- **(fastF), the diagonal, compact case** (lines 1583, 1591–1593, 1712): `FDiagStatement` for
the bands of a compact configuration. -/
def CompactFDiagStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ ν M : ℝ, 0 < ν → ν ≤ 1 / 2 → 1 ≤ M →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ (n : ℤ) (k : Fin (cc.bandSites g n).nAct),
        |(cc.bandSites g n).zmk k| ≤ 11 / 20 * Scales.d₀' g →
        c₁ * g ^ M * (cc.bandSites g n).eBand κc ((cc.bandSites g n).site k) -
            C * g ^ M * (cc.bandExt g n).bSum (fun j => cc.t j.1 / bandMom g n)
              ((cc.bandSites g n).enum k) ≤
          ((cc.bandSites g n).Fm (g ^ M) κc ((cc.bandSites g n).zmk k) k k).re

/-- **(cubes) for `𝒰`, compact case** (lines 1374–1384, 1712): `CubesStatement` for the bands of
a compact configuration. -/
def CompactCubesStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ n : ℤ,
        (∀ z ∈ bandRect (Scales.d₀' g),
          specNorm ((cc.bandSites g n).UtU κc z) ≤ C * g ^ (-C) ∧
          schattenPow (3 / 2) ((cc.bandSites g n).UtU κc z) ≤
            C * g ^ (-C) * (cc.bandSites g n).eSum κc) ∧
        ∀ k : Fin (cc.bandSites g n).nAct,
          ‖(cc.bandSites g n).UtU κc ((cc.bandSites g n).zmk k) k k‖ ≤
            C * g ^ (-C) * (cc.bandSites g n).eBand κc ((cc.bandSites g n).site k)

/-- **(cubes) for `c ↦ B_q U`, compact case** (lines 1376–1416, 1712): `CubesBqStatement` for the
bands of a compact configuration, the form consumed by the compact (fastF). -/
def CompactCubesBqStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ n : ℤ, ∀ z ∈ bandRect (Scales.d₀' g),
        famSingularValue ℂ (fun k => (cc.bandSites g n).bqCol κc k z) 0 ≤ C * g ^ (-C) ∧
        famSchattenPow ℂ 3 (fun k => (cc.bandSites g n).bqCol κc k z) ≤
          C * g ^ (-C) * (cc.bandSites g n).eSum κc

/-- **(offsum), compact case** (lines 1707–1775, 1712): `Σ_ℓ κ^r offTerm ≤ ε_d G`,
`ε_d = e^{−cdK}`, `G = CompactConfig.offG` and `D' = 0`. -/
def CompactOffsumStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            (cc.bandSites g n).offTerm κc ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) * cc.offG g κc)

/-- **The coupling of a pair, compact case** (lines 1716–1725, 1866–1870, 1712):
`CouplingStatement` for the bands of a compact configuration, with `p_i = t_i`. -/
def CompactCouplingStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∃ Qp Qp' : ι → ι → ℝ → ℝ,
        (∀ (n : ℤ) (k l : Fin (cc.bandSites g n).nAct), k ≠ l → ∀ x : ℝ,
          |x| < 7 / 10 * Scales.d₀' g →
          (cc.bandSites g n).Qm κc x k l =
            (Qp ((cc.bandSites g n).site k) ((cc.bandSites g n).site l)
              (Scales.d₀' g * n + x) : ℂ)) ∧
        (∀ i j y, Qp i j y = Qp j i y) ∧
        ∀ i j, i ≠ j → sgap cc.t i j ≤ 4 * Scales.d₀' g →
          ∀ y ∈ uIcc (Real.log (cc.t i)) (Real.log (cc.t j)),
            HasDerivAt (Qp i j) (Qp' i j y) y ∧
            |Qp i j y - besselK0 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) ∧
            |Qp' i j y + Real.exp y * dist (cc.x i) (cc.x j) *
                besselK1 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) +
                Real.exp y * dist (cc.x i) (cc.x j) *
                  besselK1 (Real.exp y * dist (cc.x i) (cc.x j)))

end LTSmallExp.Comparison
