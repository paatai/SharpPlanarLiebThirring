import LTSmallExp.Comparison.Fields.Affine
import LTSmallExp.Comparison.Fields.Band

/-!
# Definitions and statements for the simultaneous estimates (paper, Section 8, lines 1250–1270)

The definitions and the statements of (variance) and (tails); see
`LTSmallExp/Comparison/Fields/Variance.lean` for the overview and the formal readings.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank AffineApprox

/-! ### Unions of disks and core means -/

/-- The union `⋃_{j ∈ s} B(x_j, L/a_j)` of the disks of native radius `L` about the sites of `s`
(paper, lines 1253–1255): the fast unit disks for `L = 1`, `Ω_l` for `L = 10(l + 2)`, and `Ω_*`
for the sites with `a_j > 100K` and `L = 30K`. -/
def siteDisks {ι : Type*} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (L : ℝ) : Set Plane :=
  ⋃ j ∈ s, ball (x j) (L / a j)

theorem isOpen_siteDisks {ι : Type*} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (L : ℝ) :
    IsOpen (siteDisks s x a L) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem measurableSet_siteDisks {ι : Type*} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ)
    (L : ℝ) : MeasurableSet (siteDisks s x a L) :=
  (isOpen_siteDisks s x a L).measurableSet

theorem siteDisks_mono {ι : Type*} (s : Finset ι) (x : ι → Plane) {a : ι → ℝ}
    (ha : ∀ j ∈ s, 0 < a j) {L L' : ℝ} (hL : L ≤ L') :
    siteDisks s x a L ⊆ siteDisks s x a L' :=
  biUnion_mono subset_rfl fun j hj =>
    ball_subset_ball (div_le_div_of_nonneg_right hL (ha j hj).le)

/-- The core mean `A_j w = ∫ w dμ_j⁰` of an `H¹` field against the core density `ρ = μ_j⁰`
(paper, line 1251). -/
def coreMean (ρ : Plane → ℝ) (w : H1) : ℝ := ∫ y, toL2 w y * ρ y

/-! ### Families of fast sites -/

/-- The hypotheses on a finite family `s` of fast sites used for (variance) and (tails) (paper,
lines 1250–1252 and 1206–1207), in native units: momenta `a_j > 0`; centers with
`max(a_i, a_j)|x_i − x_j| ≥ 2`; core densities `ρ_j = μ_j⁰` which are probability densities
supported within `e^{-β/g}/a_j` of `x_j` (the paper's `b' = β`, line 1252) and satisfy the native
`L^p` bound `‖ρ_j‖_p ≤ C₁ a_j^{2/Q}` ((B1), `eLpNorm_dens_le`). -/
structure FastSites {ι : Type*} (s : Finset ι) (g β C₁ : ℝ) (x : ι → Plane) (a : ι → ℝ)
    (ρ : ι → Plane → ℝ) : Prop where
  a_pos : ∀ j ∈ s, 0 < a j
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ max (a i) (a j) * dist (x i) (x j)
  meas : ∀ j ∈ s, Measurable (ρ j)
  nonneg : ∀ j ∈ s, ∀ y, 0 ≤ ρ j y
  integral_eq_one : ∀ j ∈ s, ∫ y, ρ j y = 1
  support_subset : ∀ j ∈ s, support (ρ j) ⊆ closedBall (x j) (Real.exp (-(β / g)) / a j)
  eLpNorm_le : ∀ j ∈ s, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
    ENNReal.ofReal (C₁ * a j ^ (2 / Exps.Q g))

/-- **(variance)** for a family of fast sites (paper, lines 1250–1261 and 1266–1270). For every
`β > 0`, `C₁ ≥ 0` and `ε' > 0` there are `ν₀ > 0` and `c > 0` such that for small `g`, every
`ν ≤ ν₀`, every family of fast sites with neutral variances `g Var_{ρ_j} φ ≤ ν ‖∇φ‖²`, every
`k > 0` and all `u, v ∈ H¹` with `(−Δ + k²)u = s` weakly on the fast unit disks `U`,
`g Σ_j Var_{ρ_j}(u − v) ≤ ε'(‖∇v‖² + k⁻² ∫_U s²) + e^{-c/g}(‖∇u‖²_{L²(Ω₀)} + Σ_j |A_j(u − v)|²)`.
-/
def VarianceSitesStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ ε : ℝ, 0 < ε →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν : ℝ, ν ≤ ν₀ →
      ∀ {ι : Type} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (ρ : ι → Plane → ℝ),
        FastSites s g β C₁ x a ρ →
        (∀ j ∈ s, ∀ φ ∈ testFunctions, g * coreVar (ρ j) φ ≤ ν * ∫ y, ‖fderiv ℝ φ y‖ ^ 2) →
        ∀ k : ℝ, 0 < k → ∀ src : Plane → ℝ, Measurable src →
        IntegrableOn (fun y => src y ^ 2) (siteDisks s x a 1) →
        ∀ u v : H1, (∀ φ : testFunctions, tsupport (φ : Plane → ℝ) ⊆ siteDisks s x a 1 →
            innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) →
          g * ∑ j ∈ s, coreVar (ρ j) (toL2 (u - v)) ≤
            ε * (‖grad v‖ ^ 2 + (∫ y in siteDisks s x a 1, src y ^ 2) / k ^ 2) +
              Real.exp (-(c / g)) *
                ((∫ y in siteDisks s x a 20, ‖(grad u : Plane → Plane) y‖ ^ 2) +
                  ∑ j ∈ s, coreMean (ρ j) (u - v) ^ 2)

/-- **(tails)** for a family of fast sites (paper, lines 1250–1256 and 1262–1264). For every
`β > 0` and `C₁ ≥ 0` there is `c > 0` such that for small `g`, every family of fast sites with
tails `0 ≤ σ_j ≤ 4 e^{-1/g} a_j² e^{-10⁴ a_j |y - x_j|}` and every `w ∈ H¹`,
`Σ_j ∫ σ_j w² ≤ e^{-c/g}(Σ_j |A_j w|² + Σ_{l ≥ 0} e^{-9000 l} ‖∇w‖²_{L²(Ω_l)})`. -/
def TailsSitesStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ C₁ : ℝ, 0 ≤ C₁ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ {ι : Type} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (ρ σ : ι → Plane → ℝ),
      FastSites s g β C₁ x a ρ → (∀ j ∈ s, Measurable (σ j)) → (∀ j ∈ s, ∀ y, 0 ≤ σ j y) →
      (∀ j ∈ s, ∀ y, σ j y ≤
        4 * Real.exp (-(1 / g)) * a j ^ 2 * Real.exp (-(10 ^ 4 * a j * dist y (x j)))) →
      ∀ w : H1, ∑ j ∈ s, ∫ y, σ j y * toL2 w y ^ 2 ≤
        Real.exp (-(c / g)) * (∑ j ∈ s, coreMean (ρ j) w ^ 2 +
          ∑' l : ℕ, Real.exp (-(9000 * l)) *
            ∫ y in siteDisks s x a (10 * (l + 2)), ‖(grad w : Plane → Plane) y‖ ^ 2)

/-! ### The fast sites of a band of a configuration -/

/-- The error `𝒯 = Σ_{i active} |c_i|² ∫_{Ω₀} e^{-80κ|y - x_i|} κ² dy` of (variance) for the
band `κ` (paper, lines 1267–1269, in physical units; `κ = 1` gives the band units of the
paper). -/
def Config.sourceErr {ι : Type*} [Fintype ι] (cfg : Config ι) (g κ : ℝ) (cc : ι → ℝ) : ℝ :=
  ∑ i ∈ cfg.active g κ, cc i ^ 2 * κ ^ 2 *
    ∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 20, Real.exp (-(80 * κ * dist y (cfg.x i)))

/-- **(variance)** (paper, lines 1250–1261 and 1266–1270) for the fast sites of the band `κ` of a
configuration, in physical units: core densities `μ_j⁰ = dens C_j`, momenta `a_j = p_j`, fast
unit disks `B(x_j, 1/p_j)`, `k ≥ κ/2`, and the source bound
`|s| ≤ κ² e^{-1/(3g)} Σ_active |c_i| e^{-100κ|y - x_i|}` on the fast unit disks. -/
def VarianceStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ ε : ℝ, 0 < ε →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν c₀ : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ κ k : ℝ, 0 < κ → κ / 2 ≤ k → ∀ (src : Plane → ℝ) (cc : ι → ℝ), Measurable src →
      (∀ y ∈ siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1, |src y| ≤
        κ ^ 2 * Real.exp (-(1 / (3 * g))) *
          ∑ i ∈ cfg.active g κ, |cc i| * Real.exp (-(100 * κ * dist y (cfg.x i)))) →
      ∀ u v : H1, (∀ φ : testFunctions,
          tsupport (φ : Plane → ℝ) ⊆ siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1 →
          innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) →
        g * ∑ j ∈ cfg.fast g κ, coreVar (dens (cfg.C g j)) (toL2 (u - v)) ≤
          ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) *
            ((∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 20,
                ‖(grad u : Plane → Plane) y‖ ^ 2) +
              ∑ j ∈ cfg.fast g κ, coreMean (dens (cfg.C g j)) (u - v) ^ 2 +
              cfg.sourceErr g κ cc)

/-- **(tails)** (paper, lines 1250–1256 and 1262–1264) for the fast sites of the band `κ` of a
configuration, in physical units: tails `σ_j = Config.tail`, core densities `μ_j⁰ = dens C_j`,
momenta `a_j = p_j`. -/
def TailsStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν c₀ : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
    ∀ κ : ℝ, 0 < κ → ∀ w : H1,
      ∑ j ∈ cfg.fast g κ, ∫ y, cfg.tail g j y * toL2 w y ^ 2 ≤
        Real.exp (-(c' / g)) * (∑ j ∈ cfg.fast g κ, coreMean (dens (cfg.C g j)) w ^ 2 +
          ∑' l : ℕ, Real.exp (-(9000 * l)) *
            ∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) (10 * (l + 2)),
              ‖(grad w : Plane → Plane) y‖ ^ 2)

end LTSmallExp.Comparison
