import LTSmallExp.Comparison.Fields.Band
import LTSmallExp.Comparison.Fields.OneSiteBasic
import LTSmallExp.Comparison.Fields.OneSiteGaps
import LTSmallExp.Comparison.Fields.OneSiteFields
import LTSmallExp.Comparison.Fields.OneSiteSobolev
import LTSmallExp.Comparison.Fields.OneSiteVector

/-!
# One site (paper, Section 8, lines 1206–1248)

Interfaces for the analysis of a single well `Y = C + σ` satisfying `SiteHyp g ν β t x C σ`
(a template core at the nominal momentum `t` about `x` and a profile-bounded tail).

* (B1), (B2) (lines 1206–1207): `L^p` bound of the site density in native units and the pointwise
  bound of its tail component.
* (O1) neutral gap (lines 1217–1220): for neutral `h`, `F_Y(k)[h,h] ≤ −(c/g)∫h²dμ_Y` at real
  momenta `k ≥ e^{-1} p`, `p = pole Y`.
* (O6) slow gap (line 1238): on all inputs, `F_Y(pe^s)[h,h] ≤ −c min(s,1) ∫h²dμ_Y` for real
  `s ≥ 0`; from the convexity margin of `s ↦ ‖B_Y(pe^s)‖` (line 1001).
* Complex momenta: the Hermitian part of the pairing at `k` is dominated by the pairing at the
  real momentum `√(Re k²)` (Fourier transform; used for the gaps of the complementary variables
  at complex `z`, line 1444, and the regularized modulus inequality, line 1598).
* Site vectors (lines 1222–1235): `SiteVector g Y ρ c C` is the analytic coordinate `ξ(z)` of
  `L²(μ_Y)` on the disk `|z − log p| < ρ` with `F_Y(e^z)[ξ,ξ] = log p − z` and
  `F_Y(e^z)[ξ,h] = 0` for neutral `h`; `exists_siteVector` constructs it.
* (F1)–(F3) (lines 1241–1248): bounds for the field `u = G_k(ξ μ_Y)` of a site vector.

Proof plan: `docs/blueprint/comparison.md`, §4.2–4.3.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 rescale besselK0C)
open LTFixedRank.Exps (p r Q)

/-! ### (B1), (B2) -/

/-- (B1) (paper, line 1206): in native units of the nominal momentum, the site densities of the
well and of its core have `L^p` norm at most an absolute constant. -/
theorem eLpNorm_dens_le : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      eLpNorm (dens (rescale t x (Cc + σ))) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal C ∧
      eLpNorm (dens (rescale t x Cc)) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal C := by
  exact OneSiteBasic.eLpNorm_dens_bound

/-- (B2) (paper, line 1207): the tail component of the site density is at most
`e^{-1/(2g)} t² e^{-10⁴ t|y-x|}`. -/
theorem tail_div_mass_le : ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      ∀ y, σ y / mass (Cc + σ) ≤
        Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := by
  exact OneSiteBasic.tail_div_mass_bound

/-! ### Gaps of the site form -/

/-- (O1) The neutral gap (paper, lines 1217–1220): for neutral real `h ∈ L²(μ_Y)` and real
momenta `k ≥ e^{-1} p`, `F_Y(k)[h,h] ≤ −(c/g) ∫ h² dμ_Y`. (The paper states it at `k = p`; the
extension to `k ≥ e^{-1}p` is needed for the active neutrals at all real band parameters,
line 1444, and follows since `k ↦ ⟨s, G_k s⟩` is decreasing and changes by `O(∫h²dμ_Y)` on
neutral `s = hμ_Y` between `e^{-1}p` and `p`.) -/
theorem siteForm_neutral_gap : ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      SiteHyp g ν β t x Cc σ → ∀ k : ℝ, Real.exp (-1) * pole (Cc + σ) ≤ k →
      ∀ h : Plane → ℝ, MemLp h 2 (siteMeasure (Cc + σ)) →
        ∫ y, h y ∂siteMeasure (Cc + σ) = 0 →
        (siteForm (Cc + σ) k (fun y => h y) (fun y => h y)).re ≤
          -(c / g) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) :=
  OneSiteGaps.siteForm_neutral_gap_bound

/-- (O6) The slow gap (paper, line 1238 with the convexity margin of line 1001): on all real
inputs `h ∈ L²(μ_Y)`, `F_Y(pe^s)[h,h] ≤ −c min(s,1) ∫ h² dμ_Y` for real `s ≥ 0`. -/
theorem siteForm_slow_gap : ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      SiteHyp g ν β t x Cc σ → ∀ s : ℝ, 0 ≤ s →
      ∀ h : Plane → ℝ, MemLp h 2 (siteMeasure (Cc + σ)) →
        (siteForm (Cc + σ) (pole (Cc + σ) * Real.exp s) (fun y => h y) (fun y => h y)).re ≤
          -(c * min s 1) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) :=
  OneSiteGaps.siteForm_slow_gap_bound

/-- Complex momenta (paper, lines 1436–1437 and 1598): for `Re(k²) > 0` and `s ∈ L¹ ∩ L²`, the
Hermitian part of the pairing at `k` is dominated by the pairing at `√(Re k²)`:
`Re ⟨s̄, G_k s⟩ ≤ ⟨s̄, G_{√(Re k²)} s⟩`, since `Re (|ξ|² + k²)⁻¹ ≤ (|ξ|² + Re k²)⁻¹`. -/
theorem re_pairC_conj_le {k : ℂ} (hk : 0 < (k ^ 2).re) {s : Plane → ℂ} (hs1 : Integrable s)
    (hs2 : MemLp s 2) :
    (pairC k (fun y => conj (s y)) s).re ≤
      (pairC (Real.sqrt (k ^ 2).re) (fun y => conj (s y)) s).re := by
  exact OneSiteBasic.re_pairC_conj_le_sqrt hk hs1 hs2

/-! ### Site vectors -/

/-- The disk `|z − log p| < ρ`, `p = pole Y`, of band parameters around the mark of `Y`. -/
def siteDisk (Y : Plane → ℝ) (ρ : ℝ) : Set ℂ := ball ((Real.log (pole Y) : ℝ) : ℂ) ρ

/-- An analytic site vector of the well `Y` on `siteDisk Y ρ` with constants `c, C` (paper, lines
1222–1235): the coordinate `ξ(z) ∈ L²(μ_Y)` with `F_Y(e^z)[ξ,ξ] = log p − z` and
`F_Y(e^z)[ξ,h] = 0` for neutral `h`, holomorphic in `z` pointwise, real on the real axis, bounded
by `C` (lines 1236–1237), with mean `1 + O(e^{-c/g})` and `‖∂_z ξ‖²_{L²(μ_Y)} ≤ e^{-c/g}` on
`siteDisk Y (ρ/2)`, and nonnegative at the pole `z = log p`. It is
`ξ = ((log p − z)/s(z))^{1/2} (ζ − N⁻¹b)` with the Perron pole vector `ζ` (mean one) and the
Schur complement `s` of the blocks of `F_Y(e^z)` in `ζ ⊕ neutral` (lines 1222–1233). -/
structure SiteVector (g : ℝ) (Y : Plane → ℝ) (ρ c C : ℝ) where
  /-- The coordinate `ξ(z)`. -/
  ξ : ℂ → Plane → ℂ
  measurable : ∀ z, Measurable (ξ z)
  holo : ∀ y, DifferentiableOn ℂ (fun z => ξ z y) (siteDisk Y ρ)
  bound : ∀ z ∈ siteDisk Y ρ, ∀ y, ‖ξ z y‖ ≤ C
  deriv_bound : ∀ z ∈ siteDisk Y (ρ / 2), ∀ y, ‖deriv (fun w => ξ w y) z‖ ≤ C
  conj_eq : ∀ z ∈ siteDisk Y ρ, ∀ y, ξ (conj z) y = conj (ξ z y)
  form_self : ∀ z ∈ siteDisk Y ρ,
    siteForm Y (Complex.exp z) (ξ z) (ξ z) = ((Real.log (pole Y) : ℝ) : ℂ) - z
  form_neutral : ∀ z ∈ siteDisk Y ρ, ∀ h : Plane → ℂ, MemLp h 2 (siteMeasure Y) →
    IsNeutral Y h → siteForm Y (Complex.exp z) (ξ z) h = 0
  mean_close : ∀ z ∈ siteDisk Y (ρ / 2),
    ‖(∫ y, ξ z y ∂siteMeasure Y) - 1‖ ≤ Real.exp (-(c / g))
  deriv_small : ∀ z ∈ siteDisk Y (ρ / 2),
    ∫ y, ‖deriv (fun w => ξ w y) z‖ ^ 2 ∂siteMeasure Y ≤ Real.exp (-(c / g))
  nonneg_pole : ∀ y, 0 ≤ (ξ ((Real.log (pole Y) : ℝ) : ℂ) y).re

/-- (O2)–(O5) Existence of site vectors (paper, lines 1222–1237): there is an absolute radius
`ρ`, and for each `β` constants `c, C, ν₀`, such that for small `g` every well satisfying the
site hypotheses with `ν ≤ ν₀` has a site vector. -/
theorem exists_siteVector : ∃ ρ : ℝ, 0 < ρ ∧ ∀ β : ℝ, 0 < β → ∃ c C ν₀ : ℝ, 0 < c ∧ 0 < C ∧
    0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
        Nonempty (SiteVector g (Cc + σ) ρ c C) := by
  obtain ⟨ρ, hρ, h⟩ := OneSiteVector.exists_siteVector_data
  refine ⟨ρ, hρ, fun β hβ => ?_⟩
  obtain ⟨c, C, ν₀, hc, hC, hν₀, h⟩ := h β hβ
  refine ⟨c, C, ν₀, hc, hC, hν₀, fun ν hν hνν => ?_⟩
  filter_upwards [h ν hν hνν] with g hg t x Cc σ H
  obtain ⟨ξ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hg t x Cc σ H
  exact ⟨⟨ξ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

namespace SiteVector

variable {g : ℝ} {Y : Plane → ℝ} {ρ c C : ℝ}

/-- The source `f(z) = ξ(z) μ_Y` of a site vector (paper, line 1241). -/
def src (sv : SiteVector g Y ρ c C) (z : ℂ) (y : Plane) : ℂ := sv.ξ z y * dens Y y

/-- The field `u(z) = G_{e^z} f(z)` of a site vector (paper, line 1241). -/
def field (sv : SiteVector g Y ρ c C) (z : ℂ) : Plane → ℂ := potC (Complex.exp z) (sv.src z)

end SiteVector

/-! ### Fields of active sites (lines 1241–1248)

Band units: the nominal momentum satisfies `|log t| ≤ 1`, and the band parameter `z` lies in
`siteDisk Y (ρ/2)` (this contains the band disk `|Re z|, |Im z| ≤ 5d/4` for active sites when `g`
is small). -/

/-- (F1) (paper, lines 1243–1244): at distance `D ≥ 5` from the center,
`|u(z)|, |∇u(z)| ≤ C L((Re k) D)`, `k = e^z`. -/
theorem field_le_far : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ sv : SiteVector g (Cc + σ) ρ c C, ∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ y : Plane,
        5 ≤ dist y x →
        ‖sv.field z y‖ ≤ C' * Lfun ((Complex.exp z).re * dist y x) ∧
        ‖fderiv ℝ (sv.field z) y‖ ≤ C' * Lfun ((Complex.exp z).re * dist y x) := by
  intro ρ hρ hρ1 β c C hβ hc hC
  refine ⟨10 ^ 9 * C, by positivity, fun ν hν hν2 => ?_⟩
  filter_upwards [OneSiteFields.field_le_far_aux ρ hρ hρ1 β C hβ hC ν hν hν2]
    with g hg t x Cc σ H hlogt sv z hz y hy
  exact hg t x Cc σ H hlogt sv.ξ sv.measurable sv.bound z hz y hy

/-- (F2) (paper, lines 1245–1246): on every unit square at distance `D` from the center,
`‖u(z)‖_{W^{1,2+g}} ≤ C g^{-C} L((Re k) D)`, written with `(2+g)`-th powers. -/
theorem field_sobolev_le : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ sv : SiteVector g (Cc + σ) ρ c C, ∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ n : Fin 2 → ℤ,
        ∫ y in unitSquare n, (‖sv.field z y‖ ^ (2 + g) + ‖fderiv ℝ (sv.field z) y‖ ^ (2 + g)) ≤
          (C' * g ^ (-C') *
            Lfun ((Complex.exp z).re * Metric.infDist x (unitSquare n))) ^ (2 + g) := by
  intro ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨C', hC', h⟩ := OneSiteSobolev.field_sobolev_le_aux ρ hρ hρ1 β C hβ hC
  refine ⟨C', hC', fun ν hν hν2 => ?_⟩
  filter_upwards [h ν hν hν2] with g hg t x Cc σ H hlogt sv z hz n
  exact hg t x Cc σ H hlogt sv.ξ sv.measurable sv.bound z hz n

/-- (F3) (paper, line 1247): at the pole the field is real with `u^* = u(log p) ≥ c L(p|y−x|)`. -/
theorem field_pole_ge : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ sv : SiteVector g (Cc + σ) ρ c C, ∀ y : Plane,
        (sv.field ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y).im = 0 ∧
        c' * Lfun (pole (Cc + σ) * dist y x) ≤
          (sv.field ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y).re := by
  intro ρ hρ _ β c C hβ hc hC
  refine ⟨Real.exp (-3) / 100, by positivity, fun ν _ hν2 => ?_⟩
  filter_upwards [OneSiteFields.field_pole_ge_aux β c C hβ hc hC ν hν2] with g hg t x Cc σ H _ sv
  exact hg t x Cc σ H ρ hρ sv.ξ sv.measurable sv.bound sv.conj_eq sv.mean_close sv.nonneg_pole

end LTSmallExp.Comparison
