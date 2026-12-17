import LTSmallExp.Comparison.Setup
import LTFixedRank.Bessel.Complex

/-!
# Band objects (paper, Section 8, lines 1200–1216)

The common objects of Sections 8–10.

## Free field at complex momentum (line 1209)
`greenC k x = (2π)⁻¹ K₀(k|x|)` for `k ∈ ℂ` (meaningful for `Re k > 0`), the potential
`potC k s = G_k s` of a complex density and the bilinear pairing `pairC k s s' = ⟨s, G_k s'⟩`
(no complex conjugation, so that it is analytic in `k`).

## Sites (lines 1206, 1213–1216)
For a well `Y`: the probability density `dens Y = Y/∫Y`, the measure `siteMeasure Y` and the
source form multiplied by `2π`,
`siteForm Y k h h' = 2π⟨hμ_Y, G_k h'μ_Y⟩ − 2π ∫ h h' dμ_Y / ∫ Y`
(source coordinates, line 216). With `φ = √Y h` it is `(2π/(∫Y)²)⟨φ, (B_Y(k) − 1) φ'⟩`.

## Bands (lines 1201–1204)
A band is a scale `κ > 0`; the marks are `z_i = log(p_i/κ)`, and a site is active, fast or slow
according as `|z_i| ≤ 2d`, `z_i > 2d`, `z_i < −2d`. Sections 8–10 are formulated in the band
`κ = 1` of an arbitrary configuration: the class of configurations is invariant under the
dilations `rescale κ 0`, which carry band `κ` to band `1`.

## Site hypotheses (lines 1124–1131, 1206–1207)
`SiteHyp g ν β t x C σ`: the well `C + σ` has a core `C` which is a template at the nominal
momentum `t` about `x` and a tail `0 ≤ σ ≤ e^{-1/g} t² e^{-10⁵ t|y-x|}`, and its pole is within
a factor `e^{1/10}` of `t`. Every `Y_i` of a configuration satisfying `Config.Hyp` is of this
form (`Config.siteHyp`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 rescale besselK0C)
open LTFixedRank.Exps (p r)

/-! ### The free field at complex momentum -/

/-- The free kernel at complex momentum, `G_k(x) = (2π)⁻¹ K₀(k|x|)` (paper, line 1209). -/
def greenC (k : ℂ) (x : Plane) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * besselK0C (k * (‖x‖ : ℂ))

/-- The potential `G_k s` of a complex density `s`. -/
def potC (k : ℂ) (s : Plane → ℂ) (y : Plane) : ℂ := ∫ x, greenC k (y - x) * s x

/-- The bilinear field pairing `⟨s, G_k s'⟩ = ∫ s · G_k s'`, without complex conjugation. -/
def pairC (k : ℂ) (s s' : Plane → ℂ) : ℂ := ∫ y, s y * potC k s' y

/-! ### Sites -/

/-- The probability density `μ_Y = Y/∫Y` of a well (paper, line 1206). -/
def dens (Y : Plane → ℝ) (y : Plane) : ℝ := Y y / mass Y

/-- The site measure `μ_Y(dy) = μ_Y(y) dy`. -/
def siteMeasure (Y : Plane → ℝ) : Measure Plane :=
  volume.withDensity fun y => ENNReal.ofReal (dens Y y)

/-- The site form, the source form multiplied by `2π` in source coordinates (paper, lines
1214–1216 and 216): `F_Y(k)[h,h'] = 2π⟨hμ_Y, G_k h'μ_Y⟩ − 2π ∫ h h' dμ_Y / ∫Y`. It is bilinear
(not sesquilinear) and analytic in `k`. -/
def siteForm (Y : Plane → ℝ) (k : ℂ) (h h' : Plane → ℂ) : ℂ :=
  2 * Real.pi * pairC k (fun y => h y * dens Y y) (fun y => h' y * dens Y y) -
    2 * Real.pi * (∫ y, h y * h' y ∂siteMeasure Y) / mass Y

/-- The lattice unit square `n + [0,1)²`, `n ∈ ℤ²`; in band units these are the unit squares of
Sections 8–10. -/
def unitSquare (n : Fin 2 → ℤ) : Set Plane := {y | ∀ a, (n a : ℝ) ≤ y a ∧ y a < n a + 1}

/-- A function is neutral for the well `Y` if its `μ_Y`-mean vanishes (paper, line 1217). -/
def IsNeutral (Y : Plane → ℝ) (h : Plane → ℂ) : Prop := ∫ y, h y ∂siteMeasure Y = 0

/-- The hypotheses on one well `C + σ` (paper, lines 1124–1131 and 1206–1207): the core `C` is a
template at the nominal momentum `t` about `x`, the tail satisfies
`0 ≤ σ ≤ e^{-1/g} t² e^{-10⁵ t|y-x|}`, and the pole of `C + σ` is within `e^{1/10}` of `t`. -/
structure SiteHyp (g ν β t : ℝ) (x : Plane) (C σ : Plane → ℝ) : Prop where
  t_pos : 0 < t
  core_meas : Measurable C
  core_nonneg : ∀ y, 0 ≤ C y
  template : TemplateBounds g ν β 3 (rescale t x C)
  tail_meas : Measurable σ
  tail_nonneg : ∀ y, 0 ≤ σ y
  tail_le : ∀ y, σ y ≤ profile g t x y
  pole_near : |Real.log (pole (C + σ) / t)| ≤ 1 / 10

/-! ### Bands -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- The mark `z_i = log a_i`, `a_i = p_i/κ`, of a site in the band `κ` (paper, line 1203). -/
def mark (κ : ℝ) (i : ι) : ℝ := Real.log (cfg.pl g i / κ)

/-- Active sites of the band `κ`: `|z_i| ≤ 2d` (paper, line 1204). -/
def IsActive (κ : ℝ) (i : ι) : Prop := |cfg.mark g κ i| ≤ 2 * Scales.d₀' g

/-- Fast sites of the band `κ`: `z_i > 2d`. -/
def IsFast (κ : ℝ) (i : ι) : Prop := 2 * Scales.d₀' g < cfg.mark g κ i

/-- Slow sites of the band `κ`: `z_i < −2d`. -/
def IsSlow (κ : ℝ) (i : ι) : Prop := cfg.mark g κ i < -(2 * Scales.d₀' g)

open Classical in
/-- The active set `𝒜` of the band `κ`. -/
def active (κ : ℝ) : Finset ι := Finset.univ.filter fun i => cfg.IsActive g κ i

open Classical in
/-- The fast sites of the band `κ`. -/
def fast (κ : ℝ) : Finset ι := Finset.univ.filter fun i => cfg.IsFast g κ i

omit [Fintype ι] in
/-- Every site is active, fast or slow. -/
theorem isActive_or_isFast_or_isSlow (κ : ℝ) (i : ι) :
    cfg.IsActive g κ i ∨ cfg.IsFast g κ i ∨ cfg.IsSlow g κ i := by
  rcases le_or_gt (|cfg.mark g κ i|) (2 * Scales.d₀' g) with h | h
  · exact Or.inl h
  · rcases lt_abs.1 h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (show cfg.mark g κ i < -(2 * Scales.d₀' g) by linarith))

end Config

end LTSmallExp.Comparison
