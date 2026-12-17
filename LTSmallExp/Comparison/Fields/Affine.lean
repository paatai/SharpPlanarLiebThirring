import LTSmallExp.Comparison.Fields.Affine.GradientBound
import LTSmallExp.Comparison.Fields.Affine.Sobolev
import LTSmallExp.Comparison.Fields.Affine.Theta
import LTSmallExp.Comparison.Fields.Affine.Square
import LTSmallExp.Comparison.Fields.Affine.Elementary
import LTSmallExp.Comparison.Fields.Affine.Cutoff
import LTSmallExp.Comparison.Fields.Affine.SmoothPart
import LTSmallExp.Comparison.Fields.Affine.RoughPart
import LTSmallExp.Comparison.Fields.Affine.Assembly
import LTSmallExp.Comparison.Fields.Affine.Variance
import LTSmallExp.Comparison.Fields.Affine.BlockFourier
import LTSmallExp.Comparison.Fields.Affine.Blocks
import LTSmallExp.Comparison.Fields.Affine.A2
import LTSmallExp.Comparison.Fields.Affine.SharpSobolev
import LTSmallExp.Comparison.Fields.Affine.Neutral
import LTSmallExp.Basic.Defs

/-!
# The multi-scale affine approximation (A1)–(A3)

Section 8 of the paper (lines 1272–1352), in band units. Fix `h ≥ log 2` and group the fast
sites `j` by `e^{mh} ≤ a_j < e^{(m+1)h}`; in the group `m` put `R = e^{-(m+1)h}` and
`B_j = B(x_j, R)`, disjoint within a group. With `φ = φ' * φ'` (a smooth radial probability
density supported in `B(0, 1/16)`, see `Affine/Kernel.lean`) let `P_j f` be the affine Taylor
polynomial of `φ_R * f` at `x_j` and `r_j f = f - P_j f`. With `Q = (1+g)/g`:

* (A1) `affine_A1`: for `L ≥ 1` and `Ω = ⋃_j (L+1) B_j`,
  `Σ_j (⨍_{L B_j} |r_j f|^{2Q})^{1/Q} ≤ C g^{-C} L^C ‖∇f‖²_{L²(Ω)}` (paper lines 1279–1284);
* (A2) `affine_A2`: for `h = N log 2 ≥ c_h / g`, cores `μ_j⁰` close to `x_j` on the scale `R`
  with `‖μ_j⁰‖_p ≤ C₁ R^{-2/Q}` and the neutral bound `g Var_{μ_j⁰}(u) ≤ C₂ ν ‖∇u‖²`,
  `g Σ_j Var_{μ_j⁰}(r_j f) ≤ ε ‖∇f‖²_{L²(Ω)}` once `ν` is small (paper lines 1285–1287);
* (A3) `affine_A3`: for `w = f + u₀`, `d_j ≥ osc_{B_j} u₀` and weights `0 ≤ m_j ≤ M`,
  `Σ_j m_j R² |∇P_j f|² ≤ C (1 + C₁) g^{-C} M ‖∇f‖²_{L²(Ω)} + C Σ_j m_j (|A_j w|² + d_j²)`,
  `A_j w = ∫ w dμ_j⁰` (paper lines 1323–1329).

The cores enter through densities `ρ j` (`μ_j⁰ = ρ_j dy`). The neutral bound for the cores is a
hypothesis of (A2); `neutral_variance_le` (proved in `Affine/Neutral.lean`) is the variational
form in which a template provides it. The Gagliardo–Nirenberg inequality with the sharp growth
`√q` of the constant (`sobolev_sharp`) is proved in `Affine/SharpSobolev.lean` from the
Birman–Schwinger bound of `LTFixedRank`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open AffineApprox LTFixedRank

/-! ### Analytic inputs -/

/-- **Sharp Gagliardo–Nirenberg inequality** (the "rescaled Sobolev inequality" of paper lines
1300–1311). For `q ≥ 2` and test functions on the plane,
`‖u‖_q ≤ √(A q) ‖u‖₂^{2/q} ‖∇u‖₂^{1 - 2/q}`, written as
`∫ |u|^q ≤ (A q)^{q/2} (∫ u²) (∫ |∇u|²)^{(q-2)/2}`. The `√q` growth is what makes the factor `g`
in (A2) sufficient; the iteration of `LTFixedRank/Analysis/GagliardoNirenberg.lean` only gives
growth `q`. Proof (`Affine/SharpSobolev.lean`): duality with `V = |u|^{q-2}` in the
Birman–Schwinger bound `∫ V u² ≤ κ^{-2/Q} ‖G₁‖_Q ‖V‖_p (‖∇u‖² + κ² ‖u‖²)`, `Q = q/2`, with
`κ = ‖∇u‖₂/‖u‖₂`, and `‖G₁‖_Q ≤ C Q`. -/
theorem sobolev_sharp : ∃ A : ℝ, 0 < A ∧ ∀ q : ℝ, 2 ≤ q → ∀ u ∈ testFunctions,
    ∫ y, |u y| ^ q ≤ (A * q) ^ (q / 2) * (∫ y, u y ^ 2) *
      (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ ((q - 2) / 2) :=
  exists_sharpGN

/-- **Neutral variance bound.** For `X` with the template bounds (tolerance `ν`) and a test
function `u`, `(∫ X) Var_{X/∫X}(u) ≤ ν ‖∇u‖₂²`: the form in which the neutral bound is used for
(A2) (paper lines 1319–1321). Proof (`Affine/Neutral.lean`): with `c = ∫uX/∫X` and a logarithmic
cutoff `φ` (`‖∇φ‖₂ → 0` as its outer radius grows), `√X (u - cφ) = √X (u - c)` is neutral, and
`B_X(k) = S S†` with `S = √X · : H¹_k → L²` gives
`‖√X (u - cφ)‖₂² ≤ ‖P B_X(k) P‖ (‖∇(u - cφ)‖₂² + k² ‖u - cφ‖₂²)` (`P` the neutral projection);
let `k → 0`, then the outer radius of `φ` tend to infinity. -/
theorem neutral_variance_le {γ ν b P₀ : ℝ} {X : Plane → ℝ} (hX : TemplateBounds γ ν b P₀ X)
    {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    mass X * coreVar (fun y => X y / mass X) u ≤ ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2 :=
  mass_mul_coreVar_le hX hu

/-! ### The statements -/

/-- **(A1)** (paper lines 1279–1284, proof lines 1289–1317). There is an absolute `C` such that
for `0 < g ≤ 1`, `h ≥ log 2`, `L ≥ 1`, finitely many sites with disks disjoint within groups, and
every test function `f`,
`Σ_j (⨍_{L B_j} |r_j f|^{2Q})^{1/Q} ≤ C g^{-C} L^C ‖∇f‖²_{L²(Ω)}`, `Ω = ⋃_j (L+1) B_j`. -/
theorem affine_A1 : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
    ∀ L : ℝ, 1 ≤ L → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated h x m → ∀ f ∈ testFunctions,
    ∑ j, (⨍ y in ball (x j) (L * groupRad h (m j)),
        |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹
      ≤ C * g ^ (-C) * L ^ C * ∫ y in siteRegion h L x m, ‖fderiv ℝ f y‖ ^ 2 :=
  sum_affineRem_le

/-- **(A2)** (paper lines 1285–1287, proof lines 1289–1321). Given `c_h, C₁, C₂, ε > 0` there
are `ν₀, ε₀ > 0` such that the following holds for `0 < g ≤ 1`, `h = N log 2 ≥ c_h / g`
(`N ≥ 1`), `0 ≤ ν ≤ ν₀`, finitely many sites with disks disjoint within groups, and probability
densities `ρ_j` (the cores `μ_j⁰`) supported in `B(x_j, ε₀ R_j)` with `‖ρ_j‖_p ≤ C₁ R_j^{-2/Q}`
and the neutral bound `g Var_{ρ_j}(u) ≤ C₂ ν ‖∇u‖₂²` for test functions `u` (see
`neutral_variance_le`): for every test function `f`,
`g Σ_j Var_{ρ_j}(r_j f) ≤ ε ‖∇f‖²_{L²(Ω)}`, `Ω = ⋃_j 2 B_j`.
The paper takes `h = b'/(4g)` and `ε = ε'/32`. -/
theorem affine_A2 : ∀ c_h : ℝ, 0 < c_h → ∀ C₁ : ℝ, 0 < C₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∀ ε : ℝ, 0 < ε → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ N : ℕ, 1 ≤ N → c_h / g ≤ N * Real.log 2 →
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ ν₀ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated (N * Real.log 2) x m → ∀ ρ : ι → Plane → ℝ,
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j, support (ρ j) ⊆ ball (x j) (ε₀ * groupRad (N * Real.log 2) (m j))) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad (N * Real.log 2) (m j) ^ (-2 / Exps.Q g))) →
    (∀ j, ∀ u ∈ testFunctions, g * coreVar (ρ j) u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2) →
    ∀ f ∈ testFunctions,
    g * ∑ j, coreVar (ρ j) (affineRem (groupRad (N * Real.log 2) (m j)) (x j) f)
      ≤ ε * ∫ y in siteRegion (N * Real.log 2) 1 x m, ‖fderiv ℝ f y‖ ^ 2 :=
  affine_A2_of_sharp sobolev_sharp

/-- **(A3)** (paper lines 1323–1329, proof lines 1330–1336). There is an absolute `C` such that
for `0 < g ≤ 1`, `h ≥ log 2`, `C₁ ≥ 0`, finitely many sites with disks disjoint within groups,
probability densities `ρ_j` (the cores `μ_j⁰`) supported in `B_j` with
`‖ρ_j‖_p ≤ C₁ R_j^{-2/Q}`, a test function `f`, a measurable `u₀` with oscillation at most `d_j`
on `B_j`, and weights `0 ≤ m_j ≤ M`:
`Σ_j m_j R_j² |∇P_j f|² ≤ C (1 + C₁) g^{-C} M ‖∇f‖²_{L²(Ω)} + C Σ_j m_j (|A_j w|² + d_j²)`,
with `w = f + u₀`, `A_j w = ∫ w ρ_j` and `Ω = ⋃_j 2 B_j` (the smallest of the regions of (A1)). -/
theorem affine_A3 : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
    ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated h x m → ∀ ρ : ι → Plane → ℝ,
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j, support (ρ j) ⊆ ball (x j) (groupRad h (m j))) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad h (m j) ^ (-2 / Exps.Q g))) →
    ∀ f ∈ testFunctions, ∀ u₀ : Plane → ℝ, Measurable u₀ →
    ∀ d : ι → ℝ, (∀ j, ∀ y ∈ ball (x j) (groupRad h (m j)),
      ∀ y' ∈ ball (x j) (groupRad h (m j)), |u₀ y - u₀ y'| ≤ d j) →
    ∀ (wt : ι → ℝ) (M : ℝ), (∀ j, 0 ≤ wt j) → (∀ j, wt j ≤ M) →
    ∑ j, wt j * (groupRad h (m j) ^ 2 * ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖ ^ 2)
      ≤ C * (1 + C₁) * g ^ (-C) * M * (∫ y in siteRegion h 1 x m, ‖fderiv ℝ f y‖ ^ 2)
        + C * ∑ j, wt j * ((∫ y, (f y + u₀ y) * ρ j y) ^ 2 + d j ^ 2) := by
  refine affine_A3_of_A1 ?_
  obtain ⟨C, hC, hA1⟩ := affine_A1
  refine ⟨C, hC, fun g hg hg1 h hh ι _ x m hsep f hf => ?_⟩
  have h1 := hA1 g hg hg1 h hh 1 le_rfl x m hsep f hf
  simp only [one_mul, Real.one_rpow, mul_one] at h1
  exact h1

end LTSmallExp.Comparison
