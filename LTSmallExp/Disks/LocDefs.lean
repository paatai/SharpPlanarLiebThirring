import LTSmallExp.Disks.Defs

/-!
# Lemma `loc`: vocabulary (paper, lines 309–457)

* `alpha g = α = 1/log(1/g)` and `Rstar g = R_* = exp(g^{-.22})` (paper, lines 308, 323);
* `innerRad g = e^{-.48/g}`, the radius of the inner disk of a well (paper, line 418);
* `wellSet g Z = K = {y : ‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - α}` (paper, line 324); `d₀ = dist(·, K)`
  is `Metric.infDist · (wellSet g Z)`;
* `IsWell g ν b Z y`: the conclusions of the recovery of the disks (paper, lines 404–431) at a
  center `y`, with tolerance `ν` and core radius `d = e^{-b/g}`: the inner disk has price at least
  `1 - ν`; the core `Z 1_{B(y,d)}` has mass `4πg(1 ± ν)`, neutral norms at most `ν` at every
  momentum, and pole `p` with `0 < p`, `g |log p| ≤ ν`;
* `ElFields g lam ε C Z m k f`: the conclusions of (el) for fields `f_j`, momenta `k_j` and the
  constant `C` of `F ≤ C/g` (paper, lines 291–307).
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul L1 freeKernel)

/-- `α = 1/log(1/g)` (paper, line 323). -/
def alpha (g : ℝ) : ℝ := 1 / Real.log (1 / g)

/-- `R_* = exp(g^{-.22})` (paper, line 308). -/
def Rstar (g : ℝ) : ℝ := Real.exp (g ^ (-(22 / 100 : ℝ)))

/-- The radius `e^{-.48/g}` of the inner disk of a well (paper, line 418). -/
def innerRad (g : ℝ) : ℝ := Real.exp (-(48 / 100) / g)

/-- The set `K = {y : ‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - α}` (paper, line 324). -/
def wellSet (g : ℝ) (Z : Plane → ℝ) : Set Plane :=
  {y | 1 - alpha g ≤ ‖bsMul (core Z y (g ^ 4)) 1‖}

/-- The well properties at a center `y` (paper, lines 404–431), with tolerance `ν` and core
radius `d = e^{-b/g}`. -/
structure IsWell (g ν b : ℝ) (Z : Plane → ℝ) (y : Plane) : Prop where
  price_inner : 1 - ν ≤ price g (core Z y (innerRad g))
  mass : |mass (core Z y (coreRad b g)) - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g)
  neutral : ∀ k : ℝ, 0 < k → neutralNorm (core Z y (coreRad b g)) k ≤ ν
  pole_pos : 0 < pole (core Z y (coreRad b g))
  log_pole : g * |Real.log (pole (core Z y (coreRad b g)))| ≤ ν

/-- The conclusions of (el) (paper, lines 291–307) for fields `f_j = k_j^{g-1} u_j` with momenta
`k_j`, and the constant `C` of `F = (Σ_j f_j²)^{1/2} ≤ C/g`. -/
structure ElFields (g lam ε C : ℝ) (Z : Plane → ℝ) (m : ℕ) (k : Fin m → ℝ)
    (f : Fin m → Plane → ℝ) : Prop where
  k_pos : ∀ j, 0 < k j
  k_le_one : ∀ j, k j ≤ 1
  cont : ∀ j, Continuous (f j)
  eq : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (Z z * f j z)
  le : ∀ y, ∑ j, f j y ^ 2 ≤ (C / g) ^ 2
  lower : ∀ᵐ y, (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤ g * ∑ j, f j y ^ 2
  upper : ∀ᵐ y, g * ∑ j, f j y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g

/-- For `ρ ≤ ρ'`, the restriction of `Z 1_{B(y,ρ')}` to `B(y,ρ)` is `Z 1_{B(y,ρ)}`. -/
theorem core_core_of_le (Z : Plane → ℝ) (y : Plane) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    core (core Z y ρ') y ρ = core Z y ρ := by
  ext z
  simp only [core]
  by_cases hz : z ∈ ball y ρ
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
      Set.indicator_of_mem (ball_subset_ball h hz)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

end LTSmallExp.Disks
