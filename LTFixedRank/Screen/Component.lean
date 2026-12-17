import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Selection.Stability
import LTFixedRank.Screen.Component.StarNorm

/-!
# The response of one compact component (interfaces)

Paper, Section 3.1. A component `W` (in units of its slowest primitive momentum) is supported in
`B(0, S)`, is a sum of `h₀` disjoint primitive cells whose Birman–Schwinger blocks are `o(1)`-close
to rank-one operators on their charges, has a uniformly small neutral norm, exactly `h₀` negative
eigenvalues, all below `-1/4`, mass `O(h₀ γ)`, and a small far part (`farinputs`). Each cell has a
centre `X_i`, a native momentum `ν_i ≥ 1` (the slowest is `1`), mass `≍ γ`, bounded native price,
bounded logarithmic moment and reference radius `ρ_i` with `γ |log ρ_i| ≤ C`, all in the
cell's own native units (`x ↦ X_i + x/ν_i`); in component units the reference radius is `ρ_i/ν_i`.

At a testing momentum `k` with `T = log(1/k)`, `γT ≥ c`, the response depth is
`τ = -1/⟨v, S_k v⟩ = -2π / ⟪√W, (1 - B_W(k))⁻¹ √W⟫` with `v = √(W/2π)`, `S_k = (1 - B_W(k))⁻¹`.

Interfaces (milestones P07/P08):
* `depth_bounds` (in `Screen/Component/Depth.lean`): `(1 - o(1)) ℓ' ≤ τ ≤ C T` (equation `(depth)`);
* `component_screen` (in `Screen/Component/PointSource.lean`): outside `B(0, S)` the resolvent kernel of the component is
  `2π Γ_k^W(x,y) = K(k|x-y|) - K(k|x|) K(k|y|)/τ + o(1) K(k|x|) K(k|y|)/τ`, the single-component
  case of `(rep1)` (from `(response_norm)` for a point source);
* `component_scatter` (in `Screen/Component/Scatter.lean`): for an incident field `h = G_k * f` with sources outside `B(0, R)`,
  `R ≥ 16S`, `kR ≤ 1`, the scattered field `∫ Γ_k^W(x,z) W(z) h(z) dz` equals
  `-K(k|x|) h(0)/τ` up to `(ε + C √τ S/R) K(k|x|) sup_{B(0,R)} |h| / τ` outside `B(0, S)`
  (from `(harmtest)`).

The last two use the kernel identities `resolventKernel_eq_bsInv` and
`integral_resolventKernel_mul` of `Spectral/Resolvent`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- A real function as an element of `L²` (`0` if it is not square integrable). -/
def toL2Fun (f : Plane → ℝ) : L2 :=
  open Classical in
  if h : MemLp f 2 volume then h.toLp f else 0

/-- `√W` as an element of `L²`. -/
def sqrtL2 (W : Plane → ℝ) : L2 := toL2Fun fun x => Real.sqrt (W x)

/-- The response depth `τ = -2π / ⟪√W, (1 - B_W(k))⁻¹ √W⟫` of a component at momentum `k`. -/
def responseDepth (W : Plane → ℝ) (k : ℝ) : ℝ :=
  -(2 * Real.pi) / ⟪sqrtL2 W, bsInv W k (sqrtL2 W)⟫_ℝ

/-- The field scattered by `W` from an incident field `h`: `x ↦ ∫ Γ_k^W(x,z) W(z) h(z) dz`. -/
def scattered (W : Plane → ℝ) (k : ℝ) (h : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ z, resolventKernel W k x z * W z * h z

/-- The hypotheses of Section 3.1 on a sequence of components, in slowest-native units. -/
structure ComponentHyp (γ : ℕ → ℝ) (W : ℕ → Plane → ℝ) (k S S' : ℕ → ℝ) (h₀ : ℕ) where
  cell : ℕ → Fin h₀ → Plane → ℝ
  ρ : ℕ → Fin h₀ → ℝ
  centre : ℕ → Fin h₀ → Plane
  native : ℕ → Fin h₀ → ℝ
  γ_pos : ∀ n, 0 < γ n
  γ_lim : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)
  admissible : ∀ n, Admissible (γ n) (W n)
  integrable : ∀ n, Integrable (W n)
  cell_admissible : ∀ n i, Admissible (γ n) (cell n i)
  cell_integrable : ∀ n i, Integrable (cell n i)
  sum_cells : ∀ n, W n = ∑ i, cell n i
  cells_disjoint : ∀ n, Pairwise fun i j =>
    Disjoint (Function.support (cell n i)) (Function.support (cell n j))
  support : ∀ n x, W n x ≠ 0 → ‖x‖ ≤ S n
  k_pos : ∀ n, 0 < k n
  depth_large : ∃ c > 0, ∀ n, c ≤ γ n * Real.log (1 / k n)
  radii : ∀ n, 1 ≤ S' n ∧ S' n < S n
  S'_lim : Tendsto S' (𝔘 : Filter ℕ) atTop
  gap_log : ∃ c > 0, ∀ n, c * Real.log (1 / k n) ≤ Real.log (S n / S' n)
  ell0 : ∃ c > 0, ∀ n, c * Real.log (1 / k n) ≤ Real.log (1 / k n) - Real.log (S n)
  count : ∀ n, ENNReal.ofReal (1 / 4) ≤ kSq (W n) h₀ ∧ kSq (W n) (h₀ + 1) = 0
  mass_le : ∃ C, ∀ n, mass (W n) Set.univ ≤ C * h₀ * γ n
  far : IsO1 fun n => Real.log (1 / k n) * S n ^ (2 / Exps.Q (γ n)) *
    lpNorm (γ n) ({x | S' n / 16 ≤ ‖x‖}.indicator (W n))
  rank_one : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (cell n i x * cell n i y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i / native n i)) ^ 2) ≤
      ENNReal.ofReal ε
  /-- Uniform neutral norm `o(1)` of the whole component at all momenta. -/
  neutral : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0, ∀ f : L2,
    (∀ i, ⟪sqrtL2 (cell n i), f⟫_ℝ = 0) → ⟪bsMul (W n) u f, f⟫_ℝ ≤ ε * ‖f‖ ^ 2
  native_ge : ∀ n i, 1 ≤ native n i
  slowest : ∀ n, ∃ i, native n i = 1
  ρ_pos : ∀ n i, 0 < ρ n i
  cell_mass : ∃ c C : ℝ, 0 < c ∧ ∀ n i,
    c * γ n ≤ mass (cell n i) Set.univ ∧ mass (cell n i) Set.univ ≤ C * γ n
  /-- Bounded price in native units (`∫ V^p` scales by `ν^{-r}`, `r = 2γ`). -/
  cell_price : ∃ C, ∀ n i, native n i ^ (-(2 * γ n)) * price (γ n) (cell n i) Set.univ ≤ C
  cell_logmoment : ∃ C, ∀ n i, ENNReal.ofReal (γ n) * ∫⁻ x, ENNReal.ofReal
    (cell n i x * Real.log (2 + native n i * ‖x - centre n i‖) ^ 2) ≤ ENNReal.ofReal C
  /-- The reference radius `ρ` is in the cell's own native units. -/
  rho_log : ∃ C, ∀ n i, γ n * |Real.log (ρ n i)| ≤ C

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

end LTFixedRank
