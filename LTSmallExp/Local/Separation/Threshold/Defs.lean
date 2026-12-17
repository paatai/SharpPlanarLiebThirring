import LTSmallExp.Local.Matrix.Outputs
import LTSmallExp.Local.Separation.Basic

/-!
# The threshold argument: definitions (paper, lines 943–983)

Plan: `docs/blueprint/local-separation.md` §2. In the scale `T' = sepT g`, around a centre
`x_{i₀}` and for a collection `I` of sites:

* `thrR g = R = e^{.6T'}` (line 943) and `thrClip CU g = U = C_U (log T')²`, the clipping level of
  Lemma `trace` that (rough) makes admissible (line 968);
* `sepGap U g b Z x I z = H_I(z)`, the trace excess of `I` with the original marks `σ_i` and
  clipping level `U` (`excess` uses the marks `max(σ_i, -20T)` and clipping level `30T`);
* `sepTail U g b Z x I a = G(a) = ∫_a^∞ e^{rz} H_I(z) dz` (line 965);
* `marksAbove g b Z x I a = I_a = {i ∈ I : σ_i ≥ a}` (line 955);
* `ThresholdAt c CU g b Z x i₀ I`: the conclusions of the threshold inequality around `x_{i₀}`
  for the collection `I` (`Threshold/Inequality.lean`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

variable {m : ℕ}

/-- The radius `R = e^{.6T'}` of the threshold argument (line 943). -/
def thrR (g : ℝ) : ℝ := Real.exp (6 * sepT g / 10)

/-- The clipping level `U = C_U (log T')²` (line 968). -/
def thrClip (CU g : ℝ) : ℝ := CU * Real.log (sepT g) ^ 2

/-- `H_I(z)`: the trace excess of the sites `I` with the marks `σ_i` and clipping level `U`. -/
def sepGap (U g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (z : ℝ) : ℝ :=
  Trace.traceGap U (fun i : I => markAt g b Z x i) (fun i : I => x i) z

/-- `G(a) = ∫_a^∞ e^{rz} H_I(z) dz` (line 965). -/
def sepTail (U g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (a : ℝ) : ℝ :=
  ∫ z in Set.Ioi a, Real.exp (r g * z) * sepGap U g b Z x I z

/-- `I_a = {i ∈ I : σ_i ≥ a}` (line 955). -/
def marksAbove (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (a : ℝ) :
    Finset (Fin m) :=
  I.filter fun i => a ≤ markAt g b Z x i

/-- The conclusions of the threshold inequality around the site `i₀` for the collection `I`
(lines 943–972): `I` contains `J(R/2)` and lies in `J(2R)`, `G(-.30T') ≤ 2T'^{20}`, and for
`-.30T' ≤ a ≤ -.10T'`
`(c/U) G(a) + E_{I_a}/r ≤ e^{ra} H_I(a) + e^{-T'/20}`,
which is the paper's `G'(a) + (c/U) G(a) + E_{I_a}/r ≤ e^{-c'T'}` since `G'(a) = -e^{ra} H_I(a)`
(line 966). -/
structure ThresholdAt (c CU g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i₀ : Fin m)
    (I : Finset (Fin m)) : Prop where
  near_subset : sitesNear x (x i₀) (thrR g / 2) ⊆ I
  subset_near : I ⊆ sitesNear x (x i₀) (2 * thrR g)
  tail_start : sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10)) ≤ 2 * sepT g ^ 20
  ineq : ∀ a : ℝ, -(3 * sepT g / 10) ≤ a → a ≤ -(sepT g / 10) →
    c / thrClip CU g * sepTail (thrClip CU g) g b Z x I a +
        extraErr g b Z x (marksAbove g b Z x I a) / r g ≤
      Real.exp (r g * a) * sepGap (thrClip CU g) g b Z x I a + Real.exp (-(sepT g / 20))

end LTSmallExp.Local
