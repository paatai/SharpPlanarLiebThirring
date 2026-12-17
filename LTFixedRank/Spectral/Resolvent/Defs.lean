import LTFixedRank.Spectral.BirmanSchwinger

/-!
# Background resolvents: definitions

* `NoEigenAt W u`: `-u²` is not a min–max eigenvalue of `-Δ - W`;
* `resolvent W u : L2 →L[ℝ] L2`, the operator `(-Δ - W + u²)⁻¹`, characterized weakly on `H¹`;
* `resolventKernel W u`, its integral kernel `Γ_u^W` (determined a.e.);
* `sqrtWG W u x = √W G_u(x - ·) ∈ L²` and `bsInv W u = (1 - B_W(u))⁻¹`;
* `stripEntry R L Rr s₀ f g s`: the matrix element `⟪f, L [I + (s - s₀) R]⁻¹ Rr g⟫` as the
  complex Neumann series `∑ₙ (-(s - s₀))ⁿ ⟪f, L Rⁿ Rr g⟫`, the analytic continuation of the
  resolvent in the spectral parameter `s = u²` (`R = R_{√s₀}`).
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- `-u²` is not an eigenvalue of `-Δ - W`: no min–max value of `W` equals `u²`. -/
def NoEigenAt (W : Plane → ℝ) (u : ℝ) : Prop :=
  ∀ j, 1 ≤ j → kSq W j ≠ ENNReal.ofReal (u ^ 2)

/-- The resolvent `(-Δ - W + u²)⁻¹` on `L²`, weakly defined through `H¹` (`0` if it does not
exist as a bounded operator). -/
def resolvent (W : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  open Classical in
  if h : ∃ T : L2 →L[ℝ] L2, ∀ g : L2, ∃ w : H1, toL2 w = T g ∧
      ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ then h.choose else 0

/-- The integral kernel `Γ_u^W` of the resolvent (`0` if there is no bounded kernel). -/
def resolventKernel (W : Plane → ℝ) (u : ℝ) : Plane → Plane → ℝ :=
  open Classical in
  if h : ∃ k : Plane → Plane → ℝ, IsBoundedKernel volume k ∧ kernelOp volume k = resolvent W u
  then h.choose else 0

/-- `z ↦ √W(z) G_u(x - z)` as an element of `L²` (`0` if it is not square integrable; it is for
`W ∈ Lᵖ`, `p > 1`). -/
def sqrtWG (W : Plane → ℝ) (u : ℝ) (x : Plane) : L2 :=
  open Classical in
  if h : MemLp (fun z => Real.sqrt (W z) * freeKernel u (x - z)) 2 then h.toLp _ else 0

/-- `S_u = (1 - B_W(u))⁻¹` on `L²` (`Ring.inverse`, so `0` if not invertible). -/
def bsInv (W : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 := Ring.inverse (1 - bsMul W u)

/-- Matrix elements of the analytic continuation `[I + (s - s₀) R]⁻¹` of a resolvent in the
spectral parameter, as a Neumann series: `∑ₙ (-(s - s₀))ⁿ ⟪f, L Rⁿ Rr g⟫`. For
`R = R_{√s₀}^W`, `s = u² e^{2iy}` this is the paper's `R_{ue^{iy}} = [I + (e^{2iy} - 1)u² R_u]⁻¹ R_u`
sandwiched between `L` and `Rr` (with `Rr` containing the last factor `R_u`). -/
def stripEntry (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (-(s - s₀)) ^ n * ((⟪f, (L ∘L (R ^ n) ∘L Rr) g⟫_ℝ : ℝ) : ℂ)

end LTFixedRank
