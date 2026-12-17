import LTSmallExp.Local.Matrix.Defs

/-!
# Separation in wavelength units: definitions (paper, Section 5, lines 818–983)

Plan: `docs/blueprint/local-separation.md`. In Section 5 the paper renames `T/1000` as `T`
(line 804); here this scale is `sepT g = T/1000`, while `k₀ = e^{-25T}`, the clipping level `30T`
and good sites keep the original `T = Scales.T g`.

* `sepT`, `annRatio` (`𝔑 = T'^{80}`), `clusterEps` (`ε = T'^{-40}`);
* for a site `i` with nearest neighbour `j` at distance `d'`: the deficit `deficit` (`𝔡`), the
  radii `rPlus = d' e^{-𝔡/4}` and `rMinus = d' e^{-𝔡/2}`;
* `Deficient`: the hypotheses of the contradiction argument for (rough) (lines 825–829);
* `Config`: in addition, a site `c` within `r₊/2` of `j` whose disk of radius `r₀` is surrounded
  by an empty annulus of ratio `𝔑` (lines 830–831);
* `clusterMat`: `B_t = M_J(t/r₀)` for the sites `J` of the closed disk of radius `r₀` about `c`;
* `ClusterBounds`: the outputs of the cluster step (lines 843–881);
* `resForm g Z w t = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩` (zero where `B_Z(√t) - 1` is not invertible),
  the function of the Herglotz step (lines 908–913).
-/

open MeasureTheory Metric Filter Topology Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

/-- The scale `T' = T/1000` of Section 5 (line 804). -/
def sepT (g : ℝ) : ℝ := Scales.T g / 1000

/-- The annulus ratio `𝔑 = T'^{80}`. -/
def annRatio (g : ℝ) : ℝ := sepT g ^ 80

/-- The lower momentum ratio `ε = T'^{-40}` of the cluster step. -/
def clusterEps (g : ℝ) : ℝ := (sepT g ^ 40)⁻¹

section Config

variable {m : ℕ}

/-- The deficit `𝔡 = log(1/(p_i d'))`, `d' = |x_i - x_j|`. -/
def deficit (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j : Fin m) : ℝ :=
  -Real.log (poleAt g b Z x i * dist (x i) (x j))

/-- `r₊ = d' e^{-𝔡/4}`. -/
def rPlus (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j : Fin m) : ℝ :=
  dist (x i) (x j) * Real.exp (-(deficit g b Z x i j / 4))

/-- `r₋ = d' e^{-𝔡/2}`. -/
def rMinus (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j : Fin m) : ℝ :=
  dist (x i) (x j) * Real.exp (-(deficit g b Z x i j / 2))

/-- The hypotheses of the contradiction argument for (rough) (lines 825–829): `j` is a nearest
neighbour of `i`, `D_i = |x_i - x_j| ≤ e^{.8T'}/4`, and the deficit exceeds `C₀ (log T')²`. -/
structure Deficient (g b C₀ : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j : Fin m) : Prop where
  ne : j ≠ i
  nearest : ∀ l, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l)
  close : dist (x i) (x j) ≤ Real.exp (8 * sepT g / 10) / 4
  deficit_gt : C₀ * Real.log (sepT g) ^ 2 < deficit g b Z x i j

/-- A deficient pair `i, j` together with a site `c` within `r₊/2` of `j` whose closed disk of
radius `r₀ ∈ [r₋, r₊/𝔑]` is surrounded by the empty open annulus `r₀ < |x - x_c| < 𝔑 r₀`
(lines 830–831). -/
structure Config (g b C₀ : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j c : Fin m) (r₀ : ℝ) : Prop
    extends Deficient g b C₀ Z x i j where
  centre : dist (x c) (x j) ≤ rPlus g b Z x i j / 2
  r₀_ge : rMinus g b Z x i j ≤ r₀
  r₀_le : annRatio g * r₀ ≤ rPlus g b Z x i j
  annulus : ∀ l, ¬ (r₀ < dist (x l) (x c) ∧ dist (x l) (x c) < annRatio g * r₀)

theorem Deficient.mono {g b C₀ C₀' : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j : Fin m}
    (h : Deficient g b C₀ Z x i j) (hC : C₀' ≤ C₀) : Deficient g b C₀' Z x i j where
  ne := h.ne
  nearest := h.nearest
  close := h.close
  deficit_gt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) h.deficit_gt

theorem Config.mono {g b C₀ C₀' : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j c : Fin m} {r₀ : ℝ}
    (h : Config g b C₀ Z x i j c r₀) (hC : C₀' ≤ C₀) : Config g b C₀' Z x i j c r₀ where
  toDeficient := h.toDeficient.mono hC
  centre := h.centre
  r₀_ge := h.r₀_ge
  r₀_le := h.r₀_le
  annulus := h.annulus

/-- `B_t = M_J(t/r₀)` on the sites `J` (marks `σ`). -/
def clusterMat (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) (r₀ t : ℝ) :
    Matrix J J ℝ :=
  (markMat (markAt g b Z x) x (t / r₀)).submatrix Subtype.val Subtype.val

/-- The outputs of the cluster step (lines 843–881) for the sites `J` of the closed disk of radius
`r₀` about `c`: `|J| ≤ C e^{2T'}`, the singleton tests `σ_l + log r₀ ≥ .4𝔡 - C`, and
`tr(B_ε)₋ ≤ C T'^{-40}`. -/
structure ClusterBounds (g b C : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j c : Fin m) (r₀ : ℝ) :
    Prop where
  card_le : ((sitesNear x (x c) r₀).card : ℝ) ≤ C * Real.exp (2 * sepT g)
  diag_ge : ∀ l ∈ sitesNear x (x c) r₀,
    4 * deficit g b Z x i j / 10 - C ≤ markAt g b Z x l + Real.log r₀
  negTrace_le : Trace.negTrace (clusterMat g b Z x (sitesNear x (x c) r₀) r₀ (clusterEps g)) ≤
    C * clusterEps g

end Config

/-- `f(t) = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩`, zero where `B_Z(√t) - 1` is not invertible. -/
def resForm (g : ℝ) (Z : Plane → ℝ) (w : L2) (t : ℝ) : ℝ :=
  2 * g * ⟪w, Ring.inverse (bsMul Z (Real.sqrt t) - 1) w⟫

end LTSmallExp.Local
