import LTSmallExp.Variation.LocalProblem

/-!
# Small disks: vocabulary (paper, Section 3, lines 240–457)

* `coreRad b g = e^{-b/g}`, the radius `d` of the cores of Lemma `loc` (line 310);
* `core Z y ρ = Z 1_{B(y,ρ)}`, the restriction of `Z` to the open disk `B(y, ρ)`;
* `diffuse Z x ρ = Z - Σ_i Z 1_{B(x_i,ρ)}`, the remainder `R` of Lemma `loc` (line 312);
* `LocalCores g ν b csep Z m x`: for the centers `x_1, …, x_m`, the conclusions (core) (except
  `max p_i ≥ c`) and (diff) of Lemma `loc`, with every `o(1)` of the paper bounded by `ν`.

Pointwise upper bounds on `Z` hold only almost everywhere: the hypotheses of the local problem
do not change if `Z` is changed on a null set.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul)

variable {γ : ℝ}

/-- The core radius `d = e^{-b/g}` (paper, line 310). -/
def coreRad (b g : ℝ) : ℝ := Real.exp (-b / g)

/-- The restriction `Z 1_{B(y,ρ)}` of `Z` to the open disk `B(y, ρ)`. -/
def core (Z : Plane → ℝ) (y : Plane) (ρ : ℝ) : Plane → ℝ := (ball y ρ).indicator Z

/-- The diffuse remainder `R = Z - Σ_i Z 1_{B(x_i,ρ)}` (paper, line 312). -/
def diffuse {m : ℕ} (Z : Plane → ℝ) (x : Fin m → Plane) (ρ : ℝ) : Plane → ℝ :=
  Z - ∑ i, core Z (x i) ρ

/-- The conclusions of Lemma `loc` (paper, lines 309–321) for centers `x_1, …, x_m`, cores
`C_i = Z 1_{B(x_i,d)}`, `d = e^{-b/g}`, and `R = Z - Σ C_i`, with tolerance `ν` for the `o(1)`
terms: separation `csep`; poles `0 < p_i ≤ 1` with `g |log p_i| ≤ ν`; `|𝒫(C_i) - 1| ≤ ν`;
`|∫ C_i - 4πg| ≤ 4πg ν`; neutral norms `≤ ν` at every momentum; `R ≤ e^{-2/g}` a.e. within
`e^{100T}` of every center; and `‖B_R(e^{-30T})‖ ≤ 1 - √g`, with `T = g^{-.080}`. -/
structure LocalCores (g ν b csep : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane) : Prop where
  sep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j)
  pole_pos : ∀ i, 0 < pole (core Z (x i) (coreRad b g))
  pole_le_one : ∀ i, pole (core Z (x i) (coreRad b g)) ≤ 1
  log_pole : ∀ i, g * |Real.log (pole (core Z (x i) (coreRad b g)))| ≤ ν
  price : ∀ i, |price g (core Z (x i) (coreRad b g)) - 1| ≤ ν
  mass : ∀ i, |mass (core Z (x i) (coreRad b g)) - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g)
  neutral : ∀ i, ∀ k : ℝ, 0 < k → neutralNorm (core Z (x i) (coreRad b g)) k ≤ ν
  diffuse_small : ∀ i, ∀ᵐ y, dist y (x i) < Real.exp (100 * Scales.T g) →
    diffuse Z x (coreRad b g) y ≤ Real.exp (-2 / g)
  diffuse_norm :
    ‖bsMul (diffuse Z x (coreRad b g)) (Real.exp (-30 * Scales.T g))‖ ≤ 1 - Real.sqrt g

/-! ### Basic API -/

theorem coreRad_pos (b g : ℝ) : 0 < coreRad b g := Real.exp_pos _

theorem core_apply (Z : Plane → ℝ) (y : Plane) (ρ : ℝ) (z : Plane) :
    core Z y ρ z = (ball y ρ).indicator Z z := rfl

theorem core_nonneg {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) (y : Plane) (ρ : ℝ) (z : Plane) :
    0 ≤ core Z y ρ z :=
  Set.indicator_nonneg (fun z _ => hZ0 z) z

theorem core_le {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) (y : Plane) (ρ : ℝ) (z : Plane) :
    core Z y ρ z ≤ Z z :=
  Set.indicator_le_self' (fun z _ => hZ0 z) z

theorem isPot_core {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane) (ρ : ℝ) :
    IsPot γ (core Z y ρ) :=
  hZ.indicator measurableSet_ball

theorem isPot_finset_sum {ι : Type*} (s : Finset ι) {X : ι → Plane → ℝ}
    (h : ∀ i ∈ s, IsPot γ (X i)) : IsPot γ (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPot_zero : IsPot γ (0 : Plane → ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem diffuse_apply {m : ℕ} (Z : Plane → ℝ) (x : Fin m → Plane) (ρ : ℝ) (z : Plane) :
    diffuse Z x ρ z = Z z - ∑ i, core Z (x i) ρ z := by
  simp [diffuse, Finset.sum_apply]

/-- For disjoint disks the cores add up to at most `Z`. -/
theorem sum_core_le {m : ℕ} {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) {x : Fin m → Plane} {ρ : ℝ}
    (hdisj : ∀ i j, i ≠ j → 2 * ρ ≤ dist (x i) (x j)) (z : Plane) :
    ∑ i, core Z (x i) ρ z ≤ Z z := by
  by_cases h : ∃ i, z ∈ ball (x i) ρ
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    · exact core_le hZ0 _ _ z
    · have hj : z ∉ ball (x j) ρ := fun hj => by
        have h1 := mem_ball.1 hi
        have h2 := mem_ball.1 hj
        have h3 := hdisj j i hji
        have h4 := dist_triangle_right (x j) (x i) z
        rw [dist_comm (x j) z, dist_comm (x i) z] at h4
        linarith
      exact Set.indicator_of_notMem hj Z
  · push Not at h
    refine (Finset.sum_eq_zero fun i _ => ?_).trans_le (hZ0 z)
    exact Set.indicator_of_notMem (h i) Z

theorem diffuse_nonneg {m : ℕ} {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) {x : Fin m → Plane}
    {ρ : ℝ} (hdisj : ∀ i j, i ≠ j → 2 * ρ ≤ dist (x i) (x j)) (z : Plane) :
    0 ≤ diffuse Z x ρ z := by
  rw [diffuse_apply]
  linarith [sum_core_le hZ0 hdisj z]

theorem diffuse_le {m : ℕ} {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) (x : Fin m → Plane) (ρ : ℝ)
    (z : Plane) : diffuse Z x ρ z ≤ Z z := by
  rw [diffuse_apply]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => core_nonneg hZ0 (x i) ρ z]

theorem isPot_diffuse {m : ℕ} {Z : Plane → ℝ} (hZ : IsPot γ Z) {x : Fin m → Plane} {ρ : ℝ}
    (hdisj : ∀ i j, i ≠ j → 2 * ρ ≤ dist (x i) (x j)) : IsPot γ (diffuse Z x ρ) := by
  refine hZ.sub_of_le (isPot_finset_sum _ fun i _ => isPot_core hZ (x i) ρ) fun z => ?_
  rw [Finset.sum_apply]
  exact sum_core_le hZ.nonneg hdisj z

end LTSmallExp.Disks
