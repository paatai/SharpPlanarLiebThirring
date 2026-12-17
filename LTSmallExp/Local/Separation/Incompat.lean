import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Separation.Threshold.Inequality
import LTSmallExp.Local.Separation.Threshold.Contradiction

/-!
# Lemma `incompat` (paper, lines 530–537; proof lines 538–983)

Under (vp) with `ε ≤ g^10`, for cores from Lemma `loc` with a small tolerance `ν₀` one of which
has pole at least `cmax`, inequality (extra) fails for some set `J` of cores inside a disk of
radius `e^{2T}`: `Extra g b Cs Z x J` is `Σ_{i ∈ J} p_i^r + E_J ≤ 𝒞(Z) - 𝒞(Z - Σ_{i ∈ J} C_i)`,
with `E_J = extraErr g b Z x J = e^{-3H₀} m₊ - e^{-F₀/2} m₋` and `m₊`, `m₋` the numbers of good
(`IsGood`) and other sites of `J` (`LTSmallExp/Local/Matrix/Defs.lean`). Plan:
`docs/blueprint/local.md` §2; proof `docs/blueprint/local-separation.md` §2.

The statement of `incompat` is frozen: Section 6 (`LTSmallExp/Local/Applications/`) consumes it.

* `incompat`: the lemma. Under the standing hypotheses `Hyp` the threshold inequality holds
  around every site (`threshold`, `Separation/Threshold/Inequality.lean`), which is impossible
  when some pole is at least `cmax` (`threshold_contradiction`,
  `Separation/Threshold/Contradiction.lean`);
* `localCores_mono`, `incompat_of_le`: `Disks.LocalCores` is monotone in the tolerance, so
  `incompat` holds for every tolerance `ν ≤ ν₀`, with the same filter in `g`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

/-- **Lemma `incompat`** (lines 530–537). -/
theorem incompat : ∀ b csep cmax : ℝ, 0 < b → 0 < csep → 0 < cmax → ∃ ν₀ > 0,
    ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν₀ b csep Z m x →
        (∃ i, cmax ≤ pole (Disks.core Z (x i) (Disks.coreRad b g))) →
        ¬ ∀ (J : Finset (Fin m)) (y : Plane),
            (∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) → Extra g b Cs Z x J := by
  intro b csep cmax hb hcsep hcmax
  obtain ⟨ν₁, c, CU, hν₁, hc, hCU, hthr⟩ := threshold b csep hb hcsep
  obtain ⟨ν₂, hν₂, hcon⟩ := threshold_contradiction b csep cmax hb hcsep hcmax c CU hc hCU
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, ?_⟩
  filter_upwards [hthr _ (lt_min hν₁ hν₂) (min_le_left _ _),
    hcon _ (lt_min hν₁ hν₂) (min_le_right _ _)] with g h₁ h₂
  intro n Cs lam ε Z hZ hε m x hx hmax hext
  have hH : Hyp g (min ν₁ ν₂) b csep n Cs lam ε Z m x := ⟨hZ, hε, hx, hext⟩
  exact h₂ n Cs lam ε Z m x hH hmax (h₁ n Cs lam ε Z m x hH)

/-- `Disks.LocalCores` is monotone in the tolerance `ν` (for `g ≥ 0`). -/
theorem localCores_mono {g ν ν' b csep : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    (h : Disks.LocalCores g ν b csep Z m x) (hg : 0 ≤ g) (hν : ν ≤ ν') :
    Disks.LocalCores g ν' b csep Z m x where
  sep := h.sep
  pole_pos := h.pole_pos
  pole_le_one := h.pole_le_one
  log_pole i := (h.log_pole i).trans hν
  price i := (h.price i).trans hν
  mass i := (h.mass i).trans (mul_le_mul_of_nonneg_right hν (by positivity))
  neutral i k hk := (h.neutral i k hk).trans hν
  diffuse_small := h.diffuse_small
  diffuse_norm := h.diffuse_norm

/-- `incompat` for every tolerance `ν ≤ ν₀`. -/
theorem incompat_of_le {b csep cmax : ℝ} (hb : 0 < b) (hcsep : 0 < csep) (hcmax : 0 < cmax) :
    ∃ ν₀ > 0, ∀ᶠ g in 𝓝[>] 0, ∀ ν : ℝ, ν ≤ ν₀ →
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν b csep Z m x →
          (∃ i, cmax ≤ pole (Disks.core Z (x i) (Disks.coreRad b g))) →
          ¬ ∀ (J : Finset (Fin m)) (y : Plane),
              (∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) → Extra g b Cs Z x J := by
  obtain ⟨ν₀, hν₀, h⟩ := incompat b csep cmax hb hcsep hcmax
  refine ⟨ν₀, hν₀, (h.and self_mem_nhdsWithin).mono
    fun g ⟨hg, hg0⟩ ν hν n Cs lam ε Z hZ hε m x hx hmax => ?_⟩
  exact hg n Cs lam ε Z hZ hε m x (localCores_mono hx (le_of_lt hg0) hν) hmax

end LTSmallExp.Local
