import LTSmallExp.Local.Separation.Annulus
import LTSmallExp.Local.Separation.Cluster
import LTSmallExp.Local.Separation.Penalty

/-!
# (rough): sites are not much closer than a wavelength (paper, lines 820–841)

Plan: `docs/blueprint/local-separation.md` §1. Under `Hyp`,
`D_i ≤ e^{.8T'}/4 ⟹ p_i D_i ≥ e^{-C₀ (log T')²}` (line 822). Proof by contradiction: a deficient
pair yields a configuration with an empty annulus (`Separation/Annulus.lean`), the cluster step
(`Separation/Cluster.lean`) gives its cluster bounds, and the rank-one penalty
(`Separation/Penalty.lean`) rules this out.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

/-- **(rough)** (line 822): `D_i ≤ e^{.8T'}/4 ⟹ log⁺(1/(p_i D_i)) ≤ C₀ (log T')²`, in the form
`p_i |x_i - x_l| ≥ e^{-C₀ (log T')²}` for every `l ≠ i`. -/
theorem rough : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C₀ : ℝ, 0 < ν₀ ∧ 0 < C₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i j : Fin m, j ≠ i →
          dist (x i) (x j) ≤ Real.exp (8 * sepT g / 10) / 4 → ∀ l : Fin m, l ≠ i →
            Real.exp (-(C₀ * Real.log (sepT g) ^ 2)) ≤ poleAt g b Z x i * dist (x i) (x l) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C₁, hν₁, hC₁, hann⟩ := empty_annulus b csep hb hcsep
  obtain ⟨ν₂, C₂, C, hν₂, -, -, hclu⟩ := cluster b csep hb hcsep
  obtain ⟨ν₃, C₃, hν₃, -, hpen⟩ := rank_one_penalty b csep hb hcsep C
  refine ⟨min ν₁ (min ν₂ ν₃), max C₁ (max C₂ C₃), lt_min hν₁ (lt_min hν₂ hν₃),
    lt_max_of_lt_left hC₁, fun ν hν hνle => ?_⟩
  have h1 := hann ν hν (hνle.trans (min_le_left _ _))
  have h2 := hclu ν hν (hνle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := hpen ν hν (hνle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
  intro n Cs lam ε Z m x hH i j hji hd l hli
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j', hj', hmin⟩ := (Finset.univ.erase i).exists_min_image (fun l => dist (x i) (x l))
    ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩⟩
  have hj'i : j' ≠ i := (Finset.mem_erase.1 hj').1
  have hnear : ∀ l, l ≠ i → dist (x i) (x j') ≤ dist (x i) (x l) := fun l hl =>
    hmin l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
  have hp : 0 < poleAt g b Z x i := hH.cores.pole_pos i
  have hdpos : 0 < dist (x i) (x j') := lt_of_lt_of_le hcsep (hH.cores.sep i j' (Ne.symm hj'i))
  have hprod : poleAt g b Z x i * dist (x i) (x j') <
      Real.exp (-(max C₁ (max C₂ C₃) * Real.log (sepT g) ^ 2)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hnear l hli) hp.le) hlt
  have hdef : max C₁ (max C₂ C₃) * Real.log (sepT g) ^ 2 < deficit g b Z x i j' := by
    have h := Real.log_lt_log (mul_pos hp hdpos) hprod
    rw [Real.log_exp] at h
    unfold deficit
    linarith
  have hD : Deficient g b (max C₁ (max C₂ C₃)) Z x i j' :=
    ⟨hj'i, hnear, (hnear j hji).trans hd, hdef⟩
  obtain ⟨c, r₀, hcfg⟩ := hg1 n Cs lam ε Z m x hH _ (le_max_left _ _) i j' hD
  exact hg3 n Cs lam ε Z m x hH i j' c r₀
    (hcfg.mono ((le_max_right _ _).trans (le_max_right _ _)))
    (hg2 n Cs lam ε Z m x hH i j' c r₀ (hcfg.mono ((le_max_left _ _).trans (le_max_right _ _))))

end LTSmallExp.Local
