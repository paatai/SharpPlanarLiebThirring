import LTSmallExp.Disks.Defs
import LTSmallExp.Disks.Sharp

/-!
# Local mass and price: (disk) (paper, lines 241–289)

For a local problem `Z` (`LocalProblem g n Cs lam ε Z`, finite `n`, `ε ≤ g^{10}`), uniformly in
the center, with `𝒞 = λ₊ 𝒫`, `λ₊ = lam + ε`:

    𝒞(Z 1_{B(y,1)}) ≤ C,    𝒞(Z 1_{B(y,s)}) ≤ 1 + C(g + s²)  (0 < s ≤ c),    ∫_{B(y,1)} Z ≤ C g.

* `disk_cost`: the bounds as stated in the paper, for `𝒞`; the unit disks from `unit_disk`
  (`UnitEstimate.lean`), the small disks from `sharp_disk` (`Sharp.lean`);
* `disk`: the same for `𝒫`, since `λ₊ ≥ 1`.

Plan: `docs/blueprint/disks.md`, Section 1.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

/-- **(disk)** in the cost form of the paper (lines 241–289): unit disks have bounded cost and
mass `O(g)`, and disks of small radius `s` have cost `λ₊ 𝒫` at most `1 + C(g + s²)`, uniformly in
the center. -/
theorem disk_cost : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        (∀ y, (lam + ε) * price g (core Z y 1) ≤ C) ∧
        (∀ y s, 0 < s → s ≤ c → (lam + ε) * price g (core Z y s) ≤ 1 + C * (g + s ^ 2)) ∧
        (∀ y, ∫ z in ball y 1, Z z ≤ C * g) := by
  obtain ⟨Cu, hCu, hunit⟩ := unit_disk
  obtain ⟨Cp, c, g₀, hCp, hc, hg₀, hsharp⟩ := sharp_disk
  refine ⟨max Cu Cp, c, lt_max_of_lt_left hCu, hc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hg₀ (by norm_num : (0 : ℝ) < 1 / 2))] with g hg
    n Cs lam ε Z hZ hε
  obtain ⟨hg0, hgmin⟩ := hg
  have hgg₀ : g ≤ g₀ := hgmin.le.trans (min_le_left _ _)
  have hg2 : g ≤ 1 / 2 := hgmin.le.trans (min_le_right _ _)
  have hε8 : ε ≤ 1 / 8 := by
    have h1 : g ^ 10 ≤ g ^ 3 := pow_le_pow_of_le_one hg0.le (by linarith) (by norm_num)
    have h2 : g ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hg0.le hg2 3
    linarith [show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
  obtain ⟨h1, h3⟩ := hunit hg0 (by linarith) hZ hε8
  refine ⟨fun y => (h1 y).trans (le_max_left _ _), fun y s hs hsc => ?_,
    fun y => (h3 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0.le)⟩
  refine (hsharp hg0 hgg₀ hZ hε y s hs hsc).trans ?_
  have := mul_le_mul_of_nonneg_right (le_max_right Cu Cp) (by positivity : (0 : ℝ) ≤ g + s ^ 2)
  linarith

/-- **(disk)** (paper, lines 241–289): unit disks have bounded price and mass `O(g)`, and disks
of small radius `s` have price at most `1 + C(g + s²)`, uniformly in the center. -/
theorem disk : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        (∀ y, price g (core Z y 1) ≤ C) ∧
        (∀ y s, 0 < s → s ≤ c → price g (core Z y s) ≤ 1 + C * (g + s ^ 2)) ∧
        (∀ y, ∫ z in ball y 1, Z z ≤ C * g) := by
  obtain ⟨C, c, hC, hc, hev⟩ := disk_cost
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hev] with g hg n Cs lam ε Z hZ hε
  obtain ⟨h1, h2, h3⟩ := hg n Cs lam ε Z hZ hε
  have hlam : 1 ≤ lam + ε := by linarith [hZ.one_sub_le]
  have hP : ∀ y ρ, price g (core Z y ρ) ≤ (lam + ε) * price g (core Z y ρ) := fun y ρ =>
    le_mul_of_one_le_left (price_nonneg (core_nonneg hZ.admissible.2.1 y ρ)) hlam
  exact ⟨fun y => (hP y 1).trans (h1 y), fun y s hs hsc => (hP y s).trans (h2 y s hs hsc), h3⟩

end LTSmallExp.Disks
