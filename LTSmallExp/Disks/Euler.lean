import LTSmallExp.Disks.Disk
import LTSmallExp.Disks.EulerBound

/-!
# The Euler bounds (el) (paper, lines 291–307)

Let `u_1, …, u_m` be real `L²`-orthonormal eigenfunctions of `-Δ - Z` for the occupied levels
`-k_j²` of rank `n` (`0 < k_j ≤ k_1 = 1`, `m ≤ n`), and `f_j = k_j^{g-1} u_j`, `F = |f|`. Then

    p λ₋ L₁ Z^g ≤ g F² ≤ p λ₊ L₁ Z^g  (a.e.),    F ≤ C/g,

with `p = 1 + g` and `λ_± = lam ± ε`. The representative of `f_j` is the continuous one given by
the resolvent equation `f_j = G_{k_j}(Z f_j)`.

* The upper bound comes from positive variations `Z + tW`, `W ≥ 0` bounded with compact
  support; the lower bound from negative variations `Z - tW` with `W` supported where `Z ≥ δ`,
  and is trivial where `Z = 0`. In both cases `M_n` of the perturbed potential is at least the
  moment of its compression to the span of the `u_j`, whose derivative at `t = 0` is
  `± g ∫ W F²` (also for a tied last level), and `(vp)` bounds the change of `M_n`.
* `F ≤ C/g`: `Z` is bounded by the first bounds; if `B = ‖Z‖_∞ > 1`, the Green representation
  on the disk of radius `√(g/B)` about a near maximum of `F` gives `F ≥ (1 - Cg) F_*` on half of
  the disk, hence `Z ≥ cB` there, and the price of the disk is `≥ c L₁ g B^g`; the unit-disk
  bound `𝒞(Z 1_{B(y,1)}) ≤ C` of (disk) gives `B^g ≤ C` (`sum_sq_le_of_bounds`, with
  `λ₊ ≤ 48` and `L₁ ≤ C/g`).

Plan: `docs/blueprint/disks.md`, Section 2.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (L1 freeKernel)

/-- **(el)** (paper, lines 291–307): the fields `f_j = k_j^{g-1} u_j` of an orthonormal choice of
the occupied eigenfunctions of rank `n` solve `f_j = G_{k_j}(Z f_j)`, are continuous, satisfy
`Σ_j f_j² ≤ (C/g)²` everywhere and `p λ₋ L₁ Z^g ≤ g Σ_j f_j² ≤ p λ₊ L₁ Z^g` almost everywhere. -/
theorem el : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∃ (m : ℕ) (k : Fin m → ℝ) (f : Fin m → Plane → ℝ),
          (∀ j, 0 < k j ∧ k j ≤ 1) ∧ (∀ j, Continuous (f j)) ∧
          (∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (Z z * f j z)) ∧
          (∀ y, ∑ j, f j y ^ 2 ≤ (C / g) ^ 2) ∧
          (∀ᵐ y, (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤ g * ∑ j, f j y ^ 2) ∧
          (∀ᵐ y, g * ∑ j, f j y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g) := by
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  obtain ⟨CL, hCL, hL2⟩ := LTFixedRank.L1_upper_proof
  obtain ⟨Cu, -, hunit⟩ := unit_disk
  obtain ⟨g₀, hg₀, -, hlam⟩ := lam_add_eps_le_crude
  set C₂ : ℝ := max 1 (2 * Real.exp 40 * Cu / (Real.pi * cL)) with hC₂
  have hC₂0 : 0 < C₂ := lt_max_of_lt_left one_pos
  refine ⟨Real.sqrt (96 * CL * C₂), Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 20) hg₀)] with g hg
  intro n Cs lam ε Z hZ hεg
  obtain ⟨hg0, hgmin⟩ := hg
  have hg20 : g ≤ 1 / 20 := hgmin.le.trans (min_le_left _ _)
  have hgg₀ : g ≤ g₀ := hgmin.le.trans (min_le_right _ _)
  have hg1 : g ≤ 1 := by linarith
  have hε0 := hZ.eps_nonneg
  have hεg' : ε ≤ g := hεg.trans (pow_le_of_le_one hg0.le hg1 (by norm_num))
  have hε8 : ε ≤ 1 / 8 := by linarith
  have hlam1 := hZ.one_sub_le
  obtain ⟨m, k, f, -, hk, hfc, hfb, -, -, hf, hlow, hup⟩ := el_fields hg0 hg1 hZ (by linarith)
  refine ⟨m, k, f, hk, hfc, hf, fun y => ?_, hlow, hup⟩
  have hZp := hZ.admissible.isPot
  have hL1g : 0 < L1 g := L1_pos hg0 hg1
  have hlam48 : lam + ε ≤ 48 := hlam hg0 hgg₀ hZ hε8
  have hlm : 0 < lam - ε := by linarith
  -- `λ₋/λ₊ ≥ 1 - 2ε` and `ε ≤ g` give `(1 - 10g) λ₊ ≤ (1 - 4g)² λ₋`
  have hab : (1 - 10 * g) * ((1 + g) * (lam + ε) * L1 g) ≤
      (1 - 4 * g) ^ 2 * ((1 + g) * (lam - ε) * L1 g) := by
    have h4 : (1 - 4 * g) ^ 2 ≤ 1 := by nlinarith
    have h0 : (1 - 10 * g) * (lam + ε) ≤ (1 - 4 * g) ^ 2 * (lam - ε) := by
      nlinarith [mul_nonneg hε0 (sub_nonneg.2 h4), sq_nonneg g,
        mul_nonneg (by linarith : (0 : ℝ) ≤ lam + ε - 1)
          (by positivity : (0 : ℝ) ≤ 2 * g + 16 * g ^ 2)]
    calc (1 - 10 * g) * ((1 + g) * (lam + ε) * L1 g)
        = (1 - 10 * g) * (lam + ε) * ((1 + g) * L1 g) := by ring
      _ ≤ (1 - 4 * g) ^ 2 * (lam - ε) * ((1 + g) * L1 g) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = (1 - 4 * g) ^ 2 * ((1 + g) * (lam - ε) * L1 g) := by ring
  -- the unit disks: `L₁ ∫_{B(y,1)} Z^{1+g} = 𝒫(Z 1_{B(y,1)}) ≤ C_u`, as `λ₊ ≥ 1`
  have hunit' : ∀ y, L1 g * ∫ z in Metric.ball y 1, Z z ^ (1 + g) ≤ Cu := fun y => by
    have h := (hunit hg0 hg1 hZ hε8).1 y
    rw [price_core_eq hg0] at h
    have hP0 : 0 ≤ L1 g * ∫ z in Metric.ball y 1, Z z ^ (1 + g) :=
      mul_nonneg hL1g.le (setIntegral_nonneg measurableSet_ball fun z _ =>
        Real.rpow_nonneg (hZp.nonneg z) _)
    nlinarith
  have key := sum_sq_le_of_bounds hg0 hg20 hZp.measurable hZp.nonneg hZp.memLp
    (fun j => (hk j).1) hfc hfb hf (mul_pos (mul_pos (by linarith) hlm) hL1g)
    (mul_pos (mul_pos (by linarith) (by linarith)) hL1g) hab hlow hup hcL (hL1 g hg0 hg1)
    hunit' y
  rw [← hC₂] at key
  -- `p λ₋ L₁ ≤ 2 · 48 · C_L/g`
  have ha : (1 + g) * (lam - ε) * L1 g * g ≤ 96 * CL := by
    have h1 : L1 g * g ≤ CL := by
      have := hL2 g hg0 hg1
      rwa [le_div_iff₀ hg0] at this
    have h2 : (1 + g) * (lam - ε) ≤ 2 * 48 :=
      mul_le_mul (by linarith) (by linarith) hlm.le (by norm_num)
    calc (1 + g) * (lam - ε) * L1 g * g = ((1 + g) * (lam - ε)) * (L1 g * g) := by ring
      _ ≤ (2 * 48) * CL := mul_le_mul h2 h1 (mul_nonneg hL1g.le hg0.le) (by norm_num)
      _ = 96 * CL := by norm_num
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 96 * CL * C₂),
    le_div_iff₀ (by positivity : (0 : ℝ) < g ^ 2)]
  calc (∑ j, f j y ^ 2) * g ^ 2 = g * (g * ∑ j, f j y ^ 2) := by ring
    _ ≤ g * ((1 + g) * (lam - ε) * L1 g * C₂) := mul_le_mul_of_nonneg_left key hg0.le
    _ = (1 + g) * (lam - ε) * L1 g * g * C₂ := by ring
    _ ≤ 96 * CL * C₂ := mul_le_mul_of_nonneg_right ha hC₂0.le

end LTSmallExp.Disks
