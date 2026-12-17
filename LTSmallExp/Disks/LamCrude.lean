import LTSmallExp.Disks.UnitEstimate
import LTSmallExp.Disks.Averaging

/-!
# An a priori bound on the multiplier (paper, lines 323–332)

The paper's local problem (vp) assumes `1 - ε ≤ λ ≤ C`; the formal `LocalProblem` assumes only
the lower bound. The upper bound follows from `‖B_Z(1)‖ = 1`: averaging over disks of the fixed
radius `s₁` of the unit estimate gives `1 ≤ sup_y ‖B_{Z 1_{B(y,s₁)}}(1)‖ + C g` (the remainder is
controlled by the unit-disk mass `O(g)`), and `(BS)` with `λ₊ 𝒫(Z 1_{B(y,s₁)}) ≤ 12` gives
`λ₊ ≤ 48` for small `g`. The sharp bound `λ₊ ≤ 1 + C g log(1/g)` is `lam_add_eps_le`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul)

/-- **A priori bound on the multiplier**: `λ₊ = lam + ε ≤ 48` for `g ≤ g₀` and `ε ≤ 1/8`. -/
theorem lam_add_eps_le_crude : ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧ ∀ {g : ℝ}, 0 < g → g ≤ g₀ →
    ∀ {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ},
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ 1 / 8 → lam + ε ≤ 48 := by
  obtain ⟨s₁, hs₁, hs₁4, hunit⟩ := unit_estimate
  obtain ⟨Cu, hCu, hdisk⟩ := unit_disk
  obtain ⟨C₂, hC₂, hrem⟩ := integral_freeKernel_one_sub_overlap_le
  set D : ℝ := C₂ * Cu * (1 + Real.log (1 / s₁)) with hD
  have hlog : 0 ≤ Real.log (1 / s₁) := Real.log_nonneg (by rw [le_div_iff₀ hs₁]; linarith)
  have hD0 : 0 < D := by positivity
  refine ⟨min 1 (1 / (2 * D)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro g hg hg0 n Cs lam ε Z hZ hε
  have hg1 : g ≤ 1 := hg0.trans (min_le_left _ _)
  have hgD : g * D ≤ 1 / 2 := by
    have := hg0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hε0 := hZ.eps_nonneg
  have hlam : 1 ≤ lam + ε := by linarith [hZ.one_sub_le]
  have hlam0 : 0 < lam + ε := by linarith
  have hp := LTFixedRank.Exps.p_pos hg
  obtain ⟨-, hmass⟩ := hdisk hg hg1 hZ hε
  set q : ℝ := 12 / (lam + ε) with hq
  have hS : ∀ y, ‖bsMul ((ball y s₁).indicator Z) 1‖ ≤ q ^ (1 / LTFixedRank.Exps.p g) := by
    intro y
    have hcy := isPot_core hZp y s₁
    have hB := norm_bsMul_le_price hg hcy.measurable hcy.nonneg hcy.memLp one_pos
    rw [Real.one_rpow, div_one] at hB
    refine hB.trans (Real.rpow_le_rpow (price_nonneg hcy.nonneg) ?_ (div_nonneg zero_le_one hp.le))
    rw [hq, le_div_iff₀ hlam0, mul_comm]
    exact hunit hg hg1 hZ hε y
  have hB := norm_bsMul_le_sup_add hg hZp one_pos hs₁ hS
    (hrem hg hZp hs₁ (by linarith) hmass)
  rw [norm_bsMul_one_of_pole hg hZ.admissible hZ.pole_eq] at hB
  have hE : C₂ * (Cu * g) * (1 + Real.log (1 / s₁)) ≤ 1 / 2 := by
    have : C₂ * (Cu * g) * (1 + Real.log (1 / s₁)) = g * D := by rw [hD]; ring
    linarith
  have hq0 : 0 < q := by positivity
  rcases le_or_gt 1 q with hq1 | hq1
  · rw [hq, le_div_iff₀ hlam0, one_mul] at hq1
    linarith
  · have hqs : q ^ (1 / LTFixedRank.Exps.p g) ≤ Real.sqrt q := by
      rw [Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (one_div_le_one_div_of_le hp ?_)
      show 1 + g ≤ 2
      linarith
    have h1 : 1 / 2 ≤ Real.sqrt q := by linarith
    have h2 : 1 / 4 ≤ q := by nlinarith [Real.sq_sqrt hq0.le]
    rw [hq, le_div_iff₀ hlam0] at h2
    linarith

end LTSmallExp.Disks
