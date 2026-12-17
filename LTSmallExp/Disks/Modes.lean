import LTSmallExp.Trace.CircleMean
import LTSmallExp.Foundations.SourcePot
import LTSmallExp.Disks.ModesCircle
import LTSmallExp.Disks.ModesParseval
import LTSmallExp.Disks.ModesSmooth

/-!
# Angular modes of solutions of `Δu = k²u` in a disk (paper, lines 345–355)

* `circle_sq_le_of_modes`: let `u` be `C²` on an open set containing `B̄(y, a)` with `Δu = k²u`
  there. If the angular modes `cos(jθ)`, `sin(jθ)`, `j < m`, of `u` vanish on the circle of
  radius `a` about `y`, then for `0 < r ≤ s ≤ a`

      ∫_0^{2π} u(y + r e(θ))² dθ ≤ (r/s)^{2m} ∫_0^{2π} u(y + s e(θ))² dθ,   e(θ) = (cos θ, sin θ).

  The mode `u_j(r)` of order `j` solves `(r u_j')' = (j²/r + k² r) u_j` on `(0, a]`. If
  `u_j(a) = 0`, then `∫_0^a (r u_j'² + (j²/r + k² r) u_j²) dr = 0`, so `u_j = 0` on `(0, a]`. For
  every `j`, `v = u_j / r^j` satisfies `(r^{2j+1} (v²)')' ≥ 0` and `r^{2j+1} (v²)' → 0` at `0`,
  so `|u_j(r)| ≤ (r/s)^j |u_j(s)|`. Parseval on the two circles concludes.
* `contDiffOn_srcPot`: the potential `G_k * s` of a source `s ∈ L^r`, `r > 1`, vanishing on an
  open set `Ω` is `C²` on `Ω` and solves `Δψ = k²ψ` there.
-/

open Real MeasureTheory Set Metric
open scoped Laplacian

noncomputable section

namespace LTSmallExp.Disks

open LTSmallExp.Trace (circlePt)

/-- **Decay of the high angular modes** (paper, lines 349–351). -/
theorem circle_sq_le_of_modes {Ω : Set Plane} (hΩ : IsOpen Ω) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {k : ℝ} (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {a : ℝ}
    (ha : 0 < a) (hsub : closedBall y a ⊆ Ω) {m : ℕ}
    (hmodes : ∀ j : ℕ, j < m →
      (∫ θ in (0 : ℝ)..(2 * π), u (y + a • circlePt θ) * Real.cos (j * θ)) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * π), u (y + a • circlePt θ) * Real.sin (j * θ)) = 0)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsa : s ≤ a) :
    ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) ^ 2 ≤
      (r / s) ^ (2 * m) * ∫ θ in (0 : ℝ)..(2 * π), u (y + s • circlePt θ) ^ 2 := by
  have hs : 0 < s := hr.trans_le hrs
  have hcont : ∀ t ∈ Icc 0 a, Continuous fun θ => u (y + t • circlePt θ) := by
    intro t ht
    refine hu.continuousOn.comp_continuous (by fun_prop) fun θ => hsub ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Trace.norm_circlePt,
      mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hmode : ∀ (n : ℤ) (w w₁ : ℝ → ℝ), (∀ θ, HasDerivAt w (w₁ θ) θ) →
      (∀ θ, HasDerivAt w₁ (-(((n.natAbs : ℕ) : ℝ) ^ 2 * w θ)) θ) → (∀ θ, |w θ| ≤ 1) →
      w (2 * π) = w 0 → w₁ (2 * π) = w₁ 0 →
      (n.natAbs < m → ∫ θ in (0 : ℝ)..(2 * π), u (y + a • circlePt θ) * w θ = 0) →
      (∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ) ^ 2 ≤
        (r / s) ^ (2 * m) * (∫ θ in (0 : ℝ)..(2 * π), u (y + s • circlePt θ) * w θ) ^ 2 := by
    intro n w w₁ hw hw₁ hwb hw0 hw₁0 hlow
    obtain ⟨hzero, hdecay⟩ :=
      Modes.circleMode_eq_zero_and_sq_le hΩ hu hΔ ha hsub hw hw₁ hwb hw0 hw₁0
    by_cases hn : n.natAbs < m
    · rw [hzero (hlow hn) r ⟨hr.le, hrs.trans hsa⟩, zero_pow two_ne_zero]
      positivity
    · push Not at hn
      refine (hdecay r s hr hrs hsa).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact pow_le_pow_of_le_one (div_nonneg hr.le hs.le) (div_le_one_of_le₀ hrs hs.le)
        (by omega)
  have hsq : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := fun n => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hcast : ∀ n : ℤ, (n : ℝ) = n.natAbs ∨ (n : ℝ) = -(n.natAbs : ℝ) := by
    intro n
    rcases Int.natAbs_eq n with h | h
    · left
      rw [← Int.cast_natCast]
      exact congrArg _ h
    · right
      rw [← Int.cast_natCast, ← Int.cast_neg]
      exact congrArg _ h
  have hsin2π : ∀ n : ℤ, Real.sin (n * (2 * π)) = 0 := fun n => by
    rw [show (n : ℝ) * (2 * π) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi _
  have hcos : ∀ n : ℤ,
      (∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * Real.cos (n * θ)) ^ 2 ≤
        (r / s) ^ (2 * m) *
          (∫ θ in (0 : ℝ)..(2 * π), u (y + s • circlePt θ) * Real.cos (n * θ)) ^ 2 := by
    intro n
    refine hmode n (fun θ => Real.cos (n * θ)) (fun θ => -(n * Real.sin (n * θ)))
      (fun θ => (((hasDerivAt_id' θ).const_mul (n : ℝ)).cos).congr_deriv (by ring))
      (fun θ => ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin.const_mul (n : ℝ)).neg).congr_deriv
        (by rw [hsq]; ring))
      (fun θ => abs_cos_le_one _) ?_ ?_ fun hn => ?_
    · simp only [mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi]
    · simp only [mul_zero, Real.sin_zero, hsin2π]
    · rcases hcast n with h | h
      · rw [h]
        exact (hmodes _ hn).1
      · simp only [h, neg_mul, Real.cos_neg]
        exact (hmodes _ hn).1
  have hsin : ∀ n : ℤ,
      (∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * Real.sin (n * θ)) ^ 2 ≤
        (r / s) ^ (2 * m) *
          (∫ θ in (0 : ℝ)..(2 * π), u (y + s • circlePt θ) * Real.sin (n * θ)) ^ 2 := by
    intro n
    refine hmode n (fun θ => Real.sin (n * θ)) (fun θ => n * Real.cos (n * θ))
      (fun θ => (((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).congr_deriv (by ring))
      (fun θ => ((((hasDerivAt_id' θ).const_mul (n : ℝ)).cos.const_mul (n : ℝ))).congr_deriv
        (by rw [hsq]; ring))
      (fun θ => abs_sin_le_one _) ?_ ?_ fun hn => ?_
    · simp only [mul_zero, Real.sin_zero, hsin2π]
    · simp only [mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi]
    · rcases hcast n with h | h
      · rw [h]
        exact (hmodes _ hn).2
      · simp only [h, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg,
          (hmodes _ hn).2, neg_zero]
  have hPr := Modes.hasSum_sq_cos_sin (hcont r ⟨hr.le, hrs.trans hsa⟩)
  have hPs := (Modes.hasSum_sq_cos_sin (hcont s ⟨hs.le, hsa⟩)).mul_left ((r / s) ^ (2 * m))
  have h := hasSum_le (fun n => by
    have := add_le_add (hcos n) (hsin n)
    rwa [← mul_add] at this) hPr hPs
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- **Potentials are smooth off the source**: for `s ∈ L^r`, `r > 1`, vanishing on an open set
`Ω`, `G_k * s` is `C²` on `Ω` and `Δ(G_k * s) = k² (G_k * s)` there. -/
theorem contDiffOn_srcPot {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) {Ω : Set Plane} (hΩ : IsOpen Ω) (hs0 : ∀ z ∈ Ω, s z = 0) :
    ContDiffOn ℝ 2 (srcPot k s) Ω ∧ ∀ p ∈ Ω, Δ (srcPot k s) p = k ^ 2 * srcPot k s p := by
  set Ψ : Plane → ℝ := fun q => ∫ z, LTFixedRank.besselK0 (k * ‖q - z‖) * s z with hΨ
  have hsrc : srcPot k s = (2 * π)⁻¹ • Ψ := by
    funext q
    simp only [srcPot, LTFixedRank.freeKernel, Pi.smul_apply, smul_eq_mul, hΨ]
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  have hloc : ∀ p ∈ Ω, ∃ δ > 0, ContDiffOn ℝ 2 Ψ (ball p δ) ∧ Δ Ψ p = k ^ 2 * Ψ p := by
    intro p hp
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ p hp
    refine ⟨ε / 2, half_pos hε,
      Modes.contDiffOn_ball_and_laplacian hk hr hs (half_pos hε) fun z hz => hs0 z (hεΩ ?_)⟩
    rwa [show 2 * (ε / 2) = ε by ring] at hz
  have hΨC : ContDiffOn ℝ 2 Ψ Ω := contDiffOn_of_locally_contDiffOn fun p hp => by
    obtain ⟨δ, hδ, h1, -⟩ := hloc p hp
    exact ⟨ball p δ, isOpen_ball, mem_ball_self hδ, h1.mono inter_subset_right⟩
  refine ⟨by rw [hsrc]; exact hΨC.const_smul ((2 * π)⁻¹ : ℝ), fun p hp => ?_⟩
  obtain ⟨δ, hδ, h1, h2⟩ := hloc p hp
  have hCp : ContDiffAt ℝ 2 Ψ p := h1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  rw [hsrc, InnerProductSpace.laplacian_smul _ hCp, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end LTSmallExp.Disks
