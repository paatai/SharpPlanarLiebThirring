import LTSmallExp.Comparison.Reduction.VeryFast.Site
import LTSmallExp.Comparison.Fields.Affine
import LTFixedRank.Optimizer.Existence.Dichotomy.IMS

/-!
# Very fast sites: summation over the sites (paper, Section 9, lines 1517–1528)

Sites `j` with centers `x_j`, group indices `m_j` (base `h = log 2`), disks `B_j = B(x_j, R_j)`,
`R_j = groupRad (log 2) m_j`, disjoint within groups; inner weights `D_j ≥ 0` supported in `LB_j`
with masses `m'_j = ∫ D_j ≤ μ`, probability densities `ρ_j` supported in `B_j` with
`‖ρ_j‖_p ≤ M R_j^{-2/Q}`, and a continuous `u` whose oscillation between `supp D_j` and `B_j`
is at most `O_j`, and on `B_j` at most `d_j`. If
`m'_j ‖ρ_j‖_p |LB_j|^{1/Q} ≤ μ ν₂` and `‖D_j‖_p |LB_j|^{1/Q} ≤ μ₂`, then for every test function
`φ`, with `w = φ + u` and `A_j w = ∫ w ρ_j` (`sum_bound`):

  `Σ_j ∫ D_j w² ≤ (5 + 20L²C₃) Σ_j m'_j (A_j w)² + Σ_j m'_j (5 O_j² + 20 L² C₃ d_j²)
      + (5 (μν₂ + μ₂) C₁ γ^{-C₁} L^{C₁} + 20 L² C₃ (1 + M) γ^{-C₃} μ) ∫_Ω |∇φ|²`,

`Ω = ⋃_j (L+1) B_j`, where `C₁` and `C₃` are the constants of (A1) and (A3). The proof applies
`site_bound` at each site, bounds the remainder terms by (A1) and the gradient terms
`m'_j R_j² |∇P_j φ|²` by (A3) with the weights `m'_j`.
-/

open MeasureTheory Metric Set Filter Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q)
open LTFixedRank (testFunctions)
open AffineApprox

/-- `∫_{B} F = |B| ⨍_B F` on a disk. -/
theorem setIntegral_eq_volume_mul_setAverage (x : Plane) (r : ℝ) (F : Plane → ℝ) :
    ∫ y in ball x r, F y = (volume (ball x r)).toReal * ⨍ y in ball x r, F y := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def]
  rcases eq_or_ne (volume (ball x r)).toReal 0 with h | h
  · rw [h, zero_mul]
    have : volume (ball x r) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
      · exact h
      · exact absurd h measure_ball_lt_top.ne
    rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]
  · field_simp

/-- **Summation over the very fast sites** (see the module docstring). -/
theorem sum_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ L : ℝ, 1 ≤ L → ∀ M μ μ₂ ν₂ : ℝ, 0 ≤ M → 0 ≤ μ → 0 ≤ μ₂ →
    0 ≤ ν₂ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated (Real.log 2) x m →
    ∀ (D ρ : ι → Plane → ℝ) (O dd : ι → ℝ) (u : Plane → ℝ), Continuous u →
    (∀ j y, 0 ≤ D j y) →
    (∀ j y, D j y ≠ 0 → y ∈ ball (x j) (L * groupRad (Real.log 2) (m j))) →
    (∀ j, MemLp (D j) (ENNReal.ofReal (p g)) volume) → (∀ j, Integrable (D j)) →
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j y, ρ j y ≠ 0 → y ∈ ball (x j) (groupRad (Real.log 2) (m j))) →
    (∀ j, MemLp (ρ j) (ENNReal.ofReal (p g)) volume) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal (M * groupRad (Real.log 2) (m j) ^ (-2 / Q g))) →
    (∀ j, ∫ y, D j y ≤ μ) →
    (∀ j, (∫ y, D j y) * (∫ y, ρ j y ^ p g) ^ (1 / p g) *
      (volume (ball (x j) (L * groupRad (Real.log 2) (m j)))).toReal ^ (1 / Q g) ≤ μ * ν₂) →
    (∀ j, (∫ y, D j y ^ p g) ^ (1 / p g) *
      (volume (ball (x j) (L * groupRad (Real.log 2) (m j)))).toReal ^ (1 / Q g) ≤ μ₂) →
    (∀ j y, D j y ≠ 0 → ∀ z ∈ ball (x j) (groupRad (Real.log 2) (m j)), |u y - u z| ≤ O j) →
    (∀ j, ∀ y ∈ ball (x j) (groupRad (Real.log 2) (m j)),
      ∀ y' ∈ ball (x j) (groupRad (Real.log 2) (m j)), |u y - u y'| ≤ dd j) →
    ∀ φ ∈ testFunctions,
    ∑ j, ∫ y, D j y * (φ y + u y) ^ 2 ≤
      (5 + 20 * L ^ 2 * C₃) * ∑ j, (∫ y, D j y) * (∫ y, (φ y + u y) * ρ j y) ^ 2 +
      ∑ j, (∫ y, D j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2) +
      (5 * (μ * ν₂ + μ₂) * C₁ * g ^ (-C₁) * L ^ C₁ + 20 * L ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * μ) *
        ∫ y in siteRegion (Real.log 2) L x m, ‖fderiv ℝ φ y‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hA1⟩ := affine_A1
  obtain ⟨C₃, hC₃, hA3⟩ := affine_A3
  refine ⟨C₁, hC₁, C₃, hC₃, ?_⟩
  intro g hg hg1 L hL M μ μ₂ ν₂ hM hμ hμ₂ hν₂ ι _ x m hsep D ρ O dd u hu hD0 hDs hDp hDi hρm hρ0
    hρ1 hρs hρp hρnorm hmμ hmρ hmD hO hdd φ hφ
  have hφc : Continuous φ := hφ.1.continuous
  set R : ι → ℝ := fun j => groupRad (Real.log 2) (m j) with hR
  set A : ι → ℝ := fun j => ∫ y, (φ y + u y) * ρ j y
  set mj : ι → ℝ := fun j => ∫ y, D j y
  set b2 : ι → ℝ := fun j => R j ^ 2 * ‖fderiv ℝ (smoothOp (R j) φ) (x j)‖ ^ 2
  set Y : ι → ℝ := fun j => (⨍ y in ball (x j) (L * R j),
    |affineRem (R j) (x j) φ y| ^ (2 * Q g)) ^ (Q g)⁻¹
  set G : ℝ := ∫ y in siteRegion (Real.log 2) L x m, ‖fderiv ℝ φ y‖ ^ 2
  have hQ := LTFixedRank.Exps.Q_pos hg
  have hmj0 : ∀ j, 0 ≤ mj j := fun j => integral_nonneg (hD0 j)
  -- the bound at one site
  have hsite : ∀ j, ∫ y, D j y * (φ y + u y) ^ 2 ≤
      5 * (mj j * A j ^ 2) + 5 * (mj j * O j ^ 2) + 20 * L ^ 2 * (mj j * b2 j) +
        5 * (μ * ν₂ + μ₂) * Y j := by
    intro j
    have h := site_bound hg hφc hu hL (hD0 j) (hDs j) (hDp j) (hDi j) (hρ0 j) (hρ1 j) (hρs j)
      (hρp j) (hO j)
    set V := (volume (ball (x j) (L * R j))).toReal
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hX : (∫ y in ball (x j) (L * R j), |affineRem (R j) (x j) φ y| ^ (2 * Q g)) ^ (1 / Q g)
        = V ^ (1 / Q g) * Y j := by
      rw [setIntegral_eq_volume_mul_setAverage, Real.mul_rpow hV0
        (average_nonneg fun y => by positivity), one_div]
    rw [hX] at h
    have hY0 : 0 ≤ Y j := Real.rpow_nonneg (average_nonneg fun y => by positivity) _
    have h1 := hmρ j
    have h2 := hmD j
    have hk : 5 * ((∫ y, D j y) * (∫ y, ρ j y ^ p g) ^ (1 / p g) + (∫ y, D j y ^ p g) ^ (1 / p g)) *
        (V ^ (1 / Q g) * Y j) ≤ 5 * (μ * ν₂ + μ₂) * Y j := by
      have : ((∫ y, D j y) * (∫ y, ρ j y ^ p g) ^ (1 / p g) + (∫ y, D j y ^ p g) ^ (1 / p g)) *
          V ^ (1 / Q g) ≤ μ * ν₂ + μ₂ := by nlinarith
      nlinarith
    calc ∫ y, D j y * (φ y + u y) ^ 2
        ≤ 5 * (∫ y, D j y) * ((∫ y, (φ y + u y) * ρ j y) ^ 2 +
            4 * L ^ 2 * (R j * ‖fderiv ℝ (smoothOp (R j) φ) (x j)‖) ^ 2 + O j ^ 2) +
          5 * ((∫ y, D j y) * (∫ y, ρ j y ^ p g) ^ (1 / p g) + (∫ y, D j y ^ p g) ^ (1 / p g)) *
            (V ^ (1 / Q g) * Y j) := h
      _ ≤ 5 * (∫ y, D j y) * ((∫ y, (φ y + u y) * ρ j y) ^ 2 +
            4 * L ^ 2 * (R j * ‖fderiv ℝ (smoothOp (R j) φ) (x j)‖) ^ 2 + O j ^ 2) +
          5 * (μ * ν₂ + μ₂) * Y j := by linarith
      _ = _ := by simp only [mj, A, b2]; ring
  -- (A3) with the weights `m'_j`
  have hA3' := hA3 g hg hg1 (Real.log 2) le_rfl M hM x m hsep ρ hρm hρ0 hρ1
    (fun j y hy => hρs j y hy) hρnorm φ hφ u hu.measurable dd hdd mj μ hmj0 hmμ
  -- (A1)
  have hA1' := hA1 g hg hg1 (Real.log 2) le_rfl L hL x m hsep φ hφ
  -- the region of (A3) lies in the region of (A1)
  have hG1 : ∫ y in siteRegion (Real.log 2) 1 x m, ‖fderiv ℝ φ y‖ ^ 2 ≤ G := by
    have hint : Integrable fun y => ‖fderiv ℝ φ y‖ ^ 2 :=
      LTFixedRank.integrable_norm_fderiv_sq_of_mem hφ
    refine setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y => by positivity)
      (Eventually.of_forall fun y hy => ?_)
    simp only [siteRegion, mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨j, hj⟩ := hy
    exact ⟨j, hj.trans_le (by
      have := groupRad_pos (Real.log 2) (m j)
      nlinarith)⟩
  -- assemble
  have hsum : ∑ j, ∫ y, D j y * (φ y + u y) ^ 2 ≤
      5 * ∑ j, mj j * A j ^ 2 + 5 * ∑ j, mj j * O j ^ 2 + 20 * L ^ 2 * ∑ j, mj j * b2 j +
        5 * (μ * ν₂ + μ₂) * ∑ j, Y j := by
    calc ∑ j, ∫ y, D j y * (φ y + u y) ^ 2
        ≤ ∑ j, (5 * (mj j * A j ^ 2) + 5 * (mj j * O j ^ 2) + 20 * L ^ 2 * (mj j * b2 j) +
            5 * (μ * ν₂ + μ₂) * Y j) := Finset.sum_le_sum fun j _ => hsite j
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hb : ∑ j, mj j * b2 j ≤ C₃ * (1 + M) * g ^ (-C₃) * μ *
      (∫ y in siteRegion (Real.log 2) 1 x m, ‖fderiv ℝ φ y‖ ^ 2) +
      C₃ * (∑ j, mj j * A j ^ 2 + ∑ j, mj j * dd j ^ 2) := by
    refine hA3'.trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, A]
  have hY : ∑ j, Y j ≤ C₁ * g ^ (-C₁) * L ^ C₁ * G := hA1'
  have hg' : 0 ≤ g ^ (-C₃) := Real.rpow_nonneg hg.le _
  have hg'' : 0 ≤ g ^ (-C₁) := Real.rpow_nonneg hg.le _
  have hL' : 0 ≤ L ^ C₁ := Real.rpow_nonneg (by linarith) _
  have h1 : 20 * L ^ 2 * ∑ j, mj j * b2 j ≤ 20 * L ^ 2 * (C₃ * (1 + M) * g ^ (-C₃) * μ * G +
      C₃ * (∑ j, mj j * A j ^ 2 + ∑ j, mj j * dd j ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
    gcongr
  have h2 : 5 * (μ * ν₂ + μ₂) * ∑ j, Y j ≤ 5 * (μ * ν₂ + μ₂) * (C₁ * g ^ (-C₁) * L ^ C₁ * G) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have e : ∑ j, (∫ y, D j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2) =
      5 * ∑ j, mj j * O j ^ 2 + 20 * L ^ 2 * C₃ * ∑ j, mj j * dd j ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mj]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring
  rw [e]
  change ∑ j, ∫ y, D j y * (φ y + u y) ^ 2 ≤
      (5 + 20 * L ^ 2 * C₃) * ∑ j, mj j * A j ^ 2 +
      (5 * ∑ j, mj j * O j ^ 2 + 20 * L ^ 2 * C₃ * ∑ j, mj j * dd j ^ 2) +
      (5 * (μ * ν₂ + μ₂) * C₁ * g ^ (-C₁) * L ^ C₁ + 20 * L ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * μ) * G
  nlinarith

end LTSmallExp.Comparison.VeryFast
