import LTFixedRank.Screen.Component.Harmtest

/-!
# An `L²` interior gradient estimate for `Δh = k²h`

If `h` is smooth on the disc `B(x₀, R)` with `Δh = k² h` there (`k > 0`) and `h ∈ L²(B(x₀, R))`,
then on `B(x₀, R/8)`

    |h(x) - h(y)| ≤ C R⁻² ‖h‖_{L²(B(x₀,R))} |x - y|,     |∇h| ≤ C R⁻² ‖h‖_{L²(B(x₀,R))},

with an absolute constant `C`, uniformly in `k`; it is used for `(far)` (paper, lines 230–238).

As for the supremum version `LTFixedRank.kHarmonic_lipschitz`, `h` is localized to a test
function `H` equal to `h` on `B(x₀, 7R/8)`. With cutoffs `η = 1` on `B̄(x₀, R/2)`, supported in
`B̄(x₀, 5R/8)`, and `θ = 1` on `B̄(x₀, 5R/8)`, supported in `B̄(x₀, 3R/4)`, the representation
`ηH = G_k * src`, `src = -2∇η·∇H - H Δη`, gives the Lipschitz constant `(2π R/4)⁻¹ ∫ |src|` on
`B(x₀, R/4)`. Cauchy–Schwarz and Caccioppoli's inequality `∫ θ²|∇H|² ≤ 16 ∫ |∇θ|² H²` bound
`∫ |∇η| |θ| |∇H|` and `∫ |Δη| |θ H|` by `C R⁻¹ ‖h‖_{L²(B(x₀,R))}`.
-/

open MeasureTheory Metric
open scoped Real Laplacian ContDiff

noncomputable section

namespace LTSmallExp

open LTFixedRank

/-- An integral over the plane of a function vanishing off `tsupport θ ⊆ B(x₀, R)` and bounded by
`c h²` on `tsupport θ` is at most `c ∫_{B(x₀,R)} h²`. -/
theorem integral_le_mul_setIntegral_sq {F h θ : Plane → ℝ} {x₀ : Plane} {R c : ℝ} (hc : 0 ≤ c)
    (hF : Integrable F) (hh : IntegrableOn (fun z => h z ^ 2) (ball x₀ R))
    (hθ : tsupport θ ⊆ ball x₀ R) (hF0 : ∀ y, y ∉ tsupport θ → F y = 0)
    (hFh : ∀ y ∈ tsupport θ, F y ≤ c * h y ^ 2) :
    ∫ y, F y ≤ c * ∫ y in ball x₀ R, h y ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x₀ R) fun y hy =>
    hF0 y fun h' => hy (hθ h'), ← integral_const_mul]
  refine setIntegral_mono_on hF.integrableOn (hh.const_mul c) measurableSet_ball fun y _ => ?_
  by_cases hy : y ∈ tsupport θ
  · exact hFh y hy
  · rw [hF0 y hy]; positivity

/-- **Local `L²` Lipschitz bound.** If `H` is a test function with `ΔH = k² H` and `H = h` on
`B(x₀, 7R/8)`, then on `B(x₀, R/4)`
`|H z - H z'| ≤ (32A² + 2A) R⁻² ‖h‖_{L²(B(x₀,R))} |z - z'|`, where `A` bounds the first and
second derivatives of the two reference bumps. -/
theorem lipschitz_of_local_L2 {H h : Plane → ℝ} (hH : H ∈ testFunctions) {k : ℝ} (hk : 0 < k)
    {x₀ : Plane} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (heq : ∀ y ∈ ball x₀ (7 / 8 * R), Δ H y = k ^ 2 * H y)
    (hHh : ∀ y ∈ ball x₀ (7 / 8 * R), H y = h y)
    (hh : IntegrableOn (fun z => h z ^ 2) (ball x₀ R))
    (hA11 : ∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y‖ ≤ A)
    (hA12 : ∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y| ≤ A)
    (hA21 : ∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y‖ ≤ A)
    (hA22 : ∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y| ≤ A)
    {z z' : Plane} (hz : z ∈ ball x₀ (R / 4)) (hz' : z' ∈ ball x₀ (R / 4)) :
    |H z - H z'| ≤ (32 * A ^ 2 + 2 * A) / R ^ 2 * √(∫ y in ball x₀ R, h y ^ 2) * ‖z - z'‖ := by
  have hb1 := bump01_mem (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)
  have hb2 := bump01_mem (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4)
  set η := rescaleFn (bump01 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8))
    x₀ R
  set θ := rescaleFn (bump01 (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4))
    x₀ R
  have hη : η ∈ testFunctions := rescale_mem hb1 x₀ hR
  have hθ : θ ∈ testFunctions := rescale_mem hb2 x₀ hR
  have hηs : tsupport η ⊆ closedBall x₀ (R * (5 / 8)) :=
    tsupport_rescale_subset (tsupport_bump01 _ _).subset x₀ hR
  have hθs : tsupport θ ⊆ closedBall x₀ (R * (3 / 4)) :=
    tsupport_rescale_subset (tsupport_bump01 _ _).subset x₀ hR
  have hin : ∀ {c : ℝ}, c < 7 / 8 → closedBall x₀ (R * c) ⊆ ball x₀ (7 / 8 * R) := fun hc =>
    closedBall_subset_ball (by nlinarith)
  have hθB : tsupport θ ⊆ ball x₀ R := fun y hy =>
    ball_subset_ball (by linarith) (hin (by norm_num) (hθs hy))
  have hηeq : ∀ y ∈ tsupport η, Δ H y = k ^ 2 * H y := fun y hy =>
    heq y (hin (by norm_num) (hηs hy))
  have hθeq : ∀ y ∈ tsupport θ, Δ H y = k ^ 2 * H y := fun y hy =>
    heq y (hin (by norm_num) (hθs hy))
  have hθh : ∀ y ∈ tsupport θ, H y = h y := fun y hy => hHh y (hin (by norm_num) (hθs hy))
  have hη1 : ∀ y ∈ ball x₀ (2 * (R / 4)), η y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one _ _ hy) x₀ hR (by
      rw [mem_ball, dist_eq_norm] at hy; linarith)
  have hθ1 : ∀ y ∈ tsupport η, θ y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one _ _ hy) x₀ hR (by
      have := hηs hy; rw [mem_closedBall, dist_eq_norm] at this; linarith)
  have hθb : ∀ y, |θ y| ≤ 1 := fun y => abs_bump01_le _ _ _
  obtain ⟨hDη, hΔη⟩ := rescale_bounds hb1 hA11 hA12 x₀ hR
  obtain ⟨hDθ, -⟩ := rescale_bounds hb2 hA21 hA22 x₀ hR
  have hcore := lipschitz_core hη hH hk hηeq (by positivity : 0 < R / 4) hη1 hz hz'
  set N := ∫ y in ball x₀ R, h y ^ 2
  have hN : 0 ≤ N := setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  -- the source term
  have hcDη : Continuous fun y => ‖fderiv ℝ η y‖ := (hη.1.continuous_fderiv (by decide)).norm
  have hcDH : Continuous fun y => ‖fderiv ℝ H y‖ := (hH.1.continuous_fderiv (by decide)).norm
  have hcDθ : Continuous fun y => ‖fderiv ℝ θ y‖ := (hθ.1.continuous_fderiv (by decide)).norm
  have hsDη : HasCompactSupport fun y => ‖fderiv ℝ η y‖ := (hη.2.fderiv (𝕜 := ℝ)).norm
  have hcΔη : Continuous (Δ η) := continuous_laplacian (hη.1.of_le (by decide))
  have hsΔη : HasCompactSupport (Δ η) :=
    HasCompactSupport.intro hη.2 fun y hy => laplacian_eq_zero_of_notMem hy
  set I₁ := ∫ y, ‖fderiv ℝ η y‖ * (|θ y| * ‖fderiv ℝ H y‖)
  set I₂ := ∫ y, |Δ η y| * (|θ y| * |H y|)
  have hint1 : Integrable fun y => ‖fderiv ℝ η y‖ * (|θ y| * ‖fderiv ℝ H y‖) :=
    integrable_of_hasCompactSupport_left hcDη hsDη (hθ.1.continuous.abs.mul hcDH)
  have hint2 : Integrable fun y => |Δ η y| * (|θ y| * |H y|) :=
    integrable_of_hasCompactSupport_left hcΔη.abs hsΔη.abs
      (hθ.1.continuous.abs.mul hH.1.continuous.abs)
  have hsrc : ∫ y, |srcTerm η H y| ≤ 4 * I₁ + I₂ := by
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
    refine integral_mono ((continuous_srcTerm hη hH).abs.integrable_of_hasCompactSupport
      (hasCompactSupport_srcTerm hη).abs) ((hint1.const_mul _).add hint2) fun y => ?_
    by_cases hy : y ∈ tsupport η
    · have hS := abs_sum_fderiv_pb_le (fderiv ℝ η y) (fderiv ℝ H y)
      simp only [srcTerm, hθ1 y hy, abs_one, one_mul]
      calc |-(2 * ∑ i, fderiv ℝ η y (pb i) * fderiv ℝ H y (pb i)) - H y * Δ η y|
          ≤ 2 * |∑ i, fderiv ℝ η y (pb i) * fderiv ℝ H y (pb i)| + |H y| * |Δ η y| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_neg, abs_mul, abs_two, abs_mul]
        _ ≤ 2 * (2 * (‖fderiv ℝ η y‖ * ‖fderiv ℝ H y‖)) + |H y| * |Δ η y| := by gcongr
        _ = _ := by ring
    · rw [srcTerm_eq_zero_of_notMem hy, abs_zero]
      positivity
  -- the local `L²` quantities
  have hθH : ∫ y, ‖fderiv ℝ θ y‖ ^ 2 * H y ^ 2 ≤ (A / R) ^ 2 * N := by
    refine integral_le_mul_setIntegral_sq (by positivity)
      (((hcDθ.pow 2).mul (hH.1.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hθ.2 fun y hy => by simp [fderiv_eq_zero_of_notMem hy]))
      hh hθB (fun y hy => by simp [fderiv_eq_zero_of_notMem hy]) fun y hy => ?_
    rw [← hθh y hy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hDθ y) 2) (sq_nonneg _)
  have hθH2 : ∫ y, θ y ^ 2 * H y ^ 2 ≤ 1 * N := by
    refine integral_le_mul_setIntegral_sq zero_le_one
      (((hθ.1.continuous.pow 2).mul (hH.1.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hθ.2 fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]))
      hh hθB (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) fun y hy => ?_
    rw [← hθh y hy, one_mul]
    have : θ y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hθb y)
    nlinarith [sq_nonneg (H y)]
  -- `I₁ ≤ 8A² R⁻¹ √N` by Cauchy–Schwarz and Caccioppoli
  have hDη2 : ∫ y, ‖fderiv ℝ η y‖ ^ 2 ≤ (A / R) ^ 2 * (π * R ^ 2) :=
    integral_le_of_bound (x := x₀) (by positivity)
      (fun y => pow_le_pow_left₀ (norm_nonneg _) (hDη y) 2)
      hR.le fun y hy => by
        rw [fderiv_eq_zero_of_notMem fun h' => hy (by
          have := hηs h'; exact closedBall_subset_closedBall (by nlinarith) this)]; simp
  have hcac := caccioppoli hH hθ hθeq
  have hI₁sq := sq_integral_mul_le (a := fun y => ‖fderiv ℝ η y‖)
    (b := fun y => |θ y| * ‖fderiv ℝ H y‖) hcDη hsDη (hθ.1.continuous.abs.mul hcDH)
    (hθ.2.abs.mul_right) (fun y => norm_nonneg _) (fun y => by positivity)
  have eb : ∫ y, (|θ y| * ‖fderiv ℝ H y‖) ^ 2 = ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 := by
    congr 1; ext y; rw [mul_pow, sq_abs]
  rw [eb] at hI₁sq
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun y => by positivity
  have hI₁ : I₁ ≤ 8 * A ^ 2 / R * √N := by
    have hsq : I₁ ^ 2 ≤ (8 * A ^ 2 / R * √N) ^ 2 := by
      calc I₁ ^ 2 ≤ (∫ y, ‖fderiv ℝ η y‖ ^ 2) * ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 := hI₁sq
        _ ≤ ((A / R) ^ 2 * (π * R ^ 2)) * (16 * ((A / R) ^ 2 * N)) :=
            mul_le_mul hDη2 (hcac.trans (by linarith)) (integral_nonneg fun y => by positivity)
              (by positivity)
        _ ≤ (8 * A ^ 2 / R * √N) ^ 2 := by
            have e1 : ((A / R) ^ 2 * (π * R ^ 2)) * (16 * ((A / R) ^ 2 * N)) =
                16 * π * (A ^ 4 * N / R ^ 2) := by field_simp
            have e2 : (8 * A ^ 2 / R * √N) ^ 2 = 64 * (A ^ 4 * N / R ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hN]; field_simp; ring
            rw [e1, e2]
            have : 0 ≤ A ^ 4 * N / R ^ 2 := by positivity
            nlinarith [Real.pi_le_four]
    exact (pow_le_pow_iff_left₀ hI₁0 (by positivity) two_ne_zero).1 hsq
  -- `I₂ ≤ 2A R⁻¹ √N` by Cauchy–Schwarz
  have hΔη2 : ∫ y, (Δ η y) ^ 2 ≤ (A / R ^ 2) ^ 2 * (π * R ^ 2) :=
    integral_le_of_bound (x := x₀) (by positivity)
      (fun y => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔη y) 2)
      hR.le fun y hy => by
        rw [laplacian_eq_zero_of_notMem fun h' => hy (by
          have := hηs h'; exact closedBall_subset_closedBall (by nlinarith) this)]; simp
  have hI₂sq := sq_integral_mul_le (a := fun y => |Δ η y|) (b := fun y => |θ y| * |H y|)
    hcΔη.abs hsΔη.abs (hθ.1.continuous.abs.mul hH.1.continuous.abs) hθ.2.abs.mul_right
    (fun y => abs_nonneg _) (fun y => by positivity)
  have ea : ∫ y, |Δ η y| ^ 2 = ∫ y, (Δ η y) ^ 2 := by congr 1; ext y; rw [sq_abs]
  have eb2 : ∫ y, (|θ y| * |H y|) ^ 2 = ∫ y, θ y ^ 2 * H y ^ 2 := by
    congr 1; ext y; rw [mul_pow, sq_abs, sq_abs]
  rw [ea, eb2] at hI₂sq
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun y => by positivity
  have hI₂ : I₂ ≤ 2 * A / R * √N := by
    have hsq : I₂ ^ 2 ≤ (2 * A / R * √N) ^ 2 := by
      calc I₂ ^ 2 ≤ (∫ y, (Δ η y) ^ 2) * ∫ y, θ y ^ 2 * H y ^ 2 := hI₂sq
        _ ≤ ((A / R ^ 2) ^ 2 * (π * R ^ 2)) * (1 * N) :=
            mul_le_mul hΔη2 hθH2 (integral_nonneg fun y => by positivity) (by positivity)
        _ ≤ (2 * A / R * √N) ^ 2 := by
            have e1 : ((A / R ^ 2) ^ 2 * (π * R ^ 2)) * (1 * N) = π * (A ^ 2 * N / R ^ 2) := by
              field_simp
            have e2 : (2 * A / R * √N) ^ 2 = 4 * (A ^ 2 * N / R ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hN]; field_simp; ring
            rw [e1, e2]
            have : 0 ≤ A ^ 2 * N / R ^ 2 := by positivity
            nlinarith [Real.pi_le_four]
    exact (pow_le_pow_iff_left₀ hI₂0 (by positivity) two_ne_zero).1 hsq
  calc |H z - H z'| ≤ ‖z - z'‖ / (2 * π * (R / 4)) * ∫ y, |srcTerm η H y| := hcore
    _ ≤ ‖z - z'‖ / (2 * π * (R / 4)) * (4 * (8 * A ^ 2 / R * √N) + 2 * A / R * √N) := by
        gcongr; linarith
    _ = 2 / π * ((32 * A ^ 2 + 2 * A) / R ^ 2 * √N * ‖z - z'‖) := by field_simp; ring
    _ ≤ 1 * ((32 * A ^ 2 + 2 * A) / R ^ 2 * √N * ‖z - z'‖) := by
        gcongr
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    _ = _ := one_mul _

/-- **`L²` interior gradient estimate** for `Δh = k²h` on `B(x₀, R)`: on `B(x₀, R/8)`, `h` is
Lipschitz with constant `C R⁻² ‖h‖_{L²(B(x₀,R))}` and `|∇h| ≤ C R⁻² ‖h‖_{L²(B(x₀,R))}`, with an
absolute constant `C`. -/
theorem kHarmonic_lipschitz_L2 : ∃ C : ℝ, 0 < C ∧ ∀ {k R : ℝ} {h : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < R → LTFixedRank.KHarmonicOn k h x₀ R →
    IntegrableOn (fun z => h z ^ 2) (Metric.ball x₀ R) →
    (∀ x ∈ Metric.ball x₀ (R / 8), ∀ y ∈ Metric.ball x₀ (R / 8),
      |h x - h y| ≤ C / R ^ 2 * Real.sqrt (∫ z in Metric.ball x₀ R, h z ^ 2) * dist x y) ∧
    ∀ x ∈ Metric.ball x₀ (R / 8),
      ‖fderiv ℝ h x‖ ≤ C / R ^ 2 * Real.sqrt (∫ z in Metric.ball x₀ R, h z ^ 2) := by
  obtain ⟨A, hA, hA11, hA12, hA21, hA22⟩ := exists_cutoff_const
  refine ⟨32 * A ^ 2 + 2 * A + 1, by positivity, fun {k R h x₀} hk hR hh hint => ?_⟩
  obtain ⟨H, hH, hHh, hHeq, -⟩ := exists_localize hR hh
  set N := ∫ z in ball x₀ R, h z ^ 2
  have hlip : ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8),
      |h x - h y| ≤ (32 * A ^ 2 + 2 * A + 1) / R ^ 2 * √N * dist x y := by
    intro x hx y hy
    have hx' : x ∈ ball x₀ (R / 4) := ball_subset_ball (by linarith) hx
    have hy' : y ∈ ball x₀ (R / 4) := ball_subset_ball (by linarith) hy
    rw [← hHh x (ball_subset_ball (by linarith) hx'), ← hHh y (ball_subset_ball (by linarith) hy'),
      dist_eq_norm]
    refine (lipschitz_of_local_L2 hH hk hR hA hHeq hHh hint hA11 hA12 hA21 hA22 hx' hy').trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (norm_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hlip, fun x hx => ?_⟩
  have hK : 0 ≤ (32 * A ^ 2 + 2 * A + 1) / R ^ 2 * √N := by positivity
  have hLip : LipschitzOnWith (Real.toNNReal ((32 * A ^ 2 + 2 * A + 1) / R ^ 2 * √N)) h
      (ball x₀ (R / 8)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, Real.coe_toNNReal _ hK]
      exact hlip a ha b hb
  have := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hLip
  rwa [Real.coe_toNNReal _ hK] at this

end LTSmallExp
