import LTSmallExp.Disks.Empty
import LTSmallExp.Disks.WellSet
import LTSmallExp.Disks.AvgMax

/-!
# Small averages (paper, lines 370–398)

**(avg)**: with `F = (Σ_j f_j²)^{1/2}`, `F_* = sup F`, `u = A_{2g²} F / F_*` (disk averages) and
`d₀ = dist(·, K)`: `u ≤ C α` where `d₀ ≤ e^{120T}`.

* `d₀ ≤ 2g` (`near_avg`): at `y ∈ K`, `X = Z 1_{B(y,g⁴)}` has price `≥ (1 - α)^p` by `(BS)`, so
  (disk) leaves price `O(α)` in `B(y, g)`, and `|G₁((Z - X) f)| ≤ C α F_*` on `supp X`. With
  `ψ = G₁((1 - D₀) f)`, `|∇ψ| ≤ C F_*`, pairing `f = ψ + G₁(Z f)` with `X v`, `v` a positive top
  eigenfunction of `G₁` on `L²(X dx)` with eigenvalue in `[1 - α, 1]`, gives `|ψ(y)| ≤ C α F_*`;
  averaging `|G₁(Z f)|` costs `C g L F_*` by (disk).
* `2g < D = d₀(x) < R₁ = R_*/16`: with circle means `𝓜_x` at radius `D/8`, `S = log(2R₁/g)` and
  `b = (log(2d₀/g)/S)^{1/2}`: `u(x) - 𝓜_x u ≤ C α^{-10} g S` (the disk Green inequality
  `setAverage_le_circleMean_add`, and (empty) on `B(x, D/4)`) and `b(x) - 𝓜_x b ≥ 2⁻¹⁸ S⁻²`
  (`distBarrier_circleMean_le`). Since `g α^{-10} S³ = o(1)` (`small_scales`), `u - Cα - b` has
  no positive maximum (`nonpos_of_le_circleMean_sub`), and `b ≤ α` up to `e^{120T}`.
Plan: `docs/blueprint/disks.md`, Section 4.3.
-/

open MeasureTheory Metric Filter Topology Set Real

noncomputable section

namespace LTSmallExp.Disks

/-- **(avg)** (paper, lines 370–398): near `K` the averages of `F` over disks of radius `2g²`
are at most `C α F_*`. -/
theorem avg : ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ (m : ℕ) (k : Fin m → ℝ) (f : Fin m → Plane → ℝ), ElFields g lam ε C₀ Z m k f →
        ∀ x, infDist x (wellSet g Z) ≤ Real.exp (120 * Scales.T g) →
          ⨍ y in ball x (2 * g ^ 2), √(∑ j, f j y ^ 2) ≤
            C * alpha g * ⨆ y, √(∑ j, f j y ^ 2) := by
  intro C₀ hC₀
  obtain ⟨C₁, hC₁, hnear⟩ := near_avg
  refine ⟨C₁ + 1, by positivity, ?_⟩
  filter_upwards [hnear, empty, wellSet_nonempty, small_scales, self_mem_nhdsWithin]
    with g hgnear hgempty hgK hgs (hg0 : 0 < g)
  intro n Cs lam ε Z hZ hε m k f hf x hx
  obtain ⟨hg256, hS2, hSsmall, hSfinal⟩ := hgs
  have hg1 : g ≤ 1 := by linarith
  have hε8 : ε ≤ 1 / 8 :=
    hε.trans ((pow_le_of_le_one hg0.le hg1 (by norm_num)).trans (by linarith))
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hZ0 := hZp.nonneg
  have hq : (1 : ℝ) < 1 + g := by linarith
  have hKne := hgK n Cs lam ε Z hZ hε8
  have hα0 : 0 ≤ alpha g := by
    rw [alpha]
    have : 0 ≤ log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
    positivity
  -- the field strength
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    have := hf.cont
    fun_prop
  have hFb : ∀ y, F y ≤ C₀ / g := fun y => by
    rw [hF]
    calc √(∑ j, f j y ^ 2) ≤ √((C₀ / g) ^ 2) := Real.sqrt_le_sqrt (hf.le y)
      _ = C₀ / g := Real.sqrt_sq (by positivity)
  have hbdd : BddAbove (range F) := ⟨C₀ / g, by rintro _ ⟨y, rfl⟩; exact hFb y⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⨆ y, F y := ⟨_, rfl⟩
  have hFM : ∀ y, F y ≤ M := fun y => hM ▸ le_ciSup hbdd y
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := (hF0 0).trans (hFM 0)
  have hFM' : ∀ y, √(∑ j, f j y ^ 2) ≤ M := fun y => by
    have := hFM y
    rwa [hF] at this
  have hFabs : ∀ y, |F y| ≤ M := fun y => by rw [abs_of_nonneg (hF0 y)]; exact hFM y
  -- the disk averages
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * g ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨A, hA⟩ : ∃ A : Plane → ℝ, A = fun z => ⨍ y in ball z r, F y := ⟨_, rfl⟩
  have hAc : Continuous A := hA ▸ continuous_setAverage_ball hFc hFabs hr0
  have hAM : ∀ z, A z ≤ M := fun z => by
    rw [hA]
    exact setAverage_ball_le z hr0 (IntegrableOn.of_bound measure_ball_lt_top
      hFc.aestronglyMeasurable.restrict M (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hFabs y)) hFM
  have hgoal : ⨍ y in ball x (2 * g ^ 2), √(∑ j, f j y ^ 2) = A x := by rw [hA, hr, hF]
  have hMeq : (⨆ y, √(∑ j, f j y ^ 2)) = M := by rw [hM, hF]
  rw [hgoal, hMeq]
  -- the case `M = 0`
  rcases hM0.eq_or_lt with hM00 | hMpos
  · rw [← hM00, mul_zero]
    have := hAM x
    rwa [← hM00] at this
  -- the scales
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / g) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = log (2 * (Rstar g / 16) / g) := ⟨_, rfl⟩
  rw [← hS] at hS2 hSfinal
  rw [← hS, ← hL] at hSsmall
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
  have hR0 : 0 < Rstar g := Real.exp_pos _
  have hT0 : 0 ≤ Scales.T g := Real.rpow_nonneg hg0.le _
  obtain ⟨K, hK⟩ : ∃ K, K = wellSet g Z := ⟨_, rfl⟩
  rw [← hK] at hKne hx
  obtain ⟨b, hb⟩ : ∃ b : Plane → ℝ, b = distBarrier g S K := ⟨_, rfl⟩
  have hbc : Continuous b := hb ▸ continuous_distBarrier g S K
  have hb0 : ∀ z, 0 ≤ b z := fun z => hb ▸ distBarrier_nonneg g S K z
  -- the gap between the barrier drop and the error of the submean inequality
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = (2 * π)⁻¹ * (S + L + 2) * (L ^ 10 * g) := ⟨_, rfl⟩
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = 1 / (2 ^ 18 * S ^ 2) - E₀ := ⟨_, rfl⟩
  have hδpos : 0 < δ₀ := by
    have hP : 0 < 2 ^ 18 * S ^ 2 := by positivity
    have h1 : E₀ * (2 ^ 18 * S ^ 2) ≤ (2 * π)⁻¹ := by
      rw [hE₀]
      calc (2 * π)⁻¹ * (S + L + 2) * (L ^ 10 * g) * (2 ^ 18 * S ^ 2) =
            (2 * π)⁻¹ * (2 ^ 18 * S ^ 2 * (S + L + 2) * L ^ 10 * g) := by ring
        _ ≤ (2 * π)⁻¹ * 1 := by gcongr
        _ = (2 * π)⁻¹ := mul_one _
    have h2 : (2 * π)⁻¹ < 1 := by
      rw [inv_lt_one₀ (by positivity)]
      linarith [Real.pi_gt_three]
    have h3 : E₀ < 1 / (2 ^ 18 * S ^ 2) := by rw [lt_div_iff₀ hP]; linarith
    rw [hδ₀]
    linarith
  -- the maximum principle for `Φ = A - M C₁ α - M b`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Plane → ℝ, Φ = fun z => A z - M * C₁ * alpha g - M * b z := ⟨_, rfl⟩
  have hΦc : Continuous Φ := by rw [hΦ]; fun_prop
  have hΦz : ∀ z, Φ z = A z - M * C₁ * alpha g - M * b z := fun z => by rw [hΦ]
  have hΦM : ∀ z, Φ z ≤ M := fun z => by
    rw [hΦz z]
    have h1 := hAM z
    have h2 : 0 ≤ M * C₁ * alpha g := by positivity
    have h3 : 0 ≤ M * b z := mul_nonneg hM0 (hb0 z)
    linarith
  have hstep : ∀ z, 0 < Φ z → ∃ ρ, Φ z ≤ circleMean Φ z ρ - M * δ₀ := by
    intro z hz
    obtain ⟨D, hD⟩ : ∃ D, D = infDist z K := ⟨_, rfl⟩
    have hAz : A z = ⨍ y in ball z (2 * g ^ 2), √(∑ j, f j y ^ 2) := by rw [hA, hr, hF]
    have hD2 : 2 * g < D := by
      by_contra h
      push Not at h
      have h1 := hgnear n Cs lam ε Z hZ hε C₀ m k f hf M hFM' z (by rw [← hK, ← hD]; exact h)
      rw [← hAz] at h1
      have h2 : 0 ≤ M * b z := mul_nonneg hM0 (hb0 z)
      have h3 := hΦz z
      have h4 : C₁ * alpha g * M = M * C₁ * alpha g := by ring
      linarith
    have hDR : D < Rstar g / 16 := by
      by_contra h
      push Not at h
      have hb1 : 1 ≤ b z := by
        rw [hb, distBarrier, ← hD]
        have h1 : S ≤ log (max (2 * D / g) 1) := by
          rw [hS]
          apply Real.log_le_log (div_pos (mul_pos two_pos (div_pos hR0 (by norm_num))) hg0)
          refine le_trans ?_ (le_max_left _ _)
          exact div_le_div_of_nonneg_right (by linarith) hg0.le
        have h2 : 1 ≤ log (max (2 * D / g) 1) / S := by
          rw [le_div_iff₀ (by linarith)]; linarith
        calc (1 : ℝ) = √1 := Real.sqrt_one.symm
          _ ≤ _ := Real.sqrt_le_sqrt h2
      have h1 := hAM z
      have h2 : 0 ≤ M * C₁ * alpha g := by positivity
      have h3 : M ≤ M * b z := le_mul_of_one_le_right hM0 hb1
      have h4 := hΦz z
      linarith
    refine ⟨D / 8, ?_⟩
    have hρ : 0 < D / 8 := by linarith
    have hsub : A z ≤ circleMean A z (D / 8) +
        (2 * π)⁻¹ * M * (log⁺ (D / 8 / r) + 2) * ∫ w in ball z (D / 8 + r), Z w := by
      have e : A = fun w => ⨍ y in ball w r, √(∑ j, f j y ^ 2) := by rw [hA, hF]
      rw [e]
      exact setAverage_le_circleMean_add hf.k_pos hq hZp.measurable hZ0 hZp.memLp hf.cont hFM'
        hf.eq z hr0 hρ
    -- the mass near `z`
    have hmass : ∫ w in ball z (D / 8 + r), Z w ≤ L ^ 10 * g := by
      have hdisj : Disjoint (ball z (4 * (D / 4))) (wellSet g Z) := by
        rw [show 4 * (D / 4) = D by ring, ← hK]
        refine Set.disjoint_left.2 fun w hw hwK => ?_
        have h1 := infDist_le_dist_of_mem (x := z) hwK
        rw [← hD] at h1
        have h2 := mem_ball.1 hw
        rw [dist_comm] at h2
        linarith
      have h1 := hgempty n Cs lam ε Z hZ hε z (D / 4) (by linarith) (by linarith) hdisj
      rw [← hL] at h1
      refine le_trans (setIntegral_mono_set (integrableOn_ball_of_memLp hq.le hZp.memLp z (D / 4))
        (Eventually.of_forall fun w => hZ0 w)
        (ball_subset_ball ?_ : ball z (D / 8 + r) ⊆ ball z (D / 4)).eventuallySubset) h1
      rw [hr]
      nlinarith
    have hmass0 : 0 ≤ ∫ w in ball z (D / 8 + r), Z w :=
      setIntegral_nonneg measurableSet_ball fun w _ => hZ0 w
    -- the logarithm
    have hlog : log⁺ (D / 8 / r) ≤ S + L := by
      show max 0 (log (D / 8 / r)) ≤ S + L
      refine max_le (by linarith) ?_
      have h1 : D / 8 / r ≤ (2 * (Rstar g / 16) / g) * (1 / g) := by
        rw [hr, div_le_iff₀ (by positivity)]
        have : (2 * (Rstar g / 16) / g) * (1 / g) * (2 * g ^ 2) = Rstar g / 4 := by
          field_simp
          ring
        rw [this]
        linarith
      calc log (D / 8 / r) ≤ log ((2 * (Rstar g / 16) / g) * (1 / g)) :=
            Real.log_le_log (div_pos hρ hr0) h1
        _ = S + L := by
            rw [Real.log_mul (div_pos (mul_pos two_pos (div_pos hR0 (by norm_num))) hg0).ne'
              (by positivity), ← hS, ← hL]
    -- the error term
    have hE : (2 * π)⁻¹ * M * (log⁺ (D / 8 / r) + 2) * ∫ w in ball z (D / 8 + r), Z w ≤
        M * E₀ := by
      rw [hE₀]
      have h1 : 0 ≤ log⁺ (D / 8 / r) + 2 := by
        have := Real.posLog_nonneg (x := D / 8 / r)
        linarith
      calc (2 * π)⁻¹ * M * (log⁺ (D / 8 / r) + 2) * ∫ w in ball z (D / 8 + r), Z w
          ≤ (2 * π)⁻¹ * M * (S + L + 2) * (L ^ 10 * g) := by
            apply mul_le_mul _ hmass hmass0 (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = M * ((2 * π)⁻¹ * (S + L + 2) * (L ^ 10 * g)) := by ring
    -- the barrier
    have hbar := distBarrier_circleMean_le hg0 hS2 hKne (x := z) (by rw [← hD]; exact hD2)
      (by
        rw [← hD, hS]
        exact Real.log_le_log (div_pos (by linarith) hg0)
          (div_le_div_of_nonneg_right (by linarith) hg0.le))
    rw [← hD, ← hb] at hbar
    have hlin := circleMean_sub_sub hAc hbc (M * C₁ * alpha g) M z (D / 8)
    rw [← hΦ] at hlin
    rw [hlin, hΦz z, hδ₀]
    have h1 := mul_le_mul_of_nonneg_left hbar hM0
    rw [mul_sub] at h1 ⊢
    linarith
  have hΦx := nonpos_of_le_circleMean_sub hΦc hΦM (mul_pos hMpos hδpos) hstep x
  have hbx : b x ≤ alpha g := by
    rw [hb]
    exact distBarrier_le_alpha hg0 (by linarith) hT0 (by linarith) hSfinal hx
  rw [hΦz x] at hΦx
  have h1 : M * b x ≤ M * alpha g := mul_le_mul_of_nonneg_left hbx hM0
  nlinarith

end LTSmallExp.Disks
