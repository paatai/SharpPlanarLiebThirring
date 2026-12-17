import LTSmallExp.Comparison.Fields.Affine.Fourier

/-!
# Square functions, convolution algebra and bounded overlap

* `sum_sq_conv_le`: the Littlewood–Paley square function estimate for lacunary dilations of a
  mean-zero test kernel (proved by Plancherel in `Affine/Fourier.lean`);
* linearity and commutation of the convolutions `conv`;
* Young's inequality `‖ρ * W‖₂ ≤ ‖W‖₂` for probability kernels;
* bounded overlap of dilated disjoint disks: `Σ_j ∫_{B(x_j, cR)} G ≤ (c+1)² ∫ G`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-! ### The square function estimate -/

/-- **The Littlewood–Paley square function estimate.** Let `k` be a smooth compactly supported
kernel with `∫ k = 0`. For every lacunary family of scales `s_m = c e^{-mh}` (`h ≥ log 2`),
`Σ_m ‖k_{s_m} * F‖₂² ≤ C ‖F‖₂²`, with `C` depending only on `k`.

By Plancherel the left side is `∫ Σ_m |k̂(s_m ξ)|² |F̂(ξ)|² dξ`, and
`|k̂(η)| ≤ A min(|η|, |η|⁻¹)` (mean zero and smoothness of `k`), so for each `ξ` the sum over the
geometric progression `s_m |ξ|` (ratio `≥ 2`) is at most `8A²/3`; see
`sum_sq_conv_le_of_fourier`. It is the only input of the proof of (A1) beyond elementary
analysis (paper lines 1289–1317, where it is used implicitly). -/
theorem sum_sq_conv_le {k : Plane → ℝ} (hk : k ∈ testFunctions) (hk0 : ∫ y, k y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c → ∀ h : ℝ, Real.log 2 ≤ h → ∀ S : Finset ℤ,
      ∀ F ∈ testFunctions,
      ∑ m ∈ S, ∫ y, conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F y ^ 2 ≤ C * ∫ y, F y ^ 2 :=
  sum_sq_conv_le_of_fourier hk hk0

/-! ### Convolution algebra -/

theorem integrable_conv_integrand {k G : Plane → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hG : Continuous G) (z : Plane) : Integrable fun t => k t * G (z - t) := by
  have hcs : HasCompactSupport fun t => k t * G (z - t) := hkc.mul_right
  exact (hk.mul (hG.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hcs

theorem conv_sub_left {k₁ k₂ G : Plane → ℝ} (hk₁ : k₁ ∈ testFunctions) (hk₂ : k₂ ∈ testFunctions)
    (hG : Continuous G) (z : Plane) :
    conv (fun t => k₁ t - k₂ t) G z = conv k₁ G z - conv k₂ G z := by
  rw [conv, conv, conv, ← integral_sub (integrable_conv_integrand hk₁.1.continuous hk₁.2 hG z)
    (integrable_conv_integrand hk₂.1.continuous hk₂.2 hG z)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

theorem conv_sub_right {k G₁ G₂ : Plane → ℝ} (hk : k ∈ testFunctions) (hG₁ : Continuous G₁)
    (hG₂ : Continuous G₂) (z : Plane) :
    conv k (fun t => G₁ t - G₂ t) z = conv k G₁ z - conv k G₂ z := by
  rw [conv, conv, conv, ← integral_sub (integrable_conv_integrand hk.1.continuous hk.2 hG₁ z)
    (integrable_conv_integrand hk.1.continuous hk.2 hG₂ z)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

theorem conv_add_left {k₁ k₂ G : Plane → ℝ} (hk₁ : k₁ ∈ testFunctions) (hk₂ : k₂ ∈ testFunctions)
    (hG : Continuous G) (z : Plane) :
    conv (fun t => k₁ t + k₂ t) G z = conv k₁ G z + conv k₂ G z := by
  rw [conv, conv, conv, ← integral_add (integrable_conv_integrand hk₁.1.continuous hk₁.2 hG z)
    (integrable_conv_integrand hk₂.1.continuous hk₂.2 hG z)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

theorem conv_const_mul_right (k G : Plane → ℝ) (a : ℝ) (z : Plane) :
    conv k (fun t => a * G t) z = a * conv k G z := by
  rw [conv, conv, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

theorem dil_dil_half (s : ℝ) (k : Plane → ℝ) : dil s (dil (1 / 2) k) = dil (s / 2) k := by
  funext x
  simp only [dil, smul_smul]
  have e1 : (s ^ 2)⁻¹ * ((1 / 2 : ℝ) ^ 2)⁻¹ = ((s / 2) ^ 2)⁻¹ := by ring
  have e2 : (1 / 2 : ℝ)⁻¹ * s⁻¹ = (s / 2)⁻¹ := by ring
  rw [← mul_assoc, e1, e2]

/-- Convolutions of test functions commute: `k * (l * G) = l * (k * G)`. -/
theorem conv_conv_comm {k l G : Plane → ℝ} (hk : k ∈ testFunctions) (hl : l ∈ testFunctions)
    (hG : Continuous G) (z : Plane) : conv k (conv l G) z = conv l (conv k G) z := by
  have hkc := hk.1.continuous
  have hlc := hl.1.continuous
  set F : Plane → Plane → ℝ := fun t u => k t * (l u * G (z - t - u)) with hF
  have hFi : Integrable (uncurry F) (volume.prod volume) := by
    have hcont : Continuous (uncurry F) :=
      (hkc.comp continuous_fst).mul ((hlc.comp continuous_snd).mul
        (hG.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
    have hcs : HasCompactSupport (uncurry F) := by
      refine HasCompactSupport.intro (hk.2.isCompact.prod hl.2.isCompact) fun p hp => ?_
      simp only [uncurry, hF]
      rcases not_and_or.1 (show ¬(p.1 ∈ tsupport k ∧ p.2 ∈ tsupport l) from hp) with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, mul_zero]
    exact hcont.integrable_of_hasCompactSupport hcs
  have e1 : conv k (conv l G) z = ∫ t, ∫ u, F t u := by
    rw [conv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [conv, hF, ← integral_const_mul, sub_sub]
  have e2 : conv l (conv k G) z = ∫ u, ∫ t, F t u := by
    rw [conv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [conv, hF, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [sub_sub, add_comm u t]
    ring
  rw [e1, e2, integral_integral_swap hFi]

/-! ### Young's inequality for probability kernels -/

/-- `‖ρ * W‖₂ ≤ ‖W‖₂` for a probability kernel `ρ`. -/
theorem integral_sq_conv_le {ρ W : Plane → ℝ} (hρ : ρ ∈ testFunctions) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hW : W ∈ testFunctions) :
    ∫ z, conv ρ W z ^ 2 ≤ ∫ z, W z ^ 2 := by
  have hρc := hρ.1.continuous
  have hWc := hW.1.continuous
  have hW2 : (fun y => W y ^ 2) ∈ testFunctions :=
    ⟨hW.1.pow 2, hW.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)⟩
  have hpd : IsProbDensity ρ univ := ⟨hρc.measurable, hρ0, hρ1, subset_univ _⟩
  have hpt : ∀ z, conv ρ W z ^ 2 ≤ conv ρ (fun y => W y ^ 2) z := by
    intro z
    have h1 : Integrable fun t => W (z - t) * ρ t := by
      simpa only [mul_comm] using integrable_conv_integrand hρc hρ.2 hWc z
    have h2 : Integrable fun t => W (z - t) ^ 2 * ρ t := by
      simpa only [mul_comm] using
        integrable_conv_integrand (G := fun y => W y ^ 2) hρc hρ.2 (hWc.pow 2) z
    have := hpd.sq_integral_le h1 h2
    simp only [conv]
    simpa only [mul_comm] using this
  have hint : Integrable (conv ρ fun y => W y ^ 2) :=
    (conv_mem hρ hW2).1.continuous.integrable_of_hasCompactSupport (conv_mem hρ hW2).2
  calc ∫ z, conv ρ W z ^ 2 ≤ ∫ z, conv ρ (fun y => W y ^ 2) z :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = (∫ y, ρ y) * ∫ y, W y ^ 2 := by
        rw [conv_eq_convolution, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
          (hρc.integrable_of_hasCompactSupport hρ.2)
          (hW2.1.continuous.integrable_of_hasCompactSupport hW2.2)]
        simp
    _ = ∫ z, W z ^ 2 := by rw [hρ1, one_mul]

/-! ### Bounded overlap -/

open scoped Classical in
/-- At most `(c+1)²` of the dilates `B(x_j, cR)` of disjoint disks `B(x_j, R)` contain a point. -/
theorem card_filter_mem_ball_le {ι : Type*} (S : Finset ι) {x : ι → Plane} {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) (hdisj : (S : Set ι).PairwiseDisjoint fun j => ball (x j) R)
    (y : Plane) : ((S.filter fun j => y ∈ ball (x j) (c * R)).card : ℝ) ≤ (c + 1) ^ 2 := by
  classical
  set J := S.filter fun j => y ∈ ball (x j) (c * R)
  have hJd : (J : Set ι).PairwiseDisjoint fun j => ball (x j) R :=
    hdisj.subset (by intro j hj; exact (Finset.mem_filter.1 hj).1)
  have hsub : (⋃ j ∈ J, ball (x j) R) ⊆ ball y ((c + 1) * R) := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨j, hj, hz⟩ := hz
    have hj' := (Finset.mem_filter.1 hj).2
    rw [mem_ball] at hz hj' ⊢
    calc dist z y ≤ dist z (x j) + dist (x j) y := dist_triangle _ _ _
      _ < R + c * R := by rw [dist_comm (x j) y]; exact add_lt_add hz hj'
      _ = (c + 1) * R := by ring
  have hmeas := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hJd fun j _ => measurableSet_ball] at hmeas
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hmeas
  rw [ENNReal.toReal_sum fun j _ => measure_ball_lt_top.ne] at hreal
  simp only [volume_ball_toReal _ hR.le, volume_ball_toReal _ (by positivity : 0 ≤ (c + 1) * R),
    Finset.sum_const, nsmul_eq_mul] at hreal
  have hpos : 0 < Real.pi * R ^ 2 := by positivity
  have : (J.card : ℝ) * (Real.pi * R ^ 2) ≤ (c + 1) ^ 2 * (Real.pi * R ^ 2) := by
    calc (J.card : ℝ) * (Real.pi * R ^ 2) ≤ Real.pi * ((c + 1) * R) ^ 2 := hreal
      _ = (c + 1) ^ 2 * (Real.pi * R ^ 2) := by ring
  exact le_of_mul_le_mul_right this hpos

/-- Bounded overlap: `Σ_j ∫_{B(x_j, cR)} G ≤ (c+1)² ∫ G` for disjoint `B(x_j, R)` and `G ≥ 0`. -/
theorem sum_setIntegral_ball_le {ι : Type*} (S : Finset ι) {x : ι → Plane} {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) (hdisj : (S : Set ι).PairwiseDisjoint fun j => ball (x j) R)
    {G : Plane → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hG : Integrable G) :
    ∑ j ∈ S, ∫ y in ball (x j) (c * R), G y ≤ (c + 1) ^ 2 * ∫ y, G y := by
  classical
  have hind : ∀ j ∈ S, Integrable ((ball (x j) (c * R)).indicator G) :=
    fun j _ => hG.indicator measurableSet_ball
  calc ∑ j ∈ S, ∫ y in ball (x j) (c * R), G y
      = ∫ y, ∑ j ∈ S, (ball (x j) (c * R)).indicator G y := by
        rw [integral_finsetSum _ hind]
        exact Finset.sum_congr rfl fun j _ => (integral_indicator measurableSet_ball).symm
    _ ≤ ∫ y, (c + 1) ^ 2 * G y := by
        refine integral_mono (integrable_finsetSum _ hind) (hG.const_mul _) fun y => ?_
        have e : ∑ j ∈ S, (ball (x j) (c * R)).indicator G y =
            ((S.filter fun j => y ∈ ball (x j) (c * R)).card : ℝ) * G y := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hy : y ∈ ball (x j) (c * R)
          · simp [hy]
          · simp [hy]
        rw [e]
        exact mul_le_mul_of_nonneg_right (card_filter_mem_ball_le S hR hc hdisj y) (hG0 y)
    _ = (c + 1) ^ 2 * ∫ y, G y := integral_const_mul _ _

end LTSmallExp.Comparison.AffineApprox
