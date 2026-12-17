import LTFixedRank.Screen.Component.PointSource.Ratio
import LTFixedRank.Screen.Component.Exterior.Bound
import LTFixedRank.Spectral.FreeResolvent

/-!
# The interior test function `χ d_x` and its capacity energy

Paper, Section 3.1, proof of `(response_norm)`: on `B(0, S/4)` the function
`d_x = K₀(k|· - x|)/K₀(k|x|) - 1` (`dx`) has `|d_x| ≤ C/ℓ`, `|∇d_x| ≤ C/(Sℓ)` and
`|D²d_x| ≤ C(k² + 1/(S²ℓ))`; with the cutoff `χ = cutoffIn (S/8)` (one on `B(0, S/8)`, zero off
`B(0, S/4)`) the test function `φ = χ d_x` (`interiorFn`) has `𝓔(φ) ≤ K/ℓ²`
(`exists_capEnergy_interior_le`).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace PointSource

/-! ### The cutoff -/

lemma cutoffIn_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) : cutoffIn R x = 1 := by
  simp only [cutoffIn, cutIn₁]
  rw [cutAngle_of_norm_le (by rw [norm_inv_smul hR, div_le_one hR]; exact hx), Real.cos_zero]

lemma cutoffIn_nonneg (R : ℝ) (x : Plane) : 0 ≤ cutoffIn R x := by
  simp only [cutoffIn, cutIn₁, cutAngle]
  have h0 := Real.smoothTransition.nonneg (‖R⁻¹ • x‖ ^ 2 - 1)
  have h1 := Real.smoothTransition.le_one (‖R⁻¹ • x‖ ^ 2 - 1)
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

lemma cutoffIn_le_one (R : ℝ) (x : Plane) : cutoffIn R x ≤ 1 := by
  simp only [cutoffIn, cutIn₁]; exact Real.cos_le_one _

lemma abs_cutoffIn_le (R : ℝ) (x : Plane) : |cutoffIn R x| ≤ 1 := by
  simp only [cutoffIn, cutIn₁]; exact Real.abs_cos_le_one _

lemma hasCompactSupport_cutIn₁ : HasCompactSupport cutIn₁ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx => by
    refine cutIn₁_of_le_norm ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    linarith

lemma exists_iteratedFDeriv_cutIn₁_le (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ i cutIn₁ x‖ ≤ M := by
  have hc : Continuous fun x => ‖iteratedFDeriv ℝ i cutIn₁ x‖ :=
    (contDiff_cutIn₁.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := hc.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_cutIn₁.iteratedFDeriv i).norm
  exact ⟨max M 0, le_max_right _ _, fun x => le_max_of_le_left (hM ⟨x, rfl⟩)⟩

lemma norm_iteratedFDeriv_cutoffIn_le {R M : ℝ} (hR : 0 < R) {i : ℕ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ i cutIn₁ x‖ ≤ M) (z : Plane) :
    ‖iteratedFDeriv ℝ i (cutoffIn R) z‖ ≤ M * R⁻¹ ^ i := by
  set L : Plane →L[ℝ] Plane := R⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hL : ‖L‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hR).le fun v => ?_
    change ‖R⁻¹ • v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have he : cutoffIn R = cutIn₁ ∘ L := by funext x; rfl
  rw [he, L.iteratedFDeriv_comp_right contDiff_cutIn₁ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  exact mul_le_mul (hM _) (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) h0

/-! ### `d_x` -/

/-- `d_x(z) = K₀(k|z - x|)/K₀(k|x|) - 1`. -/
def dx (k : ℝ) (x z : Plane) : ℝ := (besselK0 (k * ‖x‖))⁻¹ * kerG k x z - 1

variable {k S : ℝ} {x z : Plane}

lemma dx_eq (k : ℝ) (x z : Plane) :
    dx k x z = besselK0 (k * ‖z - x‖) / besselK0 (k * ‖x‖) - 1 := by
  simp [dx, kerG, div_eq_inv_mul]

lemma contDiffAt_dx (hk : 0 < k) (hz : z ≠ x) : ContDiffAt ℝ (⊤ : ℕ∞) (dx k x) z :=
  (contDiffAt_const.mul (contDiffAt_kerG hk hz)).sub contDiffAt_const

lemma hasFDerivAt_dx (hk : 0 < k) (hz : z ≠ x) :
    HasFDerivAt (dx k x) ((besselK0 (k * ‖x‖))⁻¹ • fderiv ℝ (kerG k x) z) z :=
  ((hasFDerivAt_kerG hk hz).differentiableAt.hasFDerivAt.const_mul _).sub_const 1

lemma norm_fderiv_dx (hk : 0 < k) (hx : x ≠ 0) (hz : z ≠ x) :
    ‖fderiv ℝ (dx k x) z‖ = k * besselK1 (k * ‖z - x‖) / besselK0 (k * ‖x‖) := by
  have hb := besselK0_pos (mul_pos hk (norm_pos_iff.2 hx))
  rw [(hasFDerivAt_dx hk hz).fderiv, norm_smul, norm_fderiv_kerG hk hz, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hb)]
  field_simp

lemma norm_fderiv_fderiv_dx_le (hk : 0 < k) (hx : x ≠ 0) (hz : z ≠ x) :
    ‖fderiv ℝ (fderiv ℝ (dx k x)) z‖ ≤
      (k ^ 2 * besselK0 (k * ‖z - x‖) + 3 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖) /
        besselK0 (k * ‖x‖) := by
  have hb := besselK0_pos (mul_pos hk (norm_pos_iff.2 hx))
  set D := fderiv ℝ (fderiv ℝ (kerG k x)) z
  have hD : HasFDerivAt (fun w => (besselK0 (k * ‖x‖))⁻¹ • fderiv ℝ (kerG k x) w)
      ((besselK0 (k * ‖x‖))⁻¹ • D) z :=
    HasFDerivAt.const_smul (c := (besselK0 (k * ‖x‖))⁻¹)
      ((hasFDerivAt_fderiv_kerG hk hz).differentiableAt.hasFDerivAt)
  have heq : fderiv ℝ (dx k x) =ᶠ[𝓝 z]
      fun w => (besselK0 (k * ‖x‖))⁻¹ • fderiv ℝ (kerG k x) w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (hasFDerivAt_dx hk hw).fderiv
  rw [(hD.congr_of_eventuallyEq heq).fderiv]
  have hbound : ‖(besselK0 (k * ‖x‖))⁻¹ • D‖ ≤ (besselK0 (k * ‖x‖))⁻¹ * ‖D‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖(besselK0 (k * ‖x‖))⁻¹ • D v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm v) (by positivity)
  refine hbound.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_kerG_le hk hz) (by positivity)

/-! ### The test function `χ d_x` -/

/-- `φ = χ d_x` with `χ = cutoffIn (S/8)`. -/
def interiorFn (k S : ℝ) (x z : Plane) : ℝ := cutoffIn (S / 8) z * dx k x z

lemma interiorFn_eq_zero (hS : 0 < S) {z : Plane} (hz : S / 4 ≤ ‖z‖) : interiorFn k S x z = 0 := by
  rw [interiorFn, cutoffIn_of_le_norm (by positivity) (by linarith), zero_mul]

lemma interiorFn_eventually_zero (hS : 0 < S) {z : Plane} (hz : S / 4 < ‖z‖) :
    interiorFn k S x =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact interiorFn_eq_zero hS hw.le

lemma interiorFn_eq_dx (hS : 0 < S) {z : Plane} (hz : ‖z‖ ≤ S / 8) :
    interiorFn k S x z = dx k x z := by
  rw [interiorFn, cutoffIn_of_norm_le (by positivity) hz, one_mul]

lemma interiorFn_mem (hk : 0 < k) (hS : 0 < S) (hSx : S < ‖x‖) :
    interiorFn k S x ∈ testFunctions := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · rcases lt_or_ge ‖z‖ (S / 2) with h | h
    · have hzx : z ≠ x := by rintro rfl; linarith
      exact ((contDiff_cutIn₁.comp (contDiff_const_smul _)).contDiffAt).mul (contDiffAt_dx hk hzx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (interiorFn_eventually_zero hS (by linarith))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (S / 4)) fun z hz => ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    exact interiorFn_eq_zero hS hz.le

/-! ### Integrating pointwise bounds over a disc -/

lemma volume_real_ball (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure Plane).real (ball (0 : Plane) R) = π * R ^ 2 := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity), finrank_plane, ← measureReal_def, volume_real_ball_plane]
  ring

lemma integral_le_of_le_indicator {f : Plane → ℝ} (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (h : ∀ z, ‖z‖ < R → f z ≤ c) (h' : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∫ z, f z ≤ c * (π * R ^ 2) := by
  have hg : Integrable ((ball (0 : Plane) R).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  calc ∫ z, f z ≤ ∫ z, (ball (0 : Plane) R).indicator (fun _ => c) z := by
        refine integral_mono hf hg fun z => ?_
        by_cases hz : ‖z‖ < R
        · rw [indicator_of_mem (by simpa using hz)]; exact h z hz
        · rw [h' z (not_lt.1 hz), indicator_of_notMem (by simpa using hz)]
    _ = c * (π * R ^ 2) := by
        rw [integral_indicator_const _ measurableSet_ball, volume_real_ball R hR, smul_eq_mul]
        ring

lemma abs_laplacian_le (f : Plane → ℝ) (z : Plane) :
    |Δ f z| ≤ 2 * ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  beta_reduce
  rw [Fin.sum_univ_two]
  have h : ∀ i : Fin 2, |iteratedFDeriv ℝ 2 f z
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]| ≤
      ‖iteratedFDeriv ℝ 2 f z‖ := fun i => by
    have := (iteratedFDeriv ℝ 2 f z).le_opNorm
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]
    simpa [Fin.prod_univ_two, Real.norm_eq_abs] using this
  calc _ ≤ |iteratedFDeriv ℝ 2 f z ![EuclideanSpace.basisFun (Fin 2) ℝ 0,
        EuclideanSpace.basisFun (Fin 2) ℝ 0]| + |iteratedFDeriv ℝ 2 f z
        ![EuclideanSpace.basisFun (Fin 2) ℝ 1, EuclideanSpace.basisFun (Fin 2) ℝ 1]| :=
        abs_add_le _ _
    _ ≤ _ := by linarith [h 0, h 1]

lemma norm_iteratedFDeriv_two_eq (f : Plane → ℝ) (z : Plane) :
    ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

/-! ### Pointwise bounds for `χ d_x` and the capacity energy -/

lemma capEnergy_half_le {k K : ℝ} {φ : Plane → ℝ} (hk : k ^ 2 ≤ 1 / 8) (hK : 0 ≤ K)
    (h : (∫ z, (Δ φ z) ^ 2) + ((1 / 2) ^ 2 + k ^ 2) * (∫ z, ‖fderiv ℝ φ z‖ ^ 2) +
      (1 / 2) ^ 2 * k ^ 2 * ∫ z, φ z ^ 2 ≤ K * (π / 4)) :
    capEnergy k (1 / 2) φ ≤ K := by
  have hk8 : (1 : ℝ) / 8 ≤ (1 / 2) ^ 2 - k ^ 2 := by norm_num; linarith
  have hden : π / 4 ≤ 2 * π * ((1 / 2) ^ 2 - k ^ 2) :=
    calc π / 4 = 2 * π * (1 / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk8 (by positivity)
  have hden0 : 0 < 2 * π * ((1 / 2) ^ 2 - k ^ 2) := lt_of_lt_of_le (by positivity) hden
  unfold capEnergy
  rw [div_le_iff₀ hden0]
  exact h.trans (mul_le_mul_of_nonneg_left hden hK)

theorem exists_capEnergy_interior_le : ∃ K L₀ : ℝ, 0 ≤ K ∧ ∀ {k S : ℝ} {x : Plane}, 0 < k →
    1 ≤ S → S < ‖x‖ → k ^ 2 ≤ 1 / 8 → L₀ ≤ log (1 / (k * S)) →
    (∀ z, |interiorFn k S x z| ≤ K / log (1 / (k * S))) ∧
    capEnergy k (1 / 2) (interiorFn k S x) ≤ K / log (1 / (k * S)) ^ 2 := by
  obtain ⟨C₀, L₁, hC₀, hratio⟩ := exists_ratio_bound
  obtain ⟨C₁, L₂, hC₁, hderiv⟩ := exists_kernel_deriv_bounds
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_iteratedFDeriv_cutIn₁_le 1
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_iteratedFDeriv_cutIn₁_le 2
  set E1 := C₁ + 32 * M₁ * C₀
  set E2 := C₁ + 16 * M₁ * C₁ + 256 * M₂ * C₀
  set K := 4 * (2 * C₁ ^ 2 + 2 * E2 ^ 2 + E1 ^ 2 + 4 * C₀ ^ 2) + 4 * C₀
  refine ⟨K, max (max L₁ L₂) 1, by positivity, ?_⟩
  intro k S x hk hS hSx hk2 hℓ
  set ℓ := log (1 / (k * S)) with hℓdef
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓL₁ : L₁ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hℓL₂ : L₂ ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hS0 : 0 < S := by linarith
  have hx0 : x ≠ 0 := by rintro rfl; simp at hSx; linarith
  have hkS : k * S = exp (-ℓ) := by
    rw [hℓdef, one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]
  have hkSℓ : (k * S) ^ 2 ≤ 1 / ℓ ^ 2 := by
    have h1 : ℓ ≤ exp ℓ := by linarith [Real.add_one_le_exp ℓ]
    have hel : exp (-ℓ) ≤ 1 / ℓ := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le hℓ0 h1
    rw [hkS, one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hel 2
  have hk1 : k ^ 2 ≤ 1 := by linarith
  set φ := interiorFn k S x
  have hφmem := interiorFn_mem hk hS0 hSx
  set U := ball (0 : Plane) (S / 2)
  have hU : IsOpen U := isOpen_ball
  -- bounds for `d_x` on `U`
  set D0 := 4 * C₀ / ℓ
  set D1 := C₁ / (S * ℓ)
  set D2 := C₁ * (k ^ 2 + 1 / (S ^ 2 * ℓ))
  have hzx : ∀ z ∈ U, z ≠ x := fun z hz => by
    rintro rfl; simp only [U, mem_ball, dist_zero_right] at hz; linarith
  have hnormU : ∀ z ∈ U, ‖z‖ < S / 2 := fun z hz => by simpa [U] using hz
  have hd0 : ∀ z ∈ U, |dx k x z| ≤ D0 := fun z hz => by
    have hzS : ‖z‖ ≤ S := by linarith [hnormU z hz]
    have h := hratio hk hS0 hSx hzS hℓL₁
    rw [← dx_eq] at h
    have hr : S / 2 ≤ ‖z - x‖ := by
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at this; linarith [hnormU z hz]
    have hlog : max 0 (log (2 * S / ‖z - x‖)) ≤ 3 := by
      refine max_le (by norm_num) ?_
      have h4 : 2 * S / ‖z - x‖ ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have := Real.log_le_sub_one_of_pos (show 0 < 2 * S / ‖z - x‖ from
        div_pos (by linarith) (by linarith))
      linarith
    calc |dx k x z| ≤ C₀ / ℓ * (1 + max 0 (log (2 * S / ‖z - x‖))) := h
      _ ≤ C₀ / ℓ * 4 := by gcongr; linarith
      _ = D0 := by simp only [D0]; ring
  have hd1 : ∀ z ∈ U, ‖fderiv ℝ (dx k x) z‖ ≤ D1 := fun z hz => by
    rw [norm_fderiv_dx hk hx0 (hzx z hz)]
    exact (hderiv hk hS0 hSx (hnormU z hz) hℓL₂).2.1
  have hd2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ (dx k x)) z‖ ≤ D2 := fun z hz =>
    (norm_fderiv_fderiv_dx_le hk hx0 (hzx z hz)).trans (hderiv hk hS0 hSx (hnormU z hz) hℓL₂).2.2
  have hR8 : 0 < S / 8 := by positivity
  have hχ1 : ∀ z, ‖iteratedFDeriv ℝ 1 (cutoffIn (S / 8)) z‖ ≤ M₁ * (8 / S) := fun z => by
    have := norm_iteratedFDeriv_cutoffIn_le hR8 hM₁ z
    simpa [inv_div] using this
  have hχ2 : ∀ z, ‖iteratedFDeriv ℝ 2 (cutoffIn (S / 8)) z‖ ≤ M₂ * (8 / S) ^ 2 := fun z => by
    have := norm_iteratedFDeriv_cutoffIn_le hR8 hM₂ z
    simpa [inv_div] using this
  have hχ0 : ∀ z, ‖iteratedFDeriv ℝ 0 (cutoffIn (S / 8)) z‖ ≤ 1 := fun z => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact abs_cutoffIn_le _ _
  -- Leibniz on `U`
  have hχs : ContDiffOn ℝ (⊤ : ℕ∞) (cutoffIn (S / 8)) U :=
    (contDiff_cutIn₁.comp (contDiff_const_smul _)).contDiffOn
  have hds : ContDiffOn ℝ (⊤ : ℕ∞) (dx k x) U := fun z hz =>
    (contDiffAt_dx hk (hzx z hz)).contDiffWithinAt
  have hleib : ∀ n : ℕ, n ≤ 2 → ∀ z ∈ U, ‖iteratedFDeriv ℝ n φ z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoffIn (S / 8)) z‖ *
        ‖iteratedFDeriv ℝ (n - i) (dx k x) z‖ := by
    intro n hn z hz
    have h := norm_iteratedFDerivWithin_mul_le hχs hds hU.uniqueDiffOn hz
      (n := n) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen n hU hz] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [iteratedFDerivWithin_of_isOpen i hU hz, iteratedFDerivWithin_of_isOpen (n - i) hU hz]
  have hdz : ∀ z ∈ U, ‖iteratedFDeriv ℝ 0 (dx k x) z‖ ≤ D0 := fun z hz => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hd0 z hz
  have hdo : ∀ z ∈ U, ‖iteratedFDeriv ℝ 1 (dx k x) z‖ ≤ D1 := fun z hz => by
    rw [norm_iteratedFDeriv_one]; exact hd1 z hz
  have hdt : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (dx k x) z‖ ≤ D2 := fun z hz => by
    rw [norm_iteratedFDeriv_two_eq]; exact hd2 z hz
  have hD1n : 0 ≤ D1 := by positivity
  have hD0n : 0 ≤ D0 := by positivity
  have hφ1 : ∀ z ∈ U, ‖fderiv ℝ φ z‖ ≤ E1 / (S * ℓ) := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    refine (hleib 1 (by norm_num) z hz).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, zero_add, Nat.sub_zero, Nat.sub_self]
    calc ‖iteratedFDeriv ℝ 0 (cutoffIn (S / 8)) z‖ * ‖iteratedFDeriv ℝ 1 (dx k x) z‖ +
          ‖iteratedFDeriv ℝ 1 (cutoffIn (S / 8)) z‖ * ‖iteratedFDeriv ℝ 0 (dx k x) z‖
        ≤ 1 * D1 + M₁ * (8 / S) * D0 := by
          gcongr
          · exact hχ0 z
          · exact hdo z hz
          · exact hχ1 z
          · exact hdz z hz
      _ = E1 / (S * ℓ) := by simp only [E1, D1, D0]; field_simp; ring
  have hφ2 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ C₁ * k ^ 2 + E2 / (S ^ 2 * ℓ) := fun z hz => by
    refine (hleib 2 le_rfl z hz).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, show Nat.choose 2 1 = 2 from rfl, Nat.cast_ofNat,
      show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl]
    calc ‖iteratedFDeriv ℝ 0 (cutoffIn (S / 8)) z‖ * ‖iteratedFDeriv ℝ 2 (dx k x) z‖ +
          2 * ‖iteratedFDeriv ℝ 1 (cutoffIn (S / 8)) z‖ * ‖iteratedFDeriv ℝ 1 (dx k x) z‖ +
          ‖iteratedFDeriv ℝ 2 (cutoffIn (S / 8)) z‖ * ‖iteratedFDeriv ℝ 0 (dx k x) z‖
        ≤ 1 * D2 + 2 * (M₁ * (8 / S)) * D1 + M₂ * (8 / S) ^ 2 * D0 := by
          gcongr
          · exact hχ0 z
          · exact hdt z hz
          · exact hχ1 z
          · exact hdo z hz
          · exact hχ2 z
          · exact hdz z hz
      _ = C₁ * k ^ 2 + E2 / (S ^ 2 * ℓ) := by
          simp only [E2, D2, D1, D0]; field_simp; ring
  have hφ0 : ∀ z, |φ z| ≤ D0 := fun z => by
    rcases lt_or_ge ‖z‖ (S / 2) with h | h
    · have hz : z ∈ U := by simpa [U] using h
      calc |φ z| = |cutoffIn (S / 8) z| * |dx k x z| := abs_mul _ _
        _ ≤ 1 * D0 := mul_le_mul (abs_cutoffIn_le _ _) (hd0 z hz) (abs_nonneg _) zero_le_one
        _ = D0 := one_mul _
    · show |interiorFn k S x z| ≤ D0
      rw [interiorFn_eq_zero hS0 (by linarith)]; simpa using hD0n
  -- vanishing off `U`
  have hoff : ∀ z, S / 2 ≤ ‖z‖ → φ z = 0 ∧ fderiv ℝ φ z = 0 ∧ Δ φ z = 0 := fun z hz => by
    have hev := interiorFn_eventually_zero (k := k) (x := x) hS0 (show S / 4 < ‖z‖ by linarith)
    refine ⟨interiorFn_eq_zero hS0 (by linarith), ?_, ?_⟩
    · rw [hev.fderiv_eq]; simp
    · rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 2) ℝ)]
  -- the three integrals
  have hIΔ : ∫ z, (Δ φ z) ^ 2 ≤ (2 * (C₁ * k ^ 2 + E2 / (S ^ 2 * ℓ))) ^ 2 * (π * (S / 2) ^ 2) := by
    refine integral_le_of_le_indicator ((memLp_two_iff_integrable_sq
      (memLp_laplacian hφmem).aestronglyMeasurable).1 (memLp_laplacian hφmem))
      (fun z => sq_nonneg _) (by positivity) (by positivity) (fun z hz => ?_)
      (fun z hz => by beta_reduce; rw [(hoff z hz).2.2]; ring)
    have hz' : z ∈ U := by simpa [U] using hz
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_laplacian_le φ z).trans ?_) 2
    exact mul_le_mul_of_nonneg_left (hφ2 z hz') (by norm_num)
  have hID : ∫ z, ‖fderiv ℝ φ z‖ ^ 2 ≤ (E1 / (S * ℓ)) ^ 2 * (π * (S / 2) ^ 2) := by
    refine integral_le_of_le_indicator (integrable_norm_fderiv_sq_of_mem hφmem)
      (fun z => sq_nonneg _) (by positivity) (by positivity) (fun z hz => ?_)
      (fun z hz => by beta_reduce; rw [(hoff z hz).2.1]; simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (hφ1 z (by simpa [U] using hz)) 2
  have hI0 : ∫ z, φ z ^ 2 ≤ D0 ^ 2 * (π * (S / 2) ^ 2) := by
    refine integral_le_of_le_indicator ((memLp_two_iff_integrable_sq
      (memLp_of_mem hφmem 2).aestronglyMeasurable).1 (memLp_of_mem hφmem 2))
      (fun z => sq_nonneg _) (by positivity) (by positivity) (fun z _ => ?_)
      (fun z hz => by show interiorFn k S x z ^ 2 = 0; rw [interiorFn_eq_zero hS0 (by linarith)]; ring)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ0 z) 2
  refine ⟨fun z => (hφ0 z).trans ?_, ?_⟩
  · simp only [D0]
    gcongr
    simp only [K]
    nlinarith [sq_nonneg C₀, sq_nonneg C₁, sq_nonneg E1, sq_nonneg E2]
  · have hkS1 : k * S ≤ 1 := by rw [hkS]; exact Real.exp_le_one_iff.2 (by linarith)
    have hks1 : (k * S) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkS1
    have hID0 : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have hI00 : 0 ≤ ∫ z, φ z ^ 2 := integral_nonneg fun z => sq_nonneg _
    have hA : (2 * (C₁ * k ^ 2 + E2 / (S ^ 2 * ℓ))) ^ 2 * (π * (S / 2) ^ 2) ≤
        π * (2 * (C₁ ^ 2 + E2 ^ 2)) / ℓ ^ 2 := by
      have e : (2 * (C₁ * k ^ 2 + E2 / (S ^ 2 * ℓ))) ^ 2 * (π * (S / 2) ^ 2) =
          π * (C₁ * (k * S) * k + E2 / (S * ℓ)) ^ 2 := by
        field_simp <;> ring
      rw [e]
      have h1 : (C₁ * (k * S) * k + E2 / (S * ℓ)) ^ 2 ≤
          2 * ((C₁ * (k * S) * k) ^ 2 + (E2 / (S * ℓ)) ^ 2) := by
        nlinarith [sq_nonneg (C₁ * (k * S) * k - E2 / (S * ℓ))]
      have h2 : (C₁ * (k * S) * k) ^ 2 ≤ C₁ ^ 2 / ℓ ^ 2 := by
        rw [mul_pow, mul_pow, div_eq_mul_one_div]
        calc C₁ ^ 2 * (k * S) ^ 2 * k ^ 2 ≤ C₁ ^ 2 * (1 / ℓ ^ 2) * 1 := by gcongr
          _ = _ := by ring
      have h3 : (E2 / (S * ℓ)) ^ 2 ≤ E2 ^ 2 / ℓ ^ 2 := by
        rw [div_pow, mul_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hS))
      have h4 : π * (C₁ * (k * S) * k + E2 / (S * ℓ)) ^ 2 ≤
          π * (2 * (C₁ ^ 2 / ℓ ^ 2 + E2 ^ 2 / ℓ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) Real.pi_pos.le
      exact h4.trans (le_of_eq (by ring))
    have hB : (E1 / (S * ℓ)) ^ 2 * (π * (S / 2) ^ 2) = π * E1 ^ 2 / (4 * ℓ ^ 2) := by
      field_simp <;> ring
    have hC : k ^ 2 * (D0 ^ 2 * (π * (S / 2) ^ 2)) ≤ π * (4 * C₀ ^ 2) / ℓ ^ 2 := by
      have e : k ^ 2 * (D0 ^ 2 * (π * (S / 2) ^ 2)) = π * (4 * C₀ ^ 2) / ℓ ^ 2 * (k * S) ^ 2 := by
        simp only [D0]; field_simp <;> ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) hks1
    have hT1 : ∫ z, (Δ φ z) ^ 2 ≤ π * (2 * (C₁ ^ 2 + E2 ^ 2)) / ℓ ^ 2 := hIΔ.trans hA
    have hT2 : ((1 / 2) ^ 2 + k ^ 2) * (∫ z, ‖fderiv ℝ φ z‖ ^ 2) ≤ π * E1 ^ 2 / (4 * ℓ ^ 2) := by
      have hkk : (1 / 2 : ℝ) ^ 2 + k ^ 2 ≤ 1 := by norm_num; linarith
      calc ((1 / 2) ^ 2 + k ^ 2) * (∫ z, ‖fderiv ℝ φ z‖ ^ 2) ≤ 1 * (∫ z, ‖fderiv ℝ φ z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hkk hID0
        _ ≤ _ := by rw [one_mul, ← hB]; exact hID
    have hT3 : (1 / 2) ^ 2 * k ^ 2 * ∫ z, φ z ^ 2 ≤ π * (4 * C₀ ^ 2) / ℓ ^ 2 := by
      calc (1 / 2) ^ 2 * k ^ 2 * ∫ z, φ z ^ 2 ≤ k ^ 2 * (D0 ^ 2 * (π * (S / 2) ^ 2)) := by
            rw [mul_assoc]
            calc (1 / 2) ^ 2 * (k ^ 2 * ∫ z, φ z ^ 2) ≤ 1 * (k ^ 2 * ∫ z, φ z ^ 2) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hI0 (sq_nonneg _)
        _ ≤ _ := hC
    have hnum : (∫ z, (Δ φ z) ^ 2) + ((1 / 2) ^ 2 + k ^ 2) * (∫ z, ‖fderiv ℝ φ z‖ ^ 2) +
        (1 / 2) ^ 2 * k ^ 2 * ∫ z, φ z ^ 2 ≤ K / ℓ ^ 2 * (π / 4) := by
      have hsum := add_le_add (add_le_add hT1 hT2) hT3
      have hK4 : K / 4 = 2 * C₁ ^ 2 + 2 * E2 ^ 2 + E1 ^ 2 + 4 * C₀ ^ 2 + C₀ := by
        simp only [K]; ring
      have hnum' : 2 * (C₁ ^ 2 + E2 ^ 2) + E1 ^ 2 / 4 + 4 * C₀ ^ 2 ≤ K / 4 := by
        rw [hK4]; linarith [sq_nonneg E1, hC₀]
      calc _ ≤ π * (2 * (C₁ ^ 2 + E2 ^ 2)) / ℓ ^ 2 + π * E1 ^ 2 / (4 * ℓ ^ 2) +
            π * (4 * C₀ ^ 2) / ℓ ^ 2 := hsum
        _ = π * (2 * (C₁ ^ 2 + E2 ^ 2) + E1 ^ 2 / 4 + 4 * C₀ ^ 2) / ℓ ^ 2 := by ring
        _ ≤ π * (K / 4) / ℓ ^ 2 := by gcongr
        _ = K / ℓ ^ 2 * (π / 4) := by ring
    exact capEnergy_half_le hk2 (by positivity) hnum

end PointSource

end LTFixedRank
