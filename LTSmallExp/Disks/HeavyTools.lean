import LTSmallExp.Disks.Green
import LTSmallExp.Disks.LocDefs
import LTSmallExp.Disks.UnitEstimate

/-!
# Tools for the heavy microscopic disks

* `tendsto_alpha`: `α = 1/log(1/g) → 0` as `g → 0⁺`;
* `exists_forall_mul_exp_le`: for continuous `F ≤ M` with `F(x) > 0`, the function
  `F(y) e^{-|y - x|/g}` attains its maximum;
* `exists_near_max`: for continuous `0 ≤ F ≤ C/g` with `F(x) ≥ c/g` there is `y` with
  `|x - y| ≤ (C/c) g`, `F(y) ≥ c/g` and `F ≤ e^g F(y)` on `B(y, g²)`;
* `div_le_sqrt_of_le_mul`: `F(x) ≥ c/g`, `c² = c_L e^{-2}/2`, from the lower bound of (el)
  where `Z(x) ≥ e^{-2/g}`;
* `one_sub_le_of_le_mul_add`, `sub_sub_le_of_le_mul_add`: the final arithmetic of the two
  Green inequalities;
* `setAverage_ball_le_four_mul`: `⨍_{B(y,r)} F ≤ 4 ⨍_{B(y,2r)} F` for continuous `F ≥ 0`;
* `log_div_le_besselK0_of_le`: `log(s/t) ≤ K₀(t)` for `0 < s ≤ e^{-1}` and `t ≥ 0`;
* `setIntegral_log_mul_le`: for `0 < r ≤ e^{-1}`, `ρ > 0`, `0 ≤ β`, `log(r/ρ) ≤ β` and
  `0 ≤ F ≤ K` on `B(x, r)`,
  `(2π)⁻¹ ∫_{B(x,r)} log(r/|x - z|) Z(z) F(z) dz ≤ K (G₁(Z 1_{B(x,ρ)})(x) + (2π)⁻¹ β ∫_{B(x,r)} Z)`:
  inside `B(x, ρ)` the logarithm is at most `K₀ = 2π G₁`, outside it is at most `β`;
* `integral_freeKernel_mul_le_normG1`: Hölder's inequality `G₁X(x) ≤ ‖G₁‖_Q ‖X‖_p`;
* `price_ge_of_le_integral_freeKernel`: if `G₁X(x) ≥ a` with `0 < a ≤ 1`, then `𝒫(X) ≥ c a²`,
  since `‖G₁‖_Q ≤ C Q ≤ 2C/g` and `L₁ ≥ c/g`.
-/

open MeasureTheory Metric Filter Topology Real

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel normG1 L1)

/-- `α = 1/log(1/g) → 0` as `g → 0⁺`. -/
theorem tendsto_alpha : Tendsto alpha (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  refine h.congr fun g => ?_
  simp only [Function.comp, alpha, one_div]

/-- `α = 1/log(1/g) ≥ 0` for `0 < g ≤ 1`. -/
theorem alpha_nonneg {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 0 ≤ alpha g :=
  div_nonneg zero_le_one (Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith))

/-- For continuous `F ≤ M` with `F(x) > 0` and `g > 0`, the function `F(y) e^{-|y - x|/g}`
attains its maximum: it is at most `F(x)` outside `B̄(x, g M/F(x))`. -/
theorem exists_forall_mul_exp_le {F : Plane → ℝ} (hFc : Continuous F) {M : ℝ}
    (hFM : ∀ z, F z ≤ M) {x : Plane} (hx : 0 < F x) {g : ℝ} (hg : 0 < g) :
    ∃ y, ∀ z, F z * Real.exp (-dist z x / g) ≤ F y * Real.exp (-dist y x / g) := by
  have hcont : Continuous fun z => F z * Real.exp (-dist z x / g) :=
    hFc.mul (Real.continuous_exp.comp ((continuous_id.dist continuous_const).neg.div_const g))
  refine hcont.exists_forall_ge' x ?_
  rw [Filter.eventually_iff, mem_cocompact]
  refine ⟨closedBall x (g * M / F x), isCompact_closedBall _ _, fun z hz => ?_⟩
  simp only [Set.mem_compl_iff, mem_closedBall, not_le] at hz
  simp only [Set.mem_ofPred_eq, dist_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  obtain ⟨d, hd⟩ : ∃ d, d = dist z x / g := ⟨_, rfl⟩
  have hdM : M < d * F x := by
    rw [div_lt_iff₀ hx] at hz
    rw [hd, div_mul_eq_mul_div, lt_div_iff₀ hg]
    linarith
  have hed : d + 1 ≤ Real.exp d := Real.add_one_le_exp d
  have hneg : -dist z x / g = -d := by rw [hd, neg_div]
  have hprod : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  have hMe : M ≤ F x * Real.exp d := by nlinarith
  rw [hneg]
  calc F z * Real.exp (-d) ≤ M * Real.exp (-d) :=
        mul_le_mul_of_nonneg_right (hFM z) (Real.exp_pos _).le
    _ ≤ F x * Real.exp d * Real.exp (-d) := mul_le_mul_of_nonneg_right hMe (Real.exp_pos _).le
    _ = F x := by rw [mul_assoc, hprod, mul_one]

/-- For continuous `0 ≤ F ≤ C/g` with `F(x) ≥ c/g`, a maximizer `y` of `F(y) e^{-|y - x|/g}`
satisfies `|x - y| ≤ (C/c) g`, `F(y) ≥ c/g` and `F ≤ e^g F(y)` on `B(y, g²)`. -/
theorem exists_near_max {F : Plane → ℝ} (hFc : Continuous F) (hF0 : ∀ z, 0 ≤ F z) {C c g : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hFC : ∀ z, F z ≤ C / g) {x : Plane} (hFx : c / g ≤ F x) :
    ∃ y, dist x y ≤ C / c * g ∧ c / g ≤ F y ∧ ∀ z ∈ ball y (g ^ 2), F z ≤ Real.exp g * F y := by
  have hFx0 : 0 < F x := lt_of_lt_of_le (by positivity) hFx
  obtain ⟨y, hy⟩ := exists_forall_mul_exp_le hFc hFC hFx0 hg
  have hΦx : F x ≤ F y * Real.exp (-dist y x / g) := by
    have := hy x
    rwa [dist_self, neg_zero, zero_div, Real.exp_zero, mul_one] at this
  have hexpy : Real.exp (-dist y x / g) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 dist_nonneg) hg.le)
  refine ⟨y, ?_, ?_, fun z hz => ?_⟩
  · have h1 : c / g ≤ C / g * Real.exp (-dist y x / g) :=
      hFx.trans (hΦx.trans (mul_le_mul_of_nonneg_right (hFC y) (Real.exp_pos _).le))
    have h2 : c ≤ C * Real.exp (-dist y x / g) := by
      have := mul_le_mul_of_nonneg_left h1 hg.le
      have e1 : g * (c / g) = c := by field_simp
      have e2 : g * (C / g * Real.exp (-dist y x / g)) = C * Real.exp (-dist y x / g) := by
        field_simp
      rwa [e1, e2] at this
    obtain ⟨D, hD⟩ : ∃ D, D = dist y x / g := ⟨_, rfl⟩
    have h3 : D + 1 ≤ Real.exp D := Real.add_one_le_exp D
    have h4 : Real.exp (-dist y x / g) * Real.exp D = 1 := by
      rw [← Real.exp_add, hD, neg_div, neg_add_cancel, Real.exp_zero]
    have h5 : c * Real.exp D ≤ C := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos D).le
      rwa [mul_assoc, h4, mul_one] at this
    have h6 : D ≤ C / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
    rw [dist_comm]
    calc dist y x = D * g := by rw [hD]; field_simp
      _ ≤ C / c * g := mul_le_mul_of_nonneg_right h6 hg.le
  · calc c / g ≤ F x := hFx
      _ ≤ F y * Real.exp (-dist y x / g) := hΦx
      _ ≤ F y * 1 := mul_le_mul_of_nonneg_left hexpy (hF0 y)
      _ = F y := mul_one _
  · have h1 := hy z
    have h2 : dist z x - dist y x ≤ g ^ 2 := by
      have := dist_triangle z y x
      have hzy : dist z y < g ^ 2 := mem_ball.1 hz
      linarith
    have h3 : Real.exp (-dist y x / g) * Real.exp (dist z x / g) ≤ Real.exp g := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e : -dist y x / g + dist z x / g = (dist z x - dist y x) / g := by ring
      rw [e, div_le_iff₀ hg]
      nlinarith
    have h4 : Real.exp (-dist z x / g) * Real.exp (dist z x / g) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    calc F z = F z * Real.exp (-dist z x / g) * Real.exp (dist z x / g) := by
          rw [mul_assoc, h4, mul_one]
      _ ≤ F y * Real.exp (-dist y x / g) * Real.exp (dist z x / g) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = F y * (Real.exp (-dist y x / g) * Real.exp (dist z x / g)) := mul_assoc _ _ _
      _ ≤ F y * Real.exp g := mul_le_mul_of_nonneg_left h3 (hF0 y)
      _ = Real.exp g * F y := mul_comm _ _

/-- `1/4 ≤ e^{-1}`. -/
theorem quarter_le_exp_neg_one : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
  have h := Real.exp_one_lt_d9
  have hm : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-1), Real.exp_pos 1]

/-- The lower bound of (el) where `Z(x) ≥ e^{-2/g}`: if `λ₋ ≥ 1/2`, `L₁ ≥ c_L/g` and
`p λ₋ L₁ Z(x)^g ≤ g F(x)²`, then `F(x) ≥ c/g` with `c² = c_L e^{-2}/2`. -/
theorem div_le_sqrt_of_le_mul {g lam ε cL L z S : ℝ} (hg : 0 < g) (hcL : 0 < cL)
    (hlam : 1 / 2 ≤ lam - ε) (hL : cL / g ≤ L) (hz : Real.exp (-2 / g) ≤ z)
    (hS : (1 + g) * (lam - ε) * L * z ^ g ≤ g * S) :
    √(cL * Real.exp (-2) / 2) / g ≤ √S := by
  have hzg : Real.exp (-2) ≤ z ^ g :=
    calc Real.exp (-2) = Real.exp (-2 / g) ^ g := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ z ^ g := Real.rpow_le_rpow (Real.exp_pos _).le hz hg.le
  have e1 : 1 / 2 ≤ (1 + g) * (lam - ε) := by
    have h := mul_nonneg hg.le (by linarith : (0 : ℝ) ≤ lam - ε)
    have e : (1 + g) * (lam - ε) = (lam - ε) + g * (lam - ε) := by ring
    linarith
  have e2 : 1 / 2 * (cL / g) ≤ (1 + g) * (lam - ε) * L :=
    mul_le_mul e1 hL (by positivity) (by linarith)
  have h1 : 1 / 2 * (cL / g) * Real.exp (-2) ≤ (1 + g) * (lam - ε) * L * z ^ g :=
    mul_le_mul e2 hzg (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / 2 * (cL / g)).trans e2)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans hS) hg.le
  have e3 : g * (1 / 2 * (cL / g) * Real.exp (-2)) = cL * Real.exp (-2) / 2 := by field_simp
  rw [e3] at h3
  rw [Real.le_sqrt' (by positivity), div_pow, Real.sq_sqrt (by positivity),
    div_le_iff₀ (by positivity)]
  calc cL * Real.exp (-2) / 2 ≤ g * (g * S) := h3
    _ = S * g ^ 2 := by ring

/-- From `F ≤ t F + e^g F W` with `F > 0`, `t, g ≥ 0` and `t + g ≤ δ ≤ 1`: `W ≥ 1 - δ`. -/
theorem one_sub_le_of_le_mul_add {Fy t W g δ : ℝ} (hFy : 0 < Fy) (ht0 : 0 ≤ t) (hg : 0 ≤ g)
    (h : Fy ≤ t * Fy + Real.exp g * Fy * W) (htg : t + g ≤ δ) (hδ1 : δ ≤ 1) : 1 - δ ≤ W := by
  have h1 : 1 ≤ t + Real.exp g * W := by
    have e : Fy * (t + Real.exp g * W) = t * Fy + Real.exp g * Fy * W := by ring
    have : Fy * 1 ≤ Fy * (t + Real.exp g * W) := by rw [mul_one, e]; exact h
    exact le_of_mul_le_mul_left this hFy
  have h2 : 1 - g ≤ Real.exp (-g) := by linarith [Real.add_one_le_exp (-g)]
  have h3 : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-g) * (1 - t) ≤ W := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - t ≤ Real.exp g * W)
      (Real.exp_pos (-g)).le
    rwa [← mul_assoc, h3, one_mul] at this
  have h5 : (1 - g) * (1 - t) ≤ Real.exp (-g) * (1 - t) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith [mul_nonneg hg ht0]

/-- From `u F_* ≤ F ≤ A + L`, `A ≤ t F_*` and `L ≤ F_* (W + E)` with `F_* > 0`:
`W ≥ u - t - E`. -/
theorem sub_sub_le_of_le_mul_add {Fs Fx A L t W E u : ℝ} (hFs : 0 < Fs) (hFx : u * Fs ≤ Fx)
    (h : Fx ≤ A + L) (hA : A ≤ t * Fs) (hL : L ≤ Fs * (W + E)) : u - t - E ≤ W := by
  have e : Fs * (t + W + E) = t * Fs + Fs * (W + E) := by ring
  have h1 : Fs * u ≤ Fs * (t + W + E) := by rw [e, mul_comm]; linarith
  have := le_of_mul_le_mul_left h1 hFs
  linarith

/-- `⨍_{B(y,r)} F ≤ 4 ⨍_{B(y,2r)} F` for continuous `F ≥ 0`. -/
theorem setAverage_ball_le_four_mul {F : Plane → ℝ} (hFc : Continuous F) (hF0 : ∀ z, 0 ≤ F z)
    (y : Plane) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, F z ≤ 4 * ⨍ z in ball y (2 * r), F z := by
  have hint : IntegrableOn F (ball y (2 * r)) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall y (2 * r))).mono_set
      ball_subset_closedBall
  have hsub : ball y r ⊆ ball y (2 * r) := ball_subset_ball (by linarith)
  have hmono : ∫ z in ball y r, F z ≤ ∫ z in ball y (2 * r), F z :=
    setIntegral_mono_set hint (Eventually.of_forall fun z => hF0 z)
      (Eventually.of_forall fun z hz => hsub hz)
  rw [setAverage_eq, setAverage_eq, LTFixedRank.volume_real_ball_plane' y hr,
    LTFixedRank.volume_real_ball_plane' y (by positivity), smul_eq_mul, smul_eq_mul]
  have hπ : 0 < π * r ^ 2 := by positivity
  have e : 4 * (π * (2 * r) ^ 2)⁻¹ = (π * r ^ 2)⁻¹ := by field_simp; ring
  rw [← mul_assoc, e]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hπ.le)

/-- `log(s/t) ≤ K₀(t)` for `0 < s ≤ e^{-1}` and `t ≥ 0` (for `t > 0` by
`log(1/t) - 1 ≤ K₀(t)`). -/
theorem log_div_le_besselK0_of_le {s t : ℝ} (hs : 0 < s) (hse : s ≤ Real.exp (-1))
    (ht : 0 ≤ t) : Real.log (s / t) ≤ besselK0 t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
    exact LTFixedRank.besselK0_nonneg 0
  · have h1 := LTFixedRank.log_inv_sub_one_le_besselK0 h
    have h2 : Real.log s ≤ -1 := by
      rw [← Real.log_exp (-1)]
      exact Real.log_le_log hs hse
    rw [Real.log_div hs.ne' h.ne']
    rw [Real.log_inv] at h1
    linarith

/-- **The logarithmic term of the Green inequality**: for `0 < r ≤ e^{-1}`, `ρ > 0`, `β ≥ 0` with
`log(r/ρ) ≤ β`, a potential `Z` and `0 ≤ F ≤ K` on `B(x, r)`,
`(2π)⁻¹ ∫_{B(x,r)} log(r/|x - z|) Z(z) F(z) dz ≤ K (G₁(Z 1_{B(x,ρ)})(x) + (2π)⁻¹ β ∫_{B(x,r)} Z)`.
-/
theorem setIntegral_log_mul_le {q r ρ β K : ℝ} (hq : 1 < q) (hr : 0 < r)
    (hre : r ≤ Real.exp (-1)) (hρ : 0 < ρ) (hβ0 : 0 ≤ β) (hβ : Real.log (r / ρ) ≤ β)
    (hK : 0 ≤ K) {Z F : Plane → ℝ} (hZm : Measurable Z) (hZ0 : ∀ z, 0 ≤ Z z)
    (hZq : MemLp Z (ENNReal.ofReal q)) (hF0 : ∀ z, 0 ≤ F z) (x : Plane)
    (hFK : ∀ z ∈ ball x r, F z ≤ K) :
    (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (Z z * F z) ≤
      K * ((∫ z, freeKernel 1 (x - z) * core Z x ρ z) +
        (2 * π)⁻¹ * β * ∫ z in ball x r, Z z) := by
  have hXm : Measurable (core Z x ρ) := hZm.indicator measurableSet_ball
  have hX : Integrable fun z => freeKernel 1 (x - z) * core Z x ρ z :=
    integrable_freeKernel_mul_of_abs_le one_pos hq hZq hXm.aestronglyMeasurable
      (fun z => abs_indicator_le_abs _ Z z) x
  have hZB : IntegrableOn Z (ball x r) := integrableOn_ball_of_memLp hq.le hZq x r
  have hX0 : ∀ z, 0 ≤ freeKernel 1 (x - z) * core Z x ρ z := fun z =>
    mul_nonneg (LTFixedRank.freeKernel_nonneg 1 _) (core_nonneg hZ0 x ρ z)
  have hpt : ∀ z ∈ ball x r, Real.log (r / dist x z) * (Z z * F z) ≤
      K * (2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z) := by
    intro z hz
    have hlog0 := log_div_dist_nonneg hz
    have h1 : Real.log (r / dist x z) * (Z z * F z) ≤ Real.log (r / dist x z) * Z z * K := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hFK z hz) (mul_nonneg hlog0 (hZ0 z))
    have h2 : Real.log (r / dist x z) * Z z ≤
        2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z := by
      have hk : 2 * π * freeKernel 1 (x - z) = besselK0 (dist x z) := by
        rw [LTFixedRank.freeKernel, one_mul, ← dist_eq_norm]
        field_simp
      by_cases hzρ : z ∈ ball x ρ
      · rw [core_apply, Set.indicator_of_mem hzρ, ← mul_assoc, hk]
        have hl := log_div_le_besselK0_of_le hr hre (dist_nonneg (x := x) (y := z))
        have := mul_le_mul_of_nonneg_right hl (hZ0 z)
        nlinarith [hZ0 z]
      · rw [core_apply, Set.indicator_of_notMem hzρ, mul_zero, mul_zero, zero_add]
        have hd : ρ ≤ dist x z := by
          rw [mem_ball, not_lt, dist_comm] at hzρ
          exact hzρ
        have hdpos : 0 < dist x z := hρ.trans_le hd
        have hl : Real.log (r / dist x z) ≤ β :=
          (Real.log_le_log (div_pos hr hdpos) (div_le_div_of_nonneg_left hr.le hρ hd)).trans hβ
        exact mul_le_mul_of_nonneg_right hl (hZ0 z)
    calc Real.log (r / dist x z) * (Z z * F z) ≤ Real.log (r / dist x z) * Z z * K := h1
      _ ≤ (2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z) * K :=
          mul_le_mul_of_nonneg_right h2 hK
      _ = _ := mul_comm _ _
  have hRint : IntegrableOn
      (fun z => K * (2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z)) (ball x r) :=
    ((hX.integrableOn.const_mul (2 * π)).add (hZB.const_mul β)).const_mul K
  have hmono : ∫ z in ball x r, Real.log (r / dist x z) * (Z z * F z) ≤
      ∫ z in ball x r, K * (2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z) := by
    refine integral_mono_of_nonneg ?_ hRint ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact mul_nonneg (log_div_dist_nonneg hz) (mul_nonneg (hZ0 z) (hF0 z))
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact hpt z hz
  have hval : ∫ z in ball x r, K * (2 * π * (freeKernel 1 (x - z) * core Z x ρ z) + β * Z z) =
      K * (2 * π * (∫ z in ball x r, freeKernel 1 (x - z) * core Z x ρ z) +
        β * ∫ z in ball x r, Z z) := by
    rw [integral_const_mul, integral_add (hX.integrableOn.const_mul _) (hZB.const_mul _),
      integral_const_mul, integral_const_mul]
  have hle : ∫ z in ball x r, freeKernel 1 (x - z) * core Z x ρ z ≤
      ∫ z, freeKernel 1 (x - z) * core Z x ρ z :=
    setIntegral_le_integral hX (Eventually.of_forall hX0)
  rw [hval] at hmono
  have h2π : 0 < 2 * π := by positivity
  calc (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (Z z * F z)
      ≤ (2 * π)⁻¹ * (K * (2 * π * (∫ z in ball x r, freeKernel 1 (x - z) * core Z x ρ z) +
          β * ∫ z in ball x r, Z z)) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = K * ((∫ z in ball x r, freeKernel 1 (x - z) * core Z x ρ z) +
          (2 * π)⁻¹ * β * ∫ z in ball x r, Z z) := by
        field_simp
    _ ≤ K * ((∫ z, freeKernel 1 (x - z) * core Z x ρ z) +
          (2 * π)⁻¹ * β * ∫ z in ball x r, Z z) := by
        gcongr

/-- `G₁ ∈ L^Q`. -/
theorem memLp_freeKernel_one_Q {g : ℝ} (hg : 0 < g) :
    MemLp (freeKernel 1) (ENNReal.ofReal (LTFixedRank.Exps.Q g)) := by
  have hQ := (LTFixedRank.Exps.one_lt_Q hg).le
  refine (integrable_norm_rpow_iff (LTFixedRank.measurable_freeKernel 1).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  refine (LTFixedRank.integrable_freeKernel_rpow one_pos hQ).congr
    (Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (LTFixedRank.freeKernel_nonneg 1 z)]

/-- **Hölder's inequality** for the Green potential: `G₁X(x) ≤ ‖G₁‖_Q ‖X‖_p`. -/
theorem integral_freeKernel_mul_le_normG1 {g : ℝ} (hg : 0 < g) {X : Plane → ℝ}
    (hX : IsPot g X) (x : Plane) :
    ∫ z, freeKernel 1 (x - z) * X z ≤
      normG1 (LTFixedRank.Exps.Q g) *
        (∫ z, X z ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) := by
  have hG : MemLp (fun z => freeKernel 1 (x - z)) (ENNReal.ofReal (LTFixedRank.Exps.Q g)) :=
    (memLp_freeKernel_one_Q hg).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (LTFixedRank.Exps.holderConjugate hg).symm
    (Eventually.of_forall fun z => LTFixedRank.freeKernel_nonneg 1 (x - z))
    (Eventually.of_forall hX.nonneg) hG hX.memLp
  have ht := integral_sub_left_eq_self (fun z => freeKernel 1 z ^ LTFixedRank.Exps.Q g) volume x
  rw [ht] at h
  exact h

/-- **A Green potential of order one forces a price of order one**: if `G₁X(x) ≥ a` with
`0 < a ≤ 1`, then `𝒫(X) ≥ c a²`. -/
theorem price_ge_of_le_integral_freeKernel : ∃ c : ℝ, 0 < c ∧ ∀ {g : ℝ}, 0 < g → g ≤ 1 →
    ∀ {X : Plane → ℝ}, IsPot g X → ∀ (x : Plane) {a : ℝ}, 0 < a → a ≤ 1 →
      a ≤ ∫ z, freeKernel 1 (x - z) * X z → c * a ^ 2 ≤ price g X := by
  obtain ⟨cL, hcL, hL⟩ := LTFixedRank.L1_lower
  obtain ⟨CG, hCG1, hCG⟩ := LTFixedRank.normG1_le
  refine ⟨cL / (12 * CG ^ 2), by positivity, fun {g} hg hg1 {X} hX x {a} ha ha1 hle => ?_⟩
  have hCG0 : 0 < CG := by linarith
  obtain ⟨p, hp_def⟩ : ∃ p, p = LTFixedRank.Exps.p g := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = LTFixedRank.Exps.Q g := ⟨_, rfl⟩
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ z, X z ^ p := ⟨_, rfl⟩
  have hp : 0 < p := hp_def ▸ LTFixedRank.Exps.p_pos hg
  have hp1 : p = 1 + g := by rw [hp_def]; rfl
  have hI0 : 0 ≤ I := by
    rw [hI_def]; exact integral_nonneg fun z => Real.rpow_nonneg (hX.nonneg z) _
  obtain ⟨u, hu_def⟩ : ∃ u, u = I ^ (1 / p) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu_def]; exact Real.rpow_nonneg hI0 _
  have hup : u ^ p = I := by
    rw [hu_def, ← Real.rpow_mul hI0, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hQ1 : 1 ≤ Q := hQ_def ▸ (LTFixedRank.Exps.one_lt_Q hg).le
  have hQ2 : Q ≤ 2 / g := by
    rw [hQ_def, LTFixedRank.Exps.Q]
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hG := integral_freeKernel_mul_le_normG1 hg hX x
  rw [← hp_def, ← hQ_def, ← hI_def, ← hu_def] at hG
  have hau : a * g ≤ 2 * CG * u := by
    have h1 : a ≤ CG * Q * u := hle.trans (hG.trans (mul_le_mul_of_nonneg_right (hCG Q hQ1) hu0))
    have h2 : CG * Q * u ≤ CG * (2 / g) * u := by gcongr
    have h3 : CG * (2 / g) * u * g = 2 * CG * u := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) hg.le
    linarith
  obtain ⟨b, hb_def⟩ : ∃ b, b = a / (2 * CG) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb_def]; positivity
  have hb1 : b ≤ 1 := by
    rw [hb_def, div_le_one (by positivity)]
    linarith
  have hbu : b * g ≤ u := by
    rw [hb_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h1 : (b * g) ^ p ≤ u ^ p := Real.rpow_le_rpow (by positivity) hbu hp.le
  have h2 : (b * g) ^ p = b ^ p * (g * g ^ g) := by
    rw [Real.mul_rpow hb0.le hg.le, hp1, Real.rpow_add hg, Real.rpow_one]
  have h3 : b ^ 2 ≤ b ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by rw [hp1]; linarith)
  have h4 : 1 / 3 ≤ g ^ g := by
    have h := rpow_neg_self_le hg
    rw [Real.rpow_neg hg.le] at h
    have hpos : 0 < g ^ g := Real.rpow_pos_of_pos hg g
    rw [inv_le_iff_one_le_mul₀ hpos] at h
    linarith
  have hLg : cL / g ≤ L1 g := hL g hg hg1
  rw [price_eq, ← hp_def, ← hI_def, ← hup]
  calc cL / (12 * CG ^ 2) * a ^ 2 = cL / g * (b ^ 2 * (g * (1 / 3))) := by
        rw [hb_def]; field_simp; ring
    _ ≤ cL / g * (b ^ p * (g * g ^ g)) := by gcongr
    _ = cL / g * (b * g) ^ p := by rw [h2]
    _ ≤ L1 g * u ^ p := mul_le_mul hLg h1 (by positivity) (L1_nonneg g)

end LTSmallExp.Disks
