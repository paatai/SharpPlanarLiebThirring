import LTFixedRank.Analysis.Young

/-!
# The Birman–Schwinger kernel operator

Facts about `kernelOp volume k` for the Birman–Schwinger kernel
`k(x, y) = √Y(x) G_u(x - y) √Y(y)` with `0 ≤ Y ∈ Lᵖ`, `p = 1 + γ`, `u > 0`. The kernel is written
out (not through `bsMul`) so that `Spectral/BirmanSchwinger.lean` can import this file.

* `isBoundedKernel_bs`, `isBoundedKernel_bs_of_admissible`: the kernel is bounded on `L²`
  (Young's inequality; no `L¹` assumption on `Y`).
* `isCompactOperator_bs`: the operator is compact (Hilbert–Schmidt for the bounded compactly
  supported truncations `truncY Y n`, the `Lᵖ` tail by the two-sided Young bound
  `norm_kernelOp_two_le`).
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank

variable {γ : ℝ} {Y : Plane → ℝ} {u : ℝ}

theorem integrable_rpow_p_of_memLp (hγ : 0 < γ) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) : Integrable fun x ↦ Y x ^ Exps.p γ := by
  have := hYp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)] at this
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (hY0 x), Exps.p]

/-- The Birman–Schwinger kernel `√Y(x) G_u(x - y) √Y(y)` is a bounded kernel on `L²(ℝ²)` for
measurable `0 ≤ Y ∈ Lᵖ`, `p = 1 + γ`, and `u > 0`. -/
theorem isBoundedKernel_bs (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) :
    IsBoundedKernel volume
      (fun x y ↦ Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)) :=
  isBoundedKernel_conv hγ hY hY0 (integrable_rpow_p_of_memLp hγ hY0 hYp)
    (measurable_freeKernel u) (freeKernel_nonneg u)
    (integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le)

theorem isBoundedKernel_bs_of_admissible (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) :
    IsBoundedKernel volume
      (fun x y ↦ Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)) :=
  isBoundedKernel_bs hγ hY.1 hY.2.1 hY.2.2.1 hu

/-! ### Two-sided kernels `a(x) G_u(x - y) b(y)` -/

/-- `‖a‖_{2p}` (valued in `ℝ≥0∞`), `p = 1 + γ`. -/
def norm2p (γ : ℝ) (a : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ‖a x‖ₑ ^ (2 * Exps.p γ)) ^ (1 / (2 * Exps.p γ))

/-- `‖G_u‖_Q` (valued in `ℝ≥0∞`), `Q = p / γ`. -/
def normGQ (γ u : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ‖freeKernel u x‖ₑ ^ Exps.Q γ) ^ (1 / Exps.Q γ)

theorem normGQ_ne_top (hγ : 0 < γ) (hu : 0 < u) : normGQ γ u ≠ ∞ := by
  have hi := (integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le).lintegral_lt_top
  have : ∫⁻ x, ‖freeKernel u x‖ₑ ^ Exps.Q γ = ∫⁻ x, ENNReal.ofReal (freeKernel u x ^ Exps.Q γ) :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (freeKernel_nonneg u x),
        ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg u x) (Exps.Q_pos hγ).le]
  exact ENNReal.rpow_ne_top_of_nonneg (by have := Exps.Q_pos hγ; positivity)
    (this ▸ hi.ne)

theorem eNorm_sqrt_rpow_two_mul {w : ℝ} (hw : 0 ≤ w) (q : ℝ) :
    ‖Real.sqrt w‖ₑ ^ (2 * q) = ENNReal.ofReal w ^ q := by
  rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.rpow_mul,
    show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hw]

theorem norm2p_sqrt_ne_top (hγ : 0 < γ) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) : norm2p γ (fun x ↦ Real.sqrt (Y x)) ≠ ∞ := by
  have hi := (integrable_rpow_p_of_memLp hγ hY0 hYp).lintegral_lt_top
  have : ∫⁻ x, ‖Real.sqrt (Y x)‖ₑ ^ (2 * Exps.p γ) =
      ∫⁻ x, ENNReal.ofReal (Y x ^ Exps.p γ) := lintegral_congr fun x ↦ by
    rw [eNorm_sqrt_rpow_two_mul (hY0 x),
      ENNReal.ofReal_rpow_of_nonneg (hY0 x) (Exps.p_pos hγ).le]
  exact ENNReal.rpow_ne_top_of_nonneg (by have := Exps.p_pos hγ; positivity) (this ▸ hi.ne)

theorem aestronglyMeasurable_two_kernel {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) (u : ℝ) :
    AEStronglyMeasurable (Function.uncurry fun x y ↦ a x * freeKernel u (x - y) * b y)
      ((volume : Measure Plane).prod volume) := by
  have : Measurable fun z : Plane × Plane ↦ a z.1 * freeKernel u (z.1 - z.2) * b z.2 :=
    ((ha.comp measurable_fst).mul ((measurable_freeKernel u).comp measurable_sub)).mul
      (hb.comp measurable_snd)
  exact this.aestronglyMeasurable

theorem kernelBound_two (hγ : 0 < γ) (hu : 0 < u) {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha' : norm2p γ a ≠ ∞) (hb' : norm2p γ b ≠ ∞) :
    KernelBound volume (fun x y ↦ a x * freeKernel u (x - y) * b y)
      (normGQ γ u * norm2p γ a * norm2p γ b).toNNReal := by
  intro f g hf hg
  refine (lintegral_conv_kernel_le₂ hγ ha hb (measurable_freeKernel u) f g hf hg).trans
    (le_of_eq ?_)
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top (normGQ_ne_top hγ hu) ha') hb')]
  rfl

theorem isBoundedKernel_two (hγ : 0 < γ) (hu : 0 < u) {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha' : norm2p γ a ≠ ∞) (hb' : norm2p γ b ≠ ∞) :
    IsBoundedKernel volume (fun x y ↦ a x * freeKernel u (x - y) * b y) :=
  ⟨aestronglyMeasurable_two_kernel ha hb u, _, kernelBound_two hγ hu ha hb ha' hb'⟩

/-- `‖a G_u(· - ·) b‖ ≤ ‖G_u‖_Q ‖a‖_{2p} ‖b‖_{2p}`. -/
theorem norm_kernelOp_two_le (hγ : 0 < γ) (hu : 0 < u) {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha' : norm2p γ a ≠ ∞) (hb' : norm2p γ b ≠ ∞) :
    ‖kernelOp volume (fun x y ↦ a x * freeKernel u (x - y) * b y)‖ ≤
      (normGQ γ u * norm2p γ a * norm2p γ b).toReal := by
  have := norm_kernelOp_le (aestronglyMeasurable_two_kernel ha hb u)
    (kernelBound_two hγ hu ha hb ha' hb')
  rwa [ENNReal.coe_toNNReal_eq_toReal] at this

/-! ### Homogeneity -/

/-- The operator for `c • Y` is `c` times the operator for `Y`, `c ≥ 0`. -/
theorem kernelOp_bs_smul (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) {c : ℝ} (hc : 0 ≤ c) :
    kernelOp volume
        (fun x y ↦ Real.sqrt (c * Y x) * freeKernel u (x - y) * Real.sqrt (c * Y y)) =
      c • kernelOp volume
        (fun x y ↦ Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)) := by
  have : (fun x y ↦ Real.sqrt (c * Y x) * freeKernel u (x - y) * Real.sqrt (c * Y y)) =
      c • fun x y ↦ Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y) := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hc]
    have := Real.mul_self_sqrt hc
    linear_combination (Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)) * this
  rw [this, kernelOp_smul c (isBoundedKernel_bs hγ hY hY0 hYp hu)]

/-! ### Compactness -/

/-- The truncation `min(Y, n)` on the closed ball of radius `n`, `0` outside. -/
def truncY (Y : Plane → ℝ) (n : ℕ) (x : Plane) : ℝ :=
  (Metric.closedBall (0 : Plane) n).indicator (fun x ↦ min (Y x) n) x

theorem measurable_truncY (hY : Measurable Y) (n : ℕ) : Measurable (truncY Y n) :=
  (hY.min measurable_const).indicator Metric.isClosed_closedBall.measurableSet

theorem truncY_nonneg (hY0 : ∀ x, 0 ≤ Y x) (n : ℕ) (x : Plane) : 0 ≤ truncY Y n x := by
  unfold truncY Set.indicator; split_ifs
  · exact le_min (hY0 x) (Nat.cast_nonneg n)
  · exact le_rfl

theorem truncY_le (hY0 : ∀ x, 0 ≤ Y x) (n : ℕ) (x : Plane) : truncY Y n x ≤ Y x := by
  unfold truncY Set.indicator; split_ifs
  · exact min_le_left _ _
  · exact hY0 x

theorem truncY_le_indicator (n : ℕ) (x : Plane) :
    truncY Y n x ≤ (Metric.closedBall (0 : Plane) n).indicator (fun _ ↦ (n : ℝ)) x := by
  unfold truncY Set.indicator; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem eventually_truncY_eq (x : Plane) : ∀ᶠ n : ℕ in Filter.atTop, truncY Y n x = Y x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ (Y x))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : max ‖x‖ (Y x) ≤ n := hN.trans (by exact_mod_cast hn)
  have hx : x ∈ Metric.closedBall (0 : Plane) n := by
    simpa using (le_max_left _ _).trans hn'
  simp only [truncY, Set.indicator_of_mem hx]
  exact min_eq_left ((le_max_right _ _).trans hn')

theorem tendsto_norm2p_sqrt_sub_truncY (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) :
    Filter.Tendsto (fun n : ℕ ↦ norm2p γ (fun x ↦ Real.sqrt (Y x) - Real.sqrt (truncY Y n x)))
      Filter.atTop (nhds 0) := by
  have hp0 : 0 < 2 * Exps.p γ := by have := Exps.p_pos hγ; positivity
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ∫⁻ x, ‖Real.sqrt (Y x) - Real.sqrt (truncY Y n x)‖ₑ ^ (2 * Exps.p γ))
      Filter.atTop (nhds (∫⁻ _ : Plane, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun x ↦ ‖Real.sqrt (Y x)‖ₑ ^ (2 * Exps.p γ)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_
    · exact ((hY.sqrt.sub (measurable_truncY hY n).sqrt).eNorm).pow_const _
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      simp only [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.sqrt_le_sqrt (truncY_le hY0 n x)
      have h2 := Real.sqrt_nonneg (truncY Y n x)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith
    · have := norm2p_sqrt_ne_top hγ hY0 hYp
      unfold norm2p at this
      exact fun h ↦ this (by rw [h]; exact ENNReal.top_rpow_of_pos (by positivity))
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_truncY_eq (Y := Y) x] with n hn
      rw [hn, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
  rw [lintegral_zero] at hlim
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 * Exps.p γ))).tendsto 0 |>.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  exact this

/-- The truncated kernels are Hilbert–Schmidt. -/
theorem memLp_bs_truncY (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x) (hu : 0 < u) (n : ℕ) :
    MemLp (Function.uncurry fun x y ↦
        Real.sqrt (truncY Y n x) * freeKernel u (x - y) * Real.sqrt (truncY Y n y)) 2
      ((volume : Measure Plane).prod volume) := by
  set W := truncY Y n
  have hW0 := truncY_nonneg hY0 n
  set B := Metric.closedBall (0 : Plane) n
  set c : ℝ≥0∞ := (n : ℝ≥0∞)
  have hGm : Measurable fun x ↦ ‖freeKernel u x‖ₑ ^ 2 := (measurable_freeKernel u).eNorm.pow_const 2
  have hG2 : ∫⁻ x, ‖freeKernel u x‖ₑ ^ 2 < ∞ := by
    have hi := (integrable_freeKernel_rpow (s := 2) hu one_le_two).lintegral_lt_top
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hi
    rw [Real.eNorm_eq_ofReal (freeKernel_nonneg u x), ← ENNReal.ofReal_pow
      (freeKernel_nonneg u x), ← Real.rpow_natCast]
    norm_num
  have hW : ∀ x, ‖Real.sqrt (W x)‖ₑ ^ 2 ≤ B.indicator (fun _ ↦ c) x := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (hW0 x)]
    refine (ENNReal.ofReal_le_ofReal (truncY_le_indicator n x)).trans (le_of_eq ?_)
    simp only [Set.indicator]; split_ifs <;> simp [c]
  have hbound : ∀ z : Plane × Plane,
      ‖Real.sqrt (W z.1) * freeKernel u (z.1 - z.2) * Real.sqrt (W z.2)‖ₑ ^ 2 ≤
        B.indicator (fun _ ↦ c) z.1 * ‖freeKernel u (z.1 - z.2)‖ₑ ^ 2 * c := by
    intro z
    rw [eNorm_mul, eNorm_mul, mul_pow, mul_pow]
    gcongr
    · exact hW z.1
    · exact (hW z.2).trans (Set.indicator_le_self' (fun _ _ ↦ zero_le) z.2)
  have hint : ∫⁻ z : Plane × Plane, B.indicator (fun _ ↦ c) z.1 *
      ‖freeKernel u (z.1 - z.2)‖ₑ ^ 2 * c ∂(volume.prod volume) < ∞ := by
    have hm : Measurable fun z : Plane × Plane ↦ B.indicator (fun _ ↦ c) z.1 *
        ‖freeKernel u (z.1 - z.2)‖ₑ ^ 2 * c :=
      (((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
        measurable_fst).mul (hGm.comp measurable_sub)).mul_const _
    rw [lintegral_prod _ hm.aemeasurable]
    have : ∀ x, ∫⁻ y, B.indicator (fun _ ↦ c) x * ‖freeKernel u (x - y)‖ₑ ^ 2 * c =
        B.indicator (fun _ ↦ c) x * (∫⁻ y, ‖freeKernel u y‖ₑ ^ 2) * c := fun x ↦ by
      have h1 : Measurable fun y ↦ ‖freeKernel u (x - y)‖ₑ ^ 2 :=
        hGm.comp (measurable_const.sub measurable_id)
      have h2 : Measurable fun y ↦ B.indicator (fun _ ↦ c) x * ‖freeKernel u (x - y)‖ₑ ^ 2 :=
        measurable_const.mul h1
      rw [lintegral_mul_const _ h2, lintegral_const_mul _ h1,
        lintegral_sub_left_eq_self (fun y ↦ ‖freeKernel u y‖ₑ ^ 2) x]
    simp_rw [this]
    rw [lintegral_mul_const _ ((measurable_const.indicator
      Metric.isClosed_closedBall.measurableSet).mul_const _),
      lintegral_mul_const _ (measurable_const.indicator Metric.isClosed_closedBall.measurableSet),
      lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp [c])
      measure_closedBall_lt_top) hG2) (by simp [c])
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (aestronglyMeasurable_two_kernel (measurable_truncY hY n).sqrt
      (measurable_truncY hY n).sqrt u)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt ?_ hint).ne
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  refine lintegral_mono fun z ↦ ?_
  have := hbound z
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at this
  exact this

theorem norm2p_mono {a b : Plane → ℝ} (h : ∀ x, ‖a x‖ ≤ ‖b x‖) (hγ : 0 < γ) :
    norm2p γ a ≤ norm2p γ b := by
  have hp0 : 0 < 2 * Exps.p γ := by have := Exps.p_pos hγ; positivity
  unfold norm2p
  gcongr with x
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using h x)

/-- **Compactness** of the Birman–Schwinger kernel operator for measurable `0 ≤ Y ∈ Lᵖ`,
`u > 0`. -/
theorem isCompactOperator_bs (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) :
    IsCompactOperator (kernelOp volume
      (fun x y ↦ Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y))) := by
  set sY : Plane → ℝ := fun x ↦ Real.sqrt (Y x)
  set sW : ℕ → Plane → ℝ := fun n x ↦ Real.sqrt (truncY Y n x)
  set d : ℕ → Plane → ℝ := fun n x ↦ sY x - sW n x
  have hsY : Measurable sY := hY.sqrt
  have hsW : ∀ n, Measurable (sW n) := fun n ↦ (measurable_truncY hY n).sqrt
  have hd : ∀ n, Measurable (d n) := fun n ↦ hsY.sub (hsW n)
  have hNY := norm2p_sqrt_ne_top hγ hY0 hYp
  have hsWle : ∀ n, norm2p γ (sW n) ≤ norm2p γ sY := fun n ↦ norm2p_mono (fun x ↦ by
    simp only [sW, sY, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (truncY_le hY0 n x)) hγ
  have hNW : ∀ n, norm2p γ (sW n) ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hNY (hsWle n)
  have hdle : ∀ n, norm2p γ (d n) ≤ norm2p γ sY := fun n ↦ norm2p_mono (fun x ↦ by
    have h1 := Real.sqrt_le_sqrt (truncY_le hY0 n x)
    have h2 := Real.sqrt_nonneg (truncY Y n x)
    simp only [d, sW, sY, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (Y x))]
    rw [abs_of_nonneg (by linarith)]; linarith) hγ
  have hNd : ∀ n, norm2p γ (d n) ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hNY (hdle n)
  have hsplit : ∀ n, (fun x y ↦ sY x * freeKernel u (x - y) * sY y) =
      (fun x y ↦ sW n x * freeKernel u (x - y) * sW n y) +
      ((fun x y ↦ d n x * freeKernel u (x - y) * sY y) +
        fun x y ↦ sW n x * freeKernel u (x - y) * d n y) := fun n ↦ by
    funext x y; simp only [Pi.add_apply, d]; ring
  have hdiff : ∀ n, kernelOp volume (fun x y ↦ sY x * freeKernel u (x - y) * sY y) -
      kernelOp volume (fun x y ↦ sW n x * freeKernel u (x - y) * sW n y) =
      kernelOp volume (fun x y ↦ d n x * freeKernel u (x - y) * sY y) +
        kernelOp volume (fun x y ↦ sW n x * freeKernel u (x - y) * d n y) := fun n ↦ by
    have h1 := isBoundedKernel_two hγ hu (hd n) hsY (hNd n) hNY
    have h2 := isBoundedKernel_two hγ hu (hsW n) (hd n) (hNW n) (hNd n)
    have h3 := isBoundedKernel_two hγ hu (hsW n) (hsW n) (hNW n) (hNW n)
    have e := kernelOp_add h3 (h1.add h2)
    rw [← hsplit n] at e
    rw [e, kernelOp_add h1 h2]
    abel
  have hGQ := normGQ_ne_top hγ hu
  have hlim : Filter.Tendsto (fun n ↦ 2 * (normGQ γ u * norm2p γ sY * norm2p γ (d n)))
      Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_norm2p_sqrt_sub_truncY hγ hY hY0 hYp)
      (Or.inr (ENNReal.mul_ne_top hGQ hNY) : (0 : ℝ≥0∞) ≠ 0 ∨ normGQ γ u * norm2p γ sY ≠ ∞)
    have := ENNReal.Tendsto.const_mul (a := 2) this (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  refine isCompactOperator_of_approx fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨_, isCompactOperator_kernelOp (memLp_bs_truncY hY hY0 hu n), ?_⟩
  change ‖kernelOp volume (fun x y ↦ sY x * freeKernel u (x - y) * sY y) -
      kernelOp volume (fun x y ↦ sW n x * freeKernel u (x - y) * sW n y)‖ < ε
  rw [hdiff n]
  have hfin : normGQ γ u * norm2p γ sY * norm2p γ (d n) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hGQ hNY) (hNd n)
  calc _ ≤ ‖kernelOp volume (fun x y ↦ d n x * freeKernel u (x - y) * sY y)‖ +
        ‖kernelOp volume (fun x y ↦ sW n x * freeKernel u (x - y) * d n y)‖ := norm_add_le _ _
    _ ≤ (normGQ γ u * norm2p γ (d n) * norm2p γ sY).toReal +
        (normGQ γ u * norm2p γ (sW n) * norm2p γ (d n)).toReal :=
        add_le_add (norm_kernelOp_two_le hγ hu (hd n) hsY (hNd n) hNY)
          (norm_kernelOp_two_le hγ hu (hsW n) (hd n) (hNW n) (hNd n))
    _ ≤ (normGQ γ u * norm2p γ sY * norm2p γ (d n)).toReal +
        (normGQ γ u * norm2p γ sY * norm2p γ (d n)).toReal := by
        refine add_le_add (ENNReal.toReal_mono hfin (le_of_eq (by ring)))
          (ENNReal.toReal_mono hfin ?_)
        gcongr
        exact hsWle n
    _ = (2 * (normGQ γ u * norm2p γ sY * norm2p γ (d n))).toReal := by
        rw [ENNReal.toReal_mul]; simp; ring
    _ < ε := by
        rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)]
        exact hn

end LTFixedRank
