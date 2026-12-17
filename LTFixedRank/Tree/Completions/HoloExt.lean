import Mathlib

/-!
# Holomorphic extension of a real function with uniform Cauchy bounds

Let `g : ℝ → ℝ` be smooth on `(a, b)` with `|g^{(m)}(t)| ≤ A m! ρ^{-m}` for all `m ≥ 1` and
`t ∈ (a, b)`. Then `g` extends to a holomorphic `G` on the strip `a < re z < b`, `|im z| < ρ/2`,
with `|G(z) - g(re z)| ≤ 2A |im z| / ρ` and `|G''(z)| ≤ 64 A / ρ²` for `|im z| < ρ/4`.

Construction: the Taylor series `G_t(z) = Σ g^{(m)}(t)/m! (z - t)^m` at real centres converge on
`B(t, ρ)`; they agree with `g` on real points to the right of the centre (Taylor's theorem) and
hence with each other on overlaps (identity theorem); `G(z) = G_{re z}(z)`.
-/

open Set Filter Topology Metric
open scoped Nat NNReal ENNReal

noncomputable section

namespace LTFixedRank

namespace HoloExt

variable (g : ℝ → ℝ)

/-- The Taylor coefficients at `t₀`. -/
def coef (t₀ : ℝ) (m : ℕ) : ℂ := ((iteratedDeriv m g t₀ / m ! : ℝ) : ℂ)

/-- The Taylor series at `t₀`. -/
def ser (t₀ : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (coef g t₀)

/-- The local extension `G_{t₀}(z) = Σ coef_m (z - t₀)^m`. -/
def loc (t₀ : ℝ) (z : ℂ) : ℂ := (ser g t₀).sum (z - t₀)

variable {g} {A ρ t₀ : ℝ}

/-- Cauchy bounds on the coefficients. -/
lemma norm_coef_le (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m) {m : ℕ}
    (hm : 1 ≤ m) : ‖coef g t₀ m‖ ≤ A * ρ⁻¹ ^ m := by
  unfold coef
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  have := hA m hm
  linarith [show A * ρ⁻¹ ^ m * m ! = A * m ! * ρ⁻¹ ^ m by ring]

lemma le_radius (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m) :
    (ENNReal.ofReal ρ) ≤ (ser g t₀).radius := by
  have hA0 : 0 ≤ A := by
    have := hA 1 le_rfl
    have h1 : 0 ≤ |iteratedDeriv 1 g t₀| := abs_nonneg _
    have : 0 < (1 ! : ℝ) * ρ⁻¹ ^ 1 := by positivity
    nlinarith
  change ((ρ.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ (max ‖coef g t₀ 0‖ A) fun m => ?_
  rw [Real.coe_toNNReal _ hρ.le, ser, FormalMultilinearSeries.ofScalars_norm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one]; exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    calc ‖coef g t₀ m‖ * ρ ^ m ≤ A * ρ⁻¹ ^ m * ρ ^ m := by gcongr; exact norm_coef_le hA hm
      _ = A := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, mul_one]


lemma hasFPS (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m) :
    HasFPowerSeriesOnBall (loc g t₀) (ser g t₀) (t₀ : ℂ) (ENNReal.ofReal ρ) := by
  have hr := le_radius hρ hA
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ
  have h0 := ((ser g t₀).hasFPowerSeriesOnBall (lt_of_lt_of_le hpos hr)).mono hpos hr
  have := h0.comp_sub (t₀ : ℂ)
  simp only [zero_add] at this
  exact this

lemma analyticOnNhd_loc (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m) :
    AnalyticOnNhd ℂ (loc g t₀) (ball (t₀ : ℂ) ρ) := fun z hz =>
  (hasFPS hρ hA).analyticAt_of_mem (by rw [Metric.eball_ofReal]; exact hz)

lemma loc_center (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m) :
    loc g t₀ t₀ = g t₀ := by
  have := (hasFPS hρ hA).coeff_zero (fun _ => 0)
  rw [← this]
  simp [ser, coef, FormalMultilinearSeries.ofScalars]

lemma hasSum_loc (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m)
    {w : ℂ} (hw : w ∈ ball (t₀ : ℂ) ρ) :
    HasSum (fun n => coef g t₀ n * (w - t₀) ^ n) (loc g t₀ w) := by
  have hy : w - t₀ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) := by
    rw [Metric.eball_ofReal, mem_ball, dist_zero_right, ← dist_eq_norm]; exact hw
  have := (hasFPS hρ hA).hasSum hy
  simp only [ser, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel] at this
  exact this

/-- `|G_{t₀}(w) - g(t₀)| ≤ A q/(1-q)`, `q = |w - t₀|/ρ`. -/
lemma norm_loc_sub_le (hρ : 0 < ρ) (hA : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m)
    {w : ℂ} (hw : w ∈ ball (t₀ : ℂ) ρ) :
    ‖loc g t₀ w - g t₀‖ ≤ A * (‖w - t₀‖ / ρ) / (1 - ‖w - t₀‖ / ρ) := by
  set q := ‖w - t₀‖ / ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [mem_ball, dist_eq_norm] at hw; rw [div_lt_one hρ]; exact hw
  have h1 := hasSum_loc hρ hA hw
  have h0 : coef g t₀ 0 = g t₀ := by simp [coef]
  have hsub : HasSum (fun n => if n = 0 then 0 else coef g t₀ n * (w - t₀) ^ n)
      (loc g t₀ w - g t₀) := by
    have := h1.sub (hasSum_ite_eq 0 (g t₀ : ℂ))
    convert this using 1
    ext n
    split_ifs with h
    · subst h; simp [h0]
    · simp
  have hgeo : HasSum (fun n : ℕ => A * (q ^ n - if n = 0 then 1 else 0)) (A * q / (1 - q)) := by
    have := ((hasSum_geometric_of_lt_one hq0 hq1).sub (hasSum_ite_eq 0 (1 : ℝ))).mul_left A
    convert this using 2
    field_simp
    ring
  refine hsub.norm_le_of_bounded hgeo fun n => ?_
  split_ifs with h
  · subst h; simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 h
    rw [norm_mul, norm_pow, sub_zero]
    have := norm_coef_le hA hn
    calc ‖coef g t₀ n‖ * ‖w - t₀‖ ^ n ≤ A * ρ⁻¹ ^ n * ‖w - t₀‖ ^ n := by gcongr
      _ = A * q ^ n := by simp only [q]; rw [div_pow, inv_pow]; ring

variable {a b : ℝ}

/-- Taylor agreement to the right of the centre. -/
lemma loc_eq_right (hρ : 0 < ρ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b))
    (hA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo a b, |iteratedDeriv m g t| ≤ A * m ! * ρ⁻¹ ^ m)
    (ht₀ : t₀ ∈ Ioo a b) {s : ℝ} (hs : s ∈ Ioo a b) (hts : t₀ ≤ s) (hsρ : s - t₀ < ρ) :
    loc g t₀ s = g s := by
  have hA₀ : ∀ m, 1 ≤ m → |iteratedDeriv m g t₀| ≤ A * m ! * ρ⁻¹ ^ m := fun m hm => hA m hm t₀ ht₀
  rcases hts.eq_or_lt with rfl | hlt
  · exact loc_center hρ hA₀
  have hsub : Icc t₀ s ⊆ Ioo a b := fun y hy => ⟨lt_of_lt_of_le ht₀.1 hy.1, lt_of_le_of_lt hy.2 hs.2⟩
  have hU : UniqueDiffOn ℝ (Icc t₀ s) := uniqueDiffOn_Icc hlt
  have hcda : ∀ y ∈ Icc t₀ s, ∀ k : ℕ, ContDiffAt ℝ k g y := fun y hy k =>
    ((hg.contDiffAt (Ioo_mem_nhds (hsub hy).1 (hsub hy).2)).of_le (by exact_mod_cast le_top))
  have hwd : ∀ y ∈ Icc t₀ s, ∀ k, iteratedDerivWithin k g (Icc t₀ s) y = iteratedDeriv k g y :=
    fun y hy k => iteratedDerivWithin_eq_iteratedDeriv hU (hcda y hy k) hy
  set q := (s - t₀) / ρ
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hρ.le
  have hq1 : q < 1 := (div_lt_one hρ).2 hsρ
  -- the Taylor polynomials converge to `g s`
  have htay : Tendsto (fun N => taylorWithinEval g N (Icc t₀ s) t₀ s) atTop (𝓝 (g s)) := by
    have hrem : ∀ N : ℕ, ‖g s - taylorWithinEval g N (Icc t₀ s) t₀ s‖ ≤ A * ((N + 1) * q ^ (N + 1)) := by
      intro N
      have hcd : ContDiffOn ℝ (N + 1 : ℕ) g (Icc t₀ s) :=
        (hg.mono hsub).of_le (by exact_mod_cast le_top)
      have h := taylor_mean_remainder_bound (n := N) (C := A * (N + 1) ! * ρ⁻¹ ^ (N + 1))
        (by exact_mod_cast hcd) (right_mem_Icc.2 hlt.le) (fun y hy => by
          rw [hwd y hy, Real.norm_eq_abs]; exact hA (N + 1) (by omega) y (hsub hy))
      refine h.trans (le_of_eq ?_)
      simp only [q]
      rw [Nat.factorial_succ, div_pow, inv_pow]; push_cast
      field_simp
    have hlim : Tendsto (fun N : ℕ => A * ((N + 1) * q ^ (N + 1))) atTop (𝓝 0) := by
      have := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp] using this.const_mul A
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
    rw [norm_sub_rev]; exact hrem N
  -- the partial sums of the complex series are the Taylor polynomials
  have hpart : ∀ N, ∑ k ∈ Finset.range (N + 1), coef g t₀ k * ((s : ℂ) - t₀) ^ k =
      ((taylorWithinEval g N (Icc t₀ s) t₀ s : ℝ) : ℂ) := by
    intro N
    rw [taylor_within_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwd t₀ (left_mem_Icc.2 hlt.le) k]
    simp only [coef, smul_eq_mul]; push_cast; ring
  have hmem : (s : ℂ) ∈ ball (t₀ : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]; exact hsρ
  have h1 := ((hasSum_loc hρ hA₀ hmem).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => ((taylorWithinEval g N (Icc t₀ s) t₀ s : ℝ) : ℂ)) atTop
      (𝓝 (g s : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp htay
  refine tendsto_nhds_unique (h1.congr fun N => ?_) h2
  simp only [Function.comp]; exact hpart N

/-- Gluing: two local extensions agree on the overlap of their discs. -/
lemma loc_eqOn (hρ : 0 < ρ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b))
    (hA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo a b, |iteratedDeriv m g t| ≤ A * m ! * ρ⁻¹ ^ m)
    {t₁ : ℝ} (h0 : t₀ ∈ Ioo a b) (h1 : t₁ ∈ Ioo a b) (h01 : |t₀ - t₁| < ρ / 2) :
    EqOn (loc g t₀) (loc g t₁) (ball (t₀ : ℂ) ρ ∩ ball (t₁ : ℂ) ρ) := by
  set m := max t₀ t₁
  have hm0 : t₀ ≤ m := le_max_left _ _
  have hm1 : t₁ ≤ m := le_max_right _ _
  have hmb : m < b := max_lt h0.2 h1.2
  have hmt : m - t₀ ≤ |t₀ - t₁| ∧ m - t₁ ≤ |t₀ - t₁| := by
    have h1 := le_abs_self (t₀ - t₁)
    have h2 := neg_abs_le (t₀ - t₁)
    rcases le_total t₀ t₁ with h | h
    · rw [show m = t₁ from max_eq_right h]; constructor <;> linarith
    · rw [show m = t₀ from max_eq_left h]; constructor <;> linarith
  have hball : ∀ (c x : ℝ), |x - c| < ρ → (x : ℂ) ∈ ball (c : ℂ) ρ := fun c x h => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h
  have hmU : (m : ℂ) ∈ ball (t₀ : ℂ) ρ ∩ ball (t₁ : ℂ) ρ :=
    ⟨hball _ _ (by rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg (t₀ - t₁)]),
     hball _ _ (by rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg (t₀ - t₁)])⟩
  have hA₀ : ∀ k, 1 ≤ k → |iteratedDeriv k g t₀| ≤ A * k ! * ρ⁻¹ ^ k := fun k hk => hA k hk t₀ h0
  have hA₁ : ∀ k, 1 ≤ k → |iteratedDeriv k g t₁| ≤ A * k ! * ρ⁻¹ ^ k := fun k hk => hA k hk t₁ h1
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_loc hρ hA₀).mono inter_subset_left)
    ((analyticOnNhd_loc hρ hA₁).mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hmU ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set δ := min ε (min (ρ / 2 - |t₀ - t₁|) (b - m)) / 2
  have hδ : 0 < δ := by
    have : 0 < min ε (min (ρ / 2 - |t₀ - t₁|) (b - m)) :=
      lt_min hε (lt_min (by linarith) (by linarith))
    positivity
  have hδε : δ < ε := by
    have := min_le_left ε (min (ρ / 2 - |t₀ - t₁|) (b - m)); simp only [δ]; linarith
  have hδρ : δ < ρ / 2 - |t₀ - t₁| := by
    have := (min_le_right ε _).trans (min_le_left (ρ / 2 - |t₀ - t₁|) (b - m))
    have : 0 < min ε (min (ρ / 2 - |t₀ - t₁|) (b - m)) :=
      lt_min hε (lt_min (by linarith) (by linarith))
    simp only [δ]; linarith
  have hδb : δ < b - m := by
    have := (min_le_right ε _).trans (min_le_right (ρ / 2 - |t₀ - t₁|) (b - m))
    have : 0 < min ε (min (ρ / 2 - |t₀ - t₁|) (b - m)) :=
      lt_min hε (lt_min (by linarith) (by linarith))
    simp only [δ]; linarith
  set s := m + δ
  refine ⟨(s : ℂ), hεU ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [s, add_sub_cancel_left, abs_of_pos hδ]; exact hδε
  · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj, s]; linarith
  · have hs : s ∈ Ioo a b := ⟨by simp only [s]; linarith [h0.1], by simp only [s]; linarith⟩
    rw [loc_eq_right hρ hg hA h0 hs (by simp only [s]; linarith)
      (by simp only [s]; linarith [hmt.1]),
      loc_eq_right hρ hg hA h1 hs (by simp only [s]; linarith)
      (by simp only [s]; linarith [hmt.2])]

/-- The global extension `G(z) = G_{re z}(z)`. -/
def ext (g : ℝ → ℝ) (z : ℂ) : ℂ := loc g z.re z

/-- The strip `a < re z < b`, `|im z| < w`. -/
def strip (a b w : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ |z.im| < w}

lemma norm_sub_re (z : ℂ) : ‖z - (z.re : ℂ)‖ = |z.im| := by
  have : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma ext_eventuallyEq (hρ : 0 < ρ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b))
    (hA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo a b, |iteratedDeriv m g t| ≤ A * m ! * ρ⁻¹ ^ m)
    {z : ℂ} (hz : z ∈ strip a b (ρ / 2)) : ext g =ᶠ[𝓝 z] loc g z.re := by
  obtain ⟨hza, hzb, hzi⟩ := hz
  set δ := min (ρ / 4) (min (z.re - a) (b - z.re))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  filter_upwards [ball_mem_nhds z hδ] with w hw
  rw [mem_ball, dist_eq_norm] at hw
  have hre : |w.re - z.re| < δ := by
    have := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at this; linarith
  have him : |w.im| < ρ / 2 + ρ / 4 := by
    have h1 := Complex.abs_im_le_norm (w - z); rw [Complex.sub_im] at h1
    have : |w.im| ≤ |w.im - z.im| + |z.im| := by
      have := abs_add_le (w.im - z.im) z.im; rwa [sub_add_cancel] at this
    linarith [min_le_left (ρ / 4) (min (z.re - a) (b - z.re))]
  have hδ4 : δ ≤ ρ / 4 := min_le_left _ _
  have hwa : a < w.re := by
    have := min_le_left (z.re - a) (b - z.re)
    have := min_le_right (ρ / 4) (min (z.re - a) (b - z.re))
    linarith [(abs_lt.1 hre).1]
  have hwb : w.re < b := by
    have := min_le_right (z.re - a) (b - z.re)
    have := min_le_right (ρ / 4) (min (z.re - a) (b - z.re))
    linarith [(abs_lt.1 hre).2]
  unfold ext
  refine (loc_eqOn hρ hg hA (t₀ := w.re) (t₁ := z.re) ⟨hwa, hwb⟩ ⟨hza, hzb⟩ (by linarith) ⟨?_, ?_⟩)
  · rw [mem_ball, dist_eq_norm, norm_sub_re]; linarith
  · rw [mem_ball, dist_eq_norm]
    have : ‖w - (z.re : ℂ)‖ ≤ ‖w - z‖ + ‖z - (z.re : ℂ)‖ := by
      have := norm_add_le (w - z) (z - (z.re : ℂ)); rwa [sub_add_sub_cancel] at this
    rw [norm_sub_re] at this
    linarith

/-- **Holomorphic extension with Cauchy bounds.** -/
theorem exists_extension (hρ : 0 < ρ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b))
    (hA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo a b, |iteratedDeriv m g t| ≤ A * m ! * ρ⁻¹ ^ m) :
    DifferentiableOn ℂ (ext g) (strip a b (ρ / 2)) ∧ (∀ t ∈ Ioo a b, ext g t = g t) ∧
      (∀ z ∈ strip a b (ρ / 2), ‖ext g z - g z.re‖ ≤ 2 * A * |z.im| / ρ) ∧
      (∀ z ∈ strip a b (ρ / 4), ‖deriv (deriv (ext g)) z‖ ≤ 64 * A / ρ ^ 2) := by
  have hAt : ∀ t ∈ Ioo a b, ∀ m, 1 ≤ m → |iteratedDeriv m g t| ≤ A * m ! * ρ⁻¹ ^ m :=
    fun t ht m hm => hA m hm t ht
  have hzball : ∀ z ∈ strip a b (ρ / 2), z ∈ ball (z.re : ℂ) ρ := fun z hz => by
    rw [mem_ball, dist_eq_norm, norm_sub_re]; linarith [hz.2.2]
  refine ⟨fun z hz => ?_, fun t ht => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hd := ((analyticOnNhd_loc hρ (hAt z.re ⟨hz.1, hz.2.1⟩)) z (hzball z hz)).differentiableAt
    exact (hd.congr_of_eventuallyEq (ext_eventuallyEq hρ hg hA hz)).differentiableWithinAt
  · simp only [ext, Complex.ofReal_re]; exact loc_center hρ (hAt t ht)
  · have h := norm_loc_sub_le hρ (hAt z.re ⟨hz.1, hz.2.1⟩) (hzball z hz)
    rw [norm_sub_re] at h
    simp only [ext]
    have hq : |z.im| / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith [hz.2.2]
    have hq0 : 0 ≤ |z.im| / ρ := by positivity
    have hA0 : 0 ≤ A := by
      have := hA 1 le_rfl z.re ⟨hz.1, hz.2.1⟩
      have : 0 < (1 ! : ℝ) * ρ⁻¹ ^ 1 := by positivity
      nlinarith [abs_nonneg (iteratedDeriv 1 g z.re)]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith), show 2 * A * |z.im| / ρ = 2 * A * (|z.im| / ρ) by ring]
    nlinarith [mul_nonneg hA0 hq0]
  · -- Cauchy estimates for `F = G_t - g(t)` on `B(t, ρ/2)`
    set t := z.re
    have hz2 : z ∈ strip a b (ρ / 2) := ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
    have hAt' := hAt t ⟨hz.1, hz.2.1⟩
    have hA0 : 0 ≤ A := by
      have := hA 1 le_rfl t ⟨hz.1, hz.2.1⟩
      have : 0 < (1 ! : ℝ) * ρ⁻¹ ^ 1 := by positivity
      nlinarith [abs_nonneg (iteratedDeriv 1 g t)]
    set F : ℂ → ℂ := fun w => loc g t w - g t
    have hFan : AnalyticOnNhd ℂ F (ball (t : ℂ) ρ) :=
      (analyticOnNhd_loc hρ hAt').sub analyticOnNhd_const
    have hFb : ∀ w ∈ closedBall (t : ℂ) (ρ / 2), ‖F w‖ ≤ A := by
      intro w hw
      have hw' : w ∈ ball (t : ℂ) ρ := by
        rw [mem_closedBall] at hw; rw [mem_ball]; linarith
      have h := norm_loc_sub_le hρ hAt' hw'
      rw [mem_closedBall, dist_eq_norm] at hw
      have hq : ‖w - t‖ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
      have hq0 : 0 ≤ ‖w - t‖ / ρ := by positivity
      refine h.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hdF : ∀ w ∈ closedBall (t : ℂ) (3 * ρ / 8), ‖deriv F w‖ ≤ 8 * A / ρ := by
      intro w hw
      have hsub : closedBall w (ρ / 8) ⊆ ball (t : ℂ) ρ := by
        intro v hv; rw [mem_closedBall] at hv hw; rw [mem_ball]
        linarith [dist_triangle v w t]
      have hdc : DiffContOnCl ℂ F (ball w (ρ / 8)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball w (show (ρ / 8 : ℝ) ≠ 0 by positivity)]
        exact fun v hv => (hFan v (hsub hv)).differentiableAt.differentiableWithinAt
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc
        (fun v hv => hFb v (by
          rw [mem_sphere] at hv; rw [mem_closedBall] at hw ⊢; linarith [dist_triangle v w t]))
      calc ‖deriv F w‖ ≤ A / (ρ / 8) := this
        _ = 8 * A / ρ := by field_simp
    have hd2 : ‖deriv (deriv F) z‖ ≤ 64 * A / ρ ^ 2 := by
      have hzt : dist z (t : ℂ) < ρ / 4 := by rw [dist_eq_norm, norm_sub_re]; exact hz.2.2
      have hsub : closedBall z (ρ / 8) ⊆ ball (t : ℂ) ρ := by
        intro v hv; rw [mem_closedBall] at hv; rw [mem_ball]
        linarith [dist_triangle v z t]
      have hdc : DiffContOnCl ℂ (deriv F) (ball z (ρ / 8)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball z (show (ρ / 8 : ℝ) ≠ 0 by positivity)]
        exact fun v hv => (hFan.deriv v (hsub hv)).differentiableAt.differentiableWithinAt
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc
        (fun v hv => hdF v (by
          rw [mem_sphere] at hv; rw [mem_closedBall]; linarith [dist_triangle v z t]))
      calc ‖deriv (deriv F) z‖ ≤ 8 * A / ρ / (ρ / 8) := this
        _ = 64 * A / ρ ^ 2 := by field_simp; ring
    have hFd : deriv F = deriv (loc g t) := funext fun w => by simp [F]
    have hev := (ext_eventuallyEq hρ hg hA hz2).deriv
    rw [hev.deriv_eq, ← hFd]
    exact hd2

/-- Pointwise tail bound: only the Cauchy bounds at the centre `re z` enter. -/
theorem norm_ext_sub_le_of_center (hρ : 0 < ρ) {B : ℝ} {z : ℂ} (hz : |z.im| < ρ / 2)
    (hB : ∀ m, 1 ≤ m → |iteratedDeriv m g z.re| ≤ B * m ! * ρ⁻¹ ^ m) :
    ‖ext g z - g z.re‖ ≤ 2 * B * |z.im| / ρ := by
  have hzb : z ∈ ball (z.re : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, norm_sub_re]; linarith [abs_nonneg z.im]
  have h := norm_loc_sub_le hρ hB hzb
  rw [norm_sub_re] at h
  have hq : |z.im| / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
  have hq0 : 0 ≤ |z.im| / ρ := by positivity
  have hB0 : 0 ≤ B := by
    have := hB 1 le_rfl
    have : 0 < (1 ! : ℝ) * ρ⁻¹ ^ 1 := by positivity
    nlinarith [abs_nonneg (iteratedDeriv 1 g z.re)]
  simp only [ext]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith), show 2 * B * |z.im| / ρ = 2 * B * (|z.im| / ρ) by ring]
  nlinarith [mul_nonneg hB0 hq0]

/-- If `g` vanishes on `(a, b)`, its extension vanishes on the strip. -/
theorem ext_eq_zero_of_eqOn (hρ : 0 < ρ) (h0 : ∀ t ∈ Ioo a b, g t = 0) {z : ℂ}
    (hz : z ∈ strip a b (ρ / 2)) : ext g z = 0 := by
  have hre : z.re ∈ Ioo a b := ⟨hz.1, hz.2.1⟩
  have hev : g =ᶠ[𝓝 z.re] fun _ => 0 :=
    Filter.mem_of_superset (Ioo_mem_nhds hre.1 hre.2) fun t ht => h0 t ht
  have hd : ∀ m, iteratedDeriv m g z.re = 0 := fun m => by
    rw [hev.iteratedDeriv_eq]; simp
  have h := norm_ext_sub_le_of_center (g := g) (B := 0) hρ hz.2.2
    (fun m _ => by rw [hd m]; simp)
  rw [h0 _ hre, Complex.ofReal_zero, sub_zero] at h
  exact norm_le_zero_iff.1 (by simpa using h)

end HoloExt

end LTFixedRank
