import LTSmallExp.Comparison.Reduction.Residual.Tools

/-!
# The field of the residual: the homogeneous field near the center (paper, lines 1480–1489)

* `sq_srcPot_le_of_vanish` (analytic core): if `s ∈ L²` vanishes on `B(x₀, L/t)`, `0 ≤ b` and
  `b + 1 ≤ L/2`, then `v = G_k s` satisfies, for `t|y - x₀| ≤ b`,
  `v(y)² ≤ 2π²e L (1 + (k/t) L) e^{-2(k/t)(L - b - 1)} ⨍_{B(x₀, L/t)} v²`.
  Proof: `B(y, ρ₁) ⊂ B(x₀, L/t)` for `ρ₁ = (L - b)/t`; with `ρ₀ = (L - b - 1)/t` the annulus
  bound `v(y)² (∫_{ρ₀}^{ρ₁} ρ I₀(kρ))² ≤ (2π)⁻² π(ρ₁² - ρ₀²) ∫ v²`
  (`sq_srcPot_mul_le_annulus`), `∫_{ρ₀}^{ρ₁} ρ I₀(kρ) ≥ (ρ₁ - ρ₀) ρ₀ I₀(kρ₀)`,
  `ρ₀ ≥ L/(2t)`, and `I₀(x)⁻² ≤ π² e (1 + x) e^{-2x}` (`besselI0_lower`).
* `Config.resField_sub_resFieldIn`: `u - u_j = G_k(1_{V_j^c} s_R)`.
* `hom_explicit`: (hom) with the constant `2π²e`, for `L_j ≥ cJ ≥ 4K + 2`.
-/

open MeasureTheory Metric Real Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTSmallExp.Trace (besselI0)

/-- **The analytic core of (hom).** If `s ∈ L²` vanishes on `B(x₀, L/t)`, `0 ≤ b`,
`b + 1 ≤ L/2` and `t|y - x₀| ≤ b`, then for `v = G_k s`
`v(y)² ≤ 2π²e L (1 + (k/t) L) e^{-2(k/t)(L-b-1)} ⨍_{B(x₀,L/t)} v²`. -/
theorem sq_srcPot_le_of_vanish {k t L b : ℝ} (hk : 0 < k) (ht : 0 < t) (hb : 0 ≤ b)
    (hbL : b + 1 ≤ L / 2) {x₀ : Plane} {s : Plane → ℝ} (hs : MemLp s 2)
    (hz : ∀ z ∈ ball x₀ (L / t), s z = 0) {y : Plane} (hy : t * dist y x₀ ≤ b) :
    srcPot k s y ^ 2 ≤ 2 * π ^ 2 * exp 1 * L * (1 + k / t * L) *
      exp (-(2 * (k / t) * (L - b - 1))) * ⨍ z in ball x₀ (L / t), srcPot k s z ^ 2 := by
  have hs2 : MemLp s (ENNReal.ofReal 2) := by simpa using hs
  have hvc : Continuous (srcPot k s) := continuous_srcPot hk one_lt_two hs2
  have hL : 0 < L := by linarith
  set ρ₀ := (L - b - 1) / t with hρ₀_def
  set ρ₁ := (L - b) / t with hρ₁_def
  have hLb : L / 2 ≤ L - b - 1 := by linarith
  have hρ₀ : 0 < ρ₀ := div_pos (by linarith) ht
  have hρ₀₁ : ρ₀ ≤ ρ₁ := div_le_div_of_nonneg_right (by linarith) ht.le
  have hyx : dist y x₀ ≤ b / t := by rw [le_div_iff₀ ht, mul_comm]; exact hy
  have hball : ball y ρ₁ ⊆ ball x₀ (L / t) := fun z hz' => by
    rw [mem_ball] at hz' ⊢
    have e : ρ₁ + b / t = L / t := by rw [hρ₁_def]; field_simp; ring
    linarith [dist_triangle z y x₀]
  have hz' : ∀ z ∈ ball y ρ₁, s z = 0 := fun z hz'' => hz z (hball hz'')
  have main := sq_srcPot_mul_le_annulus hk hs hρ₀.le hρ₀₁ hz'
  -- the integrals of `v²`
  set N := ∫ z in ball x₀ (L / t), srcPot k s z ^ 2 with hN_def
  have hint : IntegrableOn (fun z => srcPot k s z ^ 2) (ball x₀ (L / t)) := by
    refine IntegrableOn.mono_set ?_ ball_subset_closedBall
    exact (hvc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x₀ (L / t))
  have hN1 : ∫ z in ball y ρ₁, srcPot k s z ^ 2 ≤ N :=
    setIntegral_mono_set hint (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall hball)
  have hvol : volume.real (ball x₀ (L / t)) = π * (L / t) ^ 2 :=
    LTFixedRank.volume_real_ball_plane' x₀ (div_pos hL ht)
  set M := ⨍ z in ball x₀ (L / t), srcPot k s z ^ 2 with hM_def
  have hNM : N = π * (L / t) ^ 2 * M := by
    rw [hM_def, setAverage_eq, smul_eq_mul, hvol, ← hN_def]
    have : π * (L / t) ^ 2 ≠ 0 := by positivity
    field_simp
  have hM0 : 0 ≤ M := by
    rw [hM_def, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun z => sq_nonneg _)
  -- the lower bound for the radial integral
  set I := besselI0 (k * ρ₀) with hI_def
  have hI1 : 1 ≤ I := Trace.one_le_besselI0 _
  have hrad : (ρ₁ - ρ₀) * (ρ₀ * I) ≤ ∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ) := by
    have hc : Continuous fun ρ : ℝ => ρ * besselI0 (k * ρ) :=
      continuous_id.mul (Trace.continuous_besselI0.comp (continuous_const.mul continuous_id))
    have h := intervalIntegral.integral_mono_on (μ := volume) hρ₀₁ intervalIntegrable_const
      (hc.intervalIntegrable ρ₀ ρ₁) (f := fun _ => ρ₀ * I) fun ρ hρ => by
        have h1 : I ≤ besselI0 (k * ρ) :=
          Disks.besselI0_monotoneOn (Set.mem_Ici.2 (by positivity))
            (Set.mem_Ici.2 (mul_nonneg hk.le (hρ₀.le.trans hρ.1)))
            (mul_le_mul_of_nonneg_left hρ.1 hk.le)
        exact mul_le_mul hρ.1 h1 (by linarith) (hρ₀.le.trans hρ.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hd : ρ₁ - ρ₀ = 1 / t := by rw [hρ₁_def, hρ₀_def]; field_simp; ring
  have hsum : ρ₁ ^ 2 - ρ₀ ^ 2 = (2 * L - 2 * b - 1) / t ^ 2 := by
    rw [hρ₁_def, hρ₀_def]; field_simp; ring
  -- `v(y)² I² (L - b - 1)² ≤ (2L - 2b - 1) L² M / 4`
  have hstep :
      srcPot k s y ^ 2 * I ^ 2 * (L - b - 1) ^ 2 ≤ (2 * L - 2 * b - 1) * L ^ 2 * M / 4 := by
    have hv0 : 0 ≤ srcPot k s y ^ 2 := sq_nonneg _
    have hlow : ((ρ₁ - ρ₀) * (ρ₀ * I)) ^ 2 ≤ (∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)) ^ 2 :=
      pow_le_pow_left₀ (by rw [hd]; positivity) hrad 2
    have h1 : srcPot k s y ^ 2 * ((ρ₁ - ρ₀) * (ρ₀ * I)) ^ 2 ≤
        ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) * N := by
      calc srcPot k s y ^ 2 * ((ρ₁ - ρ₀) * (ρ₀ * I)) ^ 2
          ≤ srcPot k s y ^ 2 * (∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlow hv0
        _ ≤ ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) *
              ∫ z in ball y ρ₁, srcPot k s z ^ 2 := main
        _ ≤ ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) * N := by
            refine mul_le_mul_of_nonneg_left hN1 ?_
            have : ρ₀ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ hρ₀.le hρ₀₁ 2
            exact mul_nonneg (by positivity) (mul_nonneg pi_pos.le (by linarith))
    rw [hd, hsum, hNM, hρ₀_def] at h1
    have e1 : srcPot k s y ^ 2 * (1 / t * ((L - b - 1) / t * I)) ^ 2 =
        srcPot k s y ^ 2 * I ^ 2 * (L - b - 1) ^ 2 / t ^ 4 := by
      field_simp
    have e2 : ((2 * π)⁻¹) ^ 2 * (π * ((2 * L - 2 * b - 1) / t ^ 2)) * (π * (L / t) ^ 2 * M) =
        (2 * L - 2 * b - 1) * L ^ 2 * M / 4 / t ^ 4 := by
      field_simp
      ring
    rw [e1, e2] at h1
    exact (div_le_div_iff_of_pos_right (by positivity)).1 h1
  -- `v(y)² I² ≤ 2 L M`
  have hstep2 : srcPot k s y ^ 2 * I ^ 2 ≤ 2 * L * M := by
    have hLb2 : L ^ 2 / 4 ≤ (L - b - 1) ^ 2 := by nlinarith
    have hA : 0 ≤ srcPot k s y ^ 2 * I ^ 2 := by positivity
    have h1 : srcPot k s y ^ 2 * I ^ 2 * (L ^ 2 / 4) ≤ 2 * L * M * (L ^ 2 / 4) := by
      calc srcPot k s y ^ 2 * I ^ 2 * (L ^ 2 / 4)
          ≤ srcPot k s y ^ 2 * I ^ 2 * (L - b - 1) ^ 2 := mul_le_mul_of_nonneg_left hLb2 hA
        _ ≤ (2 * L - 2 * b - 1) * L ^ 2 * M / 4 := hstep
        _ ≤ 2 * L * M * (L ^ 2 / 4) := by
            have : (2 * L - 2 * b - 1) ≤ 2 * L := by linarith
            have hLM : 0 ≤ L ^ 2 * M := by positivity
            nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- `I⁻² ≤ π² e (1 + x) e^{-2x}`, `x = kρ₀`
  set x := k * ρ₀ with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hIlow := besselI0_lower hx0
  have hsq1 : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  have hIsq : exp (2 * x) ≤ π ^ 2 * exp 1 * (1 + x) * I ^ 2 := by
    have h1 : π⁻¹ * exp (-(1 / 2)) * (exp x / √(1 + x)) * √(1 + x) ≤ I * √(1 + x) :=
      mul_le_mul_of_nonneg_right hIlow hsq1.le
    have e : π⁻¹ * exp (-(1 / 2)) * (exp x / √(1 + x)) * √(1 + x) =
        π⁻¹ * exp (-(1 / 2)) * exp x := by field_simp
    rw [e] at h1
    have h2 : (π⁻¹ * exp (-(1 / 2)) * exp x) ^ 2 ≤ (I * √(1 + x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have e2 : (π⁻¹ * exp (-(1 / 2)) * exp x) ^ 2 = π⁻¹ ^ 2 * exp (-1) * exp (2 * x) := by
      rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]; push_cast; ring_nf
    have e3 : (I * √(1 + x)) ^ 2 = I ^ 2 * (1 + x) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [e2, e3] at h2
    have hpi : 0 < π := pi_pos
    have hexp : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
    have hpi2 : π ^ 2 * π⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hpi.ne', one_pow]
    calc exp (2 * x) = (π ^ 2 * π⁻¹ ^ 2) * (exp (-1) * exp 1) * exp (2 * x) := by
          rw [hpi2, hexp]; ring
      _ = π ^ 2 * exp 1 * (π⁻¹ ^ 2 * exp (-1) * exp (2 * x)) := by ring
      _ ≤ π ^ 2 * exp 1 * (I ^ 2 * (1 + x)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = π ^ 2 * exp 1 * (1 + x) * I ^ 2 := by ring
  have hx1 : 1 + x ≤ 1 + k / t * L := by
    have h1 : ρ₀ ≤ L / t := div_le_div_of_nonneg_right (by linarith) ht.le
    have : x ≤ k / t * L :=
      calc x = k * ρ₀ := hx_def
        _ ≤ k * (L / t) := mul_le_mul_of_nonneg_left h1 hk.le
        _ = k / t * L := by ring
    linarith
  have hxe : exp (-(2 * (k / t) * (L - b - 1))) = exp (-(2 * x)) := by
    rw [hx_def, hρ₀_def]; congr 1; ring
  rw [hxe]
  have hI2 : 0 < I ^ 2 := by positivity
  have hfin : srcPot k s y ^ 2 * exp (2 * x) ≤
      2 * π ^ 2 * exp 1 * L * (1 + k / t * L) * M := by
    calc srcPot k s y ^ 2 * exp (2 * x)
        ≤ srcPot k s y ^ 2 * (π ^ 2 * exp 1 * (1 + x) * I ^ 2) :=
          mul_le_mul_of_nonneg_left hIsq (sq_nonneg _)
      _ = π ^ 2 * exp 1 * (1 + x) * (srcPot k s y ^ 2 * I ^ 2) := by ring
      _ ≤ π ^ 2 * exp 1 * (1 + x) * (2 * L * M) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ π ^ 2 * exp 1 * (1 + k / t * L) * (2 * L * M) := by
          gcongr
      _ = 2 * π ^ 2 * exp 1 * L * (1 + k / t * L) * M := by ring
  have hpos : 0 < exp (2 * x) := exp_pos _
  calc srcPot k s y ^ 2 = srcPot k s y ^ 2 * exp (2 * x) * exp (-(2 * x)) := by
        rw [mul_assoc, ← exp_add]; simp
    _ ≤ 2 * π ^ 2 * exp 1 * L * (1 + k / t * L) * M * exp (-(2 * x)) :=
        mul_le_mul_of_nonneg_right hfin (exp_pos _).le
    _ = 2 * π ^ 2 * exp 1 * L * (1 + k / t * L) * exp (-(2 * x)) * M := by ring

/-- `4K + 2 ≤ cJ` for small `g`: `(4K + 2)/J = 4 g^{.011} + 2 g^{.05} → 0`. -/
theorem eventually_four_K_add_two_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, 4 * Scales.K g + 2 ≤ c * Scales.J g := by
  have h0 : Tendsto (fun g : ℝ => 4 * g ^ (11 / 1000 : ℝ) + 2 * g ^ (50 / 1000 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc1 : ContinuousAt (fun g : ℝ => 4 * g ^ (11 / 1000 : ℝ) + 2 * g ^ (50 / 1000 : ℝ)) 0 :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))))
    convert hc1.tendsto using 2
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  filter_upwards [h0.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have hJ : Scales.J g * g ^ (11 / 1000 : ℝ) = Scales.K g := by
    unfold Scales.J Scales.K; rw [← Real.rpow_add hg0]; norm_num
  have hJ' : Scales.J g * g ^ (50 / 1000 : ℝ) = 1 := by
    unfold Scales.J; rw [← Real.rpow_add hg0]; norm_num
  have hJpos := Scales.J_pos hg0
  calc 4 * Scales.K g + 2
      = Scales.J g * (4 * g ^ (11 / 1000 : ℝ) + 2 * g ^ (50 / 1000 : ℝ)) := by
        linear_combination (-4) * hJ - 2 * hJ'
    _ ≤ Scales.J g * c := mul_le_mul_of_nonneg_left hg.le hJpos.le
    _ = c * Scales.J g := mul_comm _ _

namespace Config

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

theorem measurableSet_Vd (j : ι) : MeasurableSet (cfg.Vd j) := measurableSet_ball

variable [Fintype ι]

/-- `s_R = √R f ∈ L²`, as `0 ≤ R ≤ V ≤ sup V`. -/
theorem memLp_resSrc (hb : cfg.Basic g) {f : Plane → ℝ} (hf : MemLp f 2) :
    MemLp (cfg.resSrc g f) 2 := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  have hR : ∀ y, √(cfg.R g y) ≤ √B := fun y =>
    Real.sqrt_le_sqrt ((cfg.R_le_V g hb.V_nonneg y).trans (hB ⟨y, rfl⟩))
  refine (hf.const_mul √B).of_le ?_ (Eventually.of_forall fun y => ?_)
  · exact ((cfg.measurable_R g hb).sqrt.aestronglyMeasurable).mul hf.aestronglyMeasurable
  · simp only [resSrc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hR y) (abs_nonneg _)

/-- `u - u_j = G_k(1_{V_j^c} s_R)`. -/
theorem resField_sub_resFieldIn (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : MemLp f 2) (j : ι) (y : Plane) :
    cfg.resField g k f y - cfg.resFieldIn g k f j y =
      srcPot k ((cfg.Vd j)ᶜ.indicator (cfg.resSrc g f)) y := by
  have hs : MemLp (cfg.resSrc g f) (ENNReal.ofReal 2) := by
    simpa using cfg.memLp_resSrc hb hf
  have := srcPot_eq_add hk one_lt_two hs (cfg.measurableSet_Vd j) y
  unfold resField resFieldIn
  linarith

/-- **(hom)** with the constant `2π²e`: for `b ≤ 2K`, `t_j |y - x_j| ≤ b` and
`L_j ≥ cJ ≥ 4K + 2`, `(u - u_j)(y)² ≤ 2π²e L_j (1 + q_j L_j) e^{-2q_j(L_j-b-1)} ⨍_{V_j}(u - u_j)²`
with `q_j = k/t_j` (paper, lines 1480–1481 and 1488–1489). -/
theorem hom_explicit (c β ν c₀ : ℝ) (hc : 0 < c) : ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (k : ℝ), 0 < k → ∀ f : Plane → ℝ, MemLp f 2 →
        ∀ b : ℝ, 0 ≤ b → b ≤ 2 * Scales.K g → ∀ y : Plane, cfg.t j * dist y (cfg.x j) ≤ b →
          (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
            2 * π ^ 2 * exp 1 * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
              Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - b - 1))) *
              cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w) := by
  filter_upwards [eventually_four_K_add_two_le hc] with g hKJ
  intro ι _ cfg hb hh j k hk f hf b hb0 hbK y hy
  have hbL : b + 1 ≤ cfg.aper j / 2 := by linarith [hh.aper_ge j]
  have hdiff : (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w) =
      srcPot k ((cfg.Vd j)ᶜ.indicator (cfg.resSrc g f)) :=
    funext (cfg.resField_sub_resFieldIn hb hk hf j)
  have hs : MemLp ((cfg.Vd j)ᶜ.indicator (cfg.resSrc g f)) 2 :=
    (cfg.memLp_resSrc hb hf).indicator (cfg.measurableSet_Vd j).compl.nullMeasurableSet
  have hz : ∀ z ∈ ball (cfg.x j) (cfg.aper j / cfg.t j),
      (cfg.Vd j)ᶜ.indicator (cfg.resSrc g f) z = 0 := fun z hz =>
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz) _
  rw [cfg.resField_sub_resFieldIn hb hk hf j y, hdiff, apMeanSq]
  exact sq_srcPot_le_of_vanish hk (hb.t_pos j) hb0 hbL hs hz hy

end Config

end LTSmallExp.Comparison
