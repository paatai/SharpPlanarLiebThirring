import LTSmallExp.Comparison.Reduction.Residual.Sites
import LTSmallExp.Comparison.Reduction.Residual.Field
import LTSmallExp.Foundations.InteriorL2

/-!
# The field of the residual: active sites (paper, lines 1497–1499)

"For active sites subtract the central value and use interior gradient estimates on the empty
unit disks with bounded overlap. Nonfast tails cost `O(e^{-c/γ})‖u‖_k²` by the preceding density
bound."

`R = 0` on `U_j = B(x_j, K/t_j)` (ii), so `u = G_k s_R` is `k`-harmonic there, and the `L²`
interior gradient estimate (`kHarmonic_lipschitz_L2`) on `U_j` bounds `|u - u(x_j)|` on the core
`B̄(x_j, e^{-β/γ}/t_j)` and `|u(x_j)|`. With `Var_{μ_j} u ≤ ∫(u - u(x_j))² dμ_j`, the disks `U_j`
of the active sites (momenta `≤ 2k`) packed by `sum_mul_setIntegral_ball_le`, and the tails by
`sum_integral_tail_mul_le`:

* `integral_sub_integral_sq_le`: `∫(u - ∫u dμ)² dμ ≤ ∫(u - a)² dμ` for a probability measure;
* `sq_le_of_abs_sub_le_ball`: the central value `h(x₀)²` by the mean of `h²` on a disk and the
  oscillation;
* `Config.kHarmonicOn_resField`: `u` is `k`-harmonic on `U_j`;
* `Config.t_le_two_mul_of_active`: active sites have `t_j ≤ 2k`;
* `Config.var_siteMeasure_le`: `Var_{μ_j} u ≤ (C₁² e^{-2β/γ}/K⁴ + C₂ e^{-1/γ}/(πγK²)) t_j² ∫_{U_j}u²
  + 2∫σ_j u²/∫Y_j` for one site;
* `active_explicit`: `Σ_{active} Var_{μ_j} u ≤ C (e^{-2β/γ} + e^{-1/(2γ)}) k² ∫u²`, `C` absolute.
-/

open MeasureTheory Metric Filter Topology
open scoped Real

noncomputable section

namespace LTSmallExp.Comparison

/-- **Variance and constants**: for a probability measure `μ`, a bounded measurable `u` and every
constant `a`, `∫(u - ∫u dμ)² dμ ≤ ∫(u - a)² dμ`. -/
theorem integral_sub_integral_sq_le {μ : Measure Plane} [IsProbabilityMeasure μ]
    {u : Plane → ℝ} (hu : Measurable u) {M : ℝ} (hM : ∀ y, |u y| ≤ M) (a : ℝ) :
    ∫ y, (u y - ∫ y', u y' ∂μ) ^ 2 ∂μ ≤ ∫ y, (u y - a) ^ 2 ∂μ := by
  set m := ∫ y', u y' ∂μ with hm
  have hi : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable M
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
  have him : Integrable (fun y => u y - m) μ := hi.sub (integrable_const m)
  have hi2 : Integrable (fun y => (u y - m) ^ 2) μ :=
    Integrable.of_bound ((hu.sub_const m).pow_const 2).aestronglyMeasurable ((M + |m|) ^ 2)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hM y])) 2)
  have hi1 : Integrable (fun y => 2 * (m - a) * (u y - m)) μ := him.const_mul _
  have hi1' : Integrable (fun y => 2 * (m - a) * (u y - m) + (m - a) ^ 2) μ :=
    hi1.add (integrable_const _)
  have h0 : ∫ y, (2 * (m - a) * (u y - m) + (m - a) ^ 2) ∂μ = (m - a) ^ 2 := by
    rw [integral_add hi1 (integrable_const _), integral_const_mul,
      integral_sub hi (integrable_const m), ← hm]
    simp
  calc ∫ y, (u y - m) ^ 2 ∂μ ≤ ∫ y, (u y - m) ^ 2 ∂μ + (m - a) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = ∫ y, (u y - a) ^ 2 ∂μ := by
        rw [← h0, ← integral_add hi2 hi1']
        congr 1; ext y; ring

/-- **The central value**: if `|h(y) - h(x₀)| ≤ L` on `B(x₀, r)`, then
`h(x₀)² ≤ 2 (πr²)⁻¹ ∫_{B(x₀,r)} h² + 2L²`. -/
theorem sq_le_of_abs_sub_le_ball {h : Plane → ℝ} {x₀ : Plane} {r L : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun y => h y ^ 2) (ball x₀ r))
    (hL : ∀ y ∈ ball x₀ r, |h y - h x₀| ≤ L) :
    h x₀ ^ 2 ≤ 2 * (∫ y in ball x₀ r, h y ^ 2) / (π * r ^ 2) + 2 * L ^ 2 := by
  have hvol := LTFixedRank.volume_real_ball_plane' x₀ hr
  have hpos : 0 < π * r ^ 2 := by positivity
  have hpt : ∀ y ∈ ball x₀ r, h x₀ ^ 2 ≤ 2 * h y ^ 2 + 2 * L ^ 2 := fun y hy => by
    have h2 : (h y - h x₀) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL y hy) 2
    nlinarith [sq_nonneg (2 * h y - h x₀)]
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) (ball x₀ r) := fun c =>
    integrableOn_const measure_ball_lt_top.ne
  have hint2 : IntegrableOn (fun y => 2 * h y ^ 2 + 2 * L ^ 2) (ball x₀ r) :=
    (hint.const_mul 2).add (hc _)
  have hmono := setIntegral_mono_on (hc _) hint2 measurableSet_ball hpt
  rw [setIntegral_const, integral_add (hint.const_mul 2) (hc _), integral_const_mul,
    setIntegral_const, hvol, smul_eq_mul, smul_eq_mul] at hmono
  rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
  linarith

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- `0 ≤ R ≤ V`, so `R ∈ L¹`. -/
theorem integrable_R (hb : cfg.Basic g) : Integrable (cfg.R g) :=
  (cfg.integrable_V_of_basic hb).mono' (cfg.measurable_R g hb).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cfg.R_nonneg g y)]
      exact cfg.R_le_V g hb.V_nonneg y)

omit [Fintype ι] in
/-- `s_R = √R f` vanishes off the support of `V ≥ R`. -/
theorem hasCompactSupport_resSrc (hb : cfg.Basic g) (f : Plane → ℝ) :
    HasCompactSupport (cfg.resSrc g f) :=
  hb.V_compact.mono fun y hy => Function.mem_support.2 fun hV => (Function.mem_support.1 hy) (by
    have hR : cfg.R g y = 0 :=
      le_antisymm ((cfg.R_le_V g hb.V_nonneg y).trans hV.le) (cfg.R_nonneg g y)
    simp [resSrc, hR])

/-- `s_R = √R f ∈ L¹` by Hölder, as `√R, f ∈ L²`. -/
theorem integrable_resSrc (hb : cfg.Basic g) {f : Plane → ℝ} (hf : MemLp f 2) :
    Integrable (cfg.resSrc g f) :=
  (memLp_sqrt_of_integrable (cfg.measurable_R g hb).aestronglyMeasurable (cfg.R_nonneg g)
    (cfg.integrable_R hb)).integrable_mul hf

/-- `u = G_k s_R` is `k`-harmonic on `U_j = B(x_j, K/t_j)`, where `R = 0` (ii). -/
theorem kHarmonicOn_resField {c β ν c₀ : ℝ} (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    {k : ℝ} (hk : 0 < k) {f : Plane → ℝ} (hf : MemLp f 2) (j : ι) :
    LTFixedRank.KHarmonicOn k (cfg.resField g k f) (cfg.x j) (Scales.K g / cfg.t j) :=
  LTFixedRank.kHarmonicOn_freeKernel_conv hk (cfg.integrable_resSrc hb hf)
    (cfg.hasCompactSupport_resSrc hb f) fun z hz => by
      have hR : cfg.R g z ≠ 0 := fun h0 => hz (by simp [resSrc, h0])
      have hU : z ∉ cfg.U g j := fun hU => hR (hh.R_zero j z hU)
      rw [U, mem_ball, not_lt, dist_eq_norm] at hU
      exact hU

/-- **Active momenta**: for `κe^{-d} ≤ k` and `3d + e^{-cJ} ≤ log 2` an active site has
`t_j ≤ 2k`, as `t_j ≤ e^{e^{-cJ}} p_j` (i), `p_j ≤ e^{2d} κ` and `κ ≤ e^{d} k`. -/
theorem t_le_two_mul_of_active {c β ν c₀ : ℝ} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ) (hk : κ * Real.exp (-Scales.d₀' g) ≤ k)
    (hsm : 3 * Scales.d₀' g + Real.exp (-(c * Scales.J g)) ≤ Real.log 2) {j : ι}
    (hj : j ∈ cfg.active g κ) : cfg.t j ≤ 2 * k := by
  set d := Scales.d₀' g
  set ε := Real.exp (-(c * Scales.J g))
  have hp := Config.pl_pos hg hb hh j
  have ht := hb.t_pos j
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have h1 : cfg.t j ≤ cfg.pl g j * Real.exp ε := by
    have hl : Real.log (cfg.t j / cfg.pl g j) ≤ ε := by
      rw [← inv_div, Real.log_inv]
      exact (neg_le_abs _).trans (hh.pole_close j)
    rw [Real.log_le_iff_le_exp (div_pos ht hp), div_le_iff₀ hp] at hl
    linarith
  have h2 : cfg.pl g j ≤ κ * Real.exp (2 * d) := by
    have hl : Real.log (cfg.pl g j / κ) ≤ 2 * d := (le_abs_self _).trans ((cfg.mem_active).1 hj)
    rw [Real.log_le_iff_le_exp (div_pos hp hκ), div_le_iff₀ hκ] at hl
    linarith
  have h3 : κ ≤ k * Real.exp d := by
    have := mul_le_mul_of_nonneg_right hk (Real.exp_pos d).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  calc cfg.t j ≤ cfg.pl g j * Real.exp ε := h1
    _ ≤ k * Real.exp d * Real.exp (2 * d) * Real.exp ε := by
        gcongr; exact h2.trans (by gcongr)
    _ = k * Real.exp (3 * d + ε) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
          show d + (2 * d + ε) = 3 * d + ε by ring]
    _ ≤ k * Real.exp (Real.log 2) := by gcongr
    _ = 2 * k := by rw [Real.exp_log two_pos, mul_comm]

/-- **One site**: if `u = G_k s_R` satisfies the interior Lipschitz bound
`|u(y) - u(x_j)| ≤ C₁ R₀⁻² √N_j |y - x_j|` on `B(x_j, R₀/8)`, `R₀ = K/t_j`,
`N_j = ∫_{U_j} u²`, and `K ≥ 8`, then
`Var_{μ_j} u ≤ (C₁² e^{-2β/γ}/K⁴ + C₂ e^{-1/γ}/(πγK²)) t_j² N_j + 2 ∫σ_j u²/∫Y_j` with
`C₂ = 128/π + C₁²/32`: the core lies in `B(x_j, R₀/8)`, `u(x_j)² ≤ C₂ N_j/R₀²` and the tail has
mass `≤ e^{-1/γ}`. -/
theorem var_siteMeasure_le {c β ν c₀ : ℝ} (hg : 0 < g) (hβ : 0 < β) (hν : ν ≤ 1 / 2)
    (hK8 : 8 ≤ Scales.K g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : MemLp f 2) (j : ι) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hlip : ∀ y ∈ ball (cfg.x j) (Scales.K g / cfg.t j / 8),
      |cfg.resField g k f y - cfg.resField g k f (cfg.x j)| ≤
        C₁ / (Scales.K g / cfg.t j) ^ 2 *
          √(∫ z in ball (cfg.x j) (Scales.K g / cfg.t j), cfg.resField g k f z ^ 2) *
            dist y (cfg.x j)) :
    ∫ y, (cfg.resField g k f y - ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
        ∂siteMeasure (cfg.Y g j) ≤
      (C₁ ^ 2 * Real.exp (-(2 * β / g)) / Scales.K g ^ 4 +
          (128 / π + C₁ ^ 2 / 32) * Real.exp (-(1 / g)) / (π * g * Scales.K g ^ 2)) *
        (cfg.t j ^ 2 * ∫ z in ball (cfg.x j) (Scales.K g / cfg.t j), cfg.resField g k f z ^ 2) +
      2 * ((∫ y, cfg.tail g j y * cfg.resField g k f y ^ 2) / mass (cfg.Y g j)) := by
  set u := cfg.resField g k f
  set t := cfg.t j
  set K := Scales.K g
  set N := ∫ z in ball (cfg.x j) (K / t), u z ^ 2
  set a := u (cfg.x j)
  set m := mass (cfg.Y g j)
  have ht : 0 < t := hb.t_pos j
  have hK : 0 < K := by linarith
  have hR₀ : 0 < K / t := div_pos hK ht
  have hN : 0 ≤ N := setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  have huc : Continuous u := cfg.continuous_resField hb hk hf
  have hu2 : Integrable fun y => u y ^ 2 := cfg.integrable_resField_sq hb hg hk hf
  obtain ⟨M, hM⟩ := cfg.exists_abs_resField_le hb hk hf
  -- the mass of the well: `∫Y_j ≥ ∫C_j ≥ 4πγ(1 - ν) ≥ 2πγ`
  have hCY : mass (cfg.C g j) ≤ m := cfg.mass_C_le_mass_Y hb j
  have hm2 : 2 * π * g ≤ m := by
    have := cfg.mass_C_ge hb hh j
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hg).le (sub_nonneg.2 hν)]
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hm2
  have := cfg.isProbabilityMeasure_siteMeasure_Y hb j hm
  -- `(u - a)²` is bounded and measurable
  have hhm : Measurable fun y => (u y - a) ^ 2 := (huc.measurable.sub_const a).pow_const 2
  have hhb : ∀ y, |(u y - a) ^ 2| ≤ (M + |a|) ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hM y])) 2
  have hhb' : ∀ᵐ y ∂volume, ‖(u y - a) ^ 2‖ ≤ (M + |a|) ^ 2 :=
    Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hhb y
  -- the core: `|u - a| ≤ Λ` on the support of `C_j`
  set Λ := C₁ / (K / t) ^ 2 * √N * (Real.exp (-β / g) / t) with hΛ_def
  have hexp1 : Real.exp (-β / g) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hβ) hg)
  have hcore : ∀ y, cfg.C g j y * (u y - a) ^ 2 ≤ cfg.C g j y * Λ ^ 2 := fun y => by
    by_cases hy : cfg.C g j y = 0
    · rw [hy, zero_mul, zero_mul]
    have hdy : dist y (cfg.x j) ≤ Real.exp (-β / g) / t := by
      rw [le_div_iff₀ ht, mul_comm]; exact cfg.t_mul_dist_le_of_C_ne_zero hb hh j hy
    have hyb : y ∈ ball (cfg.x j) (K / t / 8) := by
      rw [mem_ball]
      calc dist y (cfg.x j) ≤ Real.exp (-β / g) / t := hdy
        _ < K / 8 / t := (div_lt_div_iff_of_pos_right ht).2 (by linarith)
        _ = K / t / 8 := by ring
    have hle : |u y - a| ≤ Λ :=
      (hlip y hyb).trans (mul_le_mul_of_nonneg_left hdy (by positivity))
    have hsq : (u y - a) ^ 2 ≤ Λ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact mul_le_mul_of_nonneg_left hsq (cfg.C_nonneg g j y)
  have hCi := cfg.integrable_C hb j
  have hIC : ∫ y, cfg.C g j y * (u y - a) ^ 2 ≤ m * Λ ^ 2 :=
    calc ∫ y, cfg.C g j y * (u y - a) ^ 2 ≤ ∫ y, cfg.C g j y * Λ ^ 2 :=
          integral_mono (hCi.mul_bdd hhm.aestronglyMeasurable hhb') (hCi.mul_const _) hcore
      _ = mass (cfg.C g j) * Λ ^ 2 := integral_mul_const _ _
      _ ≤ m * Λ ^ 2 := mul_le_mul_of_nonneg_right hCY (sq_nonneg _)
  -- the tail: `(u - a)² ≤ 2u² + 2a²` and `∫σ_j ≤ e^{-1/γ}`
  have hσi := cfg.integrable_tail hb j
  have hσ0 : ∀ y, 0 ≤ cfg.tail g j y := cfg.tail_nonneg g hb.V_nonneg j
  have hσu : Integrable fun y => cfg.tail g j y * u y ^ 2 :=
    hσi.mul_bdd (huc.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2)
  have hσa : Integrable fun y => cfg.tail g j y * (u y - a) ^ 2 :=
    hσi.mul_bdd hhm.aestronglyMeasurable hhb'
  have hσb : Integrable fun y => 2 * (cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * cfg.tail g j y :=
    (hσu.const_mul 2).add (hσi.const_mul _)
  have hσpt : ∀ y, cfg.tail g j y * (u y - a) ^ 2 ≤
      2 * (cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * cfg.tail g j y := fun y => by
    have h2 : (u y - a) ^ 2 ≤ 2 * u y ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (u y + a)]
    calc cfg.tail g j y * (u y - a) ^ 2 ≤ cfg.tail g j y * (2 * u y ^ 2 + 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (hσ0 y)
      _ = 2 * (cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * cfg.tail g j y := by ring
  have hIσ : ∫ y, cfg.tail g j y * (u y - a) ^ 2 ≤
      2 * (∫ y, cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * Real.exp (-(1 / g)) :=
    calc ∫ y, cfg.tail g j y * (u y - a) ^ 2
        ≤ ∫ y, (2 * (cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * cfg.tail g j y) :=
          integral_mono hσa hσb hσpt
      _ = 2 * (∫ y, cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * ∫ y, cfg.tail g j y := by
          rw [integral_add (hσu.const_mul 2) (hσi.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (∫ y, cfg.tail g j y * u y ^ 2) + 2 * a ^ 2 * Real.exp (-(1 / g)) := by
          gcongr; exact cfg.integral_tail_le hb hg j
  -- the central value: `a² ≤ C₂ t² N/K²`
  have hcen : a ^ 2 ≤ (128 / π + C₁ ^ 2 / 32) * (t ^ 2 * N) / K ^ 2 := by
    have hr : 0 < K / t / 8 := by positivity
    have hb8 : ∀ y ∈ ball (cfg.x j) (K / t / 8),
        |u y - a| ≤ C₁ / (K / t) ^ 2 * √N * (K / t / 8) := fun y hy =>
      (hlip y hy).trans (mul_le_mul_of_nonneg_left (mem_ball.1 hy).le (by positivity))
    have hcv := sq_le_of_abs_sub_le_ball hr hu2.integrableOn hb8
    have hN8 : ∫ y in ball (cfg.x j) (K / t / 8), u y ^ 2 ≤ N :=
      setIntegral_mono_set hu2.integrableOn (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall (ball_subset_ball (by linarith)))
    calc a ^ 2 ≤ 2 * (∫ y in ball (cfg.x j) (K / t / 8), u y ^ 2) / (π * (K / t / 8) ^ 2) +
          2 * (C₁ / (K / t) ^ 2 * √N * (K / t / 8)) ^ 2 := hcv
      _ ≤ 2 * N / (π * (K / t / 8) ^ 2) + 2 * (C₁ / (K / t) ^ 2 * √N * (K / t / 8)) ^ 2 := by
          gcongr
      _ = (128 / π + C₁ ^ 2 / 32) * (t ^ 2 * N) / K ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hN]; field_simp; ring
  -- `Var_{μ_j} u ≤ ∫(u - a)² dμ_j = (∫C_j (u - a)² + ∫σ_j (u - a)²)/∫Y_j`
  have hΛ2 : Λ ^ 2 = C₁ ^ 2 * Real.exp (-(2 * β / g)) / K ^ 4 * (t ^ 2 * N) := by
    have he : Real.exp (-β / g) ^ 2 = Real.exp (-(2 * β / g)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hΛ_def, mul_pow, mul_pow, Real.sq_sqrt hN]
    simp only [div_pow]
    rw [he]
    field_simp
  have h1 := integral_sub_integral_sq_le (μ := siteMeasure (cfg.Y g j)) huc.measurable hM a
  have h2 : ∫ y, (u y - a) ^ 2 ∂siteMeasure (cfg.Y g j) =
      ((∫ y, cfg.C g j y * (u y - a) ^ 2) + ∫ y, cfg.tail g j y * (u y - a) ^ 2) / m :=
    cfg.integral_siteMeasure_Y hb j hm hhm hhb
  have h3 : 2 * a ^ 2 * Real.exp (-(1 / g)) / m ≤
      2 * ((128 / π + C₁ ^ 2 / 32) * (t ^ 2 * N) / K ^ 2) * Real.exp (-(1 / g)) /
        (2 * π * g) :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcen two_pos.le)
        (Real.exp_pos _).le) (by positivity) hm2
  calc ∫ y, (u y - ∫ y', u y' ∂siteMeasure (cfg.Y g j)) ^ 2 ∂siteMeasure (cfg.Y g j)
      ≤ ∫ y, (u y - a) ^ 2 ∂siteMeasure (cfg.Y g j) := h1
    _ = ((∫ y, cfg.C g j y * (u y - a) ^ 2) + ∫ y, cfg.tail g j y * (u y - a) ^ 2) / m := h2
    _ ≤ (m * Λ ^ 2 + (2 * (∫ y, cfg.tail g j y * u y ^ 2) +
          2 * a ^ 2 * Real.exp (-(1 / g)))) / m :=
        div_le_div_of_nonneg_right (add_le_add hIC hIσ) hm.le
    _ = Λ ^ 2 + 2 * ((∫ y, cfg.tail g j y * u y ^ 2) / m) +
          2 * a ^ 2 * Real.exp (-(1 / g)) / m := by
        field_simp
        ring
    _ ≤ Λ ^ 2 + 2 * ((∫ y, cfg.tail g j y * u y ^ 2) / m) +
          2 * ((128 / π + C₁ ^ 2 / 32) * (t ^ 2 * N) / K ^ 2) * Real.exp (-(1 / g)) /
            (2 * π * g) := by
        linarith
    _ = (C₁ ^ 2 * Real.exp (-(2 * β / g)) / K ^ 4 +
          (128 / π + C₁ ^ 2 / 32) * Real.exp (-(1 / g)) / (π * g * K ^ 2)) * (t ^ 2 * N) +
        2 * ((∫ y, cfg.tail g j y * u y ^ 2) / m) := by
        rw [hΛ2]
        field_simp
        ring

/-- **Active sites** (paper, lines 1497–1499): in the band `κ`, for `κe^{-d} ≤ k ≤ κe^{d}` and
every real test `f ∈ L²`, `Σ_{active} Var_{μ_j} u ≤ C (e^{-2β/γ} + e^{-1/(2γ)}) k² ∫u²` with an
absolute constant `C`. -/
theorem active_explicit : ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ κ k : ℝ, 0 < κ → κ * Real.exp (-Scales.d₀' g) ≤ k →
        k ≤ κ * Real.exp (Scales.d₀' g) → ∀ f : Plane → ℝ, MemLp f 2 →
          ∑ j ∈ cfg.active g κ,
              ∫ y, (cfg.resField g k f y -
                ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
                  ∂siteMeasure (cfg.Y g j) ≤
            C * (Real.exp (-(2 * β / g)) + Real.exp (-(1 / (2 * g)))) *
              (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) := by
  obtain ⟨C₁, hC₁, hlip⟩ := kHarmonic_lipschitz_L2
  set C₂ : ℝ := 128 / π + C₁ ^ 2 / 32
  set P₁ : ℝ := packExpC 1 (10 ^ 5)
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hP₁0 : 0 < P₁ := packExpC_pos one_pos (by norm_num)
  refine ⟨400 / 3 * C₁ ^ 2 + 400 / 3 * C₂ / π + 4 * P₁ / π + 1, by positivity, ?_⟩
  intro c β ν c₀ hc hβ hν
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ 1 / 10 :=
    eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 30 / 1000))
      (by norm_num)
  have hJ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c * Scales.J g)) ≤ 1 / 10 := by
    filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow 0
      (a := 50 / 1000) (b := c) (by norm_num) hc) (by norm_num : (0 : ℝ) < 1 / 10)] with g hg
    rwa [Real.rpow_zero, one_mul] at hg
  have hq : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(1 / g)) / g ≤ Real.exp (-(1 / (2 * g))) := by
    filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-1)
      (a := 1) (b := 1 / 2) one_pos (by norm_num)) one_pos, self_mem_nhdsWithin]
      with g hg (hg0 : 0 < g)
    rw [Real.rpow_neg_one] at hg
    have e : Real.exp (-(1 / g)) = Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / 2 * g⁻¹)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(1 / g)) / g
        = Real.exp (-(1 / (2 * g))) * (g⁻¹ * Real.exp (-(1 / 2 * g⁻¹))) := by rw [e]; ring
      _ ≤ Real.exp (-(1 / (2 * g))) * 1 := by gcongr
      _ = Real.exp (-(1 / (2 * g))) := mul_one _
  filter_upwards [self_mem_nhdsWithin, Scales.tendsto_K.eventually_ge_atTop 8, hd, hJ, hq]
    with g (hg : 0 < g) hK8 hd hJ hq
  intro ι _ cfg hb hh κ k hκ hk1 _ f hf
  set u := cfg.resField g k f
  set K := Scales.K g
  set S := cfg.active g κ
  have hK : 0 < K := by linarith
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hk1
  have hu2 : Integrable fun y => u y ^ 2 := cfg.integrable_resField_sq hb hg hk hf
  have hsm : 3 * Scales.d₀' g + Real.exp (-(c * Scales.J g)) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have htl : ∀ j ∈ S, cfg.t j ≤ 2 * k := fun j hj =>
    cfg.t_le_two_mul_of_active hg hb hh hκ hk1 hsm hj
  set I := ∫ y, u y ^ 2
  set E := k ^ 2 * I
  set ε₁ := Real.exp (-(2 * β / g))
  set ε₂ := Real.exp (-(1 / (2 * g)))
  set e := Real.exp (-(1 / g))
  set A := C₁ ^ 2 * ε₁ / K ^ 4 + C₂ * e / (π * g * K ^ 2)
  have hI : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hE : 0 ≤ E := by positivity
  have hε₁ : 0 ≤ ε₁ := (Real.exp_pos _).le
  have hε₂ : 0 ≤ ε₂ := (Real.exp_pos _).le
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hA0 : 0 ≤ A := by positivity
  -- one site, with the interior estimate on `U_j`
  have hsite : ∀ j ∈ S,
      ∫ y, (u y - ∫ y', u y' ∂siteMeasure (cfg.Y g j)) ^ 2 ∂siteMeasure (cfg.Y g j) ≤
        A * (cfg.t j ^ 2 * ∫ z in ball (cfg.x j) (K / cfg.t j), u z ^ 2) +
          2 * ((∫ y, cfg.tail g j y * u y ^ 2) / mass (cfg.Y g j)) := fun j _ =>
    cfg.var_siteMeasure_le hg hβ hν hK8 hb hh hk hf j hC₁.le fun y hy =>
      (hlip hk (div_pos hK (hb.t_pos j)) (cfg.kHarmonicOn_resField hb hh hk hf j)
        hu2.integrableOn).1 y hy (cfg.x j) (mem_ball_self (by have := hb.t_pos j; positivity))
  -- the disks `U_j` (`t_j ≤ 2k`, `t_j`-separation (i)) and the tails, by dyadic packing
  have hpack1 : ∑ j ∈ S, cfg.t j ^ 2 * ∫ z in ball (cfg.x j) (K / cfg.t j), u z ^ 2 ≤
      4 / 3 * (1 + 4 * K / K) ^ 2 * 1 * (2 * k) ^ 2 * I :=
    sum_mul_setIntegral_ball_le S cfg.x cfg.t (fun j => cfg.t j ^ 2) hK.le hK zero_le_one
      (fun j _ => hb.t_pos j) htl (fun j _ => sq_nonneg _) (fun j _ => (one_mul _).ge)
      (fun i _ j _ hij htij => hh.sep_center i j hij htij) (fun y => sq_nonneg (u y)) hu2
  have hpack2 : ∑ j ∈ S, (∫ y, cfg.tail g j y * u y ^ 2) / mass (cfg.Y g j) ≤
      e / (2 * π * g) * packExpC K (10 ^ 5) * (2 * k) ^ 2 * I :=
    cfg.sum_integral_tail_mul_le hg hν hb hh S htl (fun y => sq_nonneg (u y)) hu2
  -- `K ≥ 1`, `e^{-1/γ}/γ ≤ e^{-1/(2γ)}` and `packExpC K 10⁵ ≤ packExpC 1 10⁵`
  have hA : A ≤ C₁ ^ 2 * ε₁ + C₂ / π * ε₂ := by
    have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ (by linarith)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ (by linarith)
    have h1 : C₁ ^ 2 * ε₁ / K ^ 4 ≤ C₁ ^ 2 * ε₁ := div_le_self (by positivity) hK4
    have h2 : C₂ * e / (π * g * K ^ 2) ≤ C₂ / π * ε₂ := by
      rw [show C₂ * e / (π * g * K ^ 2) = C₂ / π * (e / g) / K ^ 2 by field_simp]
      calc C₂ / π * (e / g) / K ^ 2 ≤ C₂ / π * (e / g) := div_le_self (by positivity) hK2
        _ ≤ C₂ / π * ε₂ := by gcongr
    linarith
  have hX : A * (4 / 3 * (1 + 4 * K / K) ^ 2 * 1 * (2 * k) ^ 2 * I) ≤
      (C₁ ^ 2 * ε₁ + C₂ / π * ε₂) * (400 / 3 * E) := by
    have e1 : 4 / 3 * (1 + 4 * K / K) ^ 2 * 1 * (2 * k) ^ 2 * I = 400 / 3 * E := by
      rw [show 4 * K / K = 4 by field_simp]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hY : 2 * (e / (2 * π * g) * packExpC K (10 ^ 5) * (2 * k) ^ 2 * I) ≤
      4 * P₁ / π * ε₂ * E := by
    have e2 : 2 * (e / (2 * π * g) * packExpC K (10 ^ 5) * (2 * k) ^ 2 * I) =
        4 / π * (e / g) * packExpC K (10 ^ 5) * E := by
      field_simp
      ring
    rw [e2]
    have hPK0 : 0 ≤ packExpC K (10 ^ 5) := (packExpC_pos hK (by norm_num)).le
    have hPK : packExpC K (10 ^ 5) ≤ P₁ := packExpC_le one_pos (by linarith) (by norm_num)
    calc 4 / π * (e / g) * packExpC K (10 ^ 5) * E ≤ 4 / π * ε₂ * P₁ * E := by gcongr
      _ = 4 * P₁ / π * ε₂ * E := by ring
  have hfin : (C₁ ^ 2 * ε₁ + C₂ / π * ε₂) * (400 / 3 * E) + 4 * P₁ / π * ε₂ * E ≤
      (400 / 3 * C₁ ^ 2 + 400 / 3 * C₂ / π + 4 * P₁ / π + 1) * (ε₁ + ε₂) * E := by
    have key : (400 / 3 * C₁ ^ 2 + 400 / 3 * C₂ / π + 4 * P₁ / π + 1) * (ε₁ + ε₂) * E -
        ((C₁ ^ 2 * ε₁ + C₂ / π * ε₂) * (400 / 3 * E) + 4 * P₁ / π * ε₂ * E) =
        (400 / 3 * C₂ / π + 4 * P₁ / π + 1) * ε₁ * E + (400 / 3 * C₁ ^ 2 + 1) * ε₂ * E := by
      ring
    have : 0 ≤ (400 / 3 * C₂ / π + 4 * P₁ / π + 1) * ε₁ * E + (400 / 3 * C₁ ^ 2 + 1) * ε₂ * E := by
      positivity
    linarith
  calc ∑ j ∈ S, ∫ y, (u y - ∫ y', u y' ∂siteMeasure (cfg.Y g j)) ^ 2 ∂siteMeasure (cfg.Y g j)
      ≤ ∑ j ∈ S, (A * (cfg.t j ^ 2 * ∫ z in ball (cfg.x j) (K / cfg.t j), u z ^ 2) +
          2 * ((∫ y, cfg.tail g j y * u y ^ 2) / mass (cfg.Y g j))) := Finset.sum_le_sum hsite
    _ = A * (∑ j ∈ S, cfg.t j ^ 2 * ∫ z in ball (cfg.x j) (K / cfg.t j), u z ^ 2) +
          2 * ∑ j ∈ S, (∫ y, cfg.tail g j y * u y ^ 2) / mass (cfg.Y g j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * (4 / 3 * (1 + 4 * K / K) ^ 2 * 1 * (2 * k) ^ 2 * I) +
          2 * (e / (2 * π * g) * packExpC K (10 ^ 5) * (2 * k) ^ 2 * I) :=
        add_le_add (mul_le_mul_of_nonneg_left hpack1 hA0)
          (mul_le_mul_of_nonneg_left hpack2 two_pos.le)
    _ ≤ (C₁ ^ 2 * ε₁ + C₂ / π * ε₂) * (400 / 3 * E) + 4 * P₁ / π * ε₂ * E := add_le_add hX hY
    _ ≤ (400 / 3 * C₁ ^ 2 + 400 / 3 * C₂ / π + 4 * P₁ / π + 1) * (ε₁ + ε₂) * E := hfin

end Config

end LTSmallExp.Comparison
