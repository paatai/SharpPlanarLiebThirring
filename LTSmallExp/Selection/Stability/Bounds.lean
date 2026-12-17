import LTSmallExp.Selection.Stability.Neutral
import LTSmallExp.Selection.Mass
import LTFixedRank.Scalar.RankOne

/-!
# Deterministic estimates for the stability of templates

* `integrable_and_integral_le`: a potential `D` living in `B̄(a, ρ)` is integrable, with
  `∫ D ≤ 4ρ²λ + λ^{-g} ∫ D^p` for every `λ > 0` (from `z ≤ λ + λ^{1-p} z^p`);
* `mass_ge_of_pole`: a potential of pole `t` and price at most `2t^r` has mass at least `g`.
  Indeed `‖B_F(t)‖ ≥ 1`, while `‖B_F(k₁)‖ ≤ 3/4` at `k₁ = 2^{1/g} t` by `(BS)`, and
  `0 ≤ G_t - G_{k₁} ≤ (2π)⁻¹ log(k₁/t)` gives
  `⟨f, B_F(t) f⟩ ≤ ⟨|f|, B_F(k₁) |f|⟩ + (2π)⁻¹ log(k₁/t) (∫ √F |f|)²
    ≤ (3/4 + log 2 ∫F / (2πg)) ‖f‖²`;
* `pole_core`: the deterministic form of the stability of the pole, from the chord bound;
* `templateBounds_core`: the deterministic form of the stability of the template bounds.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Selection.Stability

open LTFixedRank (bsMul bsKernel freeKernel besselK0 besselP L2 rescale)
open LTFixedRank.Exps (p r)
open LTFixedRank.DropLemma (absL2 absL2_ae norm_absL2)

variable {γ : ℝ}

/-! ### Mass from price on a disk -/

theorem le_add_rpow_of_one_le {z lam q : ℝ} (hz : 0 ≤ z) (hl : 0 < lam) (hq : 1 ≤ q) :
    z ≤ lam + lam ^ (1 - q) * z ^ q := by
  rcases le_or_gt z lam with h | h
  · have : 0 ≤ lam ^ (1 - q) * z ^ q := by positivity
    linarith
  · have hz0 : 0 < z := hl.trans h
    have h1 : lam ^ (q - 1) ≤ z ^ (q - 1) := Real.rpow_le_rpow hl.le h.le (by linarith)
    have h2 : z ^ q = z * z ^ (q - 1) := by
      have := Real.rpow_add hz0 1 (q - 1)
      rw [Real.rpow_one, add_sub_cancel] at this
      exact this
    have h3 : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hl]; simp
    have h4 : 0 ≤ lam ^ (1 - q) := by positivity
    have h5 : z ≤ lam ^ (1 - q) * z ^ q :=
      calc z = z * (lam ^ (1 - q) * lam ^ (q - 1)) := by rw [h3, mul_one]
        _ ≤ z * (lam ^ (1 - q) * z ^ (q - 1)) := by gcongr
        _ = lam ^ (1 - q) * z ^ q := by rw [h2]; ring
    linarith

theorem volume_closedBall_le_four (a : Plane) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall a R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, div_one,
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.pi_le_four, sq_nonneg R]

/-- A potential living in `B̄(a, ρ)` is integrable, and `∫ D ≤ 4ρ²λ + λ^{-γ} ∫ D^p`. -/
theorem integrable_and_integral_le (hγ : 0 < γ) {D : Plane → ℝ} (hD : IsPot γ D) {a : Plane}
    {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 < lam) (hsupp : ∀ y, D y ≠ 0 → dist y a ≤ ρ) :
    Integrable D ∧ ∫ y, D y ≤ 4 * ρ ^ 2 * lam + lam ^ (-γ) * ∫ y, D y ^ p γ := by
  set S := closedBall a ρ with hS
  have hp1 : (1 : ℝ) ≤ p γ := by simp only [p]; linarith
  have hpg : 1 - p γ = -γ := by simp only [p]; ring
  have hDp := integrable_rpow_p hγ hD.nonneg hD.memLp
  have hpt : ∀ y, D y ≤ S.indicator (fun _ => lam) y + lam ^ (-γ) * D y ^ p γ := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, ← hpg]
      exact le_add_rpow_of_one_le (hD.nonneg y) hlam hp1
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hDy : D y = 0 := by
        by_contra hne
        exact hy (mem_closedBall.2 (hsupp y hne))
      rw [hDy]
      positivity
  have hSi : Integrable (S.indicator fun _ => lam) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hDi : Integrable D :=
    (hSi.add (hDp.const_mul _)).mono' hD.measurable.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hD.nonneg y)]; exact hpt y)
  refine ⟨hDi, ?_⟩
  have hint : ∫ y, D y ≤ (volume.real S) * lam + lam ^ (-γ) * ∫ y, D y ^ p γ := by
    have := integral_mono hDi (hSi.add (hDp.const_mul _)) hpt
    simp only [Pi.add_apply] at this
    rw [integral_add hSi (hDp.const_mul _), integral_indicator_const _ measurableSet_closedBall,
      integral_const_mul, smul_eq_mul] at this
    exact this
  have hvol : volume.real S ≤ 4 * ρ ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_closedBall_le_four a hρ)
  have : volume.real S * lam ≤ 4 * ρ ^ 2 * lam := mul_le_mul_of_nonneg_right hvol hlam.le
  linarith

/-! ### Convexity of the power -/

theorem add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq
  have h' := NNReal.coe_le_coe.2 h
  simp only [NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_mul,
    NNReal.coe_ofNat] at h'
  exact h'

/-! ### A lower bound for the mass -/

/-- A potential of pole `t` and price at most `2 t^r` has mass at least `γ`. -/
theorem mass_ge_of_pole (hγ : 0 < γ) (hγ1 : γ ≤ 1) {F : Plane → ℝ} (hF : Admissible γ F)
    (hFi : Integrable F) {t : ℝ} (ht : 0 < t) (hpole : pole F = t)
    (hprice : price γ F ≤ 2 * t ^ r γ) : γ ≤ mass F := by
  have hFp : IsPot γ F := hF.isPot
  set k₁ := (2 : ℝ) ^ (1 / γ) * t with hk₁
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / γ) := Real.one_le_rpow (by norm_num) (by positivity)
  have hk₁t : t ≤ k₁ := le_mul_of_one_le_left ht.le h2
  have hk₁0 : 0 < k₁ := ht.trans_le hk₁t
  have h1 : 1 ≤ ‖bsMul F t‖ := (le_pole_iff hγ hF ht).1 hpole.ge
  have hk₁r : k₁ ^ r γ = 4 * t ^ r γ := by
    rw [hk₁, Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul (by norm_num)]
    have : 1 / γ * r γ = 2 := by simp only [r]; field_simp
    rw [this]
    norm_num
  have hfar : ‖bsMul F k₁‖ ≤ 3 / 4 := by
    have hb := norm_bsMul_le_price hγ hF.1 hF.2.1 hF.2.2.1 hk₁0
    have hq : price γ F / k₁ ^ r γ ≤ 1 / 2 := by
      rw [hk₁r, div_le_iff₀ (by positivity)]
      linarith
    have hq0 : 0 ≤ price γ F / k₁ ^ r γ := div_nonneg (price_nonneg hF.2.1) (by positivity)
    have hp : 0 < p γ := LTFixedRank.Exps.p_pos hγ
    have hp1 : (1 : ℝ) / 2 ≤ 1 / p γ :=
      one_div_le_one_div_of_le hp (by simp only [p]; linarith)
    calc ‖bsMul F k₁‖ ≤ (price γ F / k₁ ^ r γ) ^ (1 / p γ) := hb
      _ ≤ (1 / 2) ^ (1 / p γ) := Real.rpow_le_rpow hq0 hq (by positivity)
      _ ≤ (1 / 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp1
      _ ≤ 3 / 4 := by
          rw [← Real.sqrt_eq_rpow, show (3 : ℝ) / 4 = Real.sqrt ((3 / 4) ^ 2) by
            rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
  set c := (2 * Real.pi)⁻¹ * Real.log (k₁ / t) with hc_def
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div ht).2 hk₁t))
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hF.1 hF.2.1 hF.2.2.1 ht
  have hpos := LTFixedRank.Cells.bsMul_isPositive' hγ hF.1 hF.2.1 hF.2.2.1 ht
  have hsF := sqrtL2_ae_eq hF.1.aestronglyMeasurable hF.2.1 hFi
  have hsFn := norm_sqrtL2_sq hF.1.aestronglyMeasurable hF.2.1 hFi
  have hFL := memLp_sqrt_of_integrable hF.1.aestronglyMeasurable hF.2.1 hFi
  have key : ∀ f : L2, ⟪f, bsMul F t f⟫_ℝ ≤ (3 / 4 + c * mass F) * ‖f‖ ^ 2 := by
    intro f
    refine (LTFixedRank.DropLemma.inner_le_inner_absL2 hK f).trans ?_
    set a := absL2 f with ha_def
    have ha0 : ∀ᵐ x ∂volume, 0 ≤ a x :=
      (absL2_ae f).mono fun x hx => by rw [hx]; exact abs_nonneg _
    set φ : Plane → ℝ := fun x => Real.sqrt (F x) * a x with hφ_def
    have hφ : φ =ᵐ[volume] fun x => Real.sqrt (F x) * a x := Eventually.of_forall fun _ => rfl
    rw [← gform_eq_inner hγ hFp ht hφ]
    have hφi : Integrable φ := integrable_mul_of_memLp hFL (Lp.memLp a)
    have hdiff : gform t φ ≤ gform k₁ φ + c * (∫ x, φ x) ^ 2 := by
      have hI1 := integrable_gform hγ hFp ht hφ
      have hI2 := integrable_gform hγ hFp hk₁0 hφ
      have hI3 : Integrable (fun z : Plane × Plane => φ z.1 * (c * φ z.2)) (volume.prod volume) :=
        hφi.mul_prod (hφi.const_mul c)
      have e3 : ∫ z : Plane × Plane, φ z.1 * (c * φ z.2) ∂(volume.prod volume) =
          c * (∫ x, φ x) ^ 2 := by
        rw [integral_prod_mul (f := φ) (g := fun y => c * φ y), integral_const_mul]
        ring
      unfold gform
      rw [← e3, ← integral_add hI2 hI3]
      refine integral_mono_ae hI1 (hI2.add hI3) ?_
      have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ a z.1 :=
        Measure.quasiMeasurePreserving_fst.ae ha0
      have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ a z.2 :=
        Measure.quasiMeasurePreserving_snd.ae ha0
      filter_upwards [h1, h2] with z hz1 hz2
      have hφ1 : 0 ≤ φ z.1 := mul_nonneg (Real.sqrt_nonneg _) hz1
      have hφ2 : 0 ≤ φ z.2 := mul_nonneg (Real.sqrt_nonneg _) hz2
      obtain ⟨-, hle⟩ := freeKernel_sub_le ht hk₁t (z.1 - z.2)
      have hle' : freeKernel t (z.1 - z.2) ≤ freeKernel k₁ (z.1 - z.2) + c := by linarith
      calc φ z.1 * (freeKernel t (z.1 - z.2) * φ z.2)
          ≤ φ z.1 * ((freeKernel k₁ (z.1 - z.2) + c) * φ z.2) := by gcongr
        _ = φ z.1 * (freeKernel k₁ (z.1 - z.2) * φ z.2) + φ z.1 * (c * φ z.2) := by ring
    have hg1 := gform_le_norm hγ hFp hk₁0 hφ
    rw [ha_def, norm_absL2] at hg1
    have hint : (∫ x, φ x) ^ 2 ≤ mass F * ‖f‖ ^ 2 := by
      have e : ∫ x, φ x = ⟪sqrtL2 F, a⟫_ℝ := by
        rw [LTSmallExp.Sources.inner_eq_integral_mul]
        refine integral_congr_ae ?_
        filter_upwards [hsF] with x hx
        rw [hx]
      rw [e]
      have hcs := abs_real_inner_le_norm (sqrtL2 F) a
      have hsq : ⟪sqrtL2 F, a⟫_ℝ ^ 2 ≤ (‖sqrtL2 F‖ * ‖a‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [mul_pow, hsFn, ha_def, norm_absL2] at hsq
      exact hsq
    calc gform t φ ≤ gform k₁ φ + c * (∫ x, φ x) ^ 2 := hdiff
      _ ≤ ‖bsMul F k₁‖ * ‖f‖ ^ 2 + c * (mass F * ‖f‖ ^ 2) :=
          add_le_add hg1 (mul_le_mul_of_nonneg_left hint hc0)
      _ ≤ 3 / 4 * ‖f‖ ^ 2 + c * (mass F * ‖f‖ ^ 2) := by gcongr
      _ = (3 / 4 + c * mass F) * ‖f‖ ^ 2 := by ring
  have hmF0 : 0 ≤ mass F := mass_nonneg hF.2.1
  have hnorm : ‖bsMul F t‖ ≤ 3 / 4 + c * mass F :=
    LTFixedRank.DropLemma.norm_le_of_inner_le hpos (by positivity) key
  have hc : c = Real.log 2 / (2 * Real.pi * γ) := by
    rw [hc_def, hk₁, mul_div_assoc, div_self ht.ne', mul_one, Real.log_rpow (by norm_num)]
    field_simp
  rw [hc] at hnorm
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h3 : 1 / 4 ≤ Real.log 2 / (2 * Real.pi * γ) * mass F := by linarith
  have h4 : 2 * Real.pi * γ / 4 ≤ Real.log 2 * mass F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
    linarith
  have h5 : Real.log 2 * mass F ≤ mass F := by nlinarith
  nlinarith [Real.pi_gt_three]

/-! ### Stability of the pole -/

theorem sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; ring_nf
  rw [this, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- `‖B_D(t e^s)‖ ≤ 2 √ε` for `|s| ≤ 1` if `𝒫(D) ≤ ε t^r` and `e ε ≤ 1`. -/
theorem norm_bsMul_small (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2) {D : Plane → ℝ} (hD : IsPot γ D)
    {ε t s : ℝ} (hε : 0 < ε) (hεe : Real.exp 1 * ε ≤ 1) (ht : 0 < t) (hs : |s| ≤ 1)
    (hpr : price γ D ≤ ε * t ^ r γ) : ‖bsMul D (t * Real.exp s)‖ ≤ 2 * Real.sqrt ε := by
  have hk : 0 < t * Real.exp s := mul_pos ht (Real.exp_pos s)
  have hb := norm_bsMul_le_price hγ hD.measurable hD.nonneg hD.memLp hk
  have hkr : (t * Real.exp s) ^ r γ = t ^ r γ * Real.exp (r γ * s) := by
    rw [Real.mul_rpow ht.le (Real.exp_pos s).le, ← Real.exp_mul, mul_comm s]
  have htr : 0 < t ^ r γ := Real.rpow_pos_of_pos ht _
  have hq : price γ D / (t * Real.exp s) ^ r γ ≤ Real.exp 1 * ε := by
    rw [hkr, div_le_iff₀ (mul_pos htr (Real.exp_pos _))]
    have hrs : -1 ≤ r γ * s := by
      have h1 : |r γ * s| ≤ 1 := by
        rw [abs_mul, abs_of_pos (LTFixedRank.Exps.r_pos hγ)]
        have : r γ ≤ 1 := by simp only [r]; linarith
        nlinarith [abs_nonneg s]
      linarith [neg_abs_le (r γ * s)]
    have he : 1 ≤ Real.exp 1 * Real.exp (r γ * s) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc price γ D ≤ ε * t ^ r γ := hpr
      _ ≤ ε * t ^ r γ * (Real.exp 1 * Real.exp (r γ * s)) :=
          le_mul_of_one_le_right (by positivity) he
      _ = Real.exp 1 * ε * (t ^ r γ * Real.exp (r γ * s)) := by ring
  have hq0 : 0 ≤ price γ D / (t * Real.exp s) ^ r γ :=
    div_nonneg (price_nonneg hD.nonneg) (by positivity)
  have hp : 0 < p γ := LTFixedRank.Exps.p_pos hγ
  have hp1 : (1 : ℝ) / 2 ≤ 1 / p γ := one_div_le_one_div_of_le hp (by simp only [p]; linarith)
  calc ‖bsMul D (t * Real.exp s)‖ ≤ (price γ D / (t * Real.exp s) ^ r γ) ^ (1 / p γ) := hb
    _ ≤ (Real.exp 1 * ε) ^ (1 / p γ) := Real.rpow_le_rpow hq0 hq (by positivity)
    _ ≤ (Real.exp 1 * ε) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hεe hp1
    _ = Real.sqrt (Real.exp 1) * Real.sqrt ε := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Real.exp_pos 1).le]
    _ ≤ 2 * Real.sqrt ε := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have := Real.exp_one_lt_d9
        norm_num
        linarith

/-- The deterministic form of the stability of the pole. -/
theorem pole_core {cc : ℝ} (hcc : 0 < cc)
    (hch : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ 2 →
      pole X = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖bsMul X (Real.exp s)‖ ≤ 1 - cc * γ * s ∧ 1 + cc * γ * s ≤ ‖bsMul X (Real.exp (-s))‖)
    {g ε : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 2) (hε : 0 < ε) (hεe : Real.exp 1 * ε ≤ 1)
    (hσ : 4 * Real.sqrt ε / (cc * g) ≤ 1) {ν b t : ℝ} {c : Plane} {F Y : Plane → ℝ}
    (ht : 0 < t) (hF : IsTemplateAt g ν b 2 t c F) (hY : IsPot g Y)
    (hD : price g (fun y => |Y y - F y|) ≤ ε * t ^ r g) :
    0 < pole Y ∧ |Real.log (pole Y / t)| ≤ 4 * Real.sqrt ε / (cc * g) := by
  have hFa : Admissible g F := admissible_of_isTemplateAt hg ht hF
  have hX : IsTemplate g ν b 2 (rescale t c F) := hF
  have hpoleF : pole F = t := hF.pole_eq ht
  set D : Plane → ℝ := fun y => |Y y - F y| with hD_def
  have hDp : IsPot g D :=
    ⟨(hY.measurable.sub hFa.1).abs, fun _ => abs_nonneg _, (hY.memLp.sub hFa.2.2.1).abs⟩
  have hε1 : ε < 1 := by
    have := Real.add_one_le_exp 1
    nlinarith
  have htr : 0 < t ^ r g := Real.rpow_pos_of_pos ht _
  have hYa : Admissible g Y := by
    refine hY.admissible fun h0 => ?_
    have hDF : (fun y => D y ^ p g) =ᵐ[volume] fun y => F y ^ p g := by
      filter_upwards [h0] with y hy
      simp only [hD_def, hy, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hFa.2.1 y)]
    have hpD : price g D = price g F := by rw [price_eq, price_eq, integral_congr_ae hDF]
    have h1 := pole_rpow_le_price hg hFa
    rw [hpoleF] at h1
    have : t ^ r g ≤ ε * t ^ r g := h1.trans (hpD ▸ hD)
    nlinarith
  set σ := 4 * Real.sqrt ε / (cc * g) with hσ_def
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hσ0 : 0 < σ := by positivity
  have hcσ : cc * g * σ = 4 * Real.sqrt ε := by
    rw [hσ_def]; field_simp
  obtain ⟨hup, hlow⟩ := hch g hg (by linarith) _ hX.admissible hX.price_le hX.pole_eq σ hσ0.le hσ
  rw [norm_bsMul_rescale hg ht c hFa.1 hFa.2.1 hFa.2.2.1 (Real.exp_pos _)] at hup hlow
  have hB1 : ‖bsMul D (t * Real.exp σ)‖ ≤ 2 * Real.sqrt ε :=
    norm_bsMul_small hg hg1 hDp hε hεe ht (by rw [abs_of_pos hσ0]; exact hσ) hD
  have hB2 : ‖bsMul D (t * Real.exp (-σ))‖ ≤ 2 * Real.sqrt ε :=
    norm_bsMul_small hg hg1 hDp hε hεe ht (by rw [abs_neg, abs_of_pos hσ0]; exact hσ) hD
  have hYF : ∀ y, Y y ≤ (F + D) y := fun y => by
    simp only [Pi.add_apply, hD_def]; linarith [le_abs_self (Y y - F y)]
  have hFY : ∀ y, F y ≤ (Y + D) y := fun y => by
    simp only [Pi.add_apply, hD_def]; linarith [neg_abs_le (Y y - F y)]
  have hk1 : 0 < t * Real.exp σ := mul_pos ht (Real.exp_pos _)
  have hk2 : 0 < t * Real.exp (-σ) := mul_pos ht (Real.exp_pos _)
  have hu : pole Y < t * Real.exp σ := by
    have h1 := norm_bsMul_mono hg hY (hFa.isPot.add hDp) hYF hk1
    have h2 := norm_bsMul_add_le hg hFa.isPot hDp hk1
    have h3 : ‖bsMul Y (t * Real.exp σ)‖ < 1 := by nlinarith
    exact lt_of_not_ge fun h => absurd ((le_pole_iff hg hYa hk1).1 h) (not_le.2 h3)
  have hl : t * Real.exp (-σ) ≤ pole Y := by
    have h1 := norm_bsMul_mono hg hFa.isPot (hY.add hDp) hFY hk2
    have h2 := norm_bsMul_add_le hg hY hDp hk2
    refine (le_pole_iff hg hYa hk2).2 ?_
    nlinarith
  have hpole0 : 0 < pole Y := hk2.trans_le hl
  refine ⟨hpole0, ?_⟩
  have hq0 : 0 < pole Y / t := div_pos hpole0 ht
  rw [abs_le]
  constructor
  · have : Real.exp (-σ) ≤ pole Y / t := by rw [le_div_iff₀ ht]; linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this
    linarith
  · have : pole Y / t ≤ Real.exp σ := by rw [div_le_iff₀ ht]; linarith
    have := Real.log_le_log hq0 this
    rw [Real.log_exp] at this
    linarith

/-! ### Stability of the template bounds -/

theorem sq_sqrt_add_sqrt_le {N E ν : ℝ} (hN0 : 0 ≤ N) (hE0 : 0 ≤ E) (hN : N ≤ ν)
    (hE : E ≤ ν / 8) : (Real.sqrt N + Real.sqrt E) ^ 2 ≤ 2 * ν := by
  have hs1 := Real.sq_sqrt hN0
  have hs2 := Real.sq_sqrt hE0
  nlinarith [sq_nonneg (Real.sqrt N - 2 * Real.sqrt E)]

/-- The deterministic form of the stability of the template bounds. -/
theorem templateBounds_core {g ν β b ε cL t : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) (hν : 0 < ν)
    (hβ : 0 < β) (hcL : 0 < cL) (hL : cL / g ≤ LTFixedRank.L1 g) (hε : 0 < ε) (hε4 : 4 * ε ≤ 1)
    (h2g : (2 : ℝ) ^ g ≤ 6 / 5) (hεν : ε ≤ cL * g * ν)
    (hεP : 384 * ε ≤ cL * g * (besselP 1 * ν)) (hεs : 96 * Real.sqrt ε ≤ besselP 1 * ν)
    (hexpν : Real.exp (-β / g) ^ 2 ≤ ν) (hexpP : 1536 * Real.exp (-β / g) ^ 2 ≤ besselP 1 * ν)
    (hbβ : 3 * Real.exp (-b / g) < Real.exp (-β / g))
    (ht : 0 < t) {c x : Plane} {F C : Plane → ℝ} (hF : IsTemplateAt g ν b 2 t c F)
    (hC : IsPot g C) (hxc : dist x c ≤ 2 * Real.exp (-b / g) / t)
    (hCs : ∀ y, C y ≠ 0 → dist y x < Real.exp (-β / g) / t)
    (hD : price g (fun y => |C y - F y|) ≤ ε * t ^ r g) :
    TemplateBounds g (2 * ν) β 3 (rescale t x C) := by
  have hFa : Admissible g F := admissible_of_isTemplateAt hg ht hF
  have hFp : IsPot g F := hFa.isPot
  have hX : IsTemplate g ν b 2 (rescale t c F) := hF
  have hpoleF : pole F = t := hF.pole_eq ht
  have hpriceF : price g F ≤ 2 * t ^ r g := hF.price_le ht hFa.2.1
  have htr : 0 < t ^ r g := Real.rpow_pos_of_pos ht _
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  set e := Real.exp (-β / g) with he_def
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
  set ρ₀ := e / t with hρ₀
  have hρ₀0 : 0 < ρ₀ := div_pos he0 ht
  set Δ : Plane → ℝ := fun y => |C y - F y| with hΔ_def
  have hΔp : IsPot g Δ :=
    ⟨(hC.measurable.sub hFa.1).abs, fun _ => abs_nonneg _, (hC.memLp.sub hFa.2.2.1).abs⟩
  have hFs : ∀ y, F y ≠ 0 → dist y x < ρ₀ := by
    intro y hy
    have h1 := dist_le_of_isTemplateAt ht hF hy
    calc dist y x ≤ dist y c + dist x c := dist_triangle_right y x c
      _ ≤ Real.exp (-b / g) / t + 2 * Real.exp (-b / g) / t := add_le_add h1 hxc
      _ = 3 * Real.exp (-b / g) / t := by ring
      _ < ρ₀ := div_lt_div_of_pos_right hbβ ht
  have hΔs : ∀ y, Δ y ≠ 0 → dist y x < ρ₀ := by
    intro y hy
    by_cases hCy : C y = 0
    · have hFy : F y ≠ 0 := by
        intro hFy; apply hy; simp only [hΔ_def, hCy, hFy, sub_zero, abs_zero]
      exact hFs y hFy
    · exact hCs y hCy
  have hlam : 0 < g * t ^ 2 := by positivity
  obtain ⟨hFi, -⟩ := integrable_and_integral_le hg hFp hρ₀0.le hlam fun y hy => (hFs y hy).le
  obtain ⟨hCi, -⟩ := integrable_and_integral_le hg hC hρ₀0.le hlam fun y hy => (hCs y hy).le
  obtain ⟨-, hΔint⟩ := integrable_and_integral_le hg hΔp hρ₀0.le hlam fun y hy => (hΔs y hy).le
  have hmFg : g ≤ mass F := mass_ge_of_pole hg (by linarith) hFa hFi ht hpoleF hpriceF
  have hI0 : 0 ≤ ∫ y, Δ y ^ p g := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have hΔpI : (∫ y, Δ y ^ p g) * cL ≤ ε * t ^ r g * g := by
    have hD' := hD
    rw [price_eq] at hD'
    have h1 : cL / g * ∫ y, Δ y ^ p g ≤ ε * t ^ r g :=
      (mul_le_mul_of_nonneg_right hL hI0).trans hD'
    rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h1
    linarith
  have hlamg : (g * t ^ 2) ^ (-g) ≤ g⁻¹ * t ^ (-r g) := by
    rw [Real.mul_rpow hg.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul ht.le]
    have h1 : g ^ (-g) ≤ g⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by linarith)
    have h2 : t ^ (2 * -g) = t ^ (-r g) := by congr 1; simp only [r]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hmΔ : ∫ y, Δ y ≤ 4 * g * e ^ 2 + ε / cL := by
    refine hΔint.trans ?_
    have e1 : 4 * ρ₀ ^ 2 * (g * t ^ 2) = 4 * g * e ^ 2 := by rw [hρ₀]; field_simp
    have e2 : (g * t ^ 2) ^ (-g) * ∫ y, Δ y ^ p g ≤ ε / cL := by
      calc (g * t ^ 2) ^ (-g) * ∫ y, Δ y ^ p g ≤ (g⁻¹ * t ^ (-r g)) * ∫ y, Δ y ^ p g :=
            mul_le_mul_of_nonneg_right hlamg hI0
        _ ≤ ε / cL := by
            rw [Real.rpow_neg ht.le, le_div_iff₀ hcL]
            calc g⁻¹ * (t ^ r g)⁻¹ * (∫ y, Δ y ^ p g) * cL
                = (g⁻¹ * (t ^ r g)⁻¹) * ((∫ y, Δ y ^ p g) * cL) := by ring
              _ ≤ (g⁻¹ * (t ^ r g)⁻¹) * (ε * t ^ r g * g) :=
                  mul_le_mul_of_nonneg_left hΔpI (by positivity)
              _ = ε := by field_simp
    linarith
  have hCa : Admissible g C := by
    refine hC.admissible fun h0 => ?_
    have hΔF : (fun y => Δ y ^ p g) =ᵐ[volume] fun y => F y ^ p g := by
      filter_upwards [h0] with y hy
      simp only [hΔ_def, hy, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hFa.2.1 y)]
    have hpD : price g Δ = price g F := by rw [price_eq, price_eq, integral_congr_ae hΔF]
    have h1 := pole_rpow_le_price hg hFa
    rw [hpoleF] at h1
    have : t ^ r g ≤ ε * t ^ r g := h1.trans (hpD ▸ hD)
    have := mul_pos (by linarith : (0 : ℝ) < 1 - ε) htr
    linarith
  have hCF : ∀ y, C y ≤ F y + Δ y := fun y => by
    simp only [hΔ_def]; linarith [le_abs_self (C y - F y)]
  set k₀ := 1 / (2 * ρ₀) with hk₀_def
  have hk₀0 : 0 < k₀ := by positivity
  have hk₀ : t / 2 ≤ k₀ := by
    have e1 : k₀ = t / (2 * e) := by rw [hk₀_def, hρ₀]; field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
  have hk₀r : t ^ r g / 4 ≤ k₀ ^ r g := by
    have h1 : (t / 2) ^ r g ≤ k₀ ^ r g :=
      Real.rpow_le_rpow (by positivity) hk₀ (LTFixedRank.Exps.r_pos hg).le
    have h2 : (t / 2) ^ r g = t ^ r g / 2 ^ r g := Real.div_rpow ht.le (by norm_num) _
    have h3 : (2 : ℝ) ^ r g ≤ 4 := by
      have : (2 : ℝ) ^ r g ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [r]; linarith)
      rw [Real.rpow_one] at this
      linarith
    have h4 : t ^ r g / 4 ≤ t ^ r g / 2 ^ r g :=
      div_le_div_of_nonneg_left htr.le (by positivity) h3
    linarith
  have hBΔ : ‖bsMul Δ k₀‖ ≤ 2 * Real.sqrt ε := by
    have hb := norm_bsMul_le_price hg hΔp.measurable hΔp.nonneg hΔp.memLp hk₀0
    have hq : price g Δ / k₀ ^ r g ≤ 4 * ε := by
      rw [div_le_iff₀ (by positivity)]
      calc price g Δ ≤ ε * t ^ r g := hD
        _ = 4 * ε * (t ^ r g / 4) := by ring
        _ ≤ 4 * ε * k₀ ^ r g := mul_le_mul_of_nonneg_left hk₀r (by positivity)
    have hq0 : 0 ≤ price g Δ / k₀ ^ r g := div_nonneg (price_nonneg hΔp.nonneg) (by positivity)
    have hp1 : (1 : ℝ) / 2 ≤ 1 / p g :=
      one_div_le_one_div_of_le (LTFixedRank.Exps.p_pos hg) (by simp only [p]; linarith)
    calc ‖bsMul Δ k₀‖ ≤ (price g Δ / k₀ ^ r g) ^ (1 / p g) := hb
      _ ≤ (4 * ε) ^ (1 / p g) := Real.rpow_le_rpow hq0 hq (by positivity)
      _ ≤ (4 * ε) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge (by positivity) hε4 hp1
      _ = 2 * Real.sqrt ε := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBF : ‖bsMul F k₀‖ ≤ 8 := by
    have hb := norm_bsMul_le_price hg hFa.1 hFa.2.1 hFa.2.2.1 hk₀0
    have hq : price g F / k₀ ^ r g ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hq0 : 0 ≤ price g F / k₀ ^ r g := div_nonneg (price_nonneg hFa.2.1) (by positivity)
    have hp1 : 1 / p g ≤ 1 := by
      rw [div_le_one (LTFixedRank.Exps.p_pos hg)]; simp only [p]; linarith
    calc ‖bsMul F k₀‖ ≤ (price g F / k₀ ^ r g) ^ (1 / p g) := hb
      _ ≤ 8 ^ (1 / p g) := Real.rpow_le_rpow hq0 hq (by positivity)
      _ ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 8 := Real.rpow_one 8
  have hmF0 : 0 < mass F := hg.trans_le hmFg
  have hE : pert C F k₀ ≤ ν / 8 := by
    have hpert : pert C F k₀ =
        2 / besselP 1 * (‖bsMul Δ k₀‖ + ‖bsMul F k₀‖ * (∫ y, Δ y) / mass F) := rfl
    rw [hpert]
    have hΔI0 : 0 ≤ ∫ y, Δ y := integral_nonneg fun _ => abs_nonneg _
    have h1 : ‖bsMul F k₀‖ * (∫ y, Δ y) / mass F ≤ 32 * e ^ 2 + 8 * ε / (cL * g) := by
      rw [div_le_iff₀ hmF0]
      calc ‖bsMul F k₀‖ * (∫ y, Δ y) ≤ 8 * (4 * g * e ^ 2 + ε / cL) :=
            mul_le_mul hBF hmΔ hΔI0 (by norm_num)
        _ = (32 * e ^ 2 + 8 * ε / (cL * g)) * g := by field_simp; ring
        _ ≤ (32 * e ^ 2 + 8 * ε / (cL * g)) * mass F :=
            mul_le_mul_of_nonneg_left hmFg (by positivity)
    have h2 : 8 * ε / (cL * g) ≤ besselP 1 * ν / 48 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hP1]
    linarith [hBΔ, h1, h2, hεs, hexpP]
  have hmF : |mass F - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g) := by
    have := hX.abs_mass_sub_le
    rwa [mass_rescale ht c F] at this
  have hmCF : |mass C - mass F| ≤ ∫ y, Δ y := by
    rw [mass, mass, ← integral_sub hCi hFi]
    exact abs_integral_le_integral_abs
  refine ⟨admissible_rescale hg ht x hCa, ?_, ?_, ?_, ?_⟩
  · rw [price_rescale ht x hC.nonneg]
    have hpC : price g C ≤ 2 ^ g * (price g F + price g Δ) := by
      have hFpI := integrable_rpow_p hg hFa.2.1 hFa.2.2.1
      have hΔpI' := integrable_rpow_p hg hΔp.nonneg hΔp.memLp
      have hCpI := integrable_rpow_p hg hC.nonneg hC.memLp
      rw [price_eq, price_eq, price_eq, ← mul_add, ← integral_add hFpI hΔpI']
      have e : (2 : ℝ) ^ g * (LTFixedRank.L1 g * ∫ y, (F y ^ p g + Δ y ^ p g)) =
          LTFixedRank.L1 g * ∫ y, 2 ^ g * (F y ^ p g + Δ y ^ p g) := by
        rw [integral_const_mul]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (integral_mono hCpI ((hFpI.add hΔpI').const_mul _)
        fun y => ?_) (L1_nonneg g)
      have hp1 : (1 : ℝ) ≤ p g := by simp only [p]; linarith
      calc C y ^ p g ≤ (F y + Δ y) ^ p g := Real.rpow_le_rpow (hC.nonneg y) (hCF y) (by linarith)
        _ ≤ 2 ^ (p g - 1) * (F y ^ p g + Δ y ^ p g) :=
            add_rpow_le_two_rpow (hFa.2.1 y) (abs_nonneg _) hp1
        _ = 2 ^ g * (F y ^ p g + Δ y ^ p g) := by rw [show p g - 1 = g by simp only [p]; ring]
    calc t ^ (-r g) * price g C ≤ t ^ (-r g) * (2 ^ g * (2 * t ^ r g + ε * t ^ r g)) := by
          refine mul_le_mul_of_nonneg_left (hpC.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add hpriceF hD) (by positivity)
      _ = 2 ^ g * (2 + ε) := by rw [Real.rpow_neg ht.le]; field_simp
      _ ≤ 6 / 5 * (2 + 1 / 4) :=
          mul_le_mul h2g (by linarith) (by linarith) (by norm_num)
      _ ≤ 3 := by norm_num
  · rw [mass_rescale ht x C]
    have hm1 : ∫ y, Δ y ≤ ν * (4 * Real.pi * g) := by
      have h1 : ε / cL ≤ g * ν := by rw [div_le_iff₀ hcL]; linarith
      have h2 : 4 * g * e ^ 2 ≤ 4 * g * ν := by gcongr
      have h3 : 5 * (g * ν) ≤ 4 * Real.pi * (g * ν) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
      linarith
    calc |mass C - 4 * Real.pi * g| = |(mass C - mass F) + (mass F - 4 * Real.pi * g)| := by
          ring_nf
      _ ≤ |mass C - mass F| + |mass F - 4 * Real.pi * g| := abs_add_le _ _
      _ ≤ ν * (4 * Real.pi * g) + ν * (4 * Real.pi * g) := add_le_add (hmCF.trans hm1) hmF
      _ = 2 * ν * (4 * Real.pi * g) := by ring
  · intro y hy
    rw [Function.mem_support] at hy
    have hCy : C (x + t⁻¹ • y) ≠ 0 := right_ne_zero_of_mul hy
    have h1 := hCs _ hCy
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      inv_mul_eq_div, div_lt_div_iff_of_pos_right ht] at h1
    rw [mem_closedBall, dist_zero_right]
    exact h1.le
  · intro k hk
    rw [neutralNorm_rescale hg hC ht x hk]
    have hk' : 0 < t * k := mul_pos ht hk
    have h1 := neutralNorm_le_of_close hg hC hFp hCi hFi hmF0 hρ₀0 hCs hFs hk'
    have hNF : neutralNorm F (t * k) ≤ ν := by
      rw [← neutralNorm_rescale hg hFp ht c hk]
      exact hX.neutralNorm_le k hk
    have hN0 : 0 ≤ neutralNorm F (t * k) := norm_nonneg _
    have hE0 := pert_nonneg C F k₀ hFp.nonneg
    exact h1.trans (sq_sqrt_add_sqrt_le hN0 hE0 hNF hE)

end LTSmallExp.Selection.Stability
