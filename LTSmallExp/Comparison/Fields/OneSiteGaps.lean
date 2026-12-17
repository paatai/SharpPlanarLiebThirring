import LTSmallExp.Comparison.Fields.OneSiteBasic
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Variation.Chord

/-!
# One site: the neutral and slow gaps (paper, Section 8, lines 1214–1219 and 1238)

Proofs of (O1) `siteForm_neutral_gap` and (O6) `siteForm_slow_gap`, stated in
`Comparison/Fields/OneSite.lean`.

Write `Y = C + σ` for the well of a site (core `C`, tail `σ`), `m = ∫ Y`, `φ = √Y h`, and
`B_V(k) = √V G_k √V` for the Birman–Schwinger operator on `L²`. For real `k > 0`,
`Re F_Y(k)[h,h] = (2π/m²)(⟨B_Y(k) φ, φ⟩ − ∫ Y h²)` and `∫ h² dμ_Y = m⁻¹ ∫ Y h²`.

* Splitting: `φ = C h/√Y + σ h/√Y` and positivity of `B_Y` give
  `⟨B_Y φ, φ⟩ ≤ 2 ⟨B_C φ_C, φ_C⟩ + 2 ⟨B_σ φ_σ, φ_σ⟩` with `φ_C = √C h`, `φ_σ = √σ h`.
* Core: subtracting the core mean `a = ∫ C h/∫ C` makes `√C (h − a)` neutral for `C`, where the
  template bound gives `‖P B_C(k) P‖ ≤ ν` for every `k > 0`. The mean costs
  `‖B_C(k)‖ (∫ C h)²/∫ C`, and `(∫ C h)² = (∫ σ h)² ≤ ∫ σ · ∫ σ h²` since `∫ Y h = 0`
  (paper-gaps, Section 8, lines 1215–1219).
* Constants, for `k ≥ e^{-1} pole(Y) ≥ e^{-11/10} t`: `‖B_C(k)‖ ≤ 64` by the Birman–Schwinger
  bound with price `≤ 3`, `‖B_σ(k)‖ ≤ 21 e^{-1/g}` by Schur's test, `∫ σ ≤ 2π e^{-1/g}/10¹⁰` and
  `2πg ≤ ∫ C ≤ 4πg(1 + ν)`. For `ν ≤ 1/8` and `g ≤ 1/100` this gives `⟨B_Y φ, φ⟩ ≤ ½ ∫ Y h²`,
  hence `Re F_Y(k)[h,h] ≤ −(π/m) ∫ h² dμ_Y ≤ −(1/(8g)) ∫ h² dμ_Y`.
* The pole: the hypothesis `|log(pole(Y)/t)| ≤ 1/10` alone allows `pole(Y) = 0`. The pole is
  positive because a potential of positive mass supported in a disc binds
  (`exists_one_lt_norm_bsMul`, from `K₀(z) ≥ log(1/z) − 1`).

(O6): for all real `h`, `⟨B_Y(k) φ, φ⟩ ≤ ‖B_Y(k)‖ ∫ Y h²`, so it suffices that
`‖B_Y(p e^s)‖ ≤ 1 − (g/10) min(s, 1)` with `p = pole(Y)`. The function `s ↦ ‖B_Y(p e^s)‖` is
convex (line 1001), equals `1` at `s = 0`, and is at most `1/2` for `s ≥ 5/g`, where
`‖B_Y‖ ≤ ‖B_C‖ + ‖B_σ‖ ≤ 1/4 + 1/4` by the Birman–Schwinger bound with price `≤ 3` and by Schur's
test. The chord from `0` to `5/g` gives the bound for `s ≤ 5/g`; with `m ≤ 8πg`, `c = 1/40`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ComplexConjugate RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 bsMul rescale freeKernel besselK0)
open LTFixedRank.Exps (p r)

namespace OneSiteGaps

/-! ### Quadratic forms of Birman–Schwinger operators -/

section Forms

variable {γ k : ℝ} {V : Plane → ℝ}

/-- `⟨B_V(k) f, f⟩ = ∬ (√V w)(y) G_k(y - z) (√V w)(z)` for `f ∈ L²` given by a function `w`. -/
lemma inner_bsMul_toLp (hγ : 0 < γ) (hV : IsPot γ V) (hk : 0 < k) {w : Plane → ℝ}
    (hw : MemLp w 2) :
    ⟪bsMul V k (hw.toLp w), hw.toLp w⟫ =
      ∫ y, ∫ z, (√(V y) * w y) * freeKernel k (y - z) * (√(V z) * w z) := by
  have hb : LTFixedRank.IsBoundedKernel volume (LTFixedRank.bsKernel V k) :=
    LTFixedRank.isBoundedKernel_bs hγ hV.measurable hV.nonneg hV.memLp hk
  rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hb]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with y hy
  rw [hy, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with z hz
  rw [hz]
  simp only [LTFixedRank.bsKernel]
  ring

lemma inner_toLp {u w : Plane → ℝ} (hu : MemLp u 2) (hw : MemLp w 2) :
    ⟪hu.toLp u, hw.toLp w⟫ = ∫ y, u y * w y := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with y hu' hw'
  rw [Real.inner_apply, hu', hw']

lemma norm_toLp_sq {u : Plane → ℝ} (hu : MemLp u 2) : ‖hu.toLp u‖ ^ 2 = ∫ y, u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [sq]

lemma inner_add_self_le {T : L2 →L[ℝ] L2} (hT : T.IsPositive) (a b : L2) :
    ⟪T (a + b), a + b⟫ ≤ 2 * ⟪T a, a⟫ + 2 * ⟪T b, b⟫ := by
  have h := hT.inner_nonneg_left (a - b)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h ⊢
  linarith

lemma inner_self_le_norm (T : L2 →L[ℝ] L2) (a : L2) : ⟪T a, a⟫ ≤ ‖T‖ * ‖a‖ ^ 2 := by
  calc ⟪T a, a⟫ ≤ ‖T a‖ * ‖a‖ := real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖a‖ * ‖a‖ := mul_le_mul_of_nonneg_right (T.le_opNorm a) (norm_nonneg _)
    _ = ‖T‖ * ‖a‖ ^ 2 := by ring

lemma inner_self_le_neutralNorm {X : Plane → ℝ} {a : L2} (ha : a ∈ neutral X) :
    ⟪bsMul X k a, a⟫ ≤ neutralNorm X k * ‖a‖ ^ 2 := by
  have hP : (neutral X).starProjection a = a := Submodule.starProjection_eq_self_iff.2 ha
  have e : ⟪bsMul X k a, a⟫ = ⟪(neutralProj X ∘L bsMul X k ∘L neutralProj X) a, a⟫ := by
    simp only [ContinuousLinearMap.comp_apply, neutralProj, hP,
      Submodule.inner_starProjection_left_eq_right]
  rw [e]
  exact inner_self_le_norm _ _

/-- `∫ G_k(x - y) dy = k⁻²`. -/
lemma lintegral_freeKernel_sub (hk : 0 < k) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y)) = ENNReal.ofReal ((k ^ 2)⁻¹) := by
  rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (freeKernel k y)) x,
    ← ofReal_integral_eq_lintegral_ofReal (LTFixedRank.integrable_freeKernel hk)
      (ae_of_all _ (LTFixedRank.freeKernel_nonneg k)), LTFixedRank.integral_freeKernel hk]

/-- Schur's test: `‖B_V(k)‖ ≤ S k⁻²` for `V ≤ S`, since `∫ G_k = k⁻²`. -/
lemma norm_bsMul_le_of_le (hγ : 0 < γ) (hV : IsPot γ V) (hk : 0 < k) {S : ℝ} (hS : 0 ≤ S)
    (hVS : ∀ y, V y ≤ S) : ‖bsMul V k‖ ≤ S / k ^ 2 := by
  have hb := LTFixedRank.isBoundedKernel_bs hγ hV.measurable hV.nonneg hV.memLp hk
  have hpt : ∀ y z, ‖LTFixedRank.bsKernel V k y z‖ₑ ≤
      ENNReal.ofReal S * ENNReal.ofReal (freeKernel k (y - z)) := by
    intro y z
    rw [← ENNReal.ofReal_mul hS, LTFixedRank.bsKernel, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG := LTFixedRank.freeKernel_nonneg k (y - z)
    have h1 : √(V y) * √(V z) ≤ S := by
      calc √(V y) * √(V z) ≤ √S * √S :=
            mul_le_mul (Real.sqrt_le_sqrt (hVS y)) (Real.sqrt_le_sqrt (hVS z))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = S := Real.mul_self_sqrt hS
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.sqrt_nonneg (V y), Real.sqrt_nonneg (V z)]
  have hA : ∀ y, ∫⁻ z, ‖LTFixedRank.bsKernel V k y z‖ₑ * (fun _ => (1 : ℝ≥0∞)) z ≤
      (S / k ^ 2).toNNReal * (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    simp only [mul_one]
    calc ∫⁻ z, ‖LTFixedRank.bsKernel V k y z‖ₑ
        ≤ ∫⁻ z, ENNReal.ofReal S * ENNReal.ofReal (freeKernel k (y - z)) := lintegral_mono (hpt y)
      _ = ENNReal.ofReal S * ENNReal.ofReal ((k ^ 2)⁻¹) := by
          rw [lintegral_const_mul _ (by
            exact ENNReal.measurable_ofReal.comp ((LTFixedRank.measurable_freeKernel k).comp
              (measurable_const.sub measurable_id))), lintegral_freeKernel_sub hk]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hS, ENNReal.ofReal, div_eq_mul_inv]
  have hB : ∀ z, ∫⁻ y, ‖LTFixedRank.bsKernel V k y z‖ₑ * (fun _ => (1 : ℝ≥0∞)) y ≤
      (S / k ^ 2).toNNReal * (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    simp only [mul_one]
    calc ∫⁻ y, ‖LTFixedRank.bsKernel V k y z‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal S * ENNReal.ofReal (freeKernel k (z - y)) := by
          refine lintegral_mono fun y => (hpt y z).trans_eq ?_
          rw [LTFixedRank.freeKernel, LTFixedRank.freeKernel, ← norm_neg, neg_sub]
      _ = ENNReal.ofReal S * ENNReal.ofReal ((k ^ 2)⁻¹) := by
          rw [lintegral_const_mul _ (by
            exact ENNReal.measurable_ofReal.comp ((LTFixedRank.measurable_freeKernel k).comp
              (measurable_const.sub measurable_id))), lintegral_freeKernel_sub hk]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hS, ENNReal.ofReal, div_eq_mul_inv]
  have hKB := LTFixedRank.kernelBound_schur hb.aestronglyMeasurable aemeasurable_const
    aemeasurable_const (fun _ => ENNReal.one_ne_top) (fun _ _ h => absurd h one_ne_zero) hA hB
  rw [NNReal.sqrt_mul_self] at hKB
  calc ‖bsMul V k‖ ≤ ((S / k ^ 2).toNNReal : ℝ) :=
        LTFixedRank.norm_kernelOp_le hb.aestronglyMeasurable hKB
    _ = S / k ^ 2 := Real.coe_toNNReal _ (by positivity)

end Forms

/-! ### A potential of positive mass binds -/

/-- A potential of positive mass supported in a disc binds: `‖B_W(κ)‖ > 1` for small `κ > 0`,
since `K₀(z) ≥ log(1/z) − 1`. -/
lemma exists_one_lt_norm_bsMul {γ R : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hW : IsPot γ W)
    (hWi : Integrable W) (hR : 0 < R) (hsupp : Function.support W ⊆ closedBall 0 R)
    (hm : 0 < mass W) : ∃ κ : ℝ, 0 < κ ∧ 1 < ‖bsMul W κ‖ := by
  set M := mass W with hMdef
  set κ := Real.exp (-(2 + 2 * Real.pi / M)) / (2 * R) with hκdef
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, ?_⟩
  set c := (2 * Real.pi)⁻¹ * (Real.log (2 * κ * R)⁻¹ - 1) with hcdef
  have hlog : Real.log (2 * κ * R)⁻¹ = 2 + 2 * Real.pi / M := by
    have : 2 * κ * R = Real.exp (-(2 + 2 * Real.pi / M)) := by
      rw [hκdef]; field_simp
    rw [this, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hcM : c * M = (2 * Real.pi)⁻¹ * M + 1 := by
    rw [hcdef, hlog]; field_simp; ring
  have he2 : MemLp (fun y => √(W y)) 2 := by
    rw [memLp_two_iff_integrable_sq hW.measurable.sqrt.aestronglyMeasurable]
    exact hWi.congr (ae_of_all _ fun y => by simp only [Real.sq_sqrt (hW.nonneg y)])
  set e := he2.toLp _ with hedef
  have hnorm : ‖e‖ ^ 2 = M := by
    rw [hedef, norm_toLp_sq]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Real.sq_sqrt (hW.nonneg y)])
  have hker : ∀ y z, z ≠ y → W y ≠ 0 →
      c * W z ≤ freeKernel κ (y - z) * W z := by
    intro y z hzy hy
    by_cases hz : W z = 0
    · rw [hz, mul_zero, mul_zero]
    have hyR : ‖y‖ ≤ R := by simpa using hsupp hy
    have hzR : ‖z‖ ≤ R := by simpa using hsupp hz
    have hd0 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy.symm)
    have hd : ‖y - z‖ ≤ 2 * R := (norm_sub_le y z).trans (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg z)
    rw [LTFixedRank.freeKernel, hcdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (LTFixedRank.log_inv_sub_one_le_besselK0 (mul_pos hκ hd0))
    have : (2 * κ * R)⁻¹ ≤ (κ * ‖y - z‖)⁻¹ :=
      inv_anti₀ (mul_pos hκ hd0) (by nlinarith)
    linarith [Real.log_le_log (by positivity) this]
  have hb : LTFixedRank.IsBoundedKernel volume (LTFixedRank.bsKernel W κ) :=
    LTFixedRank.isBoundedKernel_bs hγ hW.measurable hW.nonneg hW.memLp hκ
  obtain ⟨C, hC⟩ := hb.exists_bound
  have hint := LTFixedRank.ae_integrable_kernel hb.aestronglyMeasurable hC (Lp.memLp e)
  have hBe := LTFixedRank.kernelOp_ae_eq hb e
  have hee : (e : Plane → ℝ) =ᵐ[volume] fun y => √(W y) := he2.coeFn_toLp
  have hMi : ∫ y, W y = M := rfl
  have hlow : c * M ^ 2 ≤ ⟪bsMul W κ e, e⟫ := by
    rw [real_inner_comm, LTFixedRank.bsMul, MeasureTheory.L2.inner_def]
    calc c * M ^ 2 = ∫ y, c * M * W y := by rw [integral_const_mul, hMi]; ring
      _ ≤ _ := by
        refine integral_mono_ae (hWi.const_mul _) (L2.integrable_inner _ _) ?_
        filter_upwards [hint, hBe, hee] with y hy1 hy2 hy3
        rw [Real.inner_apply, hy2, hy3, LTFixedRank.kernelApply]
        by_cases hy : W y = 0
        · simp [hy]
        have hz : ∀ᵐ z ∂volume, z ≠ y := by
          have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) y)
          filter_upwards [this] with z hz
          exact hz
        have hin : ∫ z, √(W y) * c * W z ≤
            ∫ z, LTFixedRank.bsKernel W κ y z * (e : Plane → ℝ) z := by
          refine integral_mono_ae (hWi.const_mul _) hy1 ?_
          filter_upwards [hee, hz] with z hz1 hz2
          rw [hz1, LTFixedRank.bsKernel]
          have h1 := hker y z hz2 hy
          have h2 : √(W z) * √(W z) = W z := Real.mul_self_sqrt (hW.nonneg z)
          have h3 := Real.sqrt_nonneg (W y)
          calc √(W y) * c * W z = √(W y) * (c * W z) := by ring
            _ ≤ √(W y) * (freeKernel κ (y - z) * W z) := mul_le_mul_of_nonneg_left h1 h3
            _ = √(W y) * freeKernel κ (y - z) * √(W z) * √(W z) := by
              linear_combination (-(√(W y) * freeKernel κ (y - z))) * h2
        rw [integral_const_mul, hMi] at hin
        have h4 : √(W y) * √(W y) = W y := Real.mul_self_sqrt (hW.nonneg y)
        calc c * M * W y = √(W y) * (√(W y) * c * M) := by linear_combination (-(c * M)) * h4
          _ ≤ √(W y) * ∫ z, LTFixedRank.bsKernel W κ y z * (e : Plane → ℝ) z :=
            mul_le_mul_of_nonneg_left hin (Real.sqrt_nonneg _)
  have hup := inner_self_le_norm (bsMul W κ) e
  rw [hnorm] at hup
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have : c * M ^ 2 ≤ M := by
    calc c * M ^ 2 ≤ ‖bsMul W κ‖ * M := hlow.trans hup
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hcon hm.le
      _ = M := one_mul M
  have h5 : c * M ^ 2 = (2 * Real.pi)⁻¹ * M ^ 2 + M := by
    rw [sq, ← mul_assoc, hcM]; ring
  rw [h5] at this
  have : 0 < (2 * Real.pi)⁻¹ * M ^ 2 := by positivity
  linarith

/-! ### Consequences of the site hypotheses -/

section Site

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma rescale_inv_rescale (ht : 0 < t) (x : Plane) (V : Plane → ℝ) :
    rescale t⁻¹ (-(t • x)) (rescale t x V) = V := by
  funext y
  simp only [rescale, inv_inv]
  have : x + t⁻¹ • (-(t • x) + t • y) = y := by
    rw [smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, one_smul]
    abel
  rw [this]
  field_simp

lemma measurable_rescale {V : Plane → ℝ} (hV : Measurable V) (t : ℝ) (x : Plane) :
    Measurable (rescale t x V) :=
  measurable_const.mul (hV.comp ((measurable_const_add x).comp (measurable_const_smul t⁻¹)))

lemma memLp_of_rescale (hg : 0 < g) (ht : 0 < t) (x : Plane) {V : Plane → ℝ} (hV : Measurable V)
    (hV0 : ∀ y, 0 ≤ V y) (h : MemLp (rescale t x V) (ENNReal.ofReal (1 + g))) :
    MemLp V (ENNReal.ofReal (1 + g)) := by
  have h0 : ∀ y, 0 ≤ rescale t x V y := fun y => mul_nonneg (by positivity) (hV0 _)
  have := LTFixedRank.Cells.memLp_rescale hg (inv_pos.2 ht) (-(t • x))
    (measurable_rescale hV t x) h0 h
  rwa [rescale_inv_rescale ht] at this

lemma isPot_core (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) : IsPot g Cc :=
  ⟨H.core_meas, H.core_nonneg, memLp_of_rescale hg H.t_pos x H.core_meas H.core_nonneg
    H.template.admissible.2.2.1⟩

lemma isPot_tail (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) : IsPot g σ := by
  have h : MemLp (rescale t x σ) (ENNReal.ofReal (1 + g)) :=
    (OneSiteBasic.eLpNorm_rescale_tail_le H hg).trans_lt ENNReal.ofReal_lt_top
  exact ⟨H.tail_meas, H.tail_nonneg, memLp_of_rescale hg H.t_pos x H.tail_meas H.tail_nonneg h⟩

/-- `∫ σ ≤ ∫ e^{-1/g} t² e^{-10⁵ t|y-x|} dy = 2π e^{-1/g}/10¹⁰`. -/
lemma lintegral_tail_le (H : SiteHyp g ν β t x Cc σ) :
    ∫⁻ y, ENNReal.ofReal (σ y) ≤
      ENNReal.ofReal (2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10) := by
  have ht := H.t_pos
  calc ∫⁻ y, ENNReal.ofReal (σ y)
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / g)) * t ^ 2) *
          ENNReal.ofReal (Real.exp (-((10 ^ 5 * t) * ‖y - x‖))) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((H.tail_le y).trans_eq ?_)
        rw [profile, dist_eq_norm, mul_assoc (10 ^ 5 : ℝ)]
    _ = ENNReal.ofReal (Real.exp (-(1 / g)) * t ^ 2) *
          ENNReal.ofReal (2 * Real.pi / (10 ^ 5 * t) ^ 2) := by
        rw [lintegral_const_mul _ (by fun_prop),
          LTFixedRank.lintegral_exp_neg_norm (by positivity) x]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

lemma integrable_tail (H : SiteHyp g ν β t x Cc σ) : Integrable σ :=
  ⟨H.tail_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ H.tail_nonneg)).2 ((lintegral_tail_le H).trans_lt ENNReal.ofReal_lt_top)⟩

lemma mass_tail_le (H : SiteHyp g ν β t x Cc σ) :
    mass σ ≤ 2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10 := by
  rw [mass, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ H.tail_nonneg)
    H.tail_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_tail_le H)

lemma tail_le_sup (H : SiteHyp g ν β t x Cc σ) (y : Plane) :
    σ y ≤ Real.exp (-(1 / g)) * t ^ 2 := by
  have ht := H.t_pos
  refine (H.tail_le y).trans ?_
  rw [profile]
  have : Real.exp (-(10 ^ 5 * t * dist y x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := dist_nonneg (x := y) (y := x); nlinarith)
  calc Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))
      ≤ Real.exp (-(1 / g)) * t ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

lemma mass_core_le (H : SiteHyp g ν β t x Cc σ) :
    mass Cc ≤ 4 * Real.pi * g * (1 + ν) := by
  have h1 := H.template.abs_mass_sub_le
  rw [mass_rescale H.t_pos] at h1
  have h2 := (abs_le.1 h1).2
  linarith

lemma admissible_well (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    Admissible g (Cc + σ) := by
  have hY := (isPot_core H hg).add (isPot_tail H hg)
  refine ⟨hY.measurable, hY.nonneg, hY.memLp, fun h0 => ?_⟩
  have hC0 : Cc =ᵐ[volume] 0 := by
    filter_upwards [h0] with y hy
    have h1 := H.core_nonneg y
    have h2 := H.tail_nonneg y
    simp only [Pi.add_apply, Pi.zero_apply] at hy ⊢
    linarith
  have hm : mass Cc = 0 := by rw [mass, integral_congr_ae hC0]; simp
  have := OneSiteBasic.mass_core_ge H hν hg
  rw [hm] at this
  linarith [Real.pi_pos, mul_pos (mul_pos two_pos Real.pi_pos) hg]

lemma mass_well_eq (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    mass (Cc + σ) = mass Cc + mass σ :=
  integral_add (OneSiteBasic.integrable_core H hν hg) (integrable_tail H)

lemma mass_well_pos (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    0 < mass (Cc + σ) := by
  have hmC := OneSiteBasic.mass_core_ge H hν hg
  have hmσ : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
  rw [mass_well_eq H hν hg]
  nlinarith [Real.pi_pos]

lemma mass_well_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    mass (Cc + σ) ≤ 8 * Real.pi * g := by
  have hπg : 0 < Real.pi * g := mul_pos Real.pi_pos hg
  have he := OneSiteBasic.exp_neg_inv_le hg
  have h1 : mass Cc ≤ 4 * Real.pi * g * (1 + 1 / 2) := (mass_core_le H).trans (by gcongr)
  have h2 : mass σ ≤ 2 * Real.pi * g / 10 ^ 10 := (mass_tail_le H).trans (by gcongr)
  rw [mass_well_eq H hν hg]
  linarith

/-- The well binds: `pole (Cc + σ) > 0`. -/
lemma pole_pos (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    0 < pole (Cc + σ) := by
  have ht := H.t_pos
  have hC := isPot_core H hg
  have hY := hC.add (isPot_tail H hg)
  have hadm := H.template.admissible
  have hmW : 0 < mass (rescale t x Cc) := by
    rw [mass_rescale ht]
    exact lt_of_lt_of_le (by positivity) (OneSiteBasic.mass_core_ge H hν hg)
  obtain ⟨κ, hκ, h1⟩ := exists_one_lt_norm_bsMul hg ⟨hadm.1, hadm.2.1, hadm.2.2.1⟩
    (Integrable.of_integral_ne_zero hmW.ne') (Real.exp_pos _) H.template.support_subset hmW
  rw [norm_bsMul_rescale hg ht x hC.measurable hC.nonneg hC.memLp hκ] at h1
  have h2 := norm_bsMul_mono hg hC hY (fun y => by
    simp only [Pi.add_apply]; linarith [H.tail_nonneg y]) (mul_pos ht hκ)
  have h3 := (lt_pole_iff hg (admissible_well H hν hg) (mul_pos ht hκ)).2 (h1.trans_le h2)
  exact (mul_pos ht hκ).trans h3

lemma pole_ge (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    Real.exp (-(1 / 10)) * t ≤ pole (Cc + σ) := by
  have ht := H.t_pos
  have hp := pole_pos H hν hg
  have h1 := (abs_le.1 H.pole_near).1
  have h2 : Real.exp (-(1 / 10)) ≤ pole (Cc + σ) / t := by
    rw [← Real.exp_log (div_pos hp ht)]
    exact Real.exp_le_exp.2 h1
  rwa [le_div_iff₀ ht] at h2

/-- Momenta `k ≥ e^{-1} pole (Cc + σ)` are at least `e^{-11/10} t`. -/
lemma le_of_pole_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) {k : ℝ}
    (hk : Real.exp (-1) * pole (Cc + σ) ≤ k) : Real.exp (-(11 / 10)) * t ≤ k := by
  calc Real.exp (-(11 / 10)) * t = Real.exp (-1) * (Real.exp (-(1 / 10)) * t) := by
        rw [← mul_assoc, ← Real.exp_add]; norm_num
    _ ≤ Real.exp (-1) * pole (Cc + σ) := by gcongr; exact pole_ge H hν hg
    _ ≤ k := hk

lemma neutralNorm_core_le (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) {k : ℝ} (hk : 0 < k) :
    neutralNorm Cc k ≤ ν := by
  have ht := H.t_pos
  have h := H.template.neutralNorm_le (k / t) (div_pos hk ht)
  rwa [neutralNorm_rescale hg (isPot_core H hg) ht x (div_pos hk ht),
    show t * (k / t) = k by field_simp] at h

lemma exp_eleven_fifths_le : Real.exp (11 / 5) ≤ 21 := by
  have h1 : Real.exp (11 / 5) ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [Real.exp_one_pow]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by
    gcongr
  linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 20.1 by norm_num]

/-- `‖B_{Cc}(k)‖ ≤ 64` for `k ≥ e^{-11/10} t`: `(BS)` with price `≤ 3` in native units. -/
lemma norm_bsMul_core_le (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1) {k : ℝ}
    (hk : Real.exp (-(11 / 10)) * t ≤ k) : ‖bsMul Cc k‖ ≤ 64 := by
  have ht := H.t_pos
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hκ : 0 < k / t := div_pos hk0 ht
  have hC := isPot_core H hg
  have hadm := H.template.admissible
  have e1 := norm_bsMul_rescale hg ht x hC.measurable hC.nonneg hC.memLp hκ
  rw [show t * (k / t) = k by field_simp] at e1
  rw [← e1]
  refine (norm_bsMul_le_price hg hadm.1 hadm.2.1 hadm.2.2.1 hκ).trans ?_
  have hpr : price g (rescale t x Cc) ≤ 3 := H.template.price_le
  have hpr0 : 0 ≤ price g (rescale t x Cc) := price_nonneg hadm.2.1
  have hκ1 : Real.exp (-(11 / 10)) ≤ k / t := by rw [le_div_iff₀ ht]; linarith
  have hr0 : 0 ≤ r g := by simp only [r]; positivity
  have hr : Real.exp (-(11 / 5)) ≤ (k / t) ^ r g := by
    calc Real.exp (-(11 / 5)) ≤ Real.exp (-(11 / 10) * r g) :=
          Real.exp_le_exp.2 (by simp only [r]; nlinarith)
      _ = Real.exp (-(11 / 10)) ^ r g := by rw [← Real.exp_mul]
      _ ≤ (k / t) ^ r g := Real.rpow_le_rpow (Real.exp_pos _).le hκ1 hr0
  have hrpos : 0 < (k / t) ^ r g := lt_of_lt_of_le (Real.exp_pos _) hr
  have hq : price g (rescale t x Cc) / (k / t) ^ r g ≤ 63 := by
    rw [div_le_iff₀ hrpos]
    have h5 := exp_eleven_fifths_le
    have h6 : 1 ≤ Real.exp (11 / 5) * (k / t) ^ r g := by
      calc (1 : ℝ) = Real.exp (11 / 5) * Real.exp (-(11 / 5)) := by
            rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (11 / 5) * (k / t) ^ r g := by gcongr
    nlinarith
  have hx0 : 0 ≤ price g (rescale t x Cc) / (k / t) ^ r g := div_nonneg hpr0 hrpos.le
  have hp1 : 1 / p g ≤ 1 := by
    rw [div_le_one (OneSiteBasic.p_pos hg)]; simp only [p]; linarith
  have hp0 : 0 ≤ 1 / p g := by have := OneSiteBasic.p_pos hg; positivity
  rcases le_total (price g (rescale t x Cc) / (k / t) ^ r g) 1 with h | h
  · calc _ ≤ (1 : ℝ) := Real.rpow_le_one hx0 h hp0
      _ ≤ 64 := by norm_num
  · calc _ ≤ price g (rescale t x Cc) / (k / t) ^ r g := Real.rpow_le_self_of_one_le h hp1
      _ ≤ 64 := by linarith

/-- `‖B_σ(k)‖ ≤ 21 e^{-1/g}` for `k ≥ e^{-11/10} t`, by Schur's test. -/
lemma norm_bsMul_tail_le (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) {k : ℝ}
    (hk : Real.exp (-(11 / 10)) * t ≤ k) : ‖bsMul σ k‖ ≤ 21 * Real.exp (-(1 / g)) := by
  have ht := H.t_pos
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  refine (norm_bsMul_le_of_le hg (isPot_tail H hg) hk0 (by positivity) (tail_le_sup H)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-(11 / 5)) * t ^ 2 ≤ k ^ 2 := by
    calc Real.exp (-(11 / 5)) * t ^ 2 = (Real.exp (-(11 / 10)) * t) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      _ ≤ k ^ 2 := by gcongr
  have h2 : t ^ 2 ≤ Real.exp (11 / 5) * k ^ 2 := by
    calc t ^ 2 = Real.exp (11 / 5) * (Real.exp (-(11 / 5)) * t ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp (11 / 5) * k ^ 2 := by gcongr
  have h3 := exp_eleven_fifths_le
  have h4 : 0 < Real.exp (-(1 / g)) := Real.exp_pos _
  calc Real.exp (-(1 / g)) * t ^ 2 ≤ Real.exp (-(1 / g)) * (Real.exp (11 / 5) * k ^ 2) := by
        gcongr
    _ ≤ Real.exp (-(1 / g)) * (21 * k ^ 2) := by gcongr
    _ = 21 * Real.exp (-(1 / g)) * k ^ 2 := by ring

end Site

/-! ### Splitting the quadratic form of a well -/

section Split

variable {γ k : ℝ}

lemma integrable_mul_of_sq {A h : Plane → ℝ} (hA0 : ∀ y, 0 ≤ A y) (hAi : Integrable A)
    (hAh : Integrable fun y => A y * h y ^ 2) (hm : AEStronglyMeasurable fun y => A y * h y) :
    Integrable fun y => A y * h y := by
  refine ((hAi.add hAh).div_const 2).mono' hm (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 y)]
  simp only [Pi.add_apply]
  have h0 : 0 ≤ A y * (|h y| - 1) ^ 2 := mul_nonneg (hA0 y) (sq_nonneg _)
  have e : A y * (|h y| - 1) ^ 2 = A y * h y ^ 2 - 2 * (A y * |h y|) + A y := by
    rw [show (|h y| - 1) ^ 2 = |h y| ^ 2 - 2 * |h y| + 1 by ring, sq_abs]; ring
  linarith

lemma memLp_sqrt_mul {A h : Plane → ℝ} (hA : Measurable A) (hA0 : ∀ y, 0 ≤ A y) (hh : Measurable h)
    (hAh : Integrable fun y => A y * h y ^ 2) : MemLp (fun y => √(A y) * h y) 2 := by
  rw [memLp_two_iff_integrable_sq (f := fun y => √(A y) * h y)
    (hA.sqrt.mul hh).aestronglyMeasurable]
  exact hAh.congr (ae_of_all _ fun y => by simp only [mul_pow, Real.sq_sqrt (hA0 y)])

lemma memLp_sqrt {A : Plane → ℝ} (hA : Measurable A) (hA0 : ∀ y, 0 ≤ A y) (hAi : Integrable A) :
    MemLp (fun y => √(A y)) 2 := by
  rw [memLp_two_iff_integrable_sq hA.sqrt.aestronglyMeasurable]
  exact hAi.congr (ae_of_all _ fun y => by simp only [Real.sq_sqrt (hA0 y)])

/-- For `φ = √C h`: `⟨B_C φ, φ⟩ ≤ 2 ‖P B_C P‖ ∫ C h² + 2 ‖B_C‖ (∫ C h)² / ∫ C`, splitting off
the mean `a = ∫ C h / ∫ C`: `φ = √C (h - a) + a √C` with `√C (h - a)` neutral for `C`. -/
lemma inner_bsMul_core_le (hγ : 0 < γ) (hk : 0 < k) {C h : Plane → ℝ} (hC : IsPot γ C)
    (hCi : Integrable C) (hmC : 0 < mass C) (hh : Measurable h)
    (hCh : Integrable fun y => C y * h y ^ 2) (hφ : MemLp (fun y => √(C y) * h y) 2) :
    ⟪bsMul C k (hφ.toLp _), hφ.toLp _⟫ ≤
      2 * neutralNorm C k * (∫ y, C y * h y ^ 2) +
        2 * ‖bsMul C k‖ * (∫ y, C y * h y) ^ 2 / mass C := by
  set a := (∫ y, C y * h y) / mass C with ha
  have he := memLp_sqrt hC.measurable hC.nonneg hCi
  have hφ' : MemLp (fun y => √(C y) * h y - a * √(C y)) 2 := hφ.sub (he.const_mul a)
  have hdec : hφ.toLp (fun y => √(C y) * h y) = hφ'.toLp _ + a • he.toLp _ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have hCh1 : Integrable fun y => C y * h y :=
    integrable_mul_of_sq hC.nonneg hCi hCh (hC.measurable.mul hh).aestronglyMeasurable
  have hinner : ⟪he.toLp _, hφ'.toLp _⟫ = 0 := by
    rw [inner_toLp]
    have hpt : ∀ y, √(C y) * (√(C y) * h y - a * √(C y)) = C y * h y - a * C y := by
      intro y
      have := Real.mul_self_sqrt (hC.nonneg y)
      linear_combination (h y - a) * this
    simp only [hpt]
    rw [integral_sub hCh1 (hCi.const_mul a), integral_const_mul, ha]
    change _ - _ / mass C * mass C = 0
    field_simp
    ring
  have hneut : hφ'.toLp _ ∈ neutral C := by
    rw [neutral, Submodule.mem_orthogonal_singleton_iff_inner_right, sqrtL2, dite_eq_left he]
    exact hinner
  have hpos := LTFixedRank.Cells.bsMul_isPositive' hγ hC.measurable hC.nonneg hC.memLp hk
  have h1 := inner_add_self_le hpos (hφ'.toLp _) (a • he.toLp _)
  rw [← hdec] at h1
  have h2 := inner_self_le_neutralNorm (k := k) hneut
  have hnorm_e : ‖he.toLp (fun y => √(C y))‖ ^ 2 = mass C := by
    rw [norm_toLp_sq]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Real.sq_sqrt (hC.nonneg y)])
  have h3 : ⟪bsMul C k (a • he.toLp _), a • he.toLp _⟫ ≤ ‖bsMul C k‖ * (a ^ 2 * mass C) := by
    have := inner_self_le_norm (bsMul C k) (a • he.toLp (fun y => √(C y)))
    rwa [norm_smul, mul_pow, hnorm_e, Real.norm_eq_abs, sq_abs] at this
  have hnorm_φ : ‖hφ.toLp (fun y => √(C y) * h y)‖ ^ 2 = ∫ y, C y * h y ^ 2 := by
    rw [norm_toLp_sq]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [mul_pow, Real.sq_sqrt (hC.nonneg y)])
  have h4 : ‖hφ'.toLp _‖ ^ 2 ≤ ∫ y, C y * h y ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) (hφ'.toLp _)
      (a • he.toLp _) (by rw [inner_smul_right, real_inner_comm, hinner, mul_zero])
    rw [← hdec] at hpy
    rw [← hnorm_φ, sq, sq, hpy]
    nlinarith [mul_self_nonneg ‖a • he.toLp (fun y => √(C y))‖]
  have hN0 : 0 ≤ neutralNorm C k := neutralNorm_nonneg _ _
  have ha2 : a ^ 2 * mass C = (∫ y, C y * h y) ^ 2 / mass C := by
    rw [ha]; field_simp
  calc ⟪bsMul C k (hφ.toLp _), hφ.toLp _⟫
      ≤ 2 * ⟪bsMul C k (hφ'.toLp _), hφ'.toLp _⟫ +
          2 * ⟪bsMul C k (a • he.toLp _), a • he.toLp _⟫ := h1
    _ ≤ 2 * (neutralNorm C k * ‖hφ'.toLp _‖ ^ 2) + 2 * (‖bsMul C k‖ * (a ^ 2 * mass C)) := by
        gcongr
    _ ≤ 2 * (neutralNorm C k * ∫ y, C y * h y ^ 2) + 2 * (‖bsMul C k‖ * (a ^ 2 * mass C)) := by
        gcongr
    _ = _ := by rw [ha2]; ring

lemma sqrt_mul_div_sqrt {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (c : ℝ) :
    √B * (A * c / √B) = A * c := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg B) with h | h
  · have hB : B ≤ 0 := Real.sqrt_eq_zero'.1 h.symm
    have : A = 0 := le_antisymm (hAB.trans hB) hA
    simp [this]
  · field_simp

lemma abs_mul_div_sqrt_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (c : ℝ) :
    |A * c / √B| ≤ |√B * c| := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg B) with h | h
  · rw [← h, div_zero, abs_zero]; exact abs_nonneg _
  · rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos h, div_le_iff₀ h]
    have : A ≤ √B * √B := by rw [Real.mul_self_sqrt (hA.trans hAB)]; exact hAB
    nlinarith [abs_nonneg c]

/-- The quadratic form of `B_{C+σ}(k)` on `φ = √(C+σ) h` for `h` with `∫ (C+σ) h = 0`:
`⟨B φ, φ⟩ ≤ 4 ‖P B_C P‖ ∫ C h² + (4 ‖B_C‖ ∫σ/∫C + 2 ‖B_σ‖) ∫ σ h²`. -/
lemma inner_bsMul_split (hγ : 0 < γ) (hk : 0 < k) {C σ h : Plane → ℝ} (hC : IsPot γ C)
    (hσ : IsPot γ σ) (hCi : Integrable C) (hσi : Integrable σ) (hmC : 0 < mass C)
    (hh : Measurable h) (hCh : Integrable fun y => C y * h y ^ 2)
    (hσh : Integrable fun y => σ y * h y ^ 2) (hneut : ∫ y, (C y + σ y) * h y = 0)
    (hu : MemLp (fun y => √((C + σ) y) * h y) 2) :
    ⟪bsMul (C + σ) k (hu.toLp _), hu.toLp _⟫ ≤
      4 * neutralNorm C k * (∫ y, C y * h y ^ 2) +
        (4 * ‖bsMul C k‖ * mass σ / mass C + 2 * ‖bsMul σ k‖) * ∫ y, σ y * h y ^ 2 := by
  have hY := hC.add hσ
  set u₁ : Plane → ℝ := fun y => C y * h y / √((C + σ) y) with hu₁def
  set u₂ : Plane → ℝ := fun y => σ y * h y / √((C + σ) y) with hu₂def
  have hCY : ∀ y, C y ≤ (C + σ) y := fun y => by
    simp only [Pi.add_apply]; linarith [hσ.nonneg y]
  have hσY : ∀ y, σ y ≤ (C + σ) y := fun y => by
    simp only [Pi.add_apply]; linarith [hC.nonneg y]
  have hu₁ : MemLp u₁ 2 := hu.of_le
    ((hC.measurable.mul hh).div hY.measurable.sqrt).aestronglyMeasurable
    (ae_of_all _ fun y => by
      simp only [u₁, Real.norm_eq_abs]; exact abs_mul_div_sqrt_le (hC.nonneg y) (hCY y) _)
  have hu₂ : MemLp u₂ 2 := hu.of_le
    ((hσ.measurable.mul hh).div hY.measurable.sqrt).aestronglyMeasurable
    (ae_of_all _ fun y => by
      simp only [u₂, Real.norm_eq_abs]; exact abs_mul_div_sqrt_le (hσ.nonneg y) (hσY y) _)
  have hsum : hu.toLp (fun y => √((C + σ) y) * h y) = hu₁.toLp u₁ + hu₂.toLp u₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, u₁, u₂]
    have h1 := sqrt_mul_div_sqrt (hC.nonneg y) (hCY y) (h y)
    have h2 := sqrt_mul_div_sqrt (hσ.nonneg y) (hσY y) (h y)
    simp only [Pi.add_apply] at h1 h2
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (C y + σ y)) with h0 | h0
    · rw [← h0]; simp
    · apply mul_left_cancel₀ h0.ne'
      rw [mul_add, h1, h2, ← mul_assoc, Real.mul_self_sqrt (by linarith [hC.nonneg y, hσ.nonneg y])]
      ring
  have hpos := LTFixedRank.Cells.bsMul_isPositive' hγ hY.measurable hY.nonneg hY.memLp hk
  have h1 := inner_add_self_le hpos (hu₁.toLp u₁) (hu₂.toLp u₂)
  rw [← hsum] at h1
  have hφC := memLp_sqrt_mul hC.measurable hC.nonneg hh hCh
  have hφσ := memLp_sqrt_mul hσ.measurable hσ.nonneg hh hσh
  have e₁ : ⟪bsMul (C + σ) k (hu₁.toLp u₁), hu₁.toLp u₁⟫ =
      ⟪bsMul C k (hφC.toLp _), hφC.toLp _⟫ := by
    rw [inner_bsMul_toLp hγ hY hk, inner_bsMul_toLp hγ hC hk]
    have hpt : ∀ y, √((C + σ) y) * u₁ y = √(C y) * (√(C y) * h y) := by
      intro y
      rw [sqrt_mul_div_sqrt (hC.nonneg y) (hCY y), ← mul_assoc, Real.mul_self_sqrt (hC.nonneg y)]
    simp only [hpt]
  have e₂ : ⟪bsMul (C + σ) k (hu₂.toLp u₂), hu₂.toLp u₂⟫ =
      ⟪bsMul σ k (hφσ.toLp _), hφσ.toLp _⟫ := by
    rw [inner_bsMul_toLp hγ hY hk, inner_bsMul_toLp hγ hσ hk]
    have hpt : ∀ y, √((C + σ) y) * u₂ y = √(σ y) * (√(σ y) * h y) := by
      intro y
      rw [sqrt_mul_div_sqrt (hσ.nonneg y) (hσY y), ← mul_assoc, Real.mul_self_sqrt (hσ.nonneg y)]
    simp only [hpt]
  rw [e₁, e₂] at h1
  have h2 := inner_bsMul_core_le hγ hk hC hCi hmC hh hCh hφC
  have h3 := inner_self_le_norm (bsMul σ k) (hφσ.toLp _)
  rw [norm_toLp_sq] at h3
  have hσsq : ∫ y, (√(σ y) * h y) ^ 2 = ∫ y, σ y * h y ^ 2 :=
    integral_congr_ae (ae_of_all _ fun y => by simp only [mul_pow, Real.sq_sqrt (hσ.nonneg y)])
  rw [hσsq] at h3
  have hCh1 : Integrable fun y => C y * h y :=
    integrable_mul_of_sq hC.nonneg hCi hCh (hC.measurable.mul hh).aestronglyMeasurable
  have hσh1 : Integrable fun y => σ y * h y :=
    integrable_mul_of_sq hσ.nonneg hσi hσh (hσ.measurable.mul hh).aestronglyMeasurable
  have hmean : ∫ y, C y * h y = -∫ y, σ y * h y := by
    have : ∫ y, (C y + σ y) * h y = (∫ y, C y * h y) + ∫ y, σ y * h y := by
      rw [← integral_add hCh1 hσh1]; congr 1; funext y; ring
    linarith
  have hes := memLp_sqrt hσ.measurable hσ.nonneg hσi
  have hCS : (∫ y, C y * h y) ^ 2 ≤ mass σ * ∫ y, σ y * h y ^ 2 := by
    have hi : ⟪hes.toLp _, hφσ.toLp _⟫ = ∫ y, σ y * h y := by
      rw [inner_toLp]
      exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [← mul_assoc, Real.mul_self_sqrt (hσ.nonneg y)])
    have hn1 : ‖hes.toLp (fun y => √(σ y))‖ ^ 2 = mass σ := by
      rw [norm_toLp_sq]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [Real.sq_sqrt (hσ.nonneg y)])
    have hn2 : ‖hφσ.toLp (fun y => √(σ y) * h y)‖ ^ 2 = ∫ y, σ y * h y ^ 2 := by
      rw [norm_toLp_sq, hσsq]
    have := abs_real_inner_le_norm (hes.toLp _) (hφσ.toLp _)
    rw [hi] at this
    rw [hmean, neg_sq, ← hn1, ← hn2, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hN0 : 0 ≤ neutralNorm C k := neutralNorm_nonneg _ _
  have hA0 : 0 ≤ ∫ y, C y * h y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hC.nonneg y) (sq_nonneg _)
  have hB0 : 0 ≤ ∫ y, σ y * h y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hσ.nonneg y) (sq_nonneg _)
  have h5 : 2 * ‖bsMul C k‖ * (∫ y, C y * h y) ^ 2 / mass C ≤
      2 * ‖bsMul C k‖ * mass σ / mass C * ∫ y, σ y * h y ^ 2 := by
    rw [div_mul_eq_mul_div, mul_assoc (2 * ‖bsMul C k‖)]
    gcongr
  calc ⟪bsMul (C + σ) k (hu.toLp _), hu.toLp _⟫
      ≤ 2 * ⟪bsMul C k (hφC.toLp _), hφC.toLp _⟫ + 2 * ⟪bsMul σ k (hφσ.toLp _), hφσ.toLp _⟫ := h1
    _ ≤ 2 * (2 * neutralNorm C k * (∫ y, C y * h y ^ 2) +
          2 * ‖bsMul C k‖ * mass σ / mass C * ∫ y, σ y * h y ^ 2) +
          2 * (‖bsMul σ k‖ * ∫ y, σ y * h y ^ 2) := by
        gcongr
        exact h2.trans (by linarith)
    _ = _ := by ring

end Split

/-! ### The site form in operator form -/

section Form

lemma measurable_dens {Y : Plane → ℝ} (hY : Measurable Y) : Measurable (dens Y) :=
  hY.div_const _

lemma integral_siteMeasure {Y : Plane → ℝ} (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y)
    (f : Plane → ℝ) : ∫ y, f y ∂siteMeasure Y = ∫ y, dens Y y * f y := by
  have hm : Measurable fun y => (dens Y y).toNNReal := (measurable_dens hY).real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := volume) hm f
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hd _)] at this
  exact this

lemma integrable_siteMeasure_iff {Y : Plane → ℝ} (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y)
    {f : Plane → ℝ} : Integrable f (siteMeasure Y) ↔ Integrable fun y => dens Y y * f y := by
  have hm : Measurable fun y => (dens Y y).toNNReal := (measurable_dens hY).real_toNNReal
  have := integrable_withDensity_iff_integrable_smul hm (μ := volume) (g := f)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hd _)] at this
  exact this

lemma integrable_mul_sq {Y h : Plane → ℝ} (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y)
    (hm : 0 < mass Y) (hh : MemLp h 2 (siteMeasure Y)) : Integrable fun y => Y y * h y ^ 2 := by
  have hd : ∀ y, 0 ≤ dens Y y := fun y => div_nonneg (hY0 y) hm.le
  have := (integrable_siteMeasure_iff hY hd).1 hh.integrable_sq
  refine (this.const_mul (mass Y)).congr (ae_of_all _ fun y => ?_)
  simp only [dens]
  field_simp

lemma integral_sq_siteMeasure {Y : Plane → ℝ} (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y)
    (hm : 0 < mass Y) (h : Plane → ℝ) :
    ∫ y, h y ^ 2 ∂siteMeasure Y = (∫ y, Y y * h y ^ 2) / mass Y := by
  have hd : ∀ y, 0 ≤ dens Y y := fun y => div_nonneg (hY0 y) hm.le
  rw [integral_siteMeasure hY hd, div_eq_inv_mul, ← integral_const_mul]
  congr 1; funext y; simp only [dens]; ring

lemma pairC_congr {k : ℂ} {s₁ s₁' s₂ s₂' : Plane → ℂ} (h₁ : s₁ =ᵐ[volume] s₁')
    (h₂ : s₂ =ᵐ[volume] s₂') : pairC k s₁ s₂ = pairC k s₁' s₂' := by
  have hp : potC k s₂ = potC k s₂' := by
    funext y
    exact integral_congr_ae (h₂.mono fun z hz => by simp only [hz])
  simp only [pairC, hp]
  exact integral_congr_ae (h₁.mono fun y hy => by simp only [hy])

lemma siteForm_congr {Y : Plane → ℝ} (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (k : ℂ)
    {h h' : Plane → ℝ} (hae : h =ᵐ[siteMeasure Y] h') :
    siteForm Y k (fun y => h y) (fun y => h y) =
      siteForm Y k (fun y => h' y) (fun y => h' y) := by
  have hvol : (fun y => (h y : ℂ) * (dens Y y : ℂ)) =ᵐ[volume]
      fun y => (h' y : ℂ) * (dens Y y : ℂ) := by
    have := (ae_withDensity_iff (ENNReal.measurable_ofReal.comp (measurable_dens hY))).1 hae
    filter_upwards [this] with y hy
    rcases eq_or_lt_of_le (hd y) with h0 | h0
    · simp [← h0]
    · rw [hy (by simpa using h0)]
  have hint : ∫ y, (h y : ℂ) * (h y : ℂ) ∂siteMeasure Y =
      ∫ y, (h' y : ℂ) * (h' y : ℂ) ∂siteMeasure Y :=
    integral_congr_ae (hae.mono fun y hy => by simp only [hy])
  simp only [siteForm]
  rw [pairC_congr hvol hvol, hint]

lemma pairC_ofReal (k : ℝ) (s : Plane → ℝ) :
    pairC k (fun y => (s y : ℂ)) (fun y => (s y : ℂ)) =
      ((∫ y, ∫ z, s y * freeKernel k (y - z) * s z : ℝ) : ℂ) := by
  simp only [pairC, potC, OneSiteBasic.greenC_ofReal]
  rw [← integral_complex_ofReal]
  congr 1
  funext y
  rw [← integral_complex_ofReal, ← integral_const_mul]
  congr 1
  funext z
  push_cast
  ring

/-- The site form at a real momentum in operator form: with `φ = √Y h`,
`Re F_Y(k)[h,h] = (2π/m²)(⟨B_Y(k) φ, φ⟩ − ∫ Y h²)`, `m = ∫ Y`. -/
lemma siteForm_re_eq {γ : ℝ} (hγ : 0 < γ) {Y h : Plane → ℝ} (hY : IsPot γ Y) (hm : 0 < mass Y)
    {k : ℝ} (hk : 0 < k) (hu : MemLp (fun y => √(Y y) * h y) 2) :
    (siteForm Y k (fun y => h y) (fun y => h y)).re =
      2 * Real.pi / mass Y ^ 2 *
        (⟪bsMul Y k (hu.toLp _), hu.toLp _⟫ - ∫ y, Y y * h y ^ 2) := by
  have hd : ∀ y, 0 ≤ dens Y y := fun y => div_nonneg (hY.nonneg y) hm.le
  have e1 : pairC k (fun y => (h y : ℂ) * (dens Y y : ℂ))
      (fun y => (h y : ℂ) * (dens Y y : ℂ)) =
      (((mass Y ^ 2)⁻¹ * ⟪bsMul Y k (hu.toLp _), hu.toLp _⟫ : ℝ) : ℂ) := by
    have : (fun y => (h y : ℂ) * (dens Y y : ℂ)) = fun y => ((h y * dens Y y : ℝ) : ℂ) := by
      funext y; push_cast; ring
    rw [this, pairC_ofReal, inner_bsMul_toLp hγ hY hk]
    have hpt : ∀ y, √(Y y) * (√(Y y) * h y) = Y y * h y := fun y => by
      rw [← mul_assoc, Real.mul_self_sqrt (hY.nonneg y)]
    simp only [hpt]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext y
    rw [← integral_const_mul]
    congr 1; funext z
    simp only [dens]
    field_simp
  have e2 : ∫ y, (h y : ℂ) * (h y : ℂ) ∂siteMeasure Y =
      (((mass Y)⁻¹ * ∫ y, Y y * h y ^ 2 : ℝ) : ℂ) := by
    have : (fun y => (h y : ℂ) * (h y : ℂ)) = fun y => ((h y * h y : ℝ) : ℂ) := by
      funext y; push_cast; ring
    rw [this, integral_complex_ofReal, integral_siteMeasure hY.measurable hd,
      ← integral_const_mul]
    congr 2; funext y; simp only [dens]; ring
  have hm' : (mass Y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : siteForm Y k (fun y => (h y : ℂ)) (fun y => (h y : ℂ)) =
      ((2 * Real.pi / mass Y ^ 2 *
        (⟪bsMul Y k (hu.toLp _), hu.toLp _⟫ - ∫ y, Y y * h y ^ 2) : ℝ) : ℂ) := by
    simp only [siteForm, e1, e2]
    push_cast
    field_simp
  rw [key, Complex.ofReal_re]

end Form

/-! ### The neutral gap -/

section Gap

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma neutral_gap_aux (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1 / 100)
    (hν : ν ≤ 1 / 8) {k : ℝ} (hk : Real.exp (-1) * pole (Cc + σ) ≤ k) {h : Plane → ℝ}
    (hhm : Measurable h) (hh : MemLp h 2 (siteMeasure (Cc + σ)))
    (hneut : ∫ y, h y ∂siteMeasure (Cc + σ) = 0) :
    (siteForm (Cc + σ) k (fun y => h y) (fun y => h y)).re ≤
      -(1 / 8 / g) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) := by
  have hν2 : ν ≤ 1 / 2 := by linarith
  have ht := H.t_pos
  have hC := isPot_core H hg
  have hσ := isPot_tail H hg
  have hY := hC.add hσ
  have hCi := OneSiteBasic.integrable_core H hν2 hg
  have hσi := integrable_tail H
  have hmC := OneSiteBasic.mass_core_ge H hν2 hg
  have hmσ := mass_tail_le H
  have hmσ0 : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
  have hmCpos : 0 < mass Cc := lt_of_lt_of_le (by positivity) hmC
  have hmpos := mass_well_pos H hν2 hg
  have hd : ∀ y, 0 ≤ dens (Cc + σ) y := fun y => div_nonneg (hY.nonneg y) hmpos.le
  have hk1 := le_of_pole_le H hν2 hg hk
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk1
  have hYh2 := integrable_mul_sq hY.measurable hY.nonneg hmpos hh
  have hCh : Integrable fun y => Cc y * h y ^ 2 :=
    hYh2.mono' (hC.measurable.mul (hhm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (H.core_nonneg y) (sq_nonneg _))]
        simp only [Pi.add_apply]
        nlinarith [mul_nonneg (H.tail_nonneg y) (sq_nonneg (h y))])
  have hσh : Integrable fun y => σ y * h y ^ 2 :=
    hYh2.mono' (hσ.measurable.mul (hhm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (H.tail_nonneg y) (sq_nonneg _))]
        simp only [Pi.add_apply]
        nlinarith [mul_nonneg (H.core_nonneg y) (sq_nonneg (h y))])
  have hYh : ∫ y, (Cc y + σ y) * h y = 0 := by
    have h1 := hneut
    rw [integral_siteMeasure hY.measurable hd] at h1
    have e : ∫ y, dens (Cc + σ) y * h y = (mass (Cc + σ))⁻¹ * ∫ y, (Cc y + σ y) * h y := by
      rw [← integral_const_mul]
      congr 1; funext y; simp only [dens, Pi.add_apply]; ring
    rw [e] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hmpos.ne')
  have hu := memLp_sqrt_mul hY.measurable hY.nonneg hhm hYh2
  have hsplit := inner_bsMul_split hg hk0 hC hσ hCi hσi hmCpos hhm hCh hσh hYh hu
  have hN := neutralNorm_core_le H hg hk0
  have hBc := norm_bsMul_core_le H hg (by linarith) hk1
  have hBs := norm_bsMul_tail_le H hg hk1
  set A := ∫ y, Cc y * h y ^ 2 with hAdef
  set B := ∫ y, σ y * h y ^ 2 with hBdef
  have hA0 : 0 ≤ A := integral_nonneg fun y => mul_nonneg (H.core_nonneg y) (sq_nonneg _)
  have hB0 : 0 ≤ B := integral_nonneg fun y => mul_nonneg (H.tail_nonneg y) (sq_nonneg _)
  have hAB : ∫ y, (Cc + σ) y * h y ^ 2 = A + B := by
    rw [hAdef, hBdef, ← integral_add hCh hσh]
    congr 1; funext y; simp only [Pi.add_apply]; ring
  have he := OneSiteBasic.exp_neg_inv_le hg
  have hratio : mass σ / mass Cc ≤ 1 / 10 ^ 10 := by
    rw [div_le_iff₀ hmCpos]
    have h1 : mass σ ≤ 2 * Real.pi * g / 10 ^ 10 := hmσ.trans (by gcongr)
    linarith
  have hcoef : 4 * ‖bsMul Cc k‖ * mass σ / mass Cc + 2 * ‖bsMul σ k‖ ≤ 1 / 2 := by
    have h1 : 4 * ‖bsMul Cc k‖ * mass σ / mass Cc ≤ 4 * 64 * (1 / 10 ^ 10) := by
      rw [mul_div_assoc]
      gcongr
    have h2 : ‖bsMul σ k‖ ≤ 21 * g := hBs.trans (by linarith)
    linarith
  have hquad : ⟪bsMul (Cc + σ) k (hu.toLp _), hu.toLp _⟫ ≤ (A + B) / 2 := by
    calc _ ≤ 4 * neutralNorm Cc k * A +
          (4 * ‖bsMul Cc k‖ * mass σ / mass Cc + 2 * ‖bsMul σ k‖) * B := hsplit
      _ ≤ 4 * ν * A + 1 / 2 * B :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hA0)
            (mul_le_mul_of_nonneg_right hcoef hB0)
      _ ≤ (A + B) / 2 := by nlinarith
  have hm8 := mass_well_le H hν2 hg
  rw [siteForm_re_eq hg hY hmpos hk0 hu, integral_sq_siteMeasure hY.measurable hY.nonneg hmpos,
    hAB]
  have hS : 0 ≤ A + B := by linarith
  calc 2 * Real.pi / mass (Cc + σ) ^ 2 * (⟪bsMul (Cc + σ) k (hu.toLp _), hu.toLp _⟫ - (A + B))
      ≤ 2 * Real.pi / mass (Cc + σ) ^ 2 * (-(A + B) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = -(Real.pi / mass (Cc + σ)) * ((A + B) / mass (Cc + σ)) := by
        field_simp
    _ ≤ -(1 / 8 / g) * ((A + B) / mass (Cc + σ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hS hmpos.le)
        rw [neg_le_neg_iff, div_div, div_le_div_iff₀ (by positivity) hmpos]
        linarith

/-- (O1); see `Comparison.siteForm_neutral_gap`. -/
theorem siteForm_neutral_gap_bound : ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      SiteHyp g ν β t x Cc σ → ∀ k : ℝ, Real.exp (-1) * pole (Cc + σ) ≤ k →
      ∀ h : Plane → ℝ, MemLp h 2 (siteMeasure (Cc + σ)) →
        ∫ y, h y ∂siteMeasure (Cc + σ) = 0 →
        (siteForm (Cc + σ) k (fun y => h y) (fun y => h y)).re ≤
          -(c / g) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) := by
  refine ⟨1 / 8, by norm_num, fun β _ => ⟨1 / 8, by norm_num, fun ν _ hν => ?_⟩⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with g ⟨hg, hg1⟩
  intro t x Cc σ H k hk h hh hneut
  have hY := (isPot_core H hg).add (isPot_tail H hg)
  have hmpos := mass_well_pos H (by linarith) hg
  have hd : ∀ y, 0 ≤ dens (Cc + σ) y := fun y => div_nonneg (hY.nonneg y) hmpos.le
  have hae : h =ᵐ[siteMeasure (Cc + σ)] hh.aestronglyMeasurable.mk h :=
    hh.aestronglyMeasurable.ae_eq_mk
  have hint : ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) =
      ∫ y, hh.aestronglyMeasurable.mk h y ^ 2 ∂siteMeasure (Cc + σ) :=
    integral_congr_ae (hae.mono fun y hy => by simp only [hy])
  rw [siteForm_congr hY.measurable hd _ hae, hint]
  exact neutral_gap_aux H hg hg1 hν hk hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hh.ae_eq hae) (by rw [← integral_congr_ae hae]; exact hneut)

end Gap

/-! ### The slow gap -/

section Slow

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma norm_bsMul_pole {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : Admissible γ X)
    (hp : 0 < pole X) : ‖bsMul X (pole X)‖ = 1 := by
  have h1 : 1 ≤ ‖bsMul X (pole X)‖ := (le_pole_iff hγ hX hp).1 le_rfl
  have h2 : ‖bsMul X (pole X)‖ ≤ 1 := by
    by_contra h
    exact lt_irrefl _ ((lt_pole_iff hγ hX hp).2 (lt_of_not_ge h))
  exact le_antisymm h2 h1

/-- Far from the pole the well is weak: `‖B_Y(p e^s)‖ ≤ 1/2` for `s ≥ 5/g`. -/
lemma norm_bsMul_far (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    (hg1 : g ≤ 1 / 100) {s : ℝ} (hs : 5 / g ≤ s) :
    ‖bsMul (Cc + σ) (pole (Cc + σ) * Real.exp s)‖ ≤ 1 / 2 := by
  have ht := H.t_pos
  have hp := pole_pos H hν hg
  have hpt := pole_ge H hν hg
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hsg : 5 ≤ s * g := by rwa [div_le_iff₀ hg] at hs
  set k := pole (Cc + σ) * Real.exp s with hkdef
  have hk0 : 0 < k := by positivity
  have hpk : pole (Cc + σ) ≤ k := le_mul_of_one_le_right hp.le (Real.one_le_exp hs0)
  have hk1 : Real.exp (-(11 / 10)) * t ≤ k := by
    refine le_of_pole_le H hν hg ?_
    calc Real.exp (-1) * pole (Cc + σ) ≤ 1 * pole (Cc + σ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by norm_num)) hp.le
      _ ≤ k := by rw [one_mul]; exact hpk
  have hC := isPot_core H hg
  have hσ := isPot_tail H hg
  have htail : ‖bsMul σ k‖ ≤ 1 / 4 := by
    have h1 := norm_bsMul_tail_le H hg hk1
    have h2 := OneSiteBasic.exp_neg_inv_le hg
    linarith
  have hcore : ‖bsMul Cc k‖ ≤ 1 / 4 := by
    have hκ : 0 < k / t := div_pos hk0 ht
    have hadm := H.template.admissible
    have e1 := norm_bsMul_rescale hg ht x hC.measurable hC.nonneg hC.memLp hκ
    rw [show t * (k / t) = k by field_simp] at e1
    rw [← e1]
    refine (norm_bsMul_le_price hg hadm.1 hadm.2.1 hadm.2.2.1 hκ).trans ?_
    have hκ1 : Real.exp (s - 1 / 10) ≤ k / t := by
      rw [le_div_iff₀ ht, hkdef, sub_eq_add_neg, Real.exp_add]
      calc Real.exp s * Real.exp (-(1 / 10)) * t = (Real.exp (-(1 / 10)) * t) * Real.exp s := by
            ring
        _ ≤ pole (Cc + σ) * Real.exp s := mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
    have hr0 : 0 ≤ r g := by simp only [r]; positivity
    have hr : Real.exp 9 ≤ (k / t) ^ r g := by
      calc Real.exp 9 ≤ Real.exp ((s - 1 / 10) * r g) :=
            Real.exp_le_exp.2 (by simp only [r]; nlinarith)
        _ = Real.exp (s - 1 / 10) ^ r g := Real.exp_mul _ _
        _ ≤ (k / t) ^ r g := Real.rpow_le_rpow (Real.exp_pos _).le hκ1 hr0
    have h48 : (48 : ℝ) ≤ Real.exp 9 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 by norm_num)
      linarith
    have hrpos : 0 < (k / t) ^ r g := lt_of_lt_of_le (Real.exp_pos _) hr
    have hpr : price g (rescale t x Cc) ≤ 3 := H.template.price_le
    have hx0 : 0 ≤ price g (rescale t x Cc) / (k / t) ^ r g :=
      div_nonneg (price_nonneg hadm.2.1) hrpos.le
    have hx : price g (rescale t x Cc) / (k / t) ^ r g ≤ 1 / 16 := by
      rw [div_le_iff₀ hrpos]
      linarith
    have hp0 : 0 < p g := OneSiteBasic.p_pos hg
    have hp1 : (1 : ℝ) / 2 ≤ 1 / p g :=
      one_div_le_one_div_of_le hp0 (by simp only [p]; linarith)
    have h16 : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2) = 1 / 4 := by
      rw [show ((1 : ℝ) / 16) = (1 / 4) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (price g (rescale t x Cc) / (k / t) ^ r g) ^ (1 / p g)
        ≤ (1 / 16) ^ (1 / p g) := Real.rpow_le_rpow hx0 hx (div_pos one_pos hp0).le
      _ ≤ (1 / 16) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp1
      _ = 1 / 4 := h16
  calc ‖bsMul (Cc + σ) k‖ ≤ ‖bsMul Cc k‖ + ‖bsMul σ k‖ := norm_bsMul_add_le hg hC hσ hk0
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hcore htail
    _ = 1 / 2 := by norm_num

/-- The convexity margin above the pole: `‖B_Y(p e^s)‖ ≤ 1 − (g/10) min(s, 1)` for `s ≥ 0`. -/
lemma norm_bsMul_slow_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    (hg1 : g ≤ 1 / 100) {s : ℝ} (hs : 0 ≤ s) :
    ‖bsMul (Cc + σ) (pole (Cc + σ) * Real.exp s)‖ ≤ 1 - g / 10 * min s 1 := by
  have hp := pole_pos H hν hg
  have hY := (isPot_core H hg).add (isPot_tail H hg)
  have hS : 0 < 5 / g := by positivity
  have hmin : min s 1 ≤ s := min_le_left _ _
  have hmin1 : min s 1 ≤ 1 := min_le_right _ _
  rcases le_total s (5 / g) with hsS | hsS
  · have hl0 : 0 ≤ s / (5 / g) := div_nonneg hs hS.le
    have hl1 : s / (5 / g) ≤ 1 := (div_le_one hS).2 hsS
    have h := norm_bsMul_exp_le hg hY (s₁ := Real.log (pole (Cc + σ)) + 5 / g)
      (s₂ := Real.log (pole (Cc + σ))) hl0 hl1
    have e : s / (5 / g) * (Real.log (pole (Cc + σ)) + 5 / g) +
        (1 - s / (5 / g)) * Real.log (pole (Cc + σ)) = Real.log (pole (Cc + σ)) + s := by
      field_simp
      ring
    rw [e] at h
    simp only [Real.exp_add, Real.exp_log hp] at h
    rw [norm_bsMul_pole hg (admissible_well H hν hg) hp] at h
    have hfar := norm_bsMul_far H hν hg hg1 (le_refl (5 / g))
    have h2 : s / (5 / g) * ‖bsMul (Cc + σ) (pole (Cc + σ) * Real.exp (5 / g))‖ ≤
        s / (5 / g) * (1 / 2) := mul_le_mul_of_nonneg_left hfar hl0
    have h3 : s / (5 / g) = g / 5 * s := by field_simp
    have h4 : g / 10 * min s 1 ≤ g / 10 * s := mul_le_mul_of_nonneg_left hmin (by positivity)
    rw [h3] at h h2
    linarith
  · have hfar := norm_bsMul_far H hν hg hg1 hsS
    have : g / 10 * min s 1 ≤ 1 / 2 := by
      calc g / 10 * min s 1 ≤ g / 10 * 1 := mul_le_mul_of_nonneg_left hmin1 (by positivity)
        _ ≤ 1 / 2 := by linarith
    linarith

lemma slow_gap_aux (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    (hg1 : g ≤ 1 / 100) {s : ℝ} (hs : 0 ≤ s) {h : Plane → ℝ} (hhm : Measurable h)
    (hh : MemLp h 2 (siteMeasure (Cc + σ))) :
    (siteForm (Cc + σ) (pole (Cc + σ) * Real.exp s) (fun y => h y) (fun y => h y)).re ≤
      -(1 / 40 * min s 1) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) := by
  have hp := pole_pos H hν hg
  have hY := (isPot_core H hg).add (isPot_tail H hg)
  have hmpos := mass_well_pos H hν hg
  have hm8 := mass_well_le H hν hg
  have hk0 : 0 < pole (Cc + σ) * Real.exp s := by positivity
  have hYh2 := integrable_mul_sq hY.measurable hY.nonneg hmpos hh
  have hu := memLp_sqrt_mul hY.measurable hY.nonneg hhm hYh2
  have hI := integral_sq_siteMeasure hY.measurable hY.nonneg hmpos h
  have hB := norm_bsMul_slow_le H hν hg hg1 hs
  set A := ∫ y, (Cc + σ) y * h y ^ 2 with hAdef
  have hA0 : 0 ≤ A := integral_nonneg fun y => mul_nonneg (hY.nonneg y) (sq_nonneg _)
  have hq : ⟪bsMul (Cc + σ) (pole (Cc + σ) * Real.exp s) (hu.toLp _), hu.toLp _⟫ ≤
      (1 - g / 10 * min s 1) * A := by
    have h1 := inner_self_le_norm (bsMul (Cc + σ) (pole (Cc + σ) * Real.exp s)) (hu.toLp _)
    rw [norm_toLp_sq] at h1
    have e : ∫ y, (√((Cc + σ) y) * h y) ^ 2 = A :=
      integral_congr_ae (ae_of_all _ fun y => by simp only [mul_pow, Real.sq_sqrt (hY.nonneg y)])
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hB hA0)
  have hmin0 : 0 ≤ min s 1 := le_min hs zero_le_one
  rw [← Complex.ofReal_mul, siteForm_re_eq hg hY hmpos hk0 hu, hI]
  calc 2 * Real.pi / mass (Cc + σ) ^ 2 *
        (⟪bsMul (Cc + σ) (pole (Cc + σ) * Real.exp s) (hu.toLp _), hu.toLp _⟫ - A)
      ≤ 2 * Real.pi / mass (Cc + σ) ^ 2 * (-(g / 10 * min s 1) * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = -(2 * Real.pi * g / (10 * mass (Cc + σ)) * min s 1) * (A / mass (Cc + σ)) := by
        field_simp
    _ ≤ -(1 / 40 * min s 1) * (A / mass (Cc + σ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hA0 hmpos.le)
        rw [neg_le_neg_iff]
        refine mul_le_mul_of_nonneg_right ?_ hmin0
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]

/-- (O6); see `Comparison.siteForm_slow_gap`. -/
theorem siteForm_slow_gap_bound : ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      SiteHyp g ν β t x Cc σ → ∀ s : ℝ, 0 ≤ s →
      ∀ h : Plane → ℝ, MemLp h 2 (siteMeasure (Cc + σ)) →
        (siteForm (Cc + σ) (pole (Cc + σ) * Real.exp s) (fun y => h y) (fun y => h y)).re ≤
          -(c * min s 1) * ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) := by
  refine ⟨1 / 40, by norm_num, fun β _ => ⟨1 / 2, by norm_num, fun ν _ hν => ?_⟩⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with g ⟨hg, hg1⟩
  intro t x Cc σ H s hs h hh
  have hY := (isPot_core H hg).add (isPot_tail H hg)
  have hmpos := mass_well_pos H hν hg
  have hd : ∀ y, 0 ≤ dens (Cc + σ) y := fun y => div_nonneg (hY.nonneg y) hmpos.le
  have hae : h =ᵐ[siteMeasure (Cc + σ)] hh.aestronglyMeasurable.mk h :=
    hh.aestronglyMeasurable.ae_eq_mk
  have hint : ∫ y, h y ^ 2 ∂siteMeasure (Cc + σ) =
      ∫ y, hh.aestronglyMeasurable.mk h y ^ 2 ∂siteMeasure (Cc + σ) :=
    integral_congr_ae (hae.mono fun y hy => by simp only [hy])
  rw [siteForm_congr hY.measurable hd _ hae, hint]
  exact slow_gap_aux H hν hg hg1 hs hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hh.ae_eq hae)

end Slow

end OneSiteGaps

end LTSmallExp.Comparison
