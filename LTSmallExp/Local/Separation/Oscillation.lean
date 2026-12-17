import LTSmallExp.Foundations.HilbertTransform
import LTSmallExp.Local.Separation.ResForm

/-!
# The logarithmic oscillation of the Herglotz function (paper, lines 914–929)

In logarithmic coordinates `v = log t` let `Φ` be the indicator of `{v ∈ (a, b) : f(e^v) < 0}`
(`negSet`, `negInd`), `f = resForm g Z w`.

* `exists_hilbert_exceptional`: for `Φ ∈ L²` and `λ > 0` the principal values
  `∫ Φ(v)/(v - x) dv` are at most `λ` in modulus outside a set of measure `≤ C ‖Φ‖₂² / λ²`
  (the uniform `L²` bound for the truncated Hilbert transforms
  `hilbert_trunc_lintegral_sq_le`, Fatou's lemma and Chebyshev's inequality; at points where
  `Φ(v)/(v - x)` is integrable the truncations converge by dominated convergence).
* `resForm_log_sub_le`: the exponential Herglotz inequality `resForm_herglotz` after the
  substitution `t = e^v`. With `x < y` the kernel becomes
  `e^v/(e^v - e^x) + e^v/(e^y - e^v) = 1/(v - x) - 1/(v - y) + h(v - x) - h(v - y)`, where
  `h(s) = 1/(1 - e^{-s}) - 1/s ∈ (0, 1)`, so
  `log f(e^x) - log f(e^y) ≤ ∫ Φ/(v - x) - ∫ Φ/(v - y) + |{Φ ≠ 0}|`
  whenever the integrand of `resForm_herglotz` is integrable; otherwise that lemma gives
  `log f(e^x) ≤ log f(e^y)`.
-/

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

/-- The set `{v ∈ (a, b) : f(e^v) < 0}` in logarithmic coordinates, `f = resForm g Z w`. -/
def negSet (g : ℝ) (Z : Plane → ℝ) (w : L2) (a b : ℝ) : Set ℝ :=
  {v | v ∈ Ioo a b ∧ resForm g Z w (Real.exp v) < 0}

/-- The indicator `Φ` of `negSet`. -/
def negInd (g : ℝ) (Z : Plane → ℝ) (w : L2) (a b : ℝ) : ℝ → ℝ :=
  (negSet g Z w a b).indicator 1

/-- **The exceptional set of the Hilbert transform.** -/
theorem exists_hilbert_exceptional : ∃ C : ℝ, 0 < C ∧ ∀ Φ : ℝ → ℝ, MemLp Φ 2 volume →
    ∀ lam : ℝ, 0 < lam → ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (C * (∫ v, Φ v ^ 2) / lam ^ 2) ∧
      ∀ x ∉ S, Integrable (fun v => Φ v / (v - x)) → |∫ v, Φ v / (v - x)| ≤ lam := by
  obtain ⟨C, hC, hH⟩ := hilbert_trunc_lintegral_sq_le
  refine ⟨C, hC, fun Φ hΦ lam hlam => ?_⟩
  set Ψ := hΦ.aestronglyMeasurable.mk Φ
  have hΨm : StronglyMeasurable Ψ := hΦ.aestronglyMeasurable.stronglyMeasurable_mk
  have hΦΨ : Φ =ᵐ[volume] Ψ := hΦ.aestronglyMeasurable.ae_eq_mk
  have hΨ : MemLp Ψ 2 volume := hΦ.ae_eq hΦΨ
  have hsq : ∫ v, Ψ v ^ 2 = ∫ v, Φ v ^ 2 :=
    integral_congr_ae (hΦΨ.mono fun v hv => by simp only [hv])
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by simp only [hεdef]; positivity
  have hmeasS : ∀ (n : ℕ) (x : ℝ), MeasurableSet {t : ℝ | ε n < |x - t|} := fun n x =>
    measurableSet_lt measurable_const ((measurable_const.sub measurable_id).abs)
  set H : ℕ → ℝ → ℝ := fun n x => ∫ t in {t : ℝ | ε n < |x - t|}, Ψ t / (x - t) with hHdef
  have hHind : ∀ n x,
      H n x = ∫ t, {t : ℝ | ε n < |x - t|}.indicator (fun t => Ψ t / (x - t)) t :=
    fun n x => (integral_indicator (hmeasS n x)).symm
  have hHm : ∀ n, StronglyMeasurable (H n) := by
    intro n
    have hset : MeasurableSet {p : ℝ × ℝ | ε n < |p.1 - p.2|} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs
    have hf : StronglyMeasurable ({p : ℝ × ℝ | ε n < |p.1 - p.2|}.indicator
        (fun p => Ψ p.2 / (p.1 - p.2))) :=
      (((hΨm.measurable.comp measurable_snd).div
        (measurable_fst.sub measurable_snd)).stronglyMeasurable).indicator hset
    convert hf.integral_prod_right' (ν := (volume : Measure ℝ)) using 1
    funext x
    rw [hHind]
    rfl
  have hHm2 : ∀ n, Measurable fun x => ENNReal.ofReal (H n x ^ 2) := fun n =>
    ENNReal.measurable_ofReal.comp ((hHm n).measurable.pow_const 2)
  set F : ℝ → ENNReal := fun x => liminf (fun n => ENNReal.ofReal (H n x ^ 2)) atTop with hFdef
  have hFm : Measurable F := Measurable.liminf hHm2
  have hFint : ∫⁻ x, F x ≤ ENNReal.ofReal (C * ∫ v, Φ v ^ 2) := by
    calc ∫⁻ x, F x ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (H n x ^ 2)) atTop :=
          lintegral_liminf_le hHm2
      _ ≤ ENNReal.ofReal (C * ∫ v, Φ v ^ 2) := by
          rw [← hsq]
          exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hH Ψ hΨ (ε n) (hε n))
  refine ⟨{x | ENNReal.ofReal (lam ^ 2) < F x}, measurableSet_lt measurable_const hFm, ?_, ?_⟩
  · have hl2 : ENNReal.ofReal (lam ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc volume {x | ENNReal.ofReal (lam ^ 2) < F x}
        ≤ volume {x | ENNReal.ofReal (lam ^ 2) ≤ F x} :=
          measure_mono fun x hx => (le_of_lt hx : ENNReal.ofReal (lam ^ 2) ≤ F x)
      _ ≤ (∫⁻ x, F x) / ENNReal.ofReal (lam ^ 2) :=
          meas_ge_le_lintegral_div hFm.aemeasurable hl2 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * ∫ v, Φ v ^ 2) / ENNReal.ofReal (lam ^ 2) := by gcongr
      _ = ENNReal.ofReal (C * (∫ v, Φ v ^ 2) / lam ^ 2) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]
  · intro x hx hint
    simp only [mem_ofPred_eq, not_lt] at hx
    have hcongr : (fun v => Φ v / (v - x)) =ᵐ[volume] fun v => Ψ v / (v - x) :=
      hΦΨ.mono fun v hv => by simp only [hv]
    have hintΨ : Integrable (fun v => Ψ v / (v - x)) := hint.congr hcongr
    rw [integral_congr_ae hcongr]
    have hneg : (fun t => Ψ t / (x - t)) = fun t => -(Ψ t / (t - x)) := by
      funext t; rw [← div_neg, neg_sub]
    have hint2 : Integrable (fun t => Ψ t / (x - t)) := by rw [hneg]; exact hintΨ.neg
    have hlim : Tendsto (fun n => H n x) atTop (𝓝 (∫ t, Ψ t / (x - t))) := by
      have e : (fun n => H n x) =
          fun n => ∫ t, {t : ℝ | ε n < |x - t|}.indicator (fun t => Ψ t / (x - t)) t :=
        funext fun n => hHind n x
      rw [e]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖Ψ t / (x - t)‖)
        (fun n => hint2.aestronglyMeasurable.indicator (hmeasS n x)) hint2.norm
        (fun n => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
        (ae_of_all _ fun t => ?_)
      by_cases ht : t = x
      · subst ht; simp [indicator_apply]
      · have hpos : 0 < |x - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
        have hev : ∀ᶠ n in atTop, ε n < |x - t| :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hpos)
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
        dsimp only
        rw [indicator_of_mem (show t ∈ {t : ℝ | ε n < |x - t|} from hn)]
    have hlim2 : Tendsto (fun n => ENNReal.ofReal (H n x ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((∫ t, Ψ t / (x - t)) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hlim.pow 2)
    have hF : F x = ENNReal.ofReal ((∫ t, Ψ t / (x - t)) ^ 2) := hlim2.liminf_eq
    rw [hF] at hx
    have h2 : (∫ t, Ψ t / (x - t)) ^ 2 ≤ lam ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx
    have h3 : ∫ v, Ψ v / (v - x) = -∫ t, Ψ t / (x - t) := by
      rw [hneg, integral_neg, neg_neg]
    rw [h3, abs_neg]
    exact (sq_le_sq.1 h2).trans_eq (abs_of_pos hlam)

/-- `h(s) = 1/(1 - e^{-s}) - 1/s` lies in `[0, 1]` for `s ≠ 0`. -/
theorem kernel_corr_mem {s : ℝ} (hs : s ≠ 0) :
    0 ≤ 1 / (1 - Real.exp (-s)) - 1 / s ∧ 1 / (1 - Real.exp (-s)) - 1 / s ≤ 1 := by
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have h1 : 1 - Real.exp (-s) ≠ 0 := by
    intro h
    have h' : Real.exp (-s) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h'
    exact hs (neg_eq_zero.1 h')
  have hD : 0 < (1 - Real.exp (-s)) * s := by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have : 1 < Real.exp (-s) := Real.one_lt_exp_iff.2 (by linarith)
      nlinarith
    · have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      nlinarith
  have hN : 0 ≤ s - 1 + Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hND : s - 1 + Real.exp (-s) ≤ (1 - Real.exp (-s)) * s := by
    have h2 : (1 + s) * Real.exp (-s) ≤ 1 := by
      calc (1 + s) * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp s]) he.le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have heq : 1 / (1 - Real.exp (-s)) - 1 / s =
      (s - 1 + Real.exp (-s)) / ((1 - Real.exp (-s)) * s) := by
    rw [div_sub_div _ _ h1 hs]; congr 1; ring
  rw [heq]
  exact ⟨div_nonneg hN hD.le, (div_le_one hD).2 hND⟩

/-- The kernel of the Herglotz step in logarithmic coordinates differs from
`1/(v - x) - 1/(v - y)` by at most one. -/
theorem abs_kernel_sub_le {x y v : ℝ} (hvx : v ≠ x) (hvy : v ≠ y) :
    |Real.exp v * ((Real.exp y - Real.exp x) /
        ((Real.exp v - Real.exp x) * (Real.exp y - Real.exp v))) -
      (1 / (v - x) - 1 / (v - y))| ≤ 1 := by
  have hev : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
  have h1 : Real.exp v - Real.exp x ≠ 0 := sub_ne_zero.2 fun h => hvx (Real.exp_injective h)
  have h2 : Real.exp y - Real.exp v ≠ 0 := sub_ne_zero.2 fun h => hvy (Real.exp_injective h).symm
  have hsx : v - x ≠ 0 := sub_ne_zero.2 hvx
  have hsy : v - y ≠ 0 := sub_ne_zero.2 hvy
  have hx' : Real.exp (-(v - x)) = Real.exp x / Real.exp v := by rw [neg_sub, Real.exp_sub]
  have hy' : Real.exp (-(v - y)) = Real.exp y / Real.exp v := by rw [neg_sub, Real.exp_sub]
  have hk : Real.exp v * ((Real.exp y - Real.exp x) /
      ((Real.exp v - Real.exp x) * (Real.exp y - Real.exp v))) =
      1 / (1 - Real.exp (-(v - x))) - 1 / (1 - Real.exp (-(v - y))) := by
    have h3 : Real.exp v - Real.exp y ≠ 0 := fun h => h2 (by linarith)
    rw [hx', hy']
    field_simp
    ring
  obtain ⟨a1, a2⟩ := kernel_corr_mem hsx
  obtain ⟨b1, b2⟩ := kernel_corr_mem hsy
  rw [hk, abs_le]
  constructor <;> linarith

/-- `|p/α| ≤ |p/α - p/β| + 2p/δ` if `p ≥ 0` and `|α - β| ≥ δ > 0`. -/
theorem abs_div_le_abs_div_sub_add {p α β δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    (hαβ : δ ≤ |α - β|) : |p / α| ≤ |p / α - p / β| + 2 / δ * p := by
  have key : ∀ γ : ℝ, δ / 2 ≤ |γ| → |p / γ| ≤ 2 / δ * p := by
    intro γ hγ
    have hγ0 : 0 < |γ| := lt_of_lt_of_le (by positivity) hγ
    rw [abs_div, abs_of_nonneg hp, div_le_iff₀ hγ0]
    calc p = 2 / δ * p * (δ / 2) := by field_simp
      _ ≤ 2 / δ * p * |γ| := by gcongr
  by_cases hα : δ / 2 ≤ |α|
  · exact (key α hα).trans (le_add_of_nonneg_left (abs_nonneg _))
  · push Not at hα
    have hβ : δ / 2 ≤ |β| := by
      have := abs_sub_abs_le_abs_sub α β
      have h' : |α - β| ≤ |α| + |β| := abs_sub _ _
      linarith
    calc |p / α| = |(p / α - p / β) + p / β| := by ring_nf
      _ ≤ |p / α - p / β| + |p / β| := abs_add_le _ _
      _ ≤ |p / α - p / β| + 2 / δ * p := by gcongr; exact key β hβ

/-- **The Herglotz step in logarithmic coordinates.** For `a < x < y < b` with `f(e^x)`,
`f(e^y) > 0` and `B_Z - 1` invertible at `e^{x/2}`, `e^{y/2}`: either `f(e^x) ≤ f(e^y)`, or `Φ` is
measurable, `Φ(v)/(v - x)` and `Φ(v)/(v - y)` are integrable and
`log f(e^x) - log f(e^y) ≤ ∫ Φ/(v - x) - ∫ Φ/(v - y) + |{Φ ≠ 0}|`. -/
theorem resForm_log_sub_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z) {w : L2}
    (hw : w ≠ 0) (hwZ : ∀ᵐ p, Z p = 0 → w p = 0) {a b x y : ℝ} (hax : a < x) (hxy : x < y)
    (hyb : y < b) (hx : IsUnit (bsMul Z (Real.exp (x / 2)) - 1))
    (hy : IsUnit (bsMul Z (Real.exp (y / 2)) - 1)) (hfx : 0 < resForm g Z w (Real.exp x))
    (hfy : 0 < resForm g Z w (Real.exp y)) :
    Real.log (resForm g Z w (Real.exp x)) - Real.log (resForm g Z w (Real.exp y)) ≤ 0 ∨
      (AEStronglyMeasurable (negInd g Z w a b) volume ∧
        Integrable (fun v => negInd g Z w a b v / (v - x)) ∧
        Integrable (fun v => negInd g Z w a b v / (v - y)) ∧
        Real.log (resForm g Z w (Real.exp x)) - Real.log (resForm g Z w (Real.exp y)) ≤
          (∫ v, negInd g Z w a b v / (v - x)) - (∫ v, negInd g Z w a b v / (v - y)) +
            (volume (negSet g Z w a b)).toReal) := by
  classical
  have hsq : ∀ p : ℝ, Real.sqrt (Real.exp p) = Real.exp (p / 2) := fun p => (Real.exp_half p).symm
  have hx' : IsUnit (bsMul Z (Real.sqrt (Real.exp x)) - 1) := by rw [hsq]; exact hx
  have hy' : IsUnit (bsMul Z (Real.sqrt (Real.exp y)) - 1) := by rw [hsq]; exact hy
  have hH := resForm_herglotz hg hZ hw hwZ (Real.exp_pos a) (Real.exp_lt_exp.2 hax)
    (Real.exp_lt_exp.2 hxy) (Real.exp_lt_exp.2 hyb) hx' hy' hfx hfy
  set G : ℝ → ℝ := fun t => (if resForm g Z w t < 0 then 1 else 0) *
    ((Real.exp y - Real.exp x) / ((t - Real.exp x) * (Real.exp y - t))) with hG
  by_cases hint : IntegrableOn G (Ioo (Real.exp a) (Real.exp b))
  swap
  · left; rw [integral_undef hint] at hH; exact hH
  right
  have hderiv : ∀ v ∈ Ioo a b, HasDerivWithinAt Real.exp (Real.exp v) (Ioo a b) v :=
    fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt
  have hinj : InjOn Real.exp (Ioo a b) := Real.exp_injective.injOn
  have himg : Real.exp '' Ioo a b = Ioo (Real.exp a) (Real.exp b) := Real.image_exp_Ioo a b
  have hint' : IntegrableOn (fun v => |Real.exp v| • G (Real.exp v)) (Ioo a b) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj, himg]
    exact hint
  have hcv : ∫ t in Ioo (Real.exp a) (Real.exp b), G t =
      ∫ v in Ioo a b, |Real.exp v| • G (Real.exp v) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  set k : ℝ → ℝ := fun v => Real.exp v * ((Real.exp y - Real.exp x) /
    ((Real.exp v - Real.exp x) * (Real.exp y - Real.exp v))) with hk
  set Φ := negInd g Z w a b with hΦdef
  have hΦ01 : ∀ v, Φ v = if v ∈ negSet g Z w a b then 1 else 0 := fun v => by
    simp only [hΦdef, negInd, indicator_apply, Pi.one_apply]
  have hΦnn : ∀ v, 0 ≤ Φ v := fun v => by rw [hΦ01]; split_ifs <;> norm_num
  have hΦle : ∀ v, Φ v ≤ (Ioo a b).indicator (fun _ => (1 : ℝ)) v := fun v => by
    rw [hΦ01, indicator_apply]
    split_ifs with h1 h2 <;> first | exact absurd h1.1 h2 | norm_num
  have hPeq : ∀ v, (Ioo a b).indicator (fun v => |Real.exp v| • G (Real.exp v)) v = Φ v * k v := by
    intro v
    rw [hΦ01, indicator_apply]
    by_cases hv : v ∈ Ioo a b
    · simp only [hv, ite_true, smul_eq_mul, abs_of_pos (Real.exp_pos v), hG, hk, negSet,
        mem_ofPred_eq, true_and]
      split_ifs <;> ring
    · simp only [hv, ite_false, negSet, mem_ofPred_eq, false_and, zero_mul]
  have hPint : Integrable (fun v => Φ v * k v) :=
    (hint'.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ hPeq)
  have hk_ne : ∀ v, v ≠ x → v ≠ y → k v ≠ 0 := by
    intro v hvx hvy
    have h1 : Real.exp v - Real.exp x ≠ 0 := sub_ne_zero.2 fun h => hvx (Real.exp_injective h)
    have h2 : Real.exp y - Real.exp v ≠ 0 :=
      sub_ne_zero.2 fun h => hvy (Real.exp_injective h).symm
    have h3 : Real.exp y - Real.exp x ≠ 0 :=
      sub_ne_zero.2 fun h => hxy.ne' (Real.exp_injective h)
    exact mul_ne_zero (Real.exp_pos v).ne' (div_ne_zero h3 (mul_ne_zero h1 h2))
  have hkm : Measurable k := by
    simp only [hk]
    fun_prop
  have hxy_ae : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ x ∧ v ≠ y :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)).and
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y))
  have hΦae : Φ =ᵐ[volume] fun v => (Φ v * k v) / k v :=
    hxy_ae.mono fun v hv => by
      show Φ v = Φ v * k v / k v
      rw [mul_div_assoc, div_self (hk_ne v hv.1 hv.2), mul_one]
  have hΦm : AEStronglyMeasurable Φ volume :=
    ((hPint.aemeasurable.div hkm.aemeasurable).aestronglyMeasurable).congr hΦae.symm
  have hIoo : Integrable ((Ioo a b).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  have hΦint : Integrable Φ :=
    hIoo.mono' hΦm (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦnn v)]; exact hΦle v)
  have hcorr : ∀ᵐ v ∂(volume : Measure ℝ),
      |Φ v * k v - (Φ v / (v - x) - Φ v / (v - y))| ≤ Φ v :=
    hxy_ae.mono fun v hv => by
      have e : Φ v * k v - (Φ v / (v - x) - Φ v / (v - y)) =
          Φ v * (k v - (1 / (v - x) - 1 / (v - y))) := by ring
      rw [e, abs_mul, abs_of_nonneg (hΦnn v)]
      exact mul_le_of_le_one_right (hΦnn v) (abs_kernel_sub_le hv.1 hv.2)
  have hdivm : ∀ z : ℝ, AEStronglyMeasurable (fun v => Φ v / (v - z)) volume := fun z =>
    (hΦm.aemeasurable.div (measurable_id.sub measurable_const).aemeasurable).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (fun v => Φ v / (v - x) - Φ v / (v - y)) volume :=
    (hdivm x).sub (hdivm y)
  have hDint : Integrable (fun v => Φ v / (v - x) - Φ v / (v - y)) := by
    have hR : Integrable (fun v => Φ v * k v - (Φ v / (v - x) - Φ v / (v - y))) :=
      hΦint.mono' (hPint.aestronglyMeasurable.sub hDm)
        (hcorr.mono fun v hv => by rwa [Real.norm_eq_abs])
    exact (hPint.sub hR).congr (ae_of_all _ fun v => by simp only [Pi.sub_apply]; ring)
  have hδ : 0 < y - x := sub_pos.2 hxy
  have hbound : Integrable (fun v => |Φ v / (v - x) - Φ v / (v - y)| + 2 / (y - x) * Φ v) :=
    hDint.abs.add (hΦint.const_mul _)
  have hix : Integrable (fun v => Φ v / (v - x)) :=
    hbound.mono' (hdivm _)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs]
        exact abs_div_le_abs_div_sub_add (hΦnn v) hδ (by
          rw [show v - x - (v - y) = y - x by ring, abs_of_pos hδ]))
  have hiy : Integrable (fun v => Φ v / (v - y)) :=
    hbound.mono' (hdivm _)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_sub_comm (Φ v / (v - x))]
        exact abs_div_le_abs_div_sub_add (hΦnn v) hδ (by
          rw [show v - y - (v - x) = -(y - x) by ring, abs_neg, abs_of_pos hδ]))
  refine ⟨hΦm, hix, hiy, ?_⟩
  have hnull : NullMeasurableSet (negSet g Z w a b) volume := by
    have e : negSet g Z w a b = Φ ⁻¹' {1} := by
      ext v
      simp only [mem_preimage, mem_singleton_iff, hΦ01]
      split_ifs with h <;> simp [h]
    rw [e]
    exact hΦm.aemeasurable.nullMeasurable (measurableSet_singleton 1)
  have hΦvol : ∫ v, Φ v = (volume (negSet g Z w a b)).toReal := by
    rw [hΦdef, negInd, integral_indicator₀ hnull]
    simp [Measure.real]
  have hle : ∫ v, Φ v * k v ≤ ∫ v, (Φ v / (v - x) - Φ v / (v - y) + Φ v) :=
    integral_mono_ae hPint (hDint.add hΦint) (hcorr.mono fun v hv => by
      have := (abs_le.1 hv).2
      linarith)
  rw [integral_add hDint hΦint, integral_sub hix hiy, hΦvol] at hle
  calc Real.log (resForm g Z w (Real.exp x)) - Real.log (resForm g Z w (Real.exp y))
      ≤ ∫ t in Ioo (Real.exp a) (Real.exp b), G t := hH
    _ = ∫ v, Φ v * k v := by
        rw [hcv, ← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (ae_of_all _ hPeq)
    _ ≤ _ := hle

/-- **The oscillation bound off an exceptional set.** For `λ > 0` there is a measurable set `S`
with `|S| ≤ C |negSet| / λ²` such that `log f(e^x) - log f(e^y) ≤ 2λ + |negSet|` whenever
`x < y` lie in `(a, b) ∖ S`, `B_Z - 1` is invertible at `e^{x/2}`, `e^{y/2}` and
`f(e^x), f(e^y) > 0`. If `negInd` is not measurable, `resForm_log_sub_le` gives
`log f(e^x) ≤ log f(e^y)` and `S = ∅`. -/
theorem exists_log_resForm_exceptional : ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ}, 0 < g →
    ∀ {Z : Plane → ℝ}, Admissible g Z → ∀ {w : L2}, w ≠ 0 → (∀ᵐ p, Z p = 0 → w p = 0) →
    ∀ a b lam : ℝ, 0 < lam → ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (C * volume.real (negSet g Z w a b) / lam ^ 2) ∧
      ∀ x y : ℝ, x ∉ S → y ∉ S → a < x → x < y → y < b →
        IsUnit (bsMul Z (Real.exp (x / 2)) - 1) → IsUnit (bsMul Z (Real.exp (y / 2)) - 1) →
        0 < resForm g Z w (Real.exp x) → 0 < resForm g Z w (Real.exp y) →
        Real.log (resForm g Z w (Real.exp x)) - Real.log (resForm g Z w (Real.exp y)) ≤
          2 * lam + volume.real (negSet g Z w a b) := by
  obtain ⟨C, hC, hH⟩ := exists_hilbert_exceptional
  refine ⟨C, hC, fun {g} hg {Z} hZ {w} hw hwZ a b lam hlam => ?_⟩
  classical
  have hsub : negSet g Z w a b ⊆ Ioo a b := fun v hv => hv.1
  have hnn : 0 ≤ volume.real (negSet g Z w a b) := measureReal_nonneg
  by_cases hM : AEStronglyMeasurable (negInd g Z w a b) volume
  · have hΦ : MemLp (negInd g Z w a b) 2 volume := by
      have heq : negInd g Z w a b = (Ioo a b).indicator (negInd g Z w a b) := by
        ext v
        by_cases hv : v ∈ Ioo a b
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv]
          exact indicator_of_notMem (fun h => hv (hsub h)) _
      rw [heq, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
      refine MemLp.of_bound hM.restrict 1 (Eventually.of_forall fun v => ?_)
      simp only [negInd, indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    have hnull : NullMeasurableSet (negSet g Z w a b) volume := by
      have h := hM.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
      have he : negInd g Z w a b ⁻¹' {1} = negSet g Z w a b := by
        ext v
        simp only [mem_preimage, mem_singleton_iff, negInd, indicator_apply, Pi.one_apply]
        split_ifs with hv <;> simp [hv]
      rwa [he] at h
    have hsq : ∫ v, negInd g Z w a b v ^ 2 = volume.real (negSet g Z w a b) := by
      have h1 : (fun v => negInd g Z w a b v ^ 2) = (negSet g Z w a b).indicator 1 := by
        ext v
        simp only [negInd, indicator_apply, Pi.one_apply]
        split_ifs <;> simp
      rw [h1, integral_indicator₀ hnull]
      simp only [Pi.one_apply]
      rw [setIntegral_const, smul_eq_mul, mul_one]
    obtain ⟨S, hSm, hSvol, hS⟩ := hH _ hΦ lam hlam
    refine ⟨S, hSm, by rwa [hsq] at hSvol,
      fun x y hxS hyS hax hxy hyb hx hy hfx hfy => ?_⟩
    rcases resForm_log_sub_le hg hZ hw hwZ hax hxy hyb hx hy hfx hfy with h | ⟨-, hix, hiy, h⟩
    · linarith
    · rw [← measureReal_def] at h
      have h1 := (abs_le.1 (hS x hxS hix)).2
      have h2 := (abs_le.1 (hS y hyS hiy)).1
      linarith
  · refine ⟨∅, MeasurableSet.empty, by simp, fun x y _ _ hax hxy hyb hx hy hfx hfy => ?_⟩
    rcases resForm_log_sub_le hg hZ hw hwZ hax hxy hyb hx hy hfx hfy with h | ⟨hM', -⟩
    · linarith
    · exact absurd hM' hM

end LTSmallExp.Local
