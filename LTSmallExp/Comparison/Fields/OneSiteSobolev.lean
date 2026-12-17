import LTSmallExp.Comparison.Fields.OneSiteFields

/-!
# One site: Sobolev bounds of the fields (paper, lines 1245–1246)

Proof of (F2) stated in `Comparison/Fields/OneSite.lean`. On unit squares at distance at least
`5` from the centre the pointwise bounds (F1) apply. On the remaining squares the bound is
global:

* Young's inequality `‖K * φ‖_q ≤ ‖K‖_s ‖φ‖_p` for `1/s + 1/p = 1 + 1/q`
  (`lintegral_conv_rpow_le`), from the three-factor Hölder inequality;
* the kernels `K₀((Re k)|v|)` and `|k| K₁((Re k)|v|)` lie in `L^s` for `s < 2`, with
  `‖·‖_s^s ≲ 1 + 1/(2 − s)` (`lintegral_decayKernel_rpow_le`);
* the site density lies in `L^p`, `p = 1 + g`, by (B1) and scaling (`lintegral_dens_rpow_le`);
* the gradient of `u = G_k f` is controlled by difference quotients along the coordinate
  directions: `|u(y + he) − u(y)| ≤ ∫₀^h (|∇G_k| * |f|)(y + se) ds`, and Fatou's lemma with
  Jensen's inequality give `∫ |∇u|^q ≤ 2^q ∫ (|∇G_k| * |f|)^q`
  (`lintegral_fderiv_potC_rpow_le`).

With `q = 2 + g`, `p = 1 + g` and `s = (2 + 3g + g²)/(1 + 3g + g²)` one has `2 − s ≥ g/2`, so
the loss is `O(1/g)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 freeKernel rescale)
open OneSiteKernel OneSiteFields

namespace OneSiteSobolev

/-! ### Young's inequality -/

lemma mul_eq_young (a b : ℝ≥0∞) {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hsq : s ≤ q)
    (hpq : p ≤ q) :
    a * b = (a ^ s * b ^ p) ^ (1 / q) * (a ^ s) ^ (1 / s - 1 / q) *
      (b ^ p) ^ (1 / p - 1 / q) := by
  have hq : 0 < q := hs.trans_le hsq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have e1 : s * (1 / s - 1 / q) = 1 - s * (1 / q) := by rw [mul_sub, mul_one_div_cancel hs.ne']
  have e2 : p * (1 / p - 1 / q) = 1 - p * (1 / q) := by rw [mul_sub, mul_one_div_cancel hp.ne']
  have h1 : 0 ≤ s * (1 / q) := by positivity
  have h2 : 0 ≤ 1 - s * (1 / q) := by
    rw [sub_nonneg, mul_one_div, div_le_one hq]; exact hsq
  have h3 : 0 ≤ p * (1 / q) := by positivity
  have h4 : 0 ≤ 1 - p * (1 / q) := by
    rw [sub_nonneg, mul_one_div, div_le_one hq]; exact hpq
  have e3 : s * (1 / q) + (1 - s * (1 / q)) = 1 := by ring
  have e4 : p * (1 / q) + (1 - p * (1 / q)) = 1 := by ring
  rw [e1, e2]
  calc a * b = a ^ (s * (1 / q) + (1 - s * (1 / q))) *
        b ^ (p * (1 / q) + (1 - p * (1 / q))) := by
        rw [e3, e4, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ h1 h2, ENNReal.rpow_add_of_nonneg _ _ h3 h4]; ring

/-- Young's convolution inequality: if `∫ K^s ≤ A^s` and `∫ φ^p ≤ B^p`, where
`1/s + 1/p = 1 + 1/q` and `0 < s, p ≤ q`, then `∫ (∫ K(y − x) φ(x) dx)^q dy ≤ (A B)^q`. -/
theorem lintegral_conv_rpow_le {K φ : Plane → ℝ≥0∞} (hK : Measurable K) (hφ : Measurable φ)
    {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hsq : s ≤ q) (hpq : p ≤ q)
    (hspq : 1 / s + 1 / p = 1 + 1 / q) {A B : ℝ≥0∞} (hA : ∫⁻ v, K v ^ s ≤ A ^ s)
    (hB : ∫⁻ x, φ x ^ p ≤ B ^ p) :
    ∫⁻ y, (∫⁻ x, K (y - x) * φ x) ^ q ≤ (A * B) ^ q := by
  have hq : 0 < q := hs.trans_le hsq
  set IA := ∫⁻ v, K v ^ s with hIA
  set IB := ∫⁻ x, φ x ^ p with hIB
  have hspq' : s⁻¹ + p⁻¹ = 1 + q⁻¹ := by simpa only [one_div] using hspq
  have e0 : 0 ≤ 1 / q := by positivity
  have e1 : 0 ≤ 1 / s - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hs hsq)
  have e2 : 0 ≤ 1 / p - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hp hpq)
  have hm2 : Measurable fun z : Plane × Plane => K (z.1 - z.2) ^ s * φ z.2 ^ p :=
    ((hK.comp (measurable_fst.sub measurable_snd)).pow_const s).mul
      ((hφ.comp measurable_snd).pow_const p)
  have hpt : ∀ y, ∫⁻ x, K (y - x) * φ x ≤
      (∫⁻ x, K (y - x) ^ s * φ x ^ p) ^ (1 / q) * IA ^ (1 / s - 1 / q) *
        IB ^ (1 / p - 1 / q) := by
    intro y
    have hKy : Measurable fun x => K (y - x) := hK.comp (measurable_const.sub measurable_id)
    have h := ENNReal.lintegral_prod_norm_pow_le (μ := volume) (Finset.univ : Finset (Fin 3))
      (f := ![fun x => K (y - x) ^ s * φ x ^ p, fun x => K (y - x) ^ s, fun x => φ x ^ p])
      (p := ![1 / q, 1 / s - 1 / q, 1 / p - 1 / q])
      (by
        intro i _
        fin_cases i
        · exact ((hKy.pow_const s).mul (hφ.pow_const p)).aemeasurable
        · exact (hKy.pow_const s).aemeasurable
        · exact (hφ.pow_const p).aemeasurable)
      (by simp [Fin.sum_univ_three]; linarith [hspq'])
      (by
        intro i _
        fin_cases i
        · exact e0
        · exact e1
        · exact e2)
    simp only [Fin.prod_univ_three] at h
    have hshift : ∫⁻ x, K (y - x) ^ s = IA := lintegral_sub_left_eq_self (fun v => K v ^ s) y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hshift] at h
    calc ∫⁻ x, K (y - x) * φ x = ∫⁻ x, (K (y - x) ^ s * φ x ^ p) ^ (1 / q) *
          (K (y - x) ^ s) ^ (1 / s - 1 / q) * (φ x ^ p) ^ (1 / p - 1 / q) := by
          congr 1; funext x; exact mul_eq_young _ _ hs hp hsq hpq
      _ ≤ _ := h
  have hJ : ∫⁻ y, ∫⁻ x, K (y - x) ^ s * φ x ^ p = IA * IB := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have : ∀ x, ∫⁻ y, K (y - x) ^ s * φ x ^ p = IA * φ x ^ p := by
      intro x
      have hm : Measurable fun y => K (y - x) ^ s :=
        (hK.comp (measurable_id.sub measurable_const)).pow_const s
      rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self (fun v => K v ^ s) x]
    simp_rw [this]
    rw [lintegral_const_mul _ (hφ.pow_const p)]
  have hJm : Measurable fun y => ∫⁻ x, K (y - x) ^ s * φ x ^ p := hm2.lintegral_prod_right'
  have hqs : 0 ≤ q / s - 1 := by rw [sub_nonneg, le_div_iff₀ hs]; linarith
  have hqp : 0 ≤ q / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp]; linarith
  have hA' : IA * IA ^ (q / s - 1) = IA ^ (q / s) := by
    conv_rhs => rw [show q / s = 1 + (q / s - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hqs, ENNReal.rpow_one]
  have hB' : IB * IB ^ (q / p - 1) = IB ^ (q / p) := by
    conv_rhs => rw [show q / p = 1 + (q / p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hqp, ENNReal.rpow_one]
  have h0 : 1 / q * q = 1 := by field_simp
  have h1 : (1 / s - 1 / q) * q = q / s - 1 := by field_simp
  have h2 : (1 / p - 1 / q) * q = q / p - 1 := by field_simp
  calc ∫⁻ y, (∫⁻ x, K (y - x) * φ x) ^ q
      ≤ ∫⁻ y, (∫⁻ x, K (y - x) ^ s * φ x ^ p) * (IA ^ (q / s - 1) * IB ^ (q / p - 1)) := by
        refine lintegral_mono fun y => (ENNReal.rpow_le_rpow (hpt y) hq.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h0, h1, h2,
          ENNReal.rpow_one, mul_assoc]
    _ = (IA * IB) * (IA ^ (q / s - 1) * IB ^ (q / p - 1)) := by
        rw [lintegral_mul_const _ hJm, hJ]
    _ = IA ^ (q / s) * IB ^ (q / p) := by
        rw [← hA', ← hB']; ring
    _ ≤ (A ^ s) ^ (q / s) * (B ^ p) ^ (q / p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hA (div_nonneg hq.le hs.le))
          (ENNReal.rpow_le_rpow hB (div_nonneg hq.le hp.le))
    _ = (A * B) ^ q := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne',
          mul_div_cancel₀ _ hp.ne', ENNReal.mul_rpow_of_nonneg _ _ hq.le]

/-! ### `L^s` norms of the kernels -/

/-- A decaying kernel is in `L^s(ℝ²)` for `1 ≤ s < 2`. -/
theorem lintegral_decayKernel_rpow_le {κ : ℝ → ℝ} {a A s : ℝ} (hκ : DecayKernel κ a A)
    (ha : 0 < a) (hA : 0 ≤ A) (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∫⁻ v : Plane, ENNReal.ofReal (κ ‖v‖) ^ s ≤
      ENNReal.ofReal ((4 * A) ^ s * (2 * Real.pi / (s * a) ^ 2 + 2 * Real.pi / (2 - s))) := by
  have hs0 : 0 < s := by linarith
  have hpt : ∀ v : Plane, v ≠ 0 → ENNReal.ofReal (κ ‖v‖) ^ s ≤
      ENNReal.ofReal ((4 * A) ^ s) * (ENNReal.ofReal (Real.exp (-(s * a * ‖v - 0‖))) +
        (ball (0 : Plane) 1).indicator (fun v => ENNReal.ofReal (‖v - 0‖ ^ (-s))) v) := by
    intro v hv
    have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [ENNReal.ofReal_rpow_of_nonneg (hκ.nonneg _) hs0.le]
    by_cases h1 : ‖v‖ < 1
    · have hmem : v ∈ ball (0 : Plane) 1 := by simpa using h1
      rw [indicator_of_mem hmem]
      refine le_trans ?_ (mul_le_mul' le_rfl le_add_self)
      rw [← ENNReal.ofReal_mul (by positivity), sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : κ ‖v‖ ≤ 4 * A * ‖v‖⁻¹ := by
        have h := hκ.le_exp ‖v‖ hr
        have he : Real.exp (-(a * ‖v‖)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hi : 1 ≤ ‖v‖⁻¹ := (one_le_inv₀ hr).2 h1.le
        have h1' : 1 + 1 / ‖v‖ ≤ 2 * ‖v‖⁻¹ := by rw [one_div]; linarith
        calc κ ‖v‖ ≤ A * Real.exp (-(a * ‖v‖)) * (1 + 1 / ‖v‖) := h
          _ ≤ A * 1 * (2 * ‖v‖⁻¹) := by gcongr
          _ ≤ 4 * A * ‖v‖⁻¹ := by nlinarith
      calc κ ‖v‖ ^ s ≤ (4 * A * ‖v‖⁻¹) ^ s := Real.rpow_le_rpow (hκ.nonneg _) hk hs0.le
        _ = (4 * A) ^ s * ‖v‖ ^ (-s) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr.le,
            Real.rpow_neg hr.le]
    · have hmem : v ∉ ball (0 : Plane) 1 := by simpa using h1
      rw [indicator_of_notMem hmem, add_zero, ← ENNReal.ofReal_mul (by positivity), sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      replace h1 : 1 ≤ ‖v‖ := not_lt.1 h1
      have hk : κ ‖v‖ ≤ 4 * A * Real.exp (-(a * ‖v‖)) := by
        have h := hκ.le_exp ‖v‖ hr
        have h1' : 1 + 1 / ‖v‖ ≤ 2 := by
          have : 1 / ‖v‖ ≤ 1 := by rw [div_le_one hr]; exact h1
          linarith
        have he := Real.exp_pos (-(a * ‖v‖))
        calc κ ‖v‖ ≤ A * Real.exp (-(a * ‖v‖)) * (1 + 1 / ‖v‖) := h
          _ ≤ A * Real.exp (-(a * ‖v‖)) * 2 := by gcongr
          _ ≤ 4 * A * Real.exp (-(a * ‖v‖)) := by nlinarith
      calc κ ‖v‖ ^ s ≤ (4 * A * Real.exp (-(a * ‖v‖))) ^ s :=
            Real.rpow_le_rpow (hκ.nonneg _) hk hs0.le
        _ = (4 * A) ^ s * Real.exp (-(s * a * ‖v‖)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
          congr 2; ring
  have h0 : ∀ᵐ v : Plane, v ∉ ({0} : Set Plane) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Plane))
  have hm1 : Measurable fun v : Plane => ENNReal.ofReal (Real.exp (-(s * a * ‖v - 0‖))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_id.sub measurable_const).norm.const_mul _).neg)
  calc ∫⁻ v : Plane, ENNReal.ofReal (κ ‖v‖) ^ s
      ≤ ∫⁻ v, ENNReal.ofReal ((4 * A) ^ s) *
          (ENNReal.ofReal (Real.exp (-(s * a * ‖v - 0‖))) +
            (ball (0 : Plane) 1).indicator (fun v => ENNReal.ofReal (‖v - 0‖ ^ (-s))) v) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0] with v hv
        exact hpt v (by simpa using hv)
    _ = ENNReal.ofReal ((4 * A) ^ s) * (ENNReal.ofReal (2 * Real.pi / (s * a) ^ 2) +
          ENNReal.ofReal (2 * Real.pi / (2 - s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
          LTFixedRank.lintegral_exp_neg_norm (by positivity) 0, lintegral_ball_rpow hs2 0]
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (by positivity) (by linarith)),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The exponent `s = (2 + 3g + g²)/(1 + 3g + g²)` with `1/s + 1/(1 + g) = 1 + 1/(2 + g)`. -/
def sExp (g : ℝ) : ℝ := (2 + 3 * g + g ^ 2) / (1 + 3 * g + g ^ 2)

lemma sExp_ge_one {g : ℝ} (hg : 0 ≤ g) : 1 ≤ sExp g := by
  rw [sExp, le_div_iff₀ (by positivity)]; linarith

lemma sExp_lt_two {g : ℝ} (hg : 0 < g) : sExp g < 2 := by
  rw [sExp, div_lt_iff₀ (by positivity)]; nlinarith

lemma two_sub_sExp {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : g / 2 ≤ 2 - sExp g := by
  have hd : 0 < 1 + 3 * g + g ^ 2 := by positivity
  have e : 2 - sExp g = (3 * g + g ^ 2) / (1 + 3 * g + g ^ 2) := by
    rw [sExp]; field_simp; ring
  rw [e, le_div_iff₀ hd]; nlinarith

lemma inv_sExp_add {g : ℝ} (hg : 0 ≤ g) : 1 / sExp g + 1 / (1 + g) = 1 + 1 / (2 + g) := by
  have h1 : (0 : ℝ) < 1 + g := by linarith
  have h2 : (0 : ℝ) < 2 + g := by linarith
  have h3 : (0 : ℝ) < 2 + 3 * g + g ^ 2 := by positivity
  rw [sExp, one_div_div]
  field_simp
  ring

/-- For `Re k ≥ 1/9`, a kernel with constant `A ≤ 80` has `∫ κ^s ≤ (2·10⁵/g)^s`, `s = sExp g`. -/
lemma lintegral_kernel_sExp_le {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 1 / 9 ≤ a)
    (hA0 : 0 ≤ A) (hA : A ≤ 80) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    ∫⁻ v : Plane, ENNReal.ofReal (κ ‖v‖) ^ sExp g ≤
      ENNReal.ofReal (2 * 10 ^ 5 / g) ^ sExp g := by
  have hs1 := sExp_ge_one hg.le
  have hs2 := sExp_lt_two hg
  have hgs := two_sub_sExp hg hg1
  set s := sExp g with hs
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h2s : 0 < 2 - s := by linarith
  refine (lintegral_decayKernel_rpow_le hκ ha0 hA0 hs1 hs2).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0]
  refine ENNReal.ofReal_le_ofReal ?_
  set Yv := 2 * Real.pi / (s * a) ^ 2 + 2 * Real.pi / (2 - s) with hYv
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have hY1 : 1 ≤ Yv := by
    have h1 : 0 ≤ 2 * Real.pi / (s * a) ^ 2 := by positivity
    have h2 : 1 ≤ 2 * Real.pi / (2 - s) := by
      rw [le_div_iff₀ h2s]; nlinarith
    linarith
  have hsa : 1 / 9 ≤ s * a := by nlinarith
  have hT1 : 2 * Real.pi / (s * a) ^ 2 ≤ 2 * Real.pi * 81 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 81 * (s * a) ^ 2 := by nlinarith
    nlinarith
  have hT2 : 2 * Real.pi / (2 - s) ≤ 4 * Real.pi / g := by
    rw [div_le_div_iff₀ h2s hg]; nlinarith
  have hYg : Yv ≤ 600 / g := by
    have h3 : 2 * Real.pi * 81 ≤ 2 * Real.pi * 81 / g := by
      rw [le_div_iff₀ hg]; nlinarith
    have h4 : 2 * Real.pi * 81 / g + 4 * Real.pi / g = 166 * Real.pi / g := by ring
    have h5 : 166 * Real.pi / g ≤ 600 / g := by
      apply div_le_div_of_nonneg_right _ hg.le; linarith
    linarith
  have hY0 : 0 ≤ Yv := by linarith
  calc (4 * A) ^ s * Yv ≤ (4 * A) ^ s * Yv ^ s := by
        gcongr; exact Real.self_le_rpow_of_one_le hY1 hs1
    _ = (4 * A * Yv) ^ s := (Real.mul_rpow (by positivity) hY0).symm
    _ ≤ (2 * 10 ^ 5 / g) ^ s := by
        refine Real.rpow_le_rpow (by positivity) ?_ hs0
        calc 4 * A * Yv ≤ 4 * 80 * (600 / g) := by gcongr
          _ = 192000 / g := by ring
          _ ≤ 2 * 10 ^ 5 / g := div_le_div_of_nonneg_right (by norm_num) hg.le

/-! ### Scaling of the site density -/

lemma lintegral_comp_smul (G : Plane → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ X, G (r • X) = ENNReal.ofReal |(r ^ 2)⁻¹| * ∫⁻ X, G X := by
  have e := lintegral_map_equiv G (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
    (μ := (volume : Measure Plane))
  have hmap : Measure.map (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
      (volume : Measure Plane) = ENNReal.ofReal |(r ^ 2)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure Plane) hr
    simpa [finrank_euclideanSpace] using this
  rw [hmap, lintegral_smul_measure] at e
  simpa using e.symm

/-- Change of variables `∫ F(x + y/t) dy = t² ∫ F`. -/
lemma lintegral_comp_native (F : Plane → ℝ≥0∞) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∫⁻ y, F (x + t⁻¹ • y) = ENNReal.ofReal (t ^ 2) * ∫⁻ w, F w := by
  rw [lintegral_comp_smul (fun Y => F (x + Y)) (inv_ne_zero ht.ne'),
    lintegral_add_left_eq_self (fun Y => F Y) x]
  congr 2
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- If the rescaled density has `L^p` norm at most `M`, then `∫ (dens Y)^p ≤ t^{2p−2} M^p`. -/
lemma lintegral_dens_rpow_le {t p M : ℝ} (ht : 0 < t) (hp : 1 ≤ p) (x : Plane)
    {Y : Plane → ℝ} (hYm : Measurable Y) (hY : ∀ y, 0 ≤ dens Y y) (hM : 0 ≤ M)
    (hB : eLpNorm (dens (rescale t x Y)) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M) :
    ∫⁻ y, ENNReal.ofReal (dens Y y) ^ p ≤ ENNReal.ofReal (t ^ (2 * p - 2) * M ^ p) := by
  have hp0 : 0 < p := by linarith
  have hdr : ∀ y, dens (rescale t x Y) y = t⁻¹ ^ 2 * dens Y (x + t⁻¹ • y) := by
    intro y; simp only [dens, mass_rescale ht, rescale]; ring
  have hm : AEStronglyMeasurable (dens (rescale t x Y)) volume := by
    have : dens (rescale t x Y) = fun y => t⁻¹ ^ 2 * dens Y (x + t⁻¹ • y) := funext hdr
    rw [this]
    exact (measurable_const.mul ((OneSiteGaps.measurable_dens hYm).comp
      (measurable_const.add (measurable_const_smul _)))).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le] at hB
  have hB' : ∫⁻ y, ‖dens (rescale t x Y) y‖ₑ ^ p ≤ ENNReal.ofReal (M ^ p) := by
    have h := ENNReal.rpow_le_rpow hB hp0.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hM hp0.le] at h
  have hpt : ∀ y, ‖dens (rescale t x Y) y‖ₑ ^ p =
      ENNReal.ofReal ((t⁻¹ ^ 2) ^ p) *
        (fun w => ENNReal.ofReal (dens Y w) ^ p) (x + t⁻¹ • y) := by
    intro y
    rw [hdr, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by positivity) (hY _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_native (fun w => ENNReal.ofReal (dens Y w) ^ p) ht x, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)] at hB'
  have e1 : (t⁻¹ ^ 2) ^ p * t ^ 2 = (t ^ (2 * p - 2))⁻¹ := by
    have h1 : (t⁻¹ ^ 2) ^ p = t ^ (-(2 * p)) := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_two, ← Real.rpow_mul ht.le,
        Real.rpow_neg ht.le]
    rw [h1, ← Real.rpow_two, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]
    congr 1; ring
  rw [e1] at hB'
  have htp : 0 < t ^ (2 * p - 2) := Real.rpow_pos_of_pos ht _
  calc ∫⁻ y, ENNReal.ofReal (dens Y y) ^ p
      = ENNReal.ofReal (t ^ (2 * p - 2)) * (ENNReal.ofReal ((t ^ (2 * p - 2))⁻¹) *
          ∫⁻ y, ENNReal.ofReal (dens Y y) ^ p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul htp.le, mul_inv_cancel₀ htp.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (2 * p - 2)) * ENNReal.ofReal (M ^ p) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul htp.le]

/-! ### Unit squares and integrals -/

lemma unitSquare_eq (n : Fin 2 → ℤ) :
    unitSquare n = WithLp.ofLp ⁻¹' (Set.pi univ fun a => Ico (n a : ℝ) (n a + 1)) := by
  ext y; simp [unitSquare, Set.mem_pi]

lemma volume_unitSquare (n : Fin 2 → ℤ) : volume (unitSquare n) = 1 := by
  rw [unitSquare_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun a => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

lemma integral_le_of_lintegral_le {μ : Measure Plane} {F : Plane → ℝ} (hF : ∀ y, 0 ≤ F y)
    {R : ℝ} (hR : 0 ≤ R) (h : ∫⁻ y, ENNReal.ofReal (F y) ∂μ ≤ ENNReal.ofReal R) :
    ∫ y, F y ∂μ ≤ R := by
  by_cases hm : AEStronglyMeasurable F μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF) hm]
    exact ENNReal.toReal_le_of_le_ofReal hR h
  · rw [integral_non_aestronglyMeasurable hm]; exact hR

/-! ### Gradients through difference quotients -/

lemma norm_clm_le_basis (L : Plane →L[ℝ] ℂ) :
    ‖L‖ ≤ ‖L (EuclideanSpace.single 0 1)‖ + ‖L (EuclideanSpace.single 1 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  have hL0 := norm_nonneg (L (EuclideanSpace.single 0 1))
  have hL1 := norm_nonneg (L (EuclideanSpace.single 1 1))
  calc ‖L v‖ = ‖v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1)‖ := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
    _ ≤ |v 0| * ‖L (EuclideanSpace.single 0 1)‖ + |v 1| * ‖L (EuclideanSpace.single 1 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖L (EuclideanSpace.single 0 1)‖ + ‖v‖ * ‖L (EuclideanSpace.single 1 1)‖ := by
        gcongr
    _ = _ := by ring

lemma enorm_clm_le_basis (L : Plane →L[ℝ] ℂ) :
    ‖L‖ₑ ≤ ‖L (EuclideanSpace.single 0 1)‖ₑ + ‖L (EuclideanSpace.single 1 1)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_clm_le_basis L)

/-- At a point of differentiability, `|∇u(y) e|^q ≤ liminf G_n^q` whenever
`(n + 1) |u(y + e/(n + 1)) − u(y)| ≤ G_n`. -/
lemma enorm_fderiv_apply_rpow_le {u : Plane → ℂ} {y : Plane} (hd : DifferentiableAt ℝ u y)
    (e : Plane) {q : ℝ} (hq : 0 < q) {G : ℕ → ℝ≥0∞}
    (hG : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) * ‖u (y + ((n : ℝ) + 1)⁻¹ • e) - u y‖ₑ ≤ G n) :
    ‖fderiv ℝ u y e‖ₑ ^ q ≤ liminf (fun n => G n ^ q) atTop := by
  have hc : Tendsto (fun n : ℕ => ‖((n : ℝ) + 1)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h1 := hd.hasFDerivAt.lim e hc
  have h2 : Tendsto (fun n : ℕ => ‖((n : ℝ) + 1) • (u (y + ((n : ℝ) + 1)⁻¹ • e) - u y)‖ₑ ^ q)
      atTop (𝓝 (‖fderiv ℝ u y e‖ₑ ^ q)) :=
    ((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp h1
  rw [← h2.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
  exact ENNReal.rpow_le_rpow (hG n) hq.le

/-- Jensen and Tonelli: averaging translates along a segment does not increase `∫ F^q`. -/
lemma lintegral_avg_rpow_le {F : Plane → ℝ≥0∞} (hF : Measurable F) (e : Plane) {h q : ℝ}
    (hh : 0 < h) (hq : 1 ≤ q) :
    ∫⁻ y, (ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e)) ^ q ≤ ∫⁻ y, F y ^ q := by
  have hq0 : 0 < q := by linarith
  have hFm : Measurable fun z : Plane × ℝ => F (z.1 + z.2 • e) ^ q :=
    (hF.comp (measurable_fst.add (measurable_snd.smul_const e))).pow_const q
  have hvol : (volume : Measure ℝ) (Ioc 0 h) = ENNReal.ofReal h := by
    rw [Real.volume_Ioc, sub_zero]
  have hq1 : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one hq0).2 hq)
  have hpt : ∀ y, (ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e)) ^ q ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e) ^ q := by
    intro y
    have hFy : Measurable fun s : ℝ => F (y + s • e) :=
      hF.comp (measurable_const.add (measurable_id.smul_const e))
    have hH := ENNReal.lintegral_prod_norm_pow_le (μ := volume.restrict (Ioc 0 h))
      (Finset.univ : Finset (Fin 2)) (f := ![fun s => F (y + s • e) ^ q, fun _ => 1])
      (p := ![1 / q, 1 - 1 / q])
      (by
        intro i _
        fin_cases i
        · exact (hFy.pow_const q).aemeasurable
        · exact aemeasurable_const)
      (by simp [Fin.sum_univ_two])
      (by
        intro i _
        fin_cases i
        · exact (by positivity : (0 : ℝ) ≤ 1 / q)
        · exact hq1)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ENNReal.one_rpow, mul_one, lintegral_one,
      Measure.restrict_apply_univ, hvol] at hH
    have hsimp : ∀ s : ℝ, (F (y + s • e) ^ q) ^ (1 / q) = F (y + s • e) := fun s => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hsimp] at hH
    set J := ∫⁻ s in Ioc 0 h, F (y + s • e) ^ q with hJ
    have e1 : (h⁻¹) ^ q * h ^ ((1 - 1 / q) * q) = h⁻¹ := by
      rw [Real.inv_rpow hh.le, show (1 - 1 / q) * q = q - 1 by field_simp,
        Real.rpow_sub_one hh.ne']
      have : 0 < h ^ q := Real.rpow_pos_of_pos hh q
      field_simp
    calc (ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e)) ^ q
        ≤ (ENNReal.ofReal h⁻¹ * (J ^ (1 / q) * ENNReal.ofReal h ^ (1 - 1 / q))) ^ q := by
          gcongr
      _ = ENNReal.ofReal ((h⁻¹) ^ q * h ^ ((1 - 1 / q) * q)) * J := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
            ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
            ENNReal.ofReal_rpow_of_nonneg hh.le (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
      _ = ENNReal.ofReal h⁻¹ * J := by rw [e1]
  calc ∫⁻ y, (ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e)) ^ q
      ≤ ∫⁻ y, ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (y + s • e) ^ q := lintegral_mono hpt
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, ∫⁻ y, F (y + s • e) ^ q := by
        rw [lintegral_const_mul _ hFm.lintegral_prod_right',
          lintegral_lintegral_swap hFm.aemeasurable]
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, ∫⁻ y, F y ^ q := by
        congr 1
        exact lintegral_congr fun s => lintegral_add_right_eq_self (fun y => F y ^ q) (s • e)
    _ = ∫⁻ y, F y ^ q := by
        rw [setLIntegral_const, hvol, ← mul_assoc, mul_comm (ENNReal.ofReal h⁻¹),
          mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le), inv_mul_cancel₀ hh.ne',
          ENNReal.ofReal_one, mul_one]

/-- For `u = G_k f` with `∫ K₀((Re k)|w − x'|) |f(x')| dx' < ∞` for every `w` and `q ≥ 1`,
`∫ |∇u|^q ≤ 2^q ∫ (∫ kerD_k(y − x') |f(x')| dx')^q dy`. -/
theorem lintegral_fderiv_potC_rpow_le {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ}
    (hf : Measurable f) (hfin : ∀ w, ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ y, ‖fderiv ℝ (potC k f) y‖ₑ ^ q ≤
      2 ^ q * ∫⁻ y, (∫⁻ x', ENNReal.ofReal (kerD k (y - x')) * ‖f x'‖ₑ) ^ q := by
  have hq0 : 0 < q := by linarith
  set F : Plane → ℝ≥0∞ := fun w => ∫⁻ x', ENNReal.ofReal (kerD k (w - x')) * ‖f x'‖ₑ with hF
  have hFm : Measurable F := by
    have : Measurable fun z : Plane × Plane =>
        ENNReal.ofReal (kerD k (z.1 - z.2)) * ‖f z.2‖ₑ :=
      (ENNReal.measurable_ofReal.comp ((measurable_kerD k).comp
        (measurable_fst.sub measurable_snd))).mul (hf.comp measurable_snd).eNorm
    exact this.lintegral_prod_right'
  have hen : ∀ i : Fin 2, ‖(EuclideanSpace.single i (1 : ℝ) : Plane)‖ ≤ 1 := fun i => by
    simp
  set G : Fin 2 → ℕ → Plane → ℝ≥0∞ := fun i n y =>
    ENNReal.ofReal ((n : ℝ) + 1) *
      ∫⁻ s in Ioc 0 ((n : ℝ) + 1)⁻¹, F (y + s • EuclideanSpace.single i (1 : ℝ)) with hG
  have hGm : ∀ i n, Measurable (G i n) := fun i n => by
    have : Measurable fun z : Plane × ℝ => F (z.1 + z.2 • EuclideanSpace.single i (1 : ℝ)) :=
      hFm.comp (measurable_fst.add (measurable_snd.smul_const _))
    exact measurable_const.mul this.lintegral_prod_right'
  have hGq : ∀ i n, ∫⁻ y, G i n y ^ q ≤ ∫⁻ y, F y ^ q := fun i n => by
    have h := lintegral_avg_rpow_le hFm (EuclideanSpace.single i (1 : ℝ))
      (h := ((n : ℝ) + 1)⁻¹) (by positivity) hq
    simpa only [inv_inv] using h
  have hdiff : ∀ (i : Fin 2) (n : ℕ) (y : Plane), ENNReal.ofReal ((n : ℝ) + 1) *
      ‖potC k f (y + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i (1 : ℝ)) - potC k f y‖ₑ ≤
        G i n y := by
    intro i n y
    refine mul_le_mul' le_rfl ?_
    have h1 := integrable_greenC_mul hf (hfin y)
    have h2 := integrable_greenC_mul hf
      (hfin (y + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i (1 : ℝ)))
    exact enorm_potC_sub_le hk hf y _ (hen i) (by positivity) h1 h2
  have hpt : ∀ y, ‖fderiv ℝ (potC k f) y‖ₑ ^ q ≤
      2 ^ (q - 1) * (liminf (fun n => G 0 n y ^ q) atTop +
        liminf (fun n => G 1 n y ^ q) atTop) := by
    intro y
    by_cases hd : DifferentiableAt ℝ (potC k f) y
    · calc ‖fderiv ℝ (potC k f) y‖ₑ ^ q
          ≤ (‖fderiv ℝ (potC k f) y (EuclideanSpace.single 0 1)‖ₑ +
              ‖fderiv ℝ (potC k f) y (EuclideanSpace.single 1 1)‖ₑ) ^ q :=
            ENNReal.rpow_le_rpow (enorm_clm_le_basis _) hq0.le
        _ ≤ 2 ^ (q - 1) * (‖fderiv ℝ (potC k f) y (EuclideanSpace.single 0 1)‖ₑ ^ q +
              ‖fderiv ℝ (potC k f) y (EuclideanSpace.single 1 1)‖ₑ ^ q) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
        _ ≤ _ := by
            gcongr
            · exact enorm_fderiv_apply_rpow_le hd _ hq0 (fun n => hdiff 0 n y)
            · exact enorm_fderiv_apply_rpow_le hd _ hq0 (fun n => hdiff 1 n y)
    · rw [fderiv_zero_of_not_differentiableAt hd, ← ofReal_norm, norm_zero,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
      exact zero_le
  have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have h22 : (2 : ℝ≥0∞) ^ (q - 1) * 2 = 2 ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  calc ∫⁻ y, ‖fderiv ℝ (potC k f) y‖ₑ ^ q
      ≤ ∫⁻ y, 2 ^ (q - 1) * (liminf (fun n => G 0 n y ^ q) atTop +
          liminf (fun n => G 1 n y ^ q) atTop) := lintegral_mono hpt
    _ = 2 ^ (q - 1) * ((∫⁻ y, liminf (fun n => G 0 n y ^ q) atTop) +
          ∫⁻ y, liminf (fun n => G 1 n y ^ q) atTop) := by
        rw [lintegral_const_mul' _ _ h2,
          lintegral_add_left (Measurable.liminf fun n => (hGm 0 n).pow_const q)]
    _ ≤ 2 ^ (q - 1) * (liminf (fun n => ∫⁻ y, G 0 n y ^ q) atTop +
          liminf (fun n => ∫⁻ y, G 1 n y ^ q) atTop) := by
        gcongr
        · exact lintegral_liminf_le fun n => (hGm 0 n).pow_const q
        · exact lintegral_liminf_le fun n => (hGm 1 n).pow_const q
    _ ≤ 2 ^ (q - 1) * ((∫⁻ y, F y ^ q) + ∫⁻ y, F y ^ q) := by
        gcongr
        · exact (liminf_le_liminf (Eventually.of_forall fun n => hGq 0 n)).trans
            (liminf_const _).le
        · exact (liminf_le_liminf (Eventually.of_forall fun n => hGq 1 n)).trans
            (liminf_const _).le
    _ = 2 ^ q * ∫⁻ y, F y ^ q := by rw [← two_mul, ← mul_assoc, h22]

/-! ### (F2) -/

/-- Global bound: for `u = G_k f` with `1/9 ≤ Re k`, `|k| ≤ 8` and `∫ |f|^{1+g} ≤ D₀^{1+g}`,
`∫ (|u|^{2+g} + |∇u|^{2+g}) ≤ (6·10⁵ D₀/g)^{2+g}` for `0 < g ≤ 1`. -/
theorem lintegral_sobolev_potC_le {k : ℂ} (hk9 : 1 / 9 ≤ k.re) (hk8 : ‖k‖ ≤ 8)
    {f : Plane → ℂ} (hf : Measurable f)
    (hfin : ∀ w, ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞)
    {g D₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hfp : ∫⁻ x, ‖f x‖ₑ ^ (1 + g) ≤ ENNReal.ofReal D₀ ^ (1 + g)) :
    ∫⁻ y, (‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g)) ≤
      ENNReal.ofReal (6 * 10 ^ 5 * D₀ / g) ^ (2 + g) := by
  set a := k.re with ha
  have ha0 : 0 < a := by linarith
  have hs1 := sExp_ge_one hg.le
  have hs2 := sExp_lt_two hg
  have hq1 : (1 : ℝ) ≤ 2 + g := by linarith
  have hq0 : (0 : ℝ) < 2 + g := by linarith
  have hspq := inv_sExp_add hg.le
  have hφm : Measurable fun x => ‖f x‖ₑ := hf.eNorm
  have ha1 : 1 / a ≤ 9 := by rw [div_le_iff₀ ha0]; linarith
  have hκ0 := decayKernel_K0 ha0
  have hκ1 := decayKernel_K1 ha0 (norm_nonneg k)
  have hA0 : 2 * (1 + 1 / a) ≤ 80 := by linarith
  have hA1 : ‖k‖ * (1 + 1 / a) ≤ 80 := by
    have h1 : 0 ≤ 1 + 1 / a := by positivity
    nlinarith [norm_nonneg k]
  have hK0s : ∫⁻ v : Plane, ENNReal.ofReal (ker0 k v) ^ sExp g ≤
      ENNReal.ofReal (2 * 10 ^ 5 / g) ^ sExp g :=
    lintegral_kernel_sExp_le hκ0 hk9 (by positivity) hA0 hg hg1
  have hK1s : ∫⁻ v : Plane, ENNReal.ofReal (kerD k v) ^ sExp g ≤
      ENNReal.ofReal (2 * 10 ^ 5 / g) ^ sExp g :=
    lintegral_kernel_sExp_le hκ1 hk9 (by positivity) hA1 hg hg1
  have hsq : sExp g ≤ 2 + g := by linarith
  have hpq : 1 + g ≤ 2 + g := by linarith
  have hY0 := lintegral_conv_rpow_le (K := fun v => ENNReal.ofReal (ker0 k v))
    (φ := fun x => ‖f x‖ₑ) (ENNReal.measurable_ofReal.comp (measurable_ker0 k)) hφm
    (by linarith) (by linarith) hsq hpq hspq hK0s hfp
  have hY1 := lintegral_conv_rpow_le (K := fun v => ENNReal.ofReal (kerD k v))
    (φ := fun x => ‖f x‖ₑ) (ENNReal.measurable_ofReal.comp (measurable_kerD k)) hφm
    (by linarith) (by linarith) hsq hpq hspq hK1s hfp
  set N := ENNReal.ofReal (2 * 10 ^ 5 / g) * ENNReal.ofReal D₀ with hN
  have hu : ∫⁻ y, ‖potC k f y‖ₑ ^ (2 + g) ≤ N ^ (2 + g) :=
    (lintegral_mono fun y => ENNReal.rpow_le_rpow (enorm_potC_le k f y) hq0.le).trans hY0
  have hdu : ∫⁻ y, ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g) ≤ 2 ^ (2 + g) * N ^ (2 + g) :=
    (lintegral_fderiv_potC_rpow_le ha0 hf hfin hq1).trans (mul_le_mul' le_rfl hY1)
  have hdm : Measurable fun y => ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g) :=
    ((measurable_fderiv ℝ (potC k f)).eNorm).pow_const _
  calc ∫⁻ y, (‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g))
      = (∫⁻ y, ‖potC k f y‖ₑ ^ (2 + g)) + ∫⁻ y, ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g) :=
        lintegral_add_right _ hdm
    _ ≤ N ^ (2 + g) + 2 ^ (2 + g) * N ^ (2 + g) := add_le_add hu hdu
    _ = (1 ^ (2 + g) + 2 ^ (2 + g)) * N ^ (2 + g) := by rw [ENNReal.one_rpow]; ring
    _ ≤ (1 + 2) ^ (2 + g) * N ^ (2 + g) := by
        gcongr; exact ENNReal.add_rpow_le_rpow_add _ _ hq1
    _ = ENNReal.ofReal (6 * 10 ^ 5 * D₀ / g) ^ (2 + g) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        congr 1
        rw [hN, show (1 + 2 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hg.le : (0 : ℝ) ≤ 2 * 10 ^ 5 / g),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring

/-- (F2) for a coordinate `ξ` bounded by `C`: on every unit square at distance `D` from the
centre, `∫ (|u|^{2+g} + |∇u|^{2+g}) ≤ (C' g^{-C'} L((Re k) D))^{2+g}`. -/
theorem field_sobolev_le_aux (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (β C : ℝ) (hβ : 0 < β)
    (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) →
      ∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2), ∀ n : Fin 2 → ℤ,
        ∫ y in unitSquare n,
            (‖potC (Complex.exp z) (fun y' => ξ z y' * dens (Cc + σ) y') y‖ ^ (2 + g) +
              ‖fderiv ℝ (potC (Complex.exp z) (fun y' => ξ z y' * dens (Cc + σ) y')) y‖ ^
                (2 + g)) ≤
          (C' * g ^ (-C') *
            Lfun ((Complex.exp z).re * Metric.infDist x (unitSquare n))) ^ (2 + g) := by
  obtain ⟨CB, hCB, hB1⟩ := OneSiteBasic.eLpNorm_dens_bound
  set D₀ := C * Real.exp 2 * CB with hD₀
  have hD₀0 : 0 ≤ D₀ := by positivity
  have hL40 : 0 < Lfun 40 := Lfun_pos (by norm_num)
  set C' := max 1 (max (2 * 10 ^ 9 * C) (6 * 10 ^ 5 * D₀ / Lfun 40)) with hC'
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have hC'0 : 0 < C' := by linarith
  have hC'far : 2 * 10 ^ 9 * C ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC'near : 6 * 10 ^ 5 * D₀ / Lfun 40 ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', hC'0, fun ν hν hν2 => ?_⟩
  filter_upwards [field_le_far_aux ρ hρ hρ1 β C hβ hC ν hν hν2, hB1 β hβ ν hν hν2,
    Ioc_mem_nhdsGT zero_lt_one] with g hfar hB ⟨hg, hg1⟩
  intro t x Cc σ H hlogt ξ hξm hbound z hz n
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hz2 : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 2) :=
    ball_subset_ball (by linarith) hz
  have hzρ : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ :=
    ball_subset_ball (by linarith) hz
  obtain ⟨ha9, hk8⟩ := momentum_bounds H hp hlogt hz2
  have ht := H.t_pos
  have ht1 : t ≤ Real.exp 1 := by
    calc t = Real.exp (Real.log t) := (Real.exp_log ht).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (abs_le.1 hlogt).2
  set k := Complex.exp z with hk
  set a := k.re with ha
  have ha0 : 0 < a := by linarith
  have ha8 : a ≤ 8 := (Complex.re_le_norm k).trans hk8
  set f : Plane → ℂ := fun y' => ξ z y' * dens (Cc + σ) y' with hf
  have hdm : Measurable (dens (Cc + σ)) :=
    OneSiteGaps.measurable_dens (H.core_meas.add H.tail_meas)
  have hfm : Measurable f := (hξm z).mul (Complex.measurable_ofReal.comp hdm)
  have hξz : ∀ y', ‖ξ z y'‖ ≤ C := hbound z hzρ
  have hd0 : ∀ y, 0 ≤ dens (Cc + σ) y := dens_nonneg H hν2 hg
  have hnf : ∀ y, ‖f y‖ ≤ C * dens (Cc + σ) y := fun y => by
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 y)]
    exact mul_le_mul_of_nonneg_right (hξz y) (hd0 y)
  set Q := unitSquare n with hQ
  set D := Metric.infDist x Q with hD
  have hD0 : 0 ≤ D := infDist_nonneg
  have hgC : 1 ≤ g ^ (-C') := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hLD0 : 0 ≤ Lfun (a * D) := Lfun_nonneg _
  have hR0 : 0 ≤ C' * g ^ (-C') * Lfun (a * D) := by positivity
  have hq0 : (0 : ℝ) ≤ 2 + g := by linarith
  refine integral_le_of_lintegral_le (fun y => by positivity) (Real.rpow_nonneg hR0 _) ?_
  have hint : ∀ y, ENNReal.ofReal (‖potC k f y‖ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ ^ (2 + g)) =
      ‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g) := by
    intro y
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0, ofReal_norm, ofReal_norm]
  simp_rw [hint]
  rw [← ENNReal.ofReal_rpow_of_nonneg hR0 hq0]
  by_cases hfarD : 5 ≤ D
  · set M := 10 ^ 9 * C * Lfun (a * D) with hM
    have hM0 : 0 ≤ M := by positivity
    have hpt : ∀ y ∈ Q, ‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g) ≤
        2 * ENNReal.ofReal M ^ (2 + g) := by
      intro y hy
      have hDy : D ≤ dist y x := by rw [dist_comm]; exact infDist_le_dist_of_mem hy
      obtain ⟨h1, h2⟩ := hfar t x Cc σ H hlogt ξ hξm hbound z hz y (by linarith)
      have hLy : Lfun (a * dist y x) ≤ Lfun (a * D) :=
        Lfun_anti (mul_nonneg ha0.le hD0) (mul_le_mul_of_nonneg_left hDy ha0.le)
      have hCL : 10 ^ 9 * C * Lfun (a * dist y x) ≤ M := by rw [hM]; gcongr
      have h1' : ‖potC k f y‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1.trans hCL)
      have h2' : ‖fderiv ℝ (potC k f) y‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h2.trans hCL)
      rw [two_mul]
      gcongr
    calc ∫⁻ y in Q, (‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g))
        ≤ ∫⁻ y in Q, 2 * ENNReal.ofReal M ^ (2 + g) := setLIntegral_mono measurable_const hpt
      _ = 2 * ENNReal.ofReal M ^ (2 + g) := by
          rw [setLIntegral_const, hQ, volume_unitSquare, mul_one]
      _ ≤ ENNReal.ofReal (C' * g ^ (-C') * Lfun (a * D)) ^ (2 + g) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hM0 hq0, ENNReal.ofReal_rpow_of_nonneg hR0 hq0,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2q : (2 : ℝ) ≤ 2 ^ (2 + g) := by
            calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ 2 ^ (2 + g) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hX : 2 * M ≤ C' * g ^ (-C') * Lfun (a * D) := by
            have hC'g : C' ≤ C' * g ^ (-C') := le_mul_of_one_le_right hC'0.le hgC
            rw [hM]
            nlinarith
          have hMq : 0 ≤ M ^ (2 + g) := Real.rpow_nonneg hM0 _
          calc 2 * M ^ (2 + g) ≤ 2 ^ (2 + g) * M ^ (2 + g) := by gcongr
            _ = (2 * M) ^ (2 + g) := (Real.mul_rpow (by norm_num) hM0).symm
            _ ≤ (C' * g ^ (-C') * Lfun (a * D)) ^ (2 + g) :=
                Real.rpow_le_rpow (by positivity) hX hq0
  · have hD5 : D < 5 := not_le.1 hfarD
    have hr1 : (1 : ℝ) < 1 + g := by linarith
    have hp0 : (0 : ℝ) < 1 + g := by linarith
    have hfin : ∀ w, ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞ := by
      intro w
      have hs : MemLp (fun x' => C * dens (Cc + σ) x') (ENNReal.ofReal (1 + g)) :=
        (memLp_dens H hg).const_mul C
      have htm : AEStronglyMeasurable (fun x' => ‖f x'‖) volume :=
        hfm.norm.aestronglyMeasurable
      have hts : ∀ x', |‖f x'‖| ≤ |C * dens (Cc + σ) x'| := fun x' => by
        rw [abs_norm, abs_of_nonneg (mul_nonneg hC.le (hd0 x'))]; exact hnf x'
      have hI := integrable_freeKernel_mul_of_abs_le (k := a) ha0 hr1 hs htm hts w
      refine lt_of_le_of_lt (le_of_eq ?_) hI.hasFiniteIntegral
      refine lintegral_congr fun x' => ?_
      have h1 : ‖freeKernel a (w - x') * ‖f x'‖‖ₑ =
          ENNReal.ofReal (freeKernel a (w - x')) * ‖f x'‖ₑ := by
        rw [← ofReal_norm (freeKernel a (w - x') * ‖f x'‖), Real.norm_of_nonneg
          (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (norm_nonneg _)),
          ENNReal.ofReal_mul (LTFixedRank.freeKernel_nonneg _ _), ofReal_norm]
      exact h1.symm
    have hfp : ∫⁻ x', ‖f x'‖ₑ ^ (1 + g) ≤ ENNReal.ofReal D₀ ^ (1 + g) := by
      have hdl := lintegral_dens_rpow_le ht (p := 1 + g) (by linarith) x (Y := Cc + σ)
        (H.core_meas.add H.tail_meas) hd0 hCB.le (hB t x Cc σ H).1
      have ht2 : t ^ (2 * (1 + g) - 2) ≤ Real.exp 2 ^ (1 + g) := by
        calc t ^ (2 * (1 + g) - 2) ≤ Real.exp 1 ^ (2 * (1 + g) - 2) :=
              Real.rpow_le_rpow ht.le ht1 (by linarith)
          _ = Real.exp (2 * (1 + g) - 2) := by rw [← Real.exp_mul, one_mul]
          _ ≤ Real.exp (2 * (1 + g)) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp 2 ^ (1 + g) := by rw [← Real.exp_mul]
      calc ∫⁻ x', ‖f x'‖ₑ ^ (1 + g)
          ≤ ∫⁻ x', ENNReal.ofReal C ^ (1 + g) * ENNReal.ofReal (dens (Cc + σ) x') ^ (1 + g) := by
            refine lintegral_mono fun x' => ?_
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul hC.le,
              ← ofReal_norm]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hnf x')) hp0.le
        _ = ENNReal.ofReal C ^ (1 + g) *
              ∫⁻ x', ENNReal.ofReal (dens (Cc + σ) x') ^ (1 + g) := by
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        _ ≤ ENNReal.ofReal C ^ (1 + g) *
              ENNReal.ofReal (t ^ (2 * (1 + g) - 2) * CB ^ (1 + g)) := by gcongr
        _ ≤ ENNReal.ofReal D₀ ^ (1 + g) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hC.le hp0.le, ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hD₀0 hp0.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hD₀, Real.mul_rpow (by positivity) hCB.le, Real.mul_rpow hC.le (by positivity)]
            have hCp : 0 ≤ C ^ (1 + g) := by positivity
            have hCBp : 0 ≤ CB ^ (1 + g) := by positivity
            calc C ^ (1 + g) * (t ^ (2 * (1 + g) - 2) * CB ^ (1 + g))
                ≤ C ^ (1 + g) * (Real.exp 2 ^ (1 + g) * CB ^ (1 + g)) := by gcongr
              _ = C ^ (1 + g) * Real.exp 2 ^ (1 + g) * CB ^ (1 + g) := by ring
    have hnear := lintegral_sobolev_potC_le ha9 hk8 hfm hfin hg hg1 hfp
    calc ∫⁻ y in Q, (‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g))
        ≤ ∫⁻ y, (‖potC k f y‖ₑ ^ (2 + g) + ‖fderiv ℝ (potC k f) y‖ₑ ^ (2 + g)) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (6 * 10 ^ 5 * D₀ / g) ^ (2 + g) := hnear
      _ ≤ ENNReal.ofReal (C' * g ^ (-C') * Lfun (a * D)) ^ (2 + g) := by
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq0
          have hLD : Lfun 40 ≤ Lfun (a * D) :=
            Lfun_anti (mul_nonneg ha0.le hD0) (by nlinarith)
          have hginv : g⁻¹ ≤ g ^ (-C') := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
          have hg0 := hg.ne'
          have hL0 := hL40.ne'
          calc 6 * 10 ^ 5 * D₀ / g = 6 * 10 ^ 5 * D₀ / Lfun 40 * g⁻¹ * Lfun 40 := by
                field_simp
            _ ≤ C' * g ^ (-C') * Lfun (a * D) := by gcongr

end OneSiteSobolev

end LTSmallExp.Comparison
