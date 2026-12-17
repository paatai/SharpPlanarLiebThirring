import LTFixedRank.Analysis.Kernels
import LTFixedRank.Basic.Exponents
import LTFixedRank.Basic.Price
import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.FreeKernel

/-!
# The three-function Young inequality

For a group `G` with an invariant measure and exponents `a, b, c ≥ 1` with
`1/a + 1/b + 1/c = 2`,
`∬ f(x) g(x - y) h(y) ≤ ‖f‖_a ‖g‖_b ‖h‖_c` for nonnegative `f, g, h` (`lintegral_mul_sub_le`).
The proof writes the integrand as a product of three factors and applies Hölder's inequality on
`G × G`.

Consequence (`norm_kernelOp_conv_le`): on `ℝ²`, the integral operator with kernel
`√Y(x) G(x - y) √Y(y)` has norm at most `‖G‖_Q ‖Y‖_p`, `p = 1 + γ`, `Q = p / γ`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank

section Young

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
  [μ.IsNegInvariant]

/-- **Three-function Young inequality**: for `a, b, c ≥ 1` with `1/a + 1/b + 1/c = 2`,
`∬ f(x) g(x - y) h(y) ≤ ‖f‖_a ‖g‖_b ‖h‖_c`. -/
theorem lintegral_mul_sub_le {f g h : G → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : Measurable g)
    (hh : AEMeasurable h μ) {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (habc : 1 / a + 1 / b + 1 / c = 2) :
    ∫⁻ x, ∫⁻ y, f x * g (x - y) * h y ∂μ ∂μ ≤
      (∫⁻ x, f x ^ a ∂μ) ^ (1 / a) * (∫⁻ x, g x ^ b ∂μ) ^ (1 / b) *
        (∫⁻ x, h x ^ c ∂μ) ^ (1 / c) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have habc' : a⁻¹ + b⁻¹ + c⁻¹ = 2 := by simpa only [one_div] using habc
  have hia : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hib : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hic : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  set θ : Fin 3 → ℝ := ![1 - c⁻¹, 1 - a⁻¹, 1 - b⁻¹] with hθ
  set F : Fin 3 → G × G → ℝ≥0∞ := ![fun z ↦ f z.1 ^ a * g (z.1 - z.2) ^ b,
    fun z ↦ g (z.1 - z.2) ^ b * h z.2 ^ c, fun z ↦ f z.1 ^ a * h z.2 ^ c] with hF
  have hgs : Measurable fun z : G × G ↦ g (z.1 - z.2) := hg.comp measurable_sub
  have hFm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (F i) (μ.prod μ) := by
    intro i _
    fin_cases i
    · exact (hf.comp_fst.pow_const a).mul (hgs.aemeasurable.pow_const b)
    · exact (hgs.aemeasurable.pow_const b).mul (hh.comp_snd.pow_const c)
    · exact (hf.comp_fst.pow_const a).mul (hh.comp_snd.pow_const c)
  have hθsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), θ i = 1 := by
    simp only [θ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hθnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ θ i := by
    intro i _; fin_cases i <;> simp [θ] <;> linarith
  have hH := ENNReal.lintegral_prod_norm_pow_le Finset.univ hFm hθsum hθnn
  simp only [Fin.prod_univ_three] at hH
  have exp_eq : ∀ {s t u : ℝ}, 0 < s → 1 - t + (1 - u) = s⁻¹ → s * (1 - t) + s * (1 - u) = 1 :=
    fun hs h ↦ by rw [← mul_add, h, mul_inv_cancel₀ hs.ne']
  have comb : ∀ (v : ℝ≥0∞) {s t u : ℝ}, 0 < s → t ≤ 1 → u ≤ 1 → 1 - t + (1 - u) = s⁻¹ →
      v ^ (s * (1 - t)) * v ^ (s * (1 - u)) = v := by
    intro v s t u hs ht hu h
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hs.le (by linarith))
      (mul_nonneg hs.le (by linarith)), exp_eq hs h, ENNReal.rpow_one]
  -- the integrand is the product of the three factors
  have hpt : ∀ z : G × G, f z.1 * g (z.1 - z.2) * h z.2 =
      F 0 z ^ θ 0 * F 1 z ^ θ 1 * F 2 z ^ θ 2 := by
    intro z
    simp only [F, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    simp only [← ENNReal.rpow_mul]
    have hu := comb (f z.1) ha0 hic hib (by linarith)
    have hv := comb (g (z.1 - z.2)) hb0 hic hia (by linarith)
    have hw := comb (h z.2) hc0 hia hib (by linarith)
    calc f z.1 * g (z.1 - z.2) * h z.2
        = (f z.1 ^ (a * (1 - c⁻¹)) * f z.1 ^ (a * (1 - b⁻¹))) *
            (g (z.1 - z.2) ^ (b * (1 - c⁻¹)) * g (z.1 - z.2) ^ (b * (1 - a⁻¹))) *
            (h z.2 ^ (c * (1 - a⁻¹)) * h z.2 ^ (c * (1 - b⁻¹))) := by rw [hu, hv, hw]
      _ = _ := by ring
  set A := ∫⁻ x, f x ^ a ∂μ
  set B := ∫⁻ x, g x ^ b ∂μ
  set C := ∫⁻ x, h x ^ c ∂μ
  have hgx : ∀ x, Measurable fun y ↦ g (x - y) ^ b := fun x ↦
    (hg.comp (measurable_const.sub measurable_id)).pow_const b
  have hgy : ∀ y, Measurable fun x ↦ g (x - y) ^ b := fun y ↦
    (hg.comp (measurable_id.sub measurable_const)).pow_const b
  have hF0 : ∫⁻ z, F 0 z ∂μ.prod μ = A * B := by
    rw [lintegral_prod _ (hFm 0 (Finset.mem_univ _))]
    show ∫⁻ x, ∫⁻ y, f x ^ a * g (x - y) ^ b ∂μ ∂μ = A * B
    have : ∀ x, ∫⁻ y, f x ^ a * g (x - y) ^ b ∂μ = f x ^ a * B := fun x ↦ by
      rw [lintegral_const_mul _ (hgx x), lintegral_sub_left_eq_self (fun y ↦ g y ^ b) x]
    simp_rw [this]
    exact lintegral_mul_const'' _ (hf.pow_const a)
  have hF1 : ∫⁻ z, F 1 z ∂μ.prod μ = B * C := by
    rw [lintegral_prod_symm _ (hFm 1 (Finset.mem_univ _))]
    show ∫⁻ y, ∫⁻ x, g (x - y) ^ b * h y ^ c ∂μ ∂μ = B * C
    have : ∀ y, ∫⁻ x, g (x - y) ^ b * h y ^ c ∂μ = B * h y ^ c := fun y ↦ by
      rw [lintegral_mul_const _ (hgy y), lintegral_sub_right_eq_self (fun x ↦ g x ^ b) y]
    simp_rw [this]
    exact lintegral_const_mul'' _ (hh.pow_const c)
  have hF2 : ∫⁻ z, F 2 z ∂μ.prod μ = A * C := by
    show ∫⁻ z, f z.1 ^ a * h z.2 ^ c ∂μ.prod μ = A * C
    exact lintegral_prod_mul (hf.pow_const a) (hh.pow_const c)
  have hLHS : ∫⁻ x, ∫⁻ y, f x * g (x - y) * h y ∂μ ∂μ =
      ∫⁻ z, F 0 z ^ θ 0 * F 1 z ^ θ 1 * F 2 z ^ θ 2 ∂μ.prod μ := by
    have hm : AEMeasurable (fun z : G × G ↦ f z.1 * g (z.1 - z.2) * h z.2) (μ.prod μ) :=
      (hf.comp_fst.mul hgs.aemeasurable).mul hh.comp_snd
    rw [← lintegral_prod _ hm]
    exact lintegral_congr fun z ↦ hpt z
  rw [hLHS]
  refine hH.trans (le_of_eq ?_)
  rw [hF0, hF1, hF2]
  simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
    ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  have e : ∀ (v : ℝ≥0∞) {s t u : ℝ}, t ≤ 1 → u ≤ 1 → 1 - t + (1 - u) = s →
      v ^ (1 - t) * v ^ (1 - u) = v ^ s := fun v s t u ht hu h ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), h]
  have eA := e A (s := 1 / a) hic hib (by rw [one_div]; linarith)
  have eB := e B (s := 1 / b) hic hia (by rw [one_div]; linarith)
  have eC := e C (s := 1 / c) hia hib (by rw [one_div]; linarith)
  calc A ^ (1 - c⁻¹) * B ^ (1 - c⁻¹) * (B ^ (1 - a⁻¹) * C ^ (1 - a⁻¹)) *
        (A ^ (1 - b⁻¹) * C ^ (1 - b⁻¹))
      = (A ^ (1 - c⁻¹) * A ^ (1 - b⁻¹)) * (B ^ (1 - c⁻¹) * B ^ (1 - a⁻¹)) *
        (C ^ (1 - a⁻¹) * C ^ (1 - b⁻¹)) := by ring
    _ = _ := by rw [eA, eB, eC]

end Young

section Conv

/-- The `ℝ≥0∞`-valued kernel bound behind `norm_kernelOp_conv_le`. -/
theorem lintegral_conv_kernel_le {γ : ℝ} (hγ : 0 < γ) {Y G : Plane → ℝ} (hY : Measurable Y)
    (hG : Measurable G) (f g : Plane → ℝ≥0∞) (hf : AEMeasurable f) (hg : AEMeasurable g) :
    ∫⁻ x, ∫⁻ y, g x * ‖Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y)‖ₑ * f y ≤
      (∫⁻ x, ‖G x‖ₑ ^ Exps.Q γ) ^ (1 / Exps.Q γ) *
        (∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
        (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hpQ : 1 / p + 1 / Q = 1 := Exps.inv_p_add_inv_Q hγ
  set r := (1 - 1 / (2 * Q))⁻¹ with hr
  have hQ0 : 0 < Q := by linarith
  have hp0 : 0 < p := by linarith
  have hinvr : 1 / r = 1 - 1 / (2 * Q) := by rw [hr, one_div, inv_inv]
  have hinvr' : 1 / r = 1 / 2 + 1 / (2 * p) := by
    rw [hinvr]; field_simp; field_simp at hpQ; linarith
  have h2Q : 0 < 1 / (2 * Q) := by positivity
  have h2Q' : 1 / (2 * Q) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr1 : 1 ≤ r := by rw [hr]; exact (one_le_inv₀ (by linarith)).2 (by linarith)
  set s : Plane → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (Y x))
  have hs : Measurable s := ENNReal.measurable_ofReal.comp hY.sqrt
  have hGm : Measurable fun x ↦ ‖G x‖ₑ := hG.eNorm
  -- Hölder: `‖g s‖_r ≤ ‖g‖₂ ‖s‖_{2p}`
  have hT : Real.HolderTriple 2 (2 * p) r := by
    refine ⟨?_, by norm_num, by positivity⟩
    have := hinvr'
    simp only [one_div] at this ⊢
    rw [this]
  have hol : ∀ φ : Plane → ℝ≥0∞, AEMeasurable φ →
      (∫⁻ x, (φ * s) x ^ r) ^ (1 / r) ≤ (∫⁻ x, φ x ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (Y x) ^ p) ^ (1 / (2 * p)) := by
    intro φ hφ
    have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hT volume hφ hs.aemeasurable
    have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ 2 := fun a ↦ by
      rw [← ENNReal.rpow_natCast]; norm_num
    have hsY : ∀ x, s x ^ (2 * p) = ENNReal.ofReal (Y x) ^ p := fun x ↦ by
      simp only [s]
      rw [ENNReal.rpow_mul]
      congr 1
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      rcases le_or_gt 0 (Y x) with h | h
      · rw [Real.sq_sqrt h]
      · rw [Real.sqrt_eq_zero'.2 h.le, ENNReal.ofReal_of_nonpos h.le]; simp
    simp only [h2, hsY] at h
    exact h
  have hint : ∀ x y, g x * ‖Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y)‖ₑ * f y =
      (g * s) x * ‖G (x - y)‖ₑ * (f * s) y := fun x y ↦ by
    simp only [Pi.mul_apply, s, eNorm_mul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    ring
  simp_rw [hint]
  have hY' := lintegral_mul_sub_le (μ := (volume : Measure Plane)) (hg.mul hs.aemeasurable) hGm
    (hf.mul hs.aemeasurable) hr1 hQ1.le hr1 (by rw [hinvr]; ring)
  refine hY'.trans ?_
  set A := ∫⁻ x, ENNReal.ofReal (Y x) ^ p
  have hA : A ^ (1 / (2 * p)) * A ^ (1 / (2 * p)) = A ^ (1 / p) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1; field_simp; ring
  calc (∫⁻ x, (g * s) x ^ r) ^ (1 / r) * (∫⁻ x, ‖G x‖ₑ ^ Q) ^ (1 / Q) *
        (∫⁻ x, (f * s) x ^ r) ^ (1 / r)
      ≤ ((∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * A ^ (1 / (2 * p))) * (∫⁻ x, ‖G x‖ₑ ^ Q) ^ (1 / Q) *
        ((∫⁻ x, f x ^ 2) ^ (1 / 2 : ℝ) * A ^ (1 / (2 * p))) := by
        gcongr
        · exact hol g hg
        · exact hol f hf
    _ = (∫⁻ x, ‖G x‖ₑ ^ Q) ^ (1 / Q) * (A ^ (1 / (2 * p)) * A ^ (1 / (2 * p))) *
        (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [hA]

/-- Asymmetric form: `∬ g(x) |a(x) G(x - y) b(y)| f(y) ≤ ‖G‖_Q ‖a‖_{2p} ‖b‖_{2p} ‖g‖₂ ‖f‖₂`. -/
theorem lintegral_conv_kernel_le₂ {γ : ℝ} (hγ : 0 < γ) {a b G : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hG : Measurable G) (f g : Plane → ℝ≥0∞) (hf : AEMeasurable f)
    (hg : AEMeasurable g) :
    ∫⁻ x, ∫⁻ y, g x * ‖a x * G (x - y) * b y‖ₑ * f y ≤
      (∫⁻ x, ‖G x‖ₑ ^ Exps.Q γ) ^ (1 / Exps.Q γ) *
        (∫⁻ x, ‖a x‖ₑ ^ (2 * Exps.p γ)) ^ (1 / (2 * Exps.p γ)) *
        (∫⁻ x, ‖b x‖ₑ ^ (2 * Exps.p γ)) ^ (1 / (2 * Exps.p γ)) *
        (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hpQ : 1 / p + 1 / Q = 1 := Exps.inv_p_add_inv_Q hγ
  set r := (1 - 1 / (2 * Q))⁻¹ with hr
  have hQ0 : 0 < Q := by linarith
  have hp0 : 0 < p := by linarith
  have hinvr : 1 / r = 1 - 1 / (2 * Q) := by rw [hr, one_div, inv_inv]
  have hinvr' : 1 / r = 1 / 2 + 1 / (2 * p) := by
    rw [hinvr]; field_simp; field_simp at hpQ; linarith
  have h2Q : 0 < 1 / (2 * Q) := by positivity
  have h2Q' : 1 / (2 * Q) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr1 : 1 ≤ r := by rw [hr]; exact (one_le_inv₀ (by linarith)).2 (by linarith)
  have hGm : Measurable fun x ↦ ‖G x‖ₑ := hG.eNorm
  have hT : Real.HolderTriple 2 (2 * p) r := by
    refine ⟨?_, by norm_num, by positivity⟩
    have := hinvr'
    simp only [one_div] at this ⊢
    rw [this]
  have hol : ∀ φ s : Plane → ℝ≥0∞, AEMeasurable φ → Measurable s →
      (∫⁻ x, (φ * s) x ^ r) ^ (1 / r) ≤ (∫⁻ x, φ x ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x, s x ^ (2 * p)) ^ (1 / (2 * p)) := by
    intro φ s hφ hs
    have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hT volume hφ hs.aemeasurable
    have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ 2 := fun a ↦ by
      rw [← ENNReal.rpow_natCast]; norm_num
    simp only [h2] at h
    exact h
  have hint : ∀ x y, g x * ‖a x * G (x - y) * b y‖ₑ * f y =
      (g * fun x ↦ ‖a x‖ₑ) x * ‖G (x - y)‖ₑ * (f * fun x ↦ ‖b x‖ₑ) y := fun x y ↦ by
    simp only [Pi.mul_apply, eNorm_mul]
    ring
  simp_rw [hint]
  have hY' := lintegral_mul_sub_le (μ := (volume : Measure Plane))
    (hg.mul ha.eNorm.aemeasurable) hGm (hf.mul hb.eNorm.aemeasurable) hr1 hQ1.le hr1
    (by rw [hinvr]; ring)
  refine hY'.trans ?_
  calc (∫⁻ x, (g * fun x ↦ ‖a x‖ₑ) x ^ r) ^ (1 / r) * (∫⁻ x, ‖G x‖ₑ ^ Q) ^ (1 / Q) *
        (∫⁻ x, (f * fun x ↦ ‖b x‖ₑ) x ^ r) ^ (1 / r)
      ≤ ((∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖a x‖ₑ ^ (2 * p)) ^ (1 / (2 * p))) *
          (∫⁻ x, ‖G x‖ₑ ^ Q) ^ (1 / Q) *
        ((∫⁻ x, f x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖b x‖ₑ ^ (2 * p)) ^ (1 / (2 * p))) := by
        gcongr
        · exact hol g _ hg ha.eNorm
        · exact hol f _ hf hb.eNorm
    _ = _ := by ring

theorem aestronglyMeasurable_conv_kernel {Y G : Plane → ℝ} (hY : Measurable Y)
    (hG : Measurable G) :
    AEStronglyMeasurable (Function.uncurry fun x y ↦ Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y))
      ((volume : Measure Plane).prod volume) := by
  have : Measurable fun z : Plane × Plane ↦
      Real.sqrt (Y z.1) * G (z.1 - z.2) * Real.sqrt (Y z.2) :=
    ((hY.sqrt.comp measurable_fst).mul (hG.comp measurable_sub)).mul
      (hY.sqrt.comp measurable_snd)
  exact this.aestronglyMeasurable

/-- The kernel `√Y(x) G(x - y) √Y(y)` has the kernel bound `‖G‖_Q ‖Y‖_p`. -/
theorem kernelBound_conv {γ : ℝ} (hγ : 0 < γ) {Y G : Plane → ℝ} (hY : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYi : Integrable fun x ↦ Y x ^ Exps.p γ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable fun x ↦ G x ^ Exps.Q γ) :
    KernelBound volume (fun x y ↦ Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y))
      ((∫ x, G x ^ Exps.Q γ) ^ (1 / Exps.Q γ) *
        (∫ x, Y x ^ Exps.p γ) ^ (1 / Exps.p γ)).toNNReal := by
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp0 : 0 < p := Exps.p_pos hγ
  have hQ0 : 0 < Q := Exps.Q_pos hγ
  have hIG : 0 ≤ ∫ x, G x ^ Q := integral_nonneg fun x ↦ Real.rpow_nonneg (hG0 x) _
  have hIY : 0 ≤ ∫ x, Y x ^ p := integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) _
  have hlG : ∫⁻ x, ‖G x‖ₑ ^ Q = ENNReal.ofReal (∫ x, G x ^ Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hG0 x) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (hG0 x), ENNReal.ofReal_rpow_of_nonneg (hG0 x) hQ0.le]
  have hlY : ∫⁻ x, ENNReal.ofReal (Y x) ^ p = ENNReal.ofReal (∫ x, Y x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hYi (Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hY0 x) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hY0 x) hp0.le]
  intro f g hf hg
  refine (lintegral_conv_kernel_le hγ hY hG f g hf hg).trans (le_of_eq ?_)
  rw [hlG, hlY, ENNReal.ofReal_rpow_of_nonneg hIG (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hIY (by positivity), ← ENNReal.ofReal_mul
    (Real.rpow_nonneg hIG _)]
  rfl

theorem isBoundedKernel_conv {γ : ℝ} (hγ : 0 < γ) {Y G : Plane → ℝ} (hY : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYi : Integrable fun x ↦ Y x ^ Exps.p γ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable fun x ↦ G x ^ Exps.Q γ) :
    IsBoundedKernel volume (fun x y ↦ Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y)) :=
  ⟨aestronglyMeasurable_conv_kernel hY hG, _, kernelBound_conv hγ hY hY0 hYi hG hG0 hGi⟩

/-- **`‖√Y G(· - ·) √Y‖ ≤ ‖G‖_Q ‖Y‖_p`** on `L²(ℝ²)`, `p = 1 + γ`, `Q = p / γ`, for nonnegative
`G ∈ L^Q` and `Y ∈ Lᵖ`. -/
theorem norm_kernelOp_conv_le {γ : ℝ} (hγ : 0 < γ) {Y G : Plane → ℝ} (hY : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYi : Integrable fun x ↦ Y x ^ Exps.p γ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable fun x ↦ G x ^ Exps.Q γ) :
    ‖kernelOp volume (fun x y ↦ Real.sqrt (Y x) * G (x - y) * Real.sqrt (Y y))‖ ≤
      (∫ x, G x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * (∫ x, Y x ^ Exps.p γ) ^ (1 / Exps.p γ) := by
  have hc0 : 0 ≤ (∫ x, G x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * (∫ x, Y x ^ Exps.p γ) ^ (1 / Exps.p γ) :=
    mul_nonneg (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hG0 x) _) _)
      (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) _) _)
  have := norm_kernelOp_le (aestronglyMeasurable_conv_kernel hY hG)
    (kernelBound_conv hγ hY hY0 hYi hG hG0 hGi)
  rwa [Real.coe_toNNReal _ hc0] at this

theorem measurable_freeKernel (u : ℝ) : Measurable (freeKernel u) :=
  (measurable_besselK0.comp (measurable_const.mul measurable_norm)).const_mul _

/-- `G_u ∈ L^s` for `s ≥ 1`, `u > 0`. -/
theorem integrable_freeKernel_rpow {u s : ℝ} (hu : 0 < u) (hs : 1 ≤ s) :
    Integrable fun x ↦ freeKernel u x ^ s := by
  obtain ⟨C, -, h⟩ := integral_exp_mul_freeKernel_rpow_le
  refine (h s u hs hu).1.mono' ((measurable_freeKernel u).pow_const s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 := freeKernel_nonneg u x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
  refine Real.rpow_le_rpow h0 ?_ (by linarith)
  exact le_mul_of_one_le_left h0 (Real.one_le_exp (by positivity))

end Conv

end LTFixedRank
