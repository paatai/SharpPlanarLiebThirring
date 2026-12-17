import LTFixedRank.Basic.Price
import LTFixedRank.Bessel.K0
import LTFixedRank.Analysis.Young
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Bessel.Norms

/-!
# The weighted pole bound (Section 5, equation `(weighted)`)

For a nonnegative source `f` let `ψ = G_u * f` (as an `ℝ≥0∞`-valued integral, `freePot u f`, so
that no junk value enters). If `log(s/u) ≥ c Q` then
`‖e^{-s|· - X|/8} ψ‖_Q ≤ C s^{-2/Q} ψ(X)` (`weighted_pole_bound`). The depth constant `c > 0` is
arbitrary (in the budget it is the small constant of `deep`); `C` depends on `c`, and the bound holds
once `Q` is large, i.e. for `γ ≤ γ₀(c)`.
By scaling, translation and Minkowski it suffices to bound `‖e^{-|z|/8} G_u(z - y)‖_Q` by
`C G_u(y)` for a point source at `y`, with `s = 1`, `X = 0`.
-/

open MeasureTheory Real Metric Set
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The free potential `G_u * f` of a source, valued in `ℝ≥0∞`. -/
def freePot (u : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * f y)

theorem measurable_freePot (u : ℝ) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (freePot u f) := by
  unfold freePot
  refine Measurable.lintegral_prod_right' (f := fun p : Plane × Plane =>
    ENNReal.ofReal (freeKernel u (p.1 - p.2) * f p.2)) ?_
  exact ENNReal.measurable_ofReal.comp
    (((measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd))

/-! ### Auxiliary estimates -/

theorem besselK0_at_zero : besselK0 0 = 0 := by
  simp [besselK0, Measure.real, Real.volume_Ioi]

theorem exp_eight_ge : (128 : ℝ) ≤ exp 8 := by
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc (128 : ℝ) ≤ 2 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8

/-- `L e^{-t/32} ≤ C K₀(e^{-L} t)` for `L ≥ 8`, `t > 0`. -/
theorem log_mul_exp_le_besselK0 {L t : ℝ} (hL : 8 ≤ L) (ht : 0 < t) :
    L * exp (-(t / 32)) ≤ 400 * exp 2 * besselK0 (exp (-L) * t) := by
  have hz : 0 < exp (-L) * t := by positivity
  have hK0 := besselK0_pos hz
  have he2 : 1 ≤ exp 2 := one_le_exp (by norm_num)
  by_cases hts : t ≤ exp (L / 2)
  · have hlt : log t ≤ L / 2 := by rw [log_le_iff_le_exp ht]; exact hts
    have hlog : log (exp (-L) * t)⁻¹ = L - log t := by
      rw [log_inv, log_mul (exp_pos _).ne' ht.ne', log_exp]; ring
    have h1 := log_inv_sub_one_le_besselK0 hz
    rw [hlog] at h1
    have h2 : L / 4 ≤ besselK0 (exp (-L) * t) := by linarith
    have h3 : L * exp (-(t / 32)) ≤ L := by
      have : exp (-(t / 32)) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith
    nlinarith
  · push Not at hts
    have hL2 : L < 2 * t := by
      have := add_one_le_exp (L / 2); linarith
    have heL : exp (-L) ≤ 1 / 128 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      calc (1 / 128 : ℝ)⁻¹ = 128 := by norm_num
        _ ≤ exp 8 := exp_eight_ge
        _ ≤ exp L := exp_le_exp.2 hL
    have h1 := exp_neg_two_mul_le_besselK0 hz
    have h2 : exp (-(t / 64)) ≤ exp (-(2 * (exp (-L) * t))) := by
      apply exp_le_exp.2
      have : 2 * (exp (-L) * t) ≤ t / 64 := by nlinarith
      linarith
    have h3 : t * exp (-(1 / 64 * t)) ≤ 64 := by
      have := Bessel.mul_exp_neg_le (a := 1 / 64) (x := t) (by norm_num)
      simpa using this
    have h4 : L * exp (-(t / 32)) ≤ 128 * exp (-(t / 64)) := by
      have e : exp (-(t / 32)) = exp (-(1 / 64 * t)) * exp (-(t / 64)) := by
        rw [← exp_add]; ring_nf
      rw [e]
      have hp : 0 < exp (-(t / 64)) := exp_pos _
      have : L * exp (-(1 / 64 * t)) ≤ 128 := by
        have := exp_pos (-(1 / 64 * t))
        nlinarith
      nlinarith
    have h5 : exp (-(t / 64)) ≤ 3 * exp 2 * besselK0 (exp (-L) * t) := by
      have : exp (-2) / 3 * exp (-(t / 64)) ≤ besselK0 (exp (-L) * t) := by
        calc exp (-2) / 3 * exp (-(t / 64)) ≤ exp (-2) / 3 * exp (-(2 * (exp (-L) * t))) := by
              gcongr
          _ ≤ _ := h1
      have he : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos 2, exp_pos (-2)]
    nlinarith

/-- Pointwise comparison: for `log(s/u) = L ≥ 8`, `a ≠ 0`,
`e^{-s|w|/8} K₀(u|w + a|) ≤ C K₀(u|a|) e^{-s|w|/16} (1 + log₊(1/(s|w + a|))/L)`. -/
theorem weighted_pointwise : ∃ C₀ > 0, ∀ s u : ℝ, 0 < s → 0 < u → 8 ≤ Real.log (s / u) →
    ∀ a w : Plane, a ≠ 0 →
      exp (-(s * ‖w‖) / 8) * besselK0 (u * ‖w + a‖) ≤
        C₀ * besselK0 (u * ‖a‖) * exp (-(s * ‖w‖) / 16) *
          (1 + max 0 (Real.log (s * ‖w + a‖)⁻¹) / Real.log (s / u)) := by
  obtain ⟨C₁, hC₁, hsub⟩ := besselK0_sub_le
  refine ⟨max C₁ (2 * (400 * exp 2)), lt_max_of_lt_left hC₁, fun s u hs hu hL a w ha => ?_⟩
  set L := Real.log (s / u) with hLdef
  set ℓ := max 0 (Real.log (s * ‖w + a‖)⁻¹)
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ ℓ := le_max_left _ _
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hKa := besselK0_pos (mul_pos hu han)
  have hfac : 1 ≤ 1 + ℓ / L := by have := div_nonneg hℓ hL0.le; linarith
  have hus : u / s = exp (-L) := by
    rw [hLdef, exp_neg, exp_log (by positivity), inv_div]
  have hu16 : u ≤ s / 16 := by
    have h1 : exp (-L) ≤ exp (-8) := exp_le_exp.2 (by linarith)
    have h2 : exp (-8) ≤ 1 / 16 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := exp_eight_ge; norm_num at this ⊢; linarith
    have : u / s ≤ 1 / 16 := by rw [hus]; linarith
    rw [div_le_iff₀ hs] at this; linarith
  have hC0 : C₁ ≤ max C₁ (2 * (400 * exp 2)) := le_max_left _ _
  have hC0' : 2 * (400 * exp 2) ≤ max C₁ (2 * (400 * exp 2)) := le_max_right _ _
  have hE : 0 < exp (-(s * ‖w‖) / 16) := exp_pos _
  by_cases hwa : ‖w‖ ≤ ‖a‖ / 2
  · -- near region
    have hlow : ‖a‖ - ‖w‖ ≤ ‖w + a‖ := by
      have := norm_sub_norm_le a (-w)
      rw [sub_neg_eq_add, add_comm, norm_neg] at this; linarith
    have hpos : 0 < u * (‖a‖ - ‖w‖) := mul_pos hu (by linarith)
    have h1 : besselK0 (u * ‖w + a‖) ≤ besselK0 (u * ‖a‖ - u * ‖w‖) := by
      rw [← mul_sub]
      have hle : u * (‖a‖ - ‖w‖) ≤ u * ‖w + a‖ := mul_le_mul_of_nonneg_left hlow hu.le
      exact besselK0_antitoneOn (mem_Ioi.2 hpos) (mem_Ioi.2 (hpos.trans_le hle)) hle
    have h2 := hsub (u * ‖a‖) (u * ‖w‖) (mul_pos hu han) (by positivity) (by nlinarith)
    have h3 : exp (u * ‖w‖) ≤ exp (s * ‖w‖ / 16) := exp_le_exp.2 (by nlinarith [norm_nonneg w])
    have h4 : exp (-(s * ‖w‖) / 8) * exp (s * ‖w‖ / 16) = exp (-(s * ‖w‖) / 16) := by
      rw [← exp_add]; ring_nf
    calc exp (-(s * ‖w‖) / 8) * besselK0 (u * ‖w + a‖)
        ≤ exp (-(s * ‖w‖) / 8) * (C₁ * exp (s * ‖w‖ / 16) * besselK0 (u * ‖a‖)) := by
          gcongr
          exact h1.trans (h2.trans (by gcongr))
      _ = C₁ * besselK0 (u * ‖a‖) * exp (-(s * ‖w‖) / 16) * 1 := by rw [← h4]; ring
      _ ≤ _ := by gcongr
  · push Not at hwa
    by_cases hz : w + a = 0
    · rw [hz, norm_zero, mul_zero, besselK0_at_zero, mul_zero]
      positivity
    have hr : 0 < ‖w + a‖ := norm_pos_iff.2 hz
    have hur : 0 < u * ‖w + a‖ := mul_pos hu hr
    have hK1 : besselK0 (u * ‖w + a‖) ≤ max 0 (Real.log (u * ‖w + a‖)⁻¹) + 2 := by
      have := abs_besselK0_sub_logPlus_le hur
      rw [abs_le] at this; linarith
    have hlog : Real.log (u * ‖w + a‖)⁻¹ = L + Real.log (s * ‖w + a‖)⁻¹ := by
      rw [hLdef, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hK2 : besselK0 (u * ‖w + a‖) ≤ 2 * L * (1 + ℓ / L) := by
      rw [hlog] at hK1
      have : max 0 (L + Real.log (s * ‖w + a‖)⁻¹) ≤ L + ℓ :=
        max_le (by linarith) (by linarith [le_max_right 0 (Real.log (s * ‖w + a‖)⁻¹)])
      have e : 2 * L * (1 + ℓ / L) = 2 * L + 2 * ℓ := by field_simp
      rw [e]; linarith
    have hexp : exp (-(s * ‖w‖) / 8) ≤ exp (-(s * ‖w‖) / 16) * exp (-(s * ‖a‖ / 32)) := by
      rw [← exp_add]; apply exp_le_exp.2; nlinarith
    have hS := log_mul_exp_le_besselK0 hL (mul_pos hs han)
    have hz' : exp (-L) * (s * ‖a‖) = u * ‖a‖ := by
      rw [← hus]; field_simp
    rw [hz'] at hS
    calc exp (-(s * ‖w‖) / 8) * besselK0 (u * ‖w + a‖)
        ≤ (exp (-(s * ‖w‖) / 16) * exp (-(s * ‖a‖ / 32))) * (2 * L * (1 + ℓ / L)) :=
          mul_le_mul hexp hK2 (besselK0_nonneg _) (by positivity)
      _ = 2 * (L * exp (-(s * ‖a‖ / 32))) * exp (-(s * ‖w‖) / 16) * (1 + ℓ / L) := by ring
      _ ≤ 2 * (400 * exp 2 * besselK0 (u * ‖a‖)) * exp (-(s * ‖w‖) / 16) * (1 + ℓ / L) := by
          gcongr
      _ ≤ _ := by
          rw [show 2 * (400 * exp 2 * besselK0 (u * ‖a‖)) = 2 * (400 * exp 2) * besselK0 (u * ‖a‖)
            by ring]
          gcongr

theorem one_add_rpow_le {b Q : ℝ} (hb : 0 ≤ b) (hQ : 1 ≤ Q) :
    (1 + b) ^ Q ≤ 2 ^ Q * (1 + b ^ Q) := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : 1 + b ≤ 2 * max 1 b := by
    rcases le_total 1 b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (1 + b) ^ Q ≤ (2 * max 1 b) ^ Q := Real.rpow_le_rpow (by linarith) h1 hQ0
    _ = 2 ^ Q * max 1 b ^ Q := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ Q * (1 + b ^ Q) := by
        gcongr
        rcases le_total 1 b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg hb Q]
        · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg hb Q]

theorem weight_rpow_le {C₀ E b Q : ℝ} (hC₀ : 0 ≤ C₀) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hb : 0 ≤ b)
    (hQ : 1 ≤ Q) : (C₀ * E * (1 + b)) ^ Q ≤ (2 * C₀) ^ Q * (E + b ^ Q) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hEQ : E ^ Q ≤ E := by
    rcases hE0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
    · calc E ^ Q ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h hE1 hQ
        _ = E := Real.rpow_one E
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₀ hE0,
    Real.mul_rpow (by norm_num) hC₀]
  have h1 := one_add_rpow_le hb hQ
  have hbQ := Real.rpow_nonneg hb Q
  have hEQ0 := Real.rpow_nonneg hE0 Q
  have hCQ := Real.rpow_nonneg hC₀ Q
  have h2Q : 0 ≤ (2 : ℝ) ^ Q := by positivity
  calc C₀ ^ Q * E ^ Q * (1 + b) ^ Q ≤ C₀ ^ Q * E ^ Q * (2 ^ Q * (1 + b ^ Q)) := by gcongr
    _ = 2 ^ Q * C₀ ^ Q * (E ^ Q * (1 + b ^ Q)) := by ring
    _ ≤ 2 ^ Q * C₀ ^ Q * (E + b ^ Q) := by
        gcongr
        have : E ^ Q * b ^ Q ≤ b ^ Q := by
          have : E ^ Q ≤ 1 := by
            calc E ^ Q ≤ E := hEQ
              _ ≤ 1 := hE1
          nlinarith
        nlinarith

/-- The constant `A = ∫ e^{-|v|/16}`. -/
def expConst : ℝ≥0∞ := ∫⁻ v : Plane, ENNReal.ofReal (exp (-(‖v‖ / 16)))

theorem expConst_ne_top : expConst ≠ ⊤ := by
  have hint : Integrable (fun v : Plane => exp (-(‖v‖ / 16))) := by
    rw [integrable_radial_iff (f := fun r => exp (-(r / 16)))]
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num)
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  rw [expConst, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun v => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem lintegral_exp_weight {s : ℝ} (hs : 0 < s) (X : Plane) :
    ∫⁻ x, ENNReal.ofReal (exp (-(s * ‖x - X‖) / 16)) = ENNReal.ofReal (s ^ 2)⁻¹ * expConst := by
  rw [← lintegral_add_right_eq_self (μ := volume) _ X]
  simp only [add_sub_cancel_right]
  have h := lintegral_smul_comp_eq hs (g := fun v : Plane => ENNReal.ofReal (exp (-(‖v‖ / 16))))
    (by fun_prop)
  refine Eq.trans (lintegral_congr fun x => ?_) h
  simp only [norm_smul, Real.norm_of_nonneg hs.le]
  ring_nf

theorem lintegral_logPlus_weight {s Q : ℝ} (hs : 0 < s) (y : Plane) :
    ∫⁻ x, ENNReal.ofReal (max 0 (Real.log (s * ‖x - y‖)⁻¹) ^ Q) =
      ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹) ^ Q) := by
  rw [← lintegral_add_right_eq_self (μ := volume) _ y]
  simp only [add_sub_cancel_right]
  have hm : Measurable fun v : Plane => ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹) ^ Q) := by
    fun_prop
  refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_smul_comp_eq hs hm)
  simp only [norm_smul, Real.norm_of_nonneg hs.le]

theorem lintegral_weightM_le : ∃ C₃ > 0, ∀ c C₀ s L Q : ℝ, 0 < c → 0 ≤ C₀ → 0 < s → 1 ≤ Q →
    c * Q ≤ L → ∀ X y : Plane,
      ∫⁻ x, ENNReal.ofReal (C₀ * exp (-(s * ‖x - X‖) / 16) *
          (1 + max 0 (Real.log (s * ‖x - y‖)⁻¹) / L)) ^ Q ≤
        ENNReal.ofReal ((2 * C₀) ^ Q) *
          (ENNReal.ofReal (s ^ 2)⁻¹ * (expConst + ENNReal.ofReal ((C₃ / c) ^ Q))) := by
  obtain ⟨Cl, hCl, hlog⟩ := integral_logPlus_rpow_le
  refine ⟨Cl, hCl, fun c C₀ s L Q hc hC₀ hs hQ hL X y => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  set E : Plane → ℝ := fun x => exp (-(s * ‖x - X‖) / 16)
  set ℓ : Plane → ℝ := fun x => max 0 (Real.log (s * ‖x - y‖)⁻¹)
  have hE0 : ∀ x, 0 ≤ E x := fun x => (exp_pos _).le
  have hE1 : ∀ x, E x ≤ 1 := fun x => exp_le_one_iff.2 (by
    have := mul_nonneg hs.le (norm_nonneg (x - X)); linarith)
  have hℓ : ∀ x, 0 ≤ ℓ x := fun x => le_max_left _ _
  have hpt : ∀ x, ENNReal.ofReal (C₀ * E x * (1 + ℓ x / L)) ^ Q ≤
      ENNReal.ofReal ((2 * C₀) ^ Q) *
        (ENNReal.ofReal (E x) + ENNReal.ofReal ((L ^ Q)⁻¹) * ENNReal.ofReal (ℓ x ^ Q)) := by
    intro x
    have hb := div_nonneg (hℓ x) hL0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by have := hE0 x; positivity) hQ0.le]
    calc ENNReal.ofReal ((C₀ * E x * (1 + ℓ x / L)) ^ Q)
        ≤ ENNReal.ofReal ((2 * C₀) ^ Q * (E x + (L ^ Q)⁻¹ * ℓ x ^ Q)) := by
          refine ENNReal.ofReal_le_ofReal ((weight_rpow_le hC₀ (hE0 x) (hE1 x) hb hQ).trans
            (le_of_eq ?_))
          rw [Real.div_rpow (hℓ x) hL0.le]; ring
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (hE0 x) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
  have hmE : Measurable fun x => ENNReal.ofReal (E x) := by fun_prop
  have hmℓ : Measurable fun x => ENNReal.ofReal (ℓ x ^ Q) := by fun_prop
  obtain ⟨hli, hlb⟩ := hlog Q hQ
  have hlam : ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹) ^ Q) ≤
      ENNReal.ofReal ((Cl * Q) ^ Q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hli
      (Filter.Eventually.of_forall fun v => Real.rpow_nonneg (le_max_left _ _) _)]
    exact ENNReal.ofReal_le_ofReal hlb
  have hratio : ENNReal.ofReal ((L ^ Q)⁻¹) * ENNReal.ofReal ((Cl * Q) ^ Q) ≤
      ENNReal.ofReal ((Cl / c) ^ Q) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hQ0.le
    have e : Cl * Q = (c * Q) * (Cl / c) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  calc ∫⁻ x, ENNReal.ofReal (C₀ * E x * (1 + ℓ x / L)) ^ Q
      ≤ ∫⁻ x, ENNReal.ofReal ((2 * C₀) ^ Q) *
          (ENNReal.ofReal (E x) + ENNReal.ofReal ((L ^ Q)⁻¹) * ENNReal.ofReal (ℓ x ^ Q)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * C₀) ^ Q) * ((∫⁻ x, ENNReal.ofReal (E x)) +
          ENNReal.ofReal ((L ^ Q)⁻¹) * ∫⁻ x, ENNReal.ofReal (ℓ x ^ Q)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmE,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((2 * C₀) ^ Q) * (ENNReal.ofReal (s ^ 2)⁻¹ * expConst +
          ENNReal.ofReal ((L ^ Q)⁻¹) * (ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal ((Cl * Q) ^ Q))) := by
        rw [lintegral_exp_weight hs X, lintegral_logPlus_weight hs y]
        gcongr
    _ ≤ ENNReal.ofReal ((2 * C₀) ^ Q) *
          (ENNReal.ofReal (s ^ 2)⁻¹ * (expConst + ENNReal.ofReal ((Cl / c) ^ Q))) := by
        refine mul_le_mul' le_rfl ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        calc ENNReal.ofReal ((L ^ Q)⁻¹) * (ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal ((Cl * Q) ^ Q))
            = ENNReal.ofReal (s ^ 2)⁻¹ * (ENNReal.ofReal ((L ^ Q)⁻¹) *
                ENNReal.ofReal ((Cl * Q) ^ Q)) := by ring
          _ ≤ _ := mul_le_mul' le_rfl hratio

/-- Weighted Hölder: `(∫ M ρ)^Q ≤ (∫ M^Q ρ) (∫ ρ)^{Q-1}` for `Q > 1`. -/
theorem lintegral_mul_rpow_le_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M ρ : α → ℝ≥0∞} (hM : AEMeasurable M μ) (hρ : AEMeasurable ρ μ) {Q : ℝ} (hQ : 1 < Q) :
    (∫⁻ y, M y * ρ y ∂μ) ^ Q ≤ (∫⁻ y, M y ^ Q * ρ y ∂μ) * (∫⁻ y, ρ y ∂μ) ^ (Q - 1) := by
  have hc := Real.HolderConjugate.conjExponent hQ
  set q := Real.conjExponent Q
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < q := hc.symm.pos
  have hsum : 1 / Q + 1 / q = 1 := by
    have := hc.inv_add_inv_eq_one; simpa [one_div] using this
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun y => M y * ρ y ^ (1 / Q)) (g := fun y => ρ y ^ (1 / q))
    (hM.mul (hρ.pow_const _)) (hρ.pow_const _)
  have e1 : ∀ y, (fun y => M y * ρ y ^ (1 / Q)) y * (fun y => ρ y ^ (1 / q)) y = M y * ρ y := by
    intro y
    simp only
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have e2 : ∀ y, (M y * ρ y ^ (1 / Q)) ^ Q = M y ^ Q * ρ y := by
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hQ0.ne',
      ENNReal.rpow_one]
  have e3 : ∀ y, (ρ y ^ (1 / q)) ^ q = ρ y := by
    intro y
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, e1, e2, e3] at hH
  have hQq : 1 / q * Q = Q - 1 := by
    have : 1 / q = 1 - 1 / Q := by linarith
    rw [this]; field_simp
  calc (∫⁻ y, M y * ρ y ∂μ) ^ Q
      ≤ ((∫⁻ y, M y ^ Q * ρ y ∂μ) ^ (1 / Q) * (∫⁻ y, ρ y ∂μ) ^ (1 / q)) ^ Q :=
        ENNReal.rpow_le_rpow hH hQ0.le
    _ = (∫⁻ y, M y ^ Q * ρ y ∂μ) * (∫⁻ y, ρ y ∂μ) ^ (Q - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hQ0.ne', ENNReal.rpow_one, hQq]

/-- The majorant `C₀ e^{-s|x - X|/16} (1 + log₊(1/(s|x - y|))/L)`. -/
def poleMajorant (C₀ s L : ℝ) (X y x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (C₀ * exp (-(s * ‖x - X‖) / 16) * (1 + max 0 (Real.log (s * ‖x - y‖)⁻¹) / L))

theorem measurable_poleMajorant (C₀ s L : ℝ) (X : Plane) :
    Measurable fun p : Plane × Plane => poleMajorant C₀ s L X p.1 p.2 := by
  unfold poleMajorant; fun_prop

/-- The source density `G_u(X - y) f(y)`. -/
def poleDensity (u : ℝ) (f : Plane → ℝ) (X y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (freeKernel u (X - y) * f y)

theorem measurable_poleDensity (u : ℝ) {f : Plane → ℝ} (hf : Measurable f) (X : Plane) :
    Measurable (poleDensity u f X) := by
  have h1 : Measurable fun y : Plane => freeKernel u (X - y) :=
    (measurable_freeKernel u).comp (measurable_const.sub measurable_id)
  exact (h1.mul hf).ennreal_ofReal

/-- `(weighted)`: for every depth constant `c > 0`, once `γ` is small,
`‖e^{-s|· - X|/8} G_u * f‖_Q ≤ C s^{-2/Q} (G_u * f)(X)` for `f ≥ 0` and `log(s/u) ≥ c Q`. -/
theorem weighted_pole_bound (c : ℝ) (hc : 0 < c) : ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ s u : ℝ, 0 < s → 0 < u → c * Exps.Q γ ≤ Real.log (s / u) →
    ∀ (X : Plane) (f : Plane → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ x, (ENNReal.ofReal (Real.exp (-(s * ‖x - X‖) / 8)) * freePot u f x) ^ Exps.Q γ) ^
          (1 / Exps.Q γ) ≤
        ENNReal.ofReal (C * s ^ (-(2 / Exps.Q γ))) * freePot u f X := by
  obtain ⟨C₀, hC₀, hP⟩ := weighted_pointwise
  obtain ⟨C₃, hC₃, hLq⟩ := lintegral_weightM_le
  set A := expConst.toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  set K := C₃ / c
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * C₀ * ((A + 1) * (1 + K)), min 1 (c / 8), by positivity, by positivity,
    fun γ hγ hγ₀ s u hs hu hcond X f hf hf0 => ?_⟩
  set Q := Exps.Q γ with hQdef
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hQ0 : 0 < Q := by linarith
  set L := Real.log (s / u) with hLdef
  have hL8 : 8 ≤ L := by
    have hγ8 : γ ≤ c / 8 := hγ₀.trans (min_le_right _ _)
    have hQγ : 1 / γ ≤ Q := by
      rw [hQdef, Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
    have : 8 / c ≤ 1 / γ := by
      rw [div_le_div_iff₀ hc hγ]; linarith
    have : (8 : ℝ) ≤ c * Q := by
      have := mul_le_mul_of_nonneg_left (this.trans hQγ) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hL0 : 0 < L := by linarith
  set ψ := freePot u f
  set ρ : Plane → ℝ≥0∞ := poleDensity u f X
  have hψX : ψ X = ∫⁻ y, ρ y := rfl
  set M : Plane → Plane → ℝ≥0∞ := poleMajorant C₀ s L X
  have hCpos : ENNReal.ofReal (2 * C₀ * ((A + 1) * (1 + K)) * s ^ (-(2 / Q))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases htop : ψ X = ⊤
  · rw [htop, ENNReal.mul_top hCpos]; exact le_top
  have hρm : Measurable ρ := measurable_poleDensity u hf X
  have hMm : Measurable fun p : Plane × Plane => M p.1 p.2 := measurable_poleMajorant C₀ s L X
  -- step 1: pointwise domination
  have hne : ∀ᵐ y ∂(volume : Measure Plane), y ≠ X := by
    rw [ae_iff]; simp
  have hstep1 : ∀ x, ENNReal.ofReal (exp (-(s * ‖x - X‖) / 8)) * ψ x ≤ ∫⁻ y, M y x * ρ y := by
    intro x
    simp only [ψ, freePot]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hne] with y hy
    have h := hP s u hs hu hL8 (X - y) (x - X) (sub_ne_zero.2 hy.symm)
    have e : x - X + (X - y) = x - y := by abel
    rw [e] at h
    simp only [M, ρ, poleMajorant, poleDensity]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by
      have := le_max_left 0 (Real.log (s * ‖x - y‖)⁻¹)
      have := div_nonneg this hL0.le
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [freeKernel]
    have hfy := hf0 y
    have h2π : 0 ≤ (2 * π)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right h (mul_nonneg h2π hfy)
    calc exp (-(s * ‖x - X‖) / 8) * ((2 * π)⁻¹ * besselK0 (u * ‖x - y‖) * f y)
        = exp (-(s * ‖x - X‖) / 8) * besselK0 (u * ‖x - y‖) * ((2 * π)⁻¹ * f y) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  -- step 2: Hölder in `y`
  have hstep2 : ∀ x, (∫⁻ y, M y x * ρ y) ^ Q ≤ (∫⁻ y, M y x ^ Q * ρ y) * ψ X ^ (Q - 1) := by
    intro x
    rw [hψX]
    exact lintegral_mul_rpow_le_weighted
      (hMm.comp (measurable_id.prodMk measurable_const)).aemeasurable hρm.aemeasurable hQ1
  -- step 3: Tonelli and the `L^Q` bound of the majorant
  set B := ENNReal.ofReal ((2 * C₀) ^ Q) *
    (ENNReal.ofReal (s ^ 2)⁻¹ * (expConst + ENNReal.ofReal (K ^ Q)))
  have hstep3 : ∫⁻ x, ∫⁻ y, M y x ^ Q * ρ y ≤ B * ψ X := by
    have hmeas : Measurable (Function.uncurry fun x y => M y x ^ Q * ρ y) := by
      have h1 : Measurable fun p : Plane × Plane => poleMajorant C₀ s L X p.2 p.1 := by
        unfold poleMajorant; fun_prop
      have h2 : Measurable fun p : Plane × Plane => poleDensity u f X p.2 :=
        (measurable_poleDensity u hf X).comp measurable_snd
      exact (h1.pow_const Q).mul h2
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ y, ∫⁻ x, M y x ^ Q * ρ y = ∫⁻ y, (∫⁻ x, M y x ^ Q) * ρ y := by
          refine lintegral_congr fun y => ?_
          exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ y, B * ρ y := lintegral_mono fun y => by
          gcongr
          exact hLq c C₀ s L Q hc hC₀.le hs hQ1.le hcond X y
      _ = B * ψ X := by rw [lintegral_const_mul' _ _ (by
            simp only [B]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.add_ne_top.2 ⟨expConst_ne_top, ENNReal.ofReal_ne_top⟩))), hψX]
  -- step 4
  have hψpow : ψ X ^ (Q - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) htop
  have hstep4 : ∫⁻ x, (ENNReal.ofReal (exp (-(s * ‖x - X‖) / 8)) * ψ x) ^ Q ≤ B * ψ X ^ Q := by
    calc ∫⁻ x, (ENNReal.ofReal (exp (-(s * ‖x - X‖) / 8)) * ψ x) ^ Q
        ≤ ∫⁻ x, (∫⁻ y, M y x ^ Q * ρ y) * ψ X ^ (Q - 1) :=
          lintegral_mono fun x => (ENNReal.rpow_le_rpow (hstep1 x) hQ0.le).trans (hstep2 x)
      _ = (∫⁻ x, ∫⁻ y, M y x ^ Q * ρ y) * ψ X ^ (Q - 1) := lintegral_mul_const' _ _ hψpow
      _ ≤ B * ψ X * ψ X ^ (Q - 1) := by gcongr
      _ = B * ψ X ^ Q := by
          rw [mul_assoc]
          congr 1
          calc ψ X * ψ X ^ (Q - 1) = ψ X ^ (1 : ℝ) * ψ X ^ (Q - 1) := by rw [ENNReal.rpow_one]
            _ = ψ X ^ ((1 : ℝ) + (Q - 1)) :=
                (ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)).symm
            _ = ψ X ^ Q := by congr 1; ring
  -- step 5
  have hB : B = ENNReal.ofReal ((2 * C₀) ^ Q * ((s ^ 2)⁻¹ * (A + K ^ Q))) := by
    simp only [B]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hA0 (by positivity), hA, ENNReal.ofReal_toReal expConst_ne_top]
  have hBQ : B ^ (1 / Q) ≤ ENNReal.ofReal (2 * C₀ * ((A + 1) * (1 + K)) * s ^ (-(2 / Q))) := by
    rw [hB, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((2 * C₀) ^ Q) ^ (1 / Q) = 2 * C₀ := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', Real.rpow_one]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (2 * C₀) ^ Q) (by positivity), h1,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹) (by positivity)]
    have hs2 : ((s ^ 2)⁻¹) ^ (1 / Q) = s ^ (-(2 / Q)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul hs.le,
        ← Real.rpow_mul hs.le]
      congr 1; push_cast; ring
    rw [hs2]
    have hAK : A + K ^ Q ≤ (A + 1) * (1 + K) ^ Q := by
      have h1 : 1 ≤ (1 + K) ^ Q := Real.one_le_rpow (by linarith) hQ0.le
      have h2 : K ^ Q ≤ (1 + K) ^ Q := Real.rpow_le_rpow hK (by linarith) hQ0.le
      nlinarith
    have hA1 : (A + K ^ Q) ^ (1 / Q) ≤ (A + 1) * (1 + K) := by
      calc (A + K ^ Q) ^ (1 / Q) ≤ ((A + 1) * (1 + K) ^ Q) ^ (1 / Q) :=
            Real.rpow_le_rpow (by positivity) hAK (by positivity)
        _ = (A + 1) ^ (1 / Q) * (1 + K) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hQ0.ne', Real.rpow_one]
        _ ≤ (A + 1) * (1 + K) := by
            gcongr
            calc (A + 1) ^ (1 / Q) ≤ (A + 1) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by
                    rw [div_le_one hQ0]; linarith)
              _ = A + 1 := Real.rpow_one _
    have : 0 ≤ 2 * C₀ * s ^ (-(2 / Q)) := by positivity
    nlinarith
  calc (∫⁻ x, (ENNReal.ofReal (exp (-(s * ‖x - X‖) / 8)) * ψ x) ^ Q) ^ (1 / Q)
      ≤ (B * ψ X ^ Q) ^ (1 / Q) := ENNReal.rpow_le_rpow hstep4 (by positivity)
    _ = B ^ (1 / Q) * ψ X := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hQ0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (2 * C₀ * ((A + 1) * (1 + K)) * s ^ (-(2 / Q))) * ψ X := by gcongr


end LTFixedRank
