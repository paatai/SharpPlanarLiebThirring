import LTFixedRank.Scalar.RankOne
import LTFixedRank.Asymp.Diagonal
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.Norms

/-!
# Concentration of a selected cell at one scale

Paper, Section 2.1, from "Rescale each piece at `P_j`" to the trimming property. In native units
(momentum one, row centre at the origin) a piece `Z` with price `1 + o(1)` and row
`∫ G₁ Z ≥ 1 - o(1)` concentrates on the annulus `ρ e^{-v/γ} ≤ |x| ≤ ρ e^{v/γ}`,
`ρ = e^{-1/(2γ)}`, for some `v = v_n → 0`, with mass `(4π + o(1)) γ`, a uniform small-disc bound
and vanishing logarithmic moments, hence uniformly rank one in Hilbert–Schmidt norm at every
momentum. The nonnegative moments are stated as lower Lebesgue integrals, so they carry no
integrability side conditions.

Proof. Off the annulus `G₁(x)^Q ≤ (S/(2πγ))^Q |x|^{γ-2}` on the unit disc with
`S → (1 - c_v)/(2e)` (from `y e^{-y} ≤ (1 - c_v) e^{-1}` away from `y = 1`), so
`‖G₁ 1_{off}‖_Q ≤ (1 - c_v/2) Q/(4πe)` for small `γ`. Hölder on the two pieces, the scalar
asymptotics `L₁^{1/p} ∼ ‖G₁‖_Q ∼ Q/(4πe)` and an ultrafilter limit force the outside price to
vanish for each fixed `v`; `v → 0` is chosen diagonally. On the annulus `4πγ G₁ = 1 + O(v + γ)`
gives the mass. The small-disc bound is Hölder against the disc area; the two-region Hölder
inequality excludes a fixed mass fraction in a disc of radius `ρ e^{-s/γ}`; the log moments
follow by the layer-cake formula with this profile, and the Hilbert–Schmidt bound from
`|K₀(a) - K₀(b)| ≤ |log(a/b)|`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

/-- The reference radius `ρ = e^{-1/(2γ)}`. -/
def refRadius (γ : ℝ) : ℝ := Real.exp (-(1 / (2 * γ)))

/-- The annulus `ρ e^{-v/γ} ≤ |x| ≤ ρ e^{v/γ}` about `x₀`. -/
def cellAnnulus (γ v : ℝ) (x₀ : Plane) : Set Plane :=
  {x | refRadius γ * Real.exp (-(v / γ)) ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ refRadius γ * Real.exp (v / γ)}

/-- Conclusion of the one-scale analysis for a sequence of native-unit pieces `Z n` centred at
the origin. -/
structure OneScale (γ : ℕ → ℝ) (Z : ℕ → Plane → ℝ) (v : ℕ → ℝ) : Prop where
  v_pos : ∀ n, 0 < v n
  v_lim : Tendsto v (𝔘 : Filter ℕ) (𝓝 0)
  int_ann : ∀ n, IntegrableOn (Z n) (cellAnnulus (γ n) (v n) 0)
  price_out : IsO1 fun n => price (γ n) (Z n) (cellAnnulus (γ n) (v n) 0)ᶜ
  mass_ann : IsO1 fun n => mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * Real.pi * γ n) - 1
  small_disc : ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane, ∀ t : ℝ, 0 ≤ t →
    mass (Z n) (cellAnnulus (γ n) (v n) 0 ∩ ball z (refRadius (γ n) * Real.exp (-(t / γ n)))) ≤
      C * Real.exp (-(2 * t / Exps.p (γ n))) * mass (Z n) (cellAnnulus (γ n) (v n) 0)
  log_moment : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane,
    ∫⁻ x in cellAnnulus (γ n) (v n) 0,
      ENNReal.ofReal (Z n x * max 0 (Real.log (refRadius (γ n) / ‖x - z‖))) ≤ ENNReal.ofReal ε
  log_pair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∫⁻ x in cellAnnulus (γ n) (v n) 0, ∫⁻ y in cellAnnulus (γ n) (v n) 0,
      ENNReal.ofReal (Z n x * Z n y * Real.log (‖x - y‖ / refRadius (γ n)) ^ 2) ≤
        ENNReal.ofReal ε
  /-- Hilbert–Schmidt rank-one approximation of the annular cell at every momentum `u`, against
  the constant kernel `G_u(ρ) = (2π)⁻¹ K₀(uρ)` (this is `freeKernelAt u ρ`). -/
  hs : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((cellAnnulus (γ n) (v n) 0).indicator (Z n) x *
      (cellAnnulus (γ n) (v n) 0).indicator (Z n) y *
      (freeKernel u (x - y) - (2 * Real.pi)⁻¹ * besselK0 (u * refRadius (γ n))) ^ 2) ≤
        ENNReal.ofReal ε

section Aux

open Real

namespace OneScaleAux

/-- `x^{1/p} ≤ x + (1 - 1/p)` for `x ≥ 0`, `p ≥ 1` (weighted AM–GM). -/
lemma rpow_inv_le_add {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : x ^ (1 / p) ≤ x + (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 ≤ 1 / p := by positivity
  have h2 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have := Real.geom_mean_le_arith_mean2_weighted h1 h2 hx zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at this
  have : 1 / p * x ≤ x := by
    calc 1 / p * x ≤ 1 * x := by
          gcongr; rw [div_le_one hp0]; exact hp
      _ = x := one_mul x
  linarith

/-- `(1+t) ≤ (1 - (δ/(2+δ))²) e^t` when `t ≥ -1` and `|t| ≥ δ`. -/
lemma one_add_le_exp_mul {t δ : ℝ} (hδ : 0 < δ) (ht1 : -1 ≤ t) (ht : δ ≤ |t|) :
    1 + t ≤ (1 - (δ / (2 + δ)) ^ 2) * exp t := by
  have h2t : 0 < 2 + t := by linarith
  have hexp : (1 + t / 2) ^ 2 ≤ exp t := by
    have h := Real.add_one_le_exp (t / 2)
    have h0 : 0 ≤ 1 + t / 2 := by linarith
    calc (1 + t / 2) ^ 2 ≤ exp (t / 2) ^ 2 := by
          gcongr; linarith
      _ = exp t := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc : (δ / (2 + δ)) ^ 2 ≤ (t / (2 + t)) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      have : δ * (2 + t) ≤ t * (2 + δ) := by nlinarith
      nlinarith [mul_nonneg hδ.le h2t.le]
    · rw [abs_of_nonpos h] at ht
      have : δ * (2 + t) ≤ (-t) * (2 + δ) := by nlinarith
      have h0 : 0 ≤ δ * (2 + t) := by positivity
      nlinarith
  have hid : 1 + t = (1 - (t / (2 + t)) ^ 2) * (1 + t / 2) ^ 2 := by
    field_simp; ring
  have hc1 : 0 ≤ 1 - (δ / (2 + δ)) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_one (by positivity)]; nlinarith
  calc 1 + t = (1 - (t / (2 + t)) ^ 2) * (1 + t / 2) ^ 2 := hid
    _ ≤ (1 - (δ / (2 + δ)) ^ 2) * (1 + t / 2) ^ 2 := by gcongr
    _ ≤ (1 - (δ / (2 + δ)) ^ 2) * exp t := by gcongr

/-- `y e^{-y} ≤ (1 - (δ/(2+δ))²) e^{-1}` when `y ≥ 0` and `|y - 1| ≥ δ`. -/
lemma mul_exp_neg_le {y δ : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (hyδ : δ ≤ |y - 1|) :
    y * exp (-y) ≤ (1 - (δ / (2 + δ)) ^ 2) * exp (-1) := by
  have h := one_add_le_exp_mul hδ (by linarith : -1 ≤ y - 1) hyδ
  have : y * exp (-y) = (1 + (y - 1)) * exp (-(y - 1)) * exp (-1) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [this]
  gcongr
  rw [← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  linarith


/-- Membership in the annulus in terms of `s = γ log(1/|x|)`. -/
lemma mem_cellAnnulus_iff {γ v : ℝ} (hγ : 0 < γ) {x : Plane} (hx : x ≠ 0) :
    x ∈ cellAnnulus γ v 0 ↔ 1 / 2 - v ≤ -(γ * log ‖x‖) ∧ -(γ * log ‖x‖) ≤ 1 / 2 + v := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [cellAnnulus, refRadius, sub_zero, Set.mem_ofPred_eq]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_log hn, Real.exp_le_exp, Real.exp_le_exp,
    Real.log_exp]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : log ‖x‖ * γ ≤ (-(1 / (2 * γ)) + v / γ) * γ := mul_le_mul_of_nonneg_right h2 hγ.le
      have e : (-(1 / (2 * γ)) + v / γ) * γ = -(1 / 2) + v := by field_simp
      linarith
    · have : (-(1 / (2 * γ)) + -(v / γ)) * γ ≤ log ‖x‖ * γ := mul_le_mul_of_nonneg_right h1 hγ.le
      have e : (-(1 / (2 * γ)) + -(v / γ)) * γ = -(1 / 2) - v := by field_simp; ring
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← mul_le_mul_iff_of_pos_right hγ]
      have e : (-(1 / (2 * γ)) + -(v / γ)) * γ = -(1 / 2) - v := by field_simp; ring
      rw [e]; linarith
    · rw [← mul_le_mul_iff_of_pos_right hγ]
      have e : (-(1 / (2 * γ)) + v / γ) * γ = -(1 / 2) + v := by field_simp
      rw [e]; linarith

lemma measurableSet_cellAnnulus (γ v : ℝ) (x₀ : Plane) : MeasurableSet (cellAnnulus γ v x₀) := by
  have : cellAnnulus γ v x₀ = (fun x => ‖x - x₀‖) ⁻¹' Set.Icc (refRadius γ * exp (-(v / γ)))
      (refRadius γ * exp (v / γ)) := rfl
  rw [this]
  exact (measurable_norm.comp (measurable_id.sub_const _)) measurableSet_Icc

/-- The gap constant `c_v = (v/(2+v))²`. -/
def gapC (v : ℝ) : ℝ := (v / (2 + v)) ^ 2

/-- The sup bound `S = (1 - c_v)/(βe) + 2γ`, `β = (2-γ)/(1+γ)`. -/
def outS (v γ : ℝ) : ℝ := (1 - gapC v) / ((2 - γ) / (1 + γ) * exp 1) + 2 * γ

lemma gapC_pos {v : ℝ} (hv : 0 < v) : 0 < gapC v := by unfold gapC; positivity

lemma gapC_lt_one {v : ℝ} (hv : 0 < v) : gapC v < 1 := by
  unfold gapC
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith

/-- Pointwise bound off the annulus inside the unit disc:
`G₁(x)^Q ≤ (S/(2πγ))^Q |x|^{γ-2}`. -/
lemma freeKernel_rpow_le_off {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hv4 : v ≤ 1 / 4)
    (hγv : γ ≤ v / 3) {x : Plane} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) (hxA : x ∉ cellAnnulus γ v 0) :
    freeKernel 1 x ^ Exps.Q γ ≤ (outS v γ / (2 * π * γ)) ^ Exps.Q γ * ‖x‖ ^ (γ - 2) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set τ := -log ‖x‖ with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ, neg_nonneg]; exact log_nonpos hn.le hx1
  set s := γ * τ with hs
  have hs0 : 0 ≤ s := mul_nonneg hγ.le hτ0
  have hQ : 0 < Exps.Q γ := Exps.Q_pos hγ
  have hγQ : γ * Exps.Q γ = 1 + γ := by rw [Exps.gamma_mul_Q hγ]; rfl
  set β := (2 - γ) / (1 + γ) with hβ
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hβ2 : β ≤ 2 := by rw [hβ, div_le_iff₀ (by linarith)]; linarith
  have hβ3 : 2 - 3 * γ ≤ β := by
    rw [hβ, le_div_iff₀ (by linarith)]; nlinarith
  -- `G ≤ (s + 2γ)/(2πγ)`
  have hG : freeKernel 1 x ≤ (s + 2 * γ) / (2 * π * γ) := by
    have h := abs_besselK0_sub_logPlus_le hn
    have hlog : log ‖x‖⁻¹ = τ := by rw [Real.log_inv]
    rw [hlog, max_eq_right hτ0] at h
    have hK : besselK0 ‖x‖ ≤ τ + 2 := by linarith [(abs_le.1 h).2]
    rw [freeKernel, one_mul, hs]
    rw [show (γ * τ + 2 * γ) / (2 * π * γ) = (2 * π)⁻¹ * (τ + 2) by field_simp]
    gcongr
  -- the window: `|βs - 1| ≥ v`
  have hwin : v ≤ |β * s - 1| := by
    have hA := (mem_cellAnnulus_iff hγ hx).not.1 hxA
    have hsx : -(γ * log ‖x‖) = s := by rw [hs, hτ]; ring
    rw [hsx] at hA
    rcases not_and_or.1 hA with h | h
    · push Not at h
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
      nlinarith
    · push Not at h
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  have hse : s * exp (-(β * s)) ≤ (1 - gapC v) / (β * exp 1) := by
    have h := mul_exp_neg_le hv (mul_nonneg hβ0.le hs0) hwin
    rw [show (1 - gapC v) / (β * exp 1) = ((1 - (v / (2 + v)) ^ 2) * exp (-1)) / β by
      rw [gapC, Real.exp_neg]; field_simp]
    rw [le_div_iff₀ hβ0]
    linarith
  have hbound : (s + 2 * γ) * exp (-(β * s)) ≤ outS v γ := by
    have h1 : 2 * γ * exp (-(β * s)) ≤ 2 * γ := by
      have : exp (-(β * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hβ0.le hs0
      nlinarith
    rw [outS, ← hβ]
    nlinarith
  -- assemble
  have hxpow : ‖x‖ ^ (2 - γ) = exp (-(β * s)) ^ Exps.Q γ := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hn]
    congr 1
    rw [hs, hβ, hτ]
    have : (2 - γ) / (1 + γ) * (γ * -log ‖x‖) * Exps.Q γ =
        (2 - γ) / (1 + γ) * (γ * Exps.Q γ) * -log ‖x‖ := by ring
    rw [neg_mul, this, hγQ]
    field_simp
  have hmain : freeKernel 1 x ^ Exps.Q γ * ‖x‖ ^ (2 - γ) ≤ (outS v γ / (2 * π * γ)) ^ Exps.Q γ := by
    rw [hxpow, ← Real.mul_rpow (freeKernel_nonneg _ _) (exp_pos _).le]
    gcongr
    · exact mul_nonneg (freeKernel_nonneg _ _) (exp_pos _).le
    calc freeKernel 1 x * exp (-(β * s)) ≤ (s + 2 * γ) / (2 * π * γ) * exp (-(β * s)) := by
          gcongr
      _ = (s + 2 * γ) * exp (-(β * s)) / (2 * π * γ) := by ring
      _ ≤ outS v γ / (2 * π * γ) := by gcongr
  have hsplit : ‖x‖ ^ (γ - 2) * ‖x‖ ^ (2 - γ) = 1 := by
    rw [← Real.rpow_add hn]; norm_num
  calc freeKernel 1 x ^ Exps.Q γ = freeKernel 1 x ^ Exps.Q γ * ‖x‖ ^ (2 - γ) * ‖x‖ ^ (γ - 2) := by
        rw [mul_assoc, mul_comm (‖x‖ ^ (2 - γ)), hsplit, mul_one]
    _ ≤ _ := by gcongr

lemma outS_pos {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (hγ2 : γ < 2) : 0 < outS v γ := by
  have := gapC_lt_one hv
  have : 0 < (2 - γ) / (1 + γ) * exp 1 := by
    have : 0 < (2 - γ) / (1 + γ) := div_pos (by linarith) (by linarith)
    positivity
  unfold outS
  have : 0 < (1 - gapC v) / ((2 - γ) / (1 + γ) * exp 1) := div_pos (by linarith) this
  linarith

/-- The radial majorant `1_{r ≤ 1} r^{γ-2}`. -/
def radMaj (γ r : ℝ) : ℝ := (Set.Iic (1 : ℝ)).indicator (fun r => r ^ (γ - 2)) r

lemma radMaj_eq_on {γ : ℝ} : Set.EqOn (fun r => r * radMaj γ r)
    ((Set.Iic (1 : ℝ)).indicator (fun r => r ^ (γ - 1))) (Set.Ioi 0) := by
  intro r hr
  have hr : 0 < r := hr
  simp only [radMaj, Set.indicator]
  split_ifs
  · rw [show γ - 1 = 1 + (γ - 2) by ring, Real.rpow_add hr, Real.rpow_one]
  · simp

lemma integrableOn_radMaj {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun r => r * radMaj γ r) (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun ?_ radMaj_eq_on.symm measurableSet_Ioi
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)).1

lemma integral_radMaj {γ : ℝ} (hγ : 0 < γ) :
    ∫ r in Set.Ioi (0 : ℝ), r * radMaj γ r = 1 / γ := by
  rw [setIntegral_congr_fun measurableSet_Ioi radMaj_eq_on, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
  rw [show γ - 1 + 1 = γ by ring, Real.one_rpow, Real.zero_rpow hγ.ne']
  ring

lemma integrable_radMaj {γ : ℝ} (hγ : 0 < γ) : Integrable (fun x : Plane => radMaj γ ‖x‖) :=
  integrable_radial_iff.2 (integrableOn_radMaj hγ)

lemma integral_plane_radMaj {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : Plane, radMaj γ ‖x‖ = 2 * π / γ := by
  rw [integral_radial, integral_radMaj hγ]; ring

lemma freeKernel_one_le_one {x : Plane} (hx : 1 ≤ ‖x‖) : freeKernel 1 x ≤ 1 := by
  have hn : 0 < ‖x‖ := by linarith
  have h := abs_besselK0_sub_logPlus_le hn
  have hl : log ‖x‖⁻¹ ≤ 0 := by rw [Real.log_inv, neg_nonpos]; exact log_nonneg hx
  rw [max_eq_left hl, sub_zero] at h
  have hK : besselK0 ‖x‖ ≤ 2 := (abs_le.1 h).2
  rw [freeKernel, one_mul]
  have : (2 * π)⁻¹ * besselK0 ‖x‖ ≤ (2 * π)⁻¹ * 2 := by gcongr
  have hpi : (2 * π)⁻¹ * 2 ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith [pi_gt_three]
  linarith

/-- `∫_{off annulus} G₁^Q ≤ 1 + (S/(2πγ))^Q · 2π/γ`. -/
lemma integral_off_le {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hv4 : v ≤ 1 / 4) (hγv : γ ≤ v / 3) :
    ∫ x in (cellAnnulus γ v 0)ᶜ, freeKernel 1 x ^ Exps.Q γ ≤
      1 + (outS v γ / (2 * π * γ)) ^ Exps.Q γ * (2 * π / γ) := by
  set M := (outS v γ / (2 * π * γ)) ^ Exps.Q γ with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (div_nonneg (outS_pos hv hγ (by linarith)).le
    (by positivity)) _
  have hQ1 : 1 ≤ Exps.Q γ := (Exps.one_lt_Q hγ).le
  have hint : Integrable (fun x : Plane => M * radMaj γ ‖x‖ + freeKernel 1 x) :=
    ((integrable_radMaj hγ).const_mul M).add (integrable_freeKernel one_pos)
  have hA := measurableSet_cellAnnulus γ v 0
  calc ∫ x in (cellAnnulus γ v 0)ᶜ, freeKernel 1 x ^ Exps.Q γ
      ≤ ∫ x in (cellAnnulus γ v 0)ᶜ, (M * radMaj γ ‖x‖ + freeKernel 1 x) := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun x => Real.rpow_nonneg (freeKernel_nonneg _ _) _)
          hint.integrableOn ?_
        refine (ae_restrict_iff' hA.compl).2 ?_
        filter_upwards [FreeKernel.ae_ne_zero_plane] with x hx hxA
        have hG0 := freeKernel_nonneg 1 x
        rcases le_or_gt ‖x‖ 1 with h1 | h1
        · have := freeKernel_rpow_le_off hγ hv hv4 hγv hx h1 hxA
          have hr : radMaj γ ‖x‖ = ‖x‖ ^ (γ - 2) := by
            simp [radMaj, Set.indicator, h1]
          rw [hr]; linarith
        · have hr : radMaj γ ‖x‖ = 0 := by
            simp [radMaj, Set.indicator, not_le.2 h1]
          rw [hr, mul_zero, zero_add]
          have hG1 := freeKernel_one_le_one h1.le
          have hGp := freeKernel_pos one_pos hx
          calc freeKernel 1 x ^ Exps.Q γ ≤ freeKernel 1 x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hGp hG1 hQ1
            _ = freeKernel 1 x := Real.rpow_one _
    _ ≤ ∫ x, (M * radMaj γ ‖x‖ + freeKernel 1 x) := by
        refine setIntegral_le_integral hint (Eventually.of_forall fun x => ?_)
        have : 0 ≤ radMaj γ ‖x‖ := by
          simp only [radMaj, Set.indicator]
          split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
        exact add_nonneg (mul_nonneg hM0 this) (freeKernel_nonneg _ _)
    _ = 1 + M * (2 * π / γ) := by
        rw [integral_add ((integrable_radMaj hγ).const_mul M) (integrable_freeKernel one_pos),
          integral_const_mul, integral_plane_radMaj hγ, integral_freeKernel one_pos]
        ring

/-- `‖G₁ 1_{off annulus}‖_Q ≤ 1 + (S/(2πγ)) (2π/γ)^{1/Q}`. -/
lemma norm_off_le {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hv4 : v ≤ 1 / 4) (hγv : γ ≤ v / 3) :
    (∫ x in (cellAnnulus γ v 0)ᶜ, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) ≤
      1 + outS v γ / (2 * π * γ) * (2 * π / γ) ^ (1 / Exps.Q γ) := by
  have hQ := Exps.Q_pos hγ
  have hQ1 : 1 / Exps.Q γ ≤ 1 := by rw [div_le_one hQ]; exact (Exps.one_lt_Q hγ).le
  have hS : 0 ≤ outS v γ / (2 * π * γ) :=
    div_nonneg (outS_pos hv hγ (by linarith)).le (by positivity)
  have h0 : 0 ≤ ∫ x in (cellAnnulus γ v 0)ᶜ, freeKernel 1 x ^ Exps.Q γ :=
    setIntegral_nonneg (measurableSet_cellAnnulus γ v 0).compl fun x _ =>
      Real.rpow_nonneg (freeKernel_nonneg _ _) _
  calc _ ≤ (1 + (outS v γ / (2 * π * γ)) ^ Exps.Q γ * (2 * π / γ)) ^ (1 / Exps.Q γ) :=
        Real.rpow_le_rpow h0 (integral_off_le hγ hv hv4 hγv) (by positivity)
    _ ≤ 1 ^ (1 / Exps.Q γ) + ((outS v γ / (2 * π * γ)) ^ Exps.Q γ * (2 * π / γ)) ^ (1 / Exps.Q γ) :=
        Real.rpow_add_le_add_rpow zero_le_one (by positivity) (by positivity) hQ1
    _ = _ := by
        rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS,
          mul_one_div_cancel hQ.ne', Real.rpow_one]

lemma tendsto_rpow_gamma :
    Tendsto (fun γ : ℝ => (2 * π / γ) ^ (γ / (1 + γ))) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun γ : ℝ => log γ * γ) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    simpa only [Real.rpow_one] using this
  have hlin : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hden : Tendsto (fun γ : ℝ => 1 + γ) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlin
  have hexp : Tendsto (fun γ : ℝ => (log (2 * π) * γ - log γ * γ) / (1 + γ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((hlin.const_mul (log (2 * π))).sub hlog).div hden one_ne_zero
    rw [mul_zero, sub_zero, zero_div] at this
    exact this
  have := (Real.continuous_exp.tendsto 0).comp hexp
  rw [Real.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hγ.ne']
  congr 1
  field_simp

/-- For fixed `v`, eventually `‖G₁ 1_{off annulus}‖_Q ≤ (1 - c_v/2) Q/(4πe)`. -/
lemma eventually_norm_off_le {v : ℝ} (hv : 0 < v) (hv4 : v ≤ 1 / 4) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      (∫ x in (cellAnnulus γ v 0)ᶜ, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) ≤
        (1 - gapC v / 2) * (Exps.Q γ / (4 * π * exp 1)) := by
  set c := gapC v
  have hc := gapC_pos hv
  -- the scaled left side
  set F : ℝ → ℝ := fun γ => γ + outS v γ / (2 * π) * (2 * π / γ) ^ (γ / (1 + γ))
  set R : ℝ → ℝ := fun γ => (1 - c / 2) * (1 + γ) / (4 * π * exp 1)
  have hlin : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hS : Tendsto (fun γ => outS v γ) (𝓝[>] 0) (𝓝 ((1 - c) / (2 * exp 1))) := by
    have hcont : ContinuousAt (fun γ => outS v γ) 0 := by
      unfold outS
      have h1 : ContinuousAt (fun γ : ℝ => (2 - γ) / (1 + γ) * exp 1) 0 :=
        ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (by show (1 : ℝ) + 0 ≠ 0; norm_num)).mul continuousAt_const
      exact (continuousAt_const.div h1 (by simp [(exp_pos 1).ne'])).add
        (continuousAt_const.mul continuousAt_id)
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert this using 2
    simp [outS, c]
  have hF : Tendsto F (𝓝[>] 0) (𝓝 ((1 - c) / (4 * π * exp 1))) := by
    have := hlin.add ((hS.div_const (2 * π)).mul tendsto_rpow_gamma)
    convert this using 2
    field_simp; ring
  have hR : Tendsto R (𝓝[>] 0) (𝓝 ((1 - c / 2) / (4 * π * exp 1))) := by
    have := ((tendsto_const_nhds (x := 1 - c / 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hlin)).div_const (4 * π * exp 1)
    convert this using 2
    ring
  have hlt : (1 - c) / (4 * π * exp 1) < (1 - c / 2) / (4 * π * exp 1) := by
    gcongr; linarith
  filter_upwards [hF.eventually_lt hR hlt, self_mem_nhdsWithin,
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity : (0 : ℝ) < v / 3)))]
    with γ hFR (hγ : 0 < γ) hγv
  refine (norm_off_le hγ hv hv4 hγv.le).trans ?_
  have hQ : 1 / Exps.Q γ = γ / (1 + γ) := by rw [Exps.Q, one_div_div]
  rw [hQ]
  simp only [F, R] at hFR
  rw [Exps.Q]
  have key : 1 + outS v γ / (2 * π * γ) * (2 * π / γ) ^ (γ / (1 + γ)) =
      (γ + outS v γ / (2 * π) * (2 * π / γ) ^ (γ / (1 + γ))) / γ := by
    field_simp
  have key2 : (1 - c / 2) * ((1 + γ) / γ / (4 * π * exp 1)) =
      (1 - c / 2) * (1 + γ) / (4 * π * exp 1) / γ := by
    field_simp
  rw [key, key2]
  exact div_le_div_of_nonneg_right hFR.le hγ.le

/-! ### Generic Hölder and layer-cake tools -/

lemma memLp_freeKernel_one {γ : ℝ} (hγ : 0 < γ) :
    MemLp (freeKernel 1) (ENNReal.ofReal (Exps.Q γ)) := by
  have hQ1 : 1 ≤ Exps.Q γ := (Exps.one_lt_Q hγ).le
  have hmeas : Measurable (freeKernel 1) := by
    unfold freeKernel
    exact measurable_const.mul (measurable_besselK0.comp (measurable_const.mul measurable_norm))
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  have hK : Integrable (fun x : Plane => besselK0 ‖x‖ ^ Exps.Q γ) :=
    (integrable_radial_iff (f := fun r => besselK0 r ^ Exps.Q γ)).2
      (integrableOn_r_mul_besselK0_rpow hQ1)
  refine (hK.const_mul (((2 * π)⁻¹) ^ Exps.Q γ)).congr (Eventually.of_forall fun x => ?_)
  have e : freeKernel 1 x = (2 * π)⁻¹ * besselK0 ‖x‖ := by rw [freeKernel, one_mul]
  show ((2 * π)⁻¹) ^ Exps.Q γ * besselK0 ‖x‖ ^ Exps.Q γ = ‖freeKernel 1 x‖ ^ Exps.Q γ
  rw [Real.norm_eq_abs, abs_of_nonneg (freeKernel_nonneg _ _), e,
    Real.mul_rpow (by positivity) (besselK0_nonneg _)]

lemma integrable_potPow {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) :
    Integrable fun x => Z x ^ Exps.p γ := by
  obtain ⟨hm, h0, hL, -⟩ := hZ
  have := (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top).2 hL
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  rfl

lemma potInt_nonneg {γ : ℝ} {Z : Plane → ℝ} (h0 : ∀ x, 0 ≤ Z x) (E : Set Plane) :
    0 ≤ potInt γ Z E :=
  setIntegral_nonneg_of_ae (Eventually.of_forall fun x => Real.rpow_nonneg (h0 x) _)

lemma potInt_add_compl {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) {E : Set Plane}
    (hE : MeasurableSet E) : potInt γ Z E + potInt γ Z Eᶜ = potInt γ Z Set.univ := by
  unfold potInt
  rw [integral_add_compl hE (integrable_potPow hγ hZ), Measure.restrict_univ]

lemma potInt_mono {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) {E F : Set Plane}
    (hEF : E ⊆ F) : potInt γ Z E ≤ potInt γ Z F :=
  setIntegral_mono_set (integrable_potPow hγ hZ).integrableOn
    (Eventually.of_forall fun x => Real.rpow_nonneg (hZ.2.1 x) _) (Eventually.of_forall hEF)

lemma memLp_restrict {γ : ℝ} {Z : Plane → ℝ} (hZ : Admissible γ Z) (E : Set Plane) :
    MemLp Z (ENNReal.ofReal (Exps.p γ)) (volume.restrict E) :=
  hZ.2.2.1.restrict E

/-- Hölder against `G₁` on a set. -/
lemma holder_freeKernel {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    (E : Set Plane) :
    ∫ x in E, freeKernel 1 x * Z x ≤
      (∫ x in E, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * potInt γ Z E ^ (1 / Exps.p γ) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg (Exps.holderConjugate hγ).symm
    (Eventually.of_forall fun x => freeKernel_nonneg _ _)
    (Eventually.of_forall fun x => hZ.2.1 x) ((memLp_freeKernel_one hγ).restrict E)
    (memLp_restrict hZ E)

/-- Hölder against `1` on a set of finite measure. -/
lemma holder_one {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) {E : Set Plane}
    (hE : volume E ≠ ⊤) :
    mass Z E ≤ (volume.real E) ^ (1 / Exps.Q γ) * potInt γ Z E ^ (1 / Exps.p γ) := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict E)
    (Exps.holderConjugate hγ).symm (f := fun _ => (1 : ℝ)) (g := Z)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun x => hZ.2.1 x)
    (memLp_const 1) (memLp_restrict hZ E)
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at h
  simpa [mass, potInt, measureReal_restrict_apply_univ] using h

lemma holder_one_pow {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) {E : Set Plane}
    (hE : volume E ≠ ⊤) :
    mass Z E ^ Exps.p γ ≤ (volume.real E) ^ γ * potInt γ Z E := by
  have hp := Exps.p_pos hγ
  have hm0 : 0 ≤ mass Z E := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => hZ.2.1 x)
  have h := holder_one hγ hZ hE
  have hV : 0 ≤ volume.real E := measureReal_nonneg
  have hP := potInt_nonneg (γ := γ) hZ.2.1 E
  calc mass Z E ^ Exps.p γ ≤ ((volume.real E) ^ (1 / Exps.Q γ) * potInt γ Z E ^ (1 / Exps.p γ))
        ^ Exps.p γ := Real.rpow_le_rpow hm0 h hp.le
    _ = (volume.real E) ^ γ * potInt γ Z E := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hV, ← Real.rpow_mul hP,
          one_div_mul_cancel hp.ne', Real.rpow_one]
        congr 2
        rw [Exps.Q, Exps.p]; field_simp

lemma integrableOn_of_finite {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    {E : Set Plane} (hE : volume E ≠ ⊤) : IntegrableOn Z E := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  exact (memLp_restrict hZ E).integrable (by simp [Exps.p]; linarith)

lemma cellAnnulus_subset (γ v : ℝ) :
    cellAnnulus γ v 0 ⊆ closedBall 0 (refRadius γ * exp (v / γ)) := fun x hx => by
  simpa [cellAnnulus] using hx.2

lemma volume_cellAnnulus_ne_top (γ v : ℝ) : volume (cellAnnulus γ v 0) ≠ ⊤ :=
  ((measure_mono (cellAnnulus_subset γ v)).trans_lt measure_closedBall_lt_top).ne

lemma volume_real_closedBall (r : ℝ) (hr : 0 < r) :
    volume.real (closedBall (0 : Plane) r) = π * r ^ 2 := by
  rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
    volume_real_ball_plane' 0 hr]

lemma volume_real_cellAnnulus_le (γ v : ℝ) :
    volume.real (cellAnnulus γ v 0) ≤ π * (refRadius γ * exp (v / γ)) ^ 2 := by
  have hr : 0 < refRadius γ * exp (v / γ) := by unfold refRadius; positivity
  rw [← volume_real_closedBall _ hr]
  exact measureReal_mono (cellAnnulus_subset γ v) measure_closedBall_lt_top.ne

/-- On the annulus, `|4πγ G₁(x) - 1| ≤ 2v + 4γ`. -/
lemma freeKernel_on_cellAnnulus {γ v : ℝ} (hγ : 0 < γ) (hv4 : v ≤ 1 / 4) {x : Plane}
    (hx : x ∈ cellAnnulus γ v 0) : |4 * π * γ * freeKernel 1 x - 1| ≤ 2 * v + 4 * γ := by
  have hx0 : x ≠ 0 := by
    intro h
    have := hx.1
    simp only [h, sub_zero, norm_zero] at this
    have : 0 < refRadius γ * exp (-(v / γ)) := by unfold refRadius; positivity
    linarith
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨h1, h2⟩ := (mem_cellAnnulus_iff hγ hx0).1 hx
  set τ := -log ‖x‖
  have hτ0 : 0 ≤ τ := by nlinarith
  have h := abs_besselK0_sub_logPlus_le hn
  rw [Real.log_inv, max_eq_right hτ0] at h
  have e : 4 * π * γ * freeKernel 1 x - 1 = 2 * γ * (besselK0 ‖x‖ - τ) + (2 * (γ * τ) - 1) := by
    rw [freeKernel, one_mul]; field_simp; ring
  rw [e]
  have hK := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith

/-- The layer-cake profile integral. -/
lemma lintegral_profile {α β a b K c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (α * (Set.Iic a).indicator 1 t +
      β * (Set.Iic b).indicator 1 t + K * exp (-(c * t))) =
      ENNReal.ofReal (α * a + β * b + K / c) := by
  have hi : ∀ a : ℝ, 0 ≤ a → IntegrableOn ((Set.Iic a).indicator (1 : ℝ → ℝ)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (Set.Iic a).indicator (1 : ℝ → ℝ) t = a := by
    intro a ha
    have hint : IntegrableOn ((Set.Iic a).indicator (1 : ℝ → ℝ)) (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
      exact integrableOn_const (by simp)
    refine ⟨hint, ?_⟩
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
    simp [Pi.one_apply, ha]
  have hexp : IntegrableOn (fun t => exp (-(c * t))) (Set.Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0
  have hexpI : ∫ t in Set.Ioi (0 : ℝ), exp (-(c * t)) = 1 / c := by
    have := integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0
    simp only [mul_zero, Real.exp_zero] at this
    simp only [← neg_mul]; rw [this]; field_simp
  have hint : IntegrableOn (fun t => α * (Set.Iic a).indicator 1 t +
      β * (Set.Iic b).indicator 1 t + K * exp (-(c * t))) (Set.Ioi 0) :=
    (((hi a ha).1.const_mul α).add ((hi b hb).1.const_mul β)).add (hexp.const_mul K)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    have h1 : IntegrableOn (fun t => α * (Set.Iic a).indicator 1 t) (Set.Ioi 0) :=
      (hi a ha).1.const_mul α
    have h2 : IntegrableOn (fun t => β * (Set.Iic b).indicator 1 t) (Set.Ioi 0) :=
      (hi b hb).1.const_mul β
    have h3 : IntegrableOn (fun t => K * exp (-(c * t))) (Set.Ioi 0) := hexp.const_mul K
    rw [integral_add (f := fun t => α * (Set.Iic a).indicator 1 t + β * (Set.Iic b).indicator 1 t)
      (h1.add h2) h3, integral_add h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul, (hi a ha).2, (hi b hb).2, hexpI]
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    have h1 : 0 ≤ (Set.Iic a).indicator (1 : ℝ → ℝ) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : 0 ≤ (Set.Iic b).indicator (1 : ℝ → ℝ) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    positivity

/-- Layer cake for `Z F(φ)` on `A`, `F(s) = ∫₀ˢ w`, with level sets `{φ > t}` inside `S t`. -/
lemma layer_cake_le {Z φ : Plane → ℝ} (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) {A : Set Plane} (hA : MeasurableSet A)
    (hZA : IntegrableOn Z A) (S : ℝ → Set Plane) (hS : ∀ t > 0, {x | t < φ x} ⊆ S t)
    (hSm : ∀ t, MeasurableSet (S t)) (w F : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hwi : ∀ t > 0, IntervalIntegrable w volume 0 t) (hF : ∀ s, 0 ≤ s → F s = ∫ t in (0 : ℝ)..s, w t)
    (hFm : Measurable F) :
    ∫⁻ x in A, ENNReal.ofReal (Z x * F (φ x)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (mass Z (A ∩ S t) * w t) := by
  set ν := (volume.restrict A).withDensity fun x => ENNReal.ofReal (Z x)
  have hZm' : Measurable fun x => ENNReal.ofReal (Z x) := ENNReal.measurable_ofReal.comp hZm
  have hlhs : ∫⁻ x in A, ENNReal.ofReal (Z x * F (φ x)) =
      ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..φ x, w t) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hZm'.aemeasurable]
    · refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (hZ0 x), hF _ (hφ0 x)]
    · refine (ENNReal.measurable_ofReal.comp (hFm.comp hφm)).aemeasurable.congr
        (Eventually.of_forall fun x => ?_)
      simp only [Function.comp, hF _ (hφ0 x)]
  rw [hlhs, lintegral_comp_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hφ0)
    hφm.aemeasurable hwi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => hw0 t (le_of_lt ht)))]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hν : ν {x | t < φ x} ≤ ENNReal.ofReal (mass Z (A ∩ S t)) := by
    calc ν {x | t < φ x} ≤ ν (S t) := measure_mono (hS t ht)
      _ = ∫⁻ x in S t ∩ A, ENNReal.ofReal (Z x) := by
          rw [withDensity_apply _ (hSm t), Measure.restrict_restrict (hSm t)]
      _ = ENNReal.ofReal (mass Z (A ∩ S t)) := by
          rw [mass, Set.inter_comm, ofReal_integral_eq_lintegral_ofReal
            (hZA.mono_set Set.inter_subset_left) (Eventually.of_forall hZ0)]
  have hm0 : 0 ≤ mass Z (A ∩ S t) := setIntegral_nonneg_of_ae (Eventually.of_forall hZ0)
  rw [ENNReal.ofReal_mul hm0]
  gcongr

lemma integrable_freeKernel_mul {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) :
    Integrable fun x => freeKernel 1 x * Z x := by
  have := (Exps.holderConjugate hγ).symm.ennrealOfReal
  have hZp : MemLp Z (ENNReal.ofReal (Exps.p γ)) := hZ.2.2.1
  exact (memLp_freeKernel_one hγ).integrable_mul hZp

lemma potInt_eq_price_div {γ : ℝ} {Z : Plane → ℝ} {E : Set Plane} (hL : 0 < L1 γ) :
    potInt γ Z E = price γ Z E / L1 γ := by
  rw [price]; field_simp

/-- Hölder in price form: `∫_E G₁ Z ≤ ‖G₁ 1_E‖_Q / L₁^{1/p} · 𝒫(E)^{1/p}`. -/
lemma holder_price {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) (hL : 0 < L1 γ)
    (E : Set Plane) :
    ∫ x in E, freeKernel 1 x * Z x ≤
      (∫ x in E, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) / L1 γ ^ (1 / Exps.p γ) *
        price γ Z E ^ (1 / Exps.p γ) := by
  have h := holder_freeKernel hγ hZ E
  have hP : 0 ≤ price γ Z E := mul_nonneg hL.le (potInt_nonneg hZ.2.1 E)
  rw [potInt_eq_price_div hL, Real.div_rpow hP hL.le] at h
  calc _ ≤ _ := h
    _ = _ := by ring

lemma norm_set_le_norm {γ : ℝ} (hγ : 0 < γ) (E : Set Plane) :
    (∫ x in E, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) ≤
      (∫ x, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) := by
  have hQ := Exps.Q_pos hγ
  have hint : Integrable fun x => freeKernel 1 x ^ Exps.Q γ := by
    have := (integrable_norm_rpow_iff (memLp_freeKernel_one hγ).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hQ).ne' ENNReal.ofReal_ne_top).2 (memLp_freeKernel_one hγ)
    rw [ENNReal.toReal_ofReal hQ.le] at this
    exact this.congr (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (freeKernel_nonneg _ _)])
  exact Real.rpow_le_rpow
    (setIntegral_nonneg_of_ae (Eventually.of_forall fun x => Real.rpow_nonneg (freeKernel_nonneg _ _) _))
    (setIntegral_le_integral hint (Eventually.of_forall fun x => Real.rpow_nonneg (freeKernel_nonneg _ _) _))
    (by positivity)

lemma refRadius_pos (γ : ℝ) : 0 < refRadius γ := Real.exp_pos _

lemma refRadius_sq {γ : ℝ} (hγ : 0 < γ) : refRadius γ ^ 2 = exp (-(1 / γ)) := by
  rw [refRadius, ← Real.exp_nat_mul]; congr 1; field_simp; ring

/-- Small-disc bound by Hölder: `∫_{A ∩ B(z, ρe^{-t/γ})} Z ≤ e^{-2t/p} π^{1/Q} e^{-1/p} 𝒫^{1/p}/L₁^{1/p}`. -/
lemma mass_ball_le {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) (hL : 0 < L1 γ)
    (A : Set Plane) (z : Plane) {t : ℝ} :
    mass Z (A ∩ ball z (refRadius γ * exp (-(t / γ)))) ≤
      exp (-(2 * t / Exps.p γ)) * (π ^ (1 / Exps.Q γ) * exp (-(1 / Exps.p γ)) *
        price γ Z Set.univ ^ (1 / Exps.p γ) / L1 γ ^ (1 / Exps.p γ)) := by
  set r := refRadius γ * exp (-(t / γ))
  have hr : 0 < r := by unfold r refRadius; positivity
  have hp := Exps.p_pos hγ
  have hQ := Exps.Q_pos hγ
  have hfin : volume (A ∩ ball z r) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h := holder_one hγ hZ hfin
  have hV : volume.real (A ∩ ball z r) ≤ π * r ^ 2 := by
    rw [← volume_real_ball_plane' z hr]
    exact measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne
  have hPI : potInt γ Z (A ∩ ball z r) ≤ price γ Z Set.univ / L1 γ := by
    rw [← potInt_eq_price_div hL]; exact potInt_mono hγ hZ (Set.subset_univ _)
  have hP0 : 0 ≤ price γ Z Set.univ := mul_nonneg hL.le (potInt_nonneg hZ.2.1 _)
  have hvol : (π * r ^ 2) ^ (1 / Exps.Q γ) =
      π ^ (1 / Exps.Q γ) * (exp (-(1 / Exps.p γ)) * exp (-(2 * t / Exps.p γ))) := by
    rw [Real.mul_rpow pi_pos.le (by positivity)]
    congr 1
    have e1 : r ^ 2 = exp (-((1 + 2 * t) / γ)) := by
      unfold r
      rw [mul_pow, refRadius_sq hγ, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp; ring
    rw [e1, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    rw [Exps.Q, Exps.p]; field_simp; ring
  calc mass Z (A ∩ ball z r) ≤ (volume.real (A ∩ ball z r)) ^ (1 / Exps.Q γ) *
        potInt γ Z (A ∩ ball z r) ^ (1 / Exps.p γ) := h
    _ ≤ (π * r ^ 2) ^ (1 / Exps.Q γ) * (price γ Z Set.univ / L1 γ) ^ (1 / Exps.p γ) := by
        gcongr
        all_goals first
          | exact potInt_nonneg hZ.2.1 _
          | exact Real.rpow_nonneg (potInt_nonneg hZ.2.1 _) _
    _ = _ := by
        rw [hvol, Real.div_rpow hP0 hL.le]; ring

/-- The two-region lower bound for the price of the annulus. -/
lemma potInt_ann_ge {γ v s : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) (z : Plane) :
    exp (2 * s) * mass Z (cellAnnulus γ v 0 ∩ ball z (refRadius γ * exp (-(s / γ)))) ^ Exps.p γ +
      exp (-(2 * v)) * (mass Z (cellAnnulus γ v 0) -
        mass Z (cellAnnulus γ v 0 ∩ ball z (refRadius γ * exp (-(s / γ))))) ^ Exps.p γ ≤
      (π * refRadius γ ^ 2) ^ γ * potInt γ Z (cellAnnulus γ v 0) := by
  set A := cellAnnulus γ v 0
  set B := ball z (refRadius γ * exp (-(s / γ)))
  have hρ := refRadius_pos γ
  have hAf := volume_cellAnnulus_ne_top γ v
  have hZA := integrableOn_of_finite hγ hZ hAf
  have hB : MeasurableSet B := measurableSet_ball
  have hmass : mass Z A - mass Z (A ∩ B) = mass Z (A \ B) := by
    unfold mass; rw [← integral_inter_add_sdiff hB hZA]; ring
  have hpot : potInt γ Z (A ∩ B) + potInt γ Z (A \ B) = potInt γ Z A := by
    unfold potInt
    exact integral_inter_add_sdiff hB (integrable_potPow hγ hZ).integrableOn
  rw [hmass, ← hpot]
  have hc : 0 ≤ (π * refRadius γ ^ 2) ^ γ := by positivity
  have h1 : exp (2 * s) * mass Z (A ∩ B) ^ Exps.p γ ≤ (π * refRadius γ ^ 2) ^ γ * potInt γ Z (A ∩ B) := by
    have hfin : volume (A ∩ B) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have h := holder_one_pow hγ hZ hfin
    have hr : 0 < refRadius γ * exp (-(s / γ)) := by positivity
    have hV : volume.real (A ∩ B) ≤ π * (refRadius γ * exp (-(s / γ))) ^ 2 := by
      rw [← volume_real_ball_plane' z hr]
      exact measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne
    have hVγ : volume.real (A ∩ B) ^ γ ≤ (π * refRadius γ ^ 2) ^ γ * exp (-(2 * s)) := by
      calc volume.real (A ∩ B) ^ γ ≤ (π * (refRadius γ * exp (-(s / γ))) ^ 2) ^ γ :=
            Real.rpow_le_rpow measureReal_nonneg hV hγ.le
        _ = (π * refRadius γ ^ 2) ^ γ * exp (-(2 * s)) := by
            rw [show π * (refRadius γ * exp (-(s / γ))) ^ 2 =
              (π * refRadius γ ^ 2) * exp (-(2 * s / γ)) by
                rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf]
            rw [Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
    have hP0 := potInt_nonneg (γ := γ) hZ.2.1 (A ∩ B)
    calc exp (2 * s) * mass Z (A ∩ B) ^ Exps.p γ
        ≤ exp (2 * s) * (volume.real (A ∩ B) ^ γ * potInt γ Z (A ∩ B)) := by gcongr
      _ ≤ exp (2 * s) * ((π * refRadius γ ^ 2) ^ γ * exp (-(2 * s)) * potInt γ Z (A ∩ B)) := by
          gcongr
      _ = _ := by
          rw [show exp (2 * s) * ((π * refRadius γ ^ 2) ^ γ * exp (-(2 * s)) * potInt γ Z (A ∩ B)) =
            (π * refRadius γ ^ 2) ^ γ * potInt γ Z (A ∩ B) * (exp (2 * s) * exp (-(2 * s))) by ring,
            ← Real.exp_add]
          simp
  have h2 : exp (-(2 * v)) * mass Z (A \ B) ^ Exps.p γ ≤ (π * refRadius γ ^ 2) ^ γ * potInt γ Z (A \ B) := by
    have hfin : volume (A \ B) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hAf.lt_top).ne
    have h := holder_one_pow hγ hZ hfin
    have hV : volume.real (A \ B) ≤ π * (refRadius γ * exp (v / γ)) ^ 2 :=
      (measureReal_mono Set.sdiff_subset hAf).trans (volume_real_cellAnnulus_le γ v)
    have hVγ : volume.real (A \ B) ^ γ ≤ (π * refRadius γ ^ 2) ^ γ * exp (2 * v) := by
      calc volume.real (A \ B) ^ γ ≤ (π * (refRadius γ * exp (v / γ)) ^ 2) ^ γ :=
            Real.rpow_le_rpow measureReal_nonneg hV hγ.le
        _ = (π * refRadius γ ^ 2) ^ γ * exp (2 * v) := by
            rw [show π * (refRadius γ * exp (v / γ)) ^ 2 =
              (π * refRadius γ ^ 2) * exp (2 * v / γ) by
                rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf]
            rw [Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
    have hP0 := potInt_nonneg (γ := γ) hZ.2.1 (A \ B)
    calc exp (-(2 * v)) * mass Z (A \ B) ^ Exps.p γ
        ≤ exp (-(2 * v)) * (volume.real (A \ B) ^ γ * potInt γ Z (A \ B)) := by gcongr
      _ ≤ exp (-(2 * v)) * ((π * refRadius γ ^ 2) ^ γ * exp (2 * v) * potInt γ Z (A \ B)) := by
          gcongr
      _ = _ := by
          rw [show exp (-(2 * v)) * ((π * refRadius γ ^ 2) ^ γ * exp (2 * v) * potInt γ Z (A \ B)) =
            (π * refRadius γ ^ 2) ^ γ * potInt γ Z (A \ B) * (exp (-(2 * v)) * exp (2 * v)) by ring,
            ← Real.exp_add]
          simp
  rw [mul_add]
  linarith

/-- `log(d/ρ)² ≤ log₊(d/ρ)² + log₊(ρ/d)²` with the positive part bounded by `M ≥ log(d/ρ)`. -/
lemma log_sq_le {d ρ M : ℝ} (hd : 0 ≤ d) (hρ : 0 < ρ) (hM : log (d / ρ) ≤ M) (hM0 : 0 ≤ M) :
    log (d / ρ) ^ 2 ≤ M ^ 2 + max 0 (log (ρ / d)) ^ 2 := by
  rcases le_total 0 (log (d / ρ)) with h | h
  · have : log (d / ρ) ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg (max 0 (log (ρ / d)))]
  · rcases hd.eq_or_lt with h0 | h0
    · subst h0; simp; positivity
    · have e : log (ρ / d) = -log (d / ρ) := by
        rw [← Real.log_inv, inv_div]
      rw [e, max_eq_right (by linarith)]
      nlinarith [sq_nonneg M]

/-- Level sets of `log₊(ρ/|x - z|)` are discs. -/
lemma levelSet_subset {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (z : Plane) :
    {x : Plane | t < max 0 (log (ρ / ‖x - z‖))} ⊆ ball z (ρ * exp (-t)) := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  have hlt : t < log (ρ / ‖x - z‖) := by
    rcases le_total 0 (log (ρ / ‖x - z‖)) with h | h
    · rwa [max_eq_right h] at hx
    · rw [max_eq_left h] at hx; linarith
  have hd : 0 < ‖x - z‖ := by
    by_contra h
    have : ‖x - z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, div_zero, Real.log_zero] at hlt; linarith
  rw [mem_ball, dist_eq_norm]
  have := Real.exp_lt_exp.2 hlt
  rw [Real.exp_log (by positivity), lt_div_iff₀ hd] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
  linarith

/-- Hilbert–Schmidt kernel bound: `(G_u(x-y) - G_u(ρ))² ≤ log(|x-y|/ρ)²` for `x ≠ y`. -/
lemma hs_kernel_le {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) {x y : Plane} (hxy : x ≠ y) :
    (freeKernel u (x - y) - (2 * π)⁻¹ * besselK0 (u * ρ)) ^ 2 ≤ log (‖x - y‖ / ρ) ^ 2 := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h := abs_besselK0_sub_le (mul_pos hu hd) (mul_pos hu hρ)
  rw [Real.log_mul hu.ne' hd.ne', Real.log_mul hu.ne' hρ.ne', add_sub_add_left_eq_sub,
    ← Real.log_div hd.ne' hρ.ne'] at h
  rw [freeKernel, ← mul_sub, mul_pow]
  have hc : ((2 * π)⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith [pi_gt_three]
  have : (besselK0 (u * ‖x - y‖) - besselK0 (u * ρ)) ^ 2 ≤ log (‖x - y‖ / ρ) ^ 2 := by
    rw [← sq_abs, ← sq_abs (log _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ((2 * π)⁻¹) ^ 2 * (besselK0 (u * ‖x - y‖) - besselK0 (u * ρ)) ^ 2
      ≤ 1 * log (‖x - y‖ / ρ) ^ 2 := mul_le_mul hc this (sq_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma rpow_inv_p_le {x γ : ℝ} (hx : 0 ≤ x) (hγ : 0 < γ) : x ^ (1 / Exps.p γ) ≤ x + γ := by
  have h := rpow_inv_le_add hx (Exps.one_lt_p hγ).le
  have : 1 - 1 / Exps.p γ ≤ γ := by
    rw [Exps.p, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-! ### Asymptotics along `𝔘` -/

section Seq

variable {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))

include hγ hγ0 in
lemma tendsto_within : Tendsto γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩

include hγ hγ0 in
lemma eventually_L1_pos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < L1 (γ n) := by
  obtain ⟨c, hc, h⟩ := L1_lower
  filter_upwards [(tendsto_order.1 hγ0).2 1 one_pos] with n hn
  exact lt_of_lt_of_le (div_pos hc (hγ n)) (h _ (hγ n) hn.le)

include hγ hγ0 in
lemma tendsto_Q_atTop : Tendsto (fun n => Exps.Q (γ n)) (𝔘 : Filter ℕ) atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_inv_nhdsGT_zero.comp (tendsto_within hγ hγ0))
  show (γ n)⁻¹ ≤ (1 + γ n) / γ n
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [hγ n]) (hγ n).le

include hγ hγ0 in
lemma tendsto_p : Tendsto (fun n => Exps.p (γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  simpa [Exps.p] using (tendsto_const_nhds (x := (1 : ℝ))).add hγ0

include hγ hγ0 in
/-- `Λ/q → 1` with `Λ = L₁^{1/p}`, `q = Q/(4πe)`. -/
lemma tendsto_Lam : Tendsto (fun n => L1 (γ n) ^ (1 / Exps.p (γ n)) /
    (Exps.Q (γ n) / (4 * π * exp 1))) (𝔘 : Filter ℕ) (𝓝 1) :=
  L1_asymp.comp (tendsto_within hγ hγ0)

include hγ hγ0 in
lemma tendsto_N_Lam : Tendsto (fun n => (∫ x, freeKernel 1 x ^ Exps.Q (γ n)) ^ (1 / Exps.Q (γ n)) /
    L1 (γ n) ^ (1 / Exps.p (γ n))) (𝔘 : Filter ℕ) (𝓝 1) := by
  have hN := tendsto_norm_freeKernel_one.comp (tendsto_Q_atTop hγ hγ0)
  have := hN.div (tendsto_Lam hγ hγ0) one_ne_zero
  rw [div_one] at this
  refine this.congr fun n => ?_
  have hq : 0 < Exps.Q (γ n) / (4 * π * exp 1) := div_pos (Exps.Q_pos (hγ n)) (by positivity)
  simp only [Pi.div_apply, Function.comp_apply]
  exact div_div_div_cancel_right₀ hq.ne' _ _

include hγ hγ0 in
lemma tendsto_q_Lam : Tendsto (fun n => Exps.Q (γ n) / (4 * π * exp 1) /
    L1 (γ n) ^ (1 / Exps.p (γ n))) (𝔘 : Filter ℕ) (𝓝 1) := by
  have := (tendsto_Lam hγ hγ0).inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr fun n => ?_
  rw [inv_div]

variable {Z : ℕ → Plane → ℝ} (hZ : ∀ n, Admissible (γ n) (Z n))
  (hprice : IsO1 fun n => price (γ n) (Z n) Set.univ - 1)
  (hrow : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 1 - ε ≤ ∫ x, freeKernel 1 x * Z n x)

lemma price_nonneg' {g : ℝ} {W : Plane → ℝ} (hW : ∀ x, 0 ≤ W x) (E : Set Plane) :
    0 ≤ price g W E :=
  mul_nonneg ENNReal.toReal_nonneg (potInt_nonneg hW E)

include hprice in
lemma tendsto_price : Tendsto (fun n => price (γ n) (Z n) Set.univ) (𝔘 : Filter ℕ) (𝓝 1) :=
  tendsto_sub_nhds_zero_iff.1 hprice

include hγ hγ0 hZ hprice hrow in
/-- Step 1: for fixed `0 < v ≤ 1/4` the price off the annulus tends to zero. -/
lemma tendsto_price_off {v : ℝ} (hv : 0 < v) (hv4 : v ≤ 1 / 4) :
    Tendsto (fun n => price (γ n) (Z n) (cellAnnulus (γ n) v 0)ᶜ) (𝔘 : Filter ℕ) (𝓝 0) := by
  set a := fun n => price (γ n) (Z n) (cellAnnulus (γ n) v 0)
  set b := fun n => price (γ n) (Z n) (cellAnnulus (γ n) v 0)ᶜ
  set P := fun n => price (γ n) (Z n) Set.univ
  set N := fun n => (∫ x, freeKernel 1 x ^ Exps.Q (γ n)) ^ (1 / Exps.Q (γ n))
  set Λ := fun n => L1 (γ n) ^ (1 / Exps.p (γ n))
  set q := fun n => Exps.Q (γ n) / (4 * π * exp 1)
  set c := gapC v
  have hc1 := gapC_lt_one hv
  have hc0 := gapC_pos hv
  have hP : Tendsto P (𝔘 : Filter ℕ) (𝓝 1) := tendsto_price hprice
  have hab : ∀ n, a n + b n = P n := fun n => by
    simp only [a, b, P, price]
    rw [← mul_add, potInt_add_compl (hγ n) (hZ n) (measurableSet_cellAnnulus _ _ _)]
  have hb0 : ∀ n, 0 ≤ b n := fun n => price_nonneg' (hZ n).2.1 _
  have hbB : IsBdd b := ⟨2, by
    filter_upwards [(tendsto_order.1 hP).2 2 (by norm_num)] with n hn
    rw [abs_of_nonneg (hb0 n)]
    have := price_nonneg' (g := γ n) (hZ n).2.1 (cellAnnulus (γ n) v 0)
    linarith [hab n]⟩
  set β := ulim b
  have hbβ : Tendsto b (𝔘 : Filter ℕ) (𝓝 β) := hbB.tendsto_ulim
  have hβ0 : 0 ≤ β := ge_of_tendsto hbβ (Eventually.of_forall hb0)
  have haβ : Tendsto a (𝔘 : Filter ℕ) (𝓝 (1 - β)) :=
    (hP.sub hbβ).congr fun n => by show P n - b n = a n; linarith [hab n]
  have hNΛ := tendsto_N_Lam hγ hγ0
  have hqΛ := tendsto_q_Lam hγ hγ0
  -- the Hölder inequality on the two pieces
  have key : ∀ᶠ n in (𝔘 : Filter ℕ), ∫ x, freeKernel 1 x * Z n x ≤
      N n / Λ n * (a n + γ n) + (1 - c / 2) * (q n / Λ n) * (b n + γ n) := by
    filter_upwards [eventually_L1_pos hγ hγ0, tendsto_within hγ hγ0 (eventually_norm_off_le hv hv4)]
      with n hL hoff
    have hA := measurableSet_cellAnnulus (γ n) v 0
    have hΛ : 0 < Λ n := Real.rpow_pos_of_pos hL _
    rw [← integral_add_compl hA (integrable_freeKernel_mul (hγ n) (hZ n))]
    have h1 := holder_price (hγ n) (hZ n) hL (cellAnnulus (γ n) v 0)
    have h2 := holder_price (hγ n) (hZ n) hL (cellAnnulus (γ n) v 0)ᶜ
    have ha0 : 0 ≤ a n := price_nonneg' (hZ n).2.1 _
    have hra := rpow_inv_p_le ha0 (hγ n)
    have hrb := rpow_inv_p_le (hb0 n) (hγ n)
    have hN0 : 0 ≤ N n := Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (freeKernel_nonneg _ _) _) _
    have hNA := norm_set_le_norm (hγ n) (cellAnnulus (γ n) v 0)
    have hc2 : 0 ≤ 1 - c / 2 := by linarith
    have hq0 : 0 ≤ q n := div_nonneg (Exps.Q_pos (hγ n)).le (by positivity)
    have e1 : ∫ x in cellAnnulus (γ n) v 0, freeKernel 1 x * Z n x ≤ N n / Λ n * (a n + γ n) :=
      calc _ ≤ _ := h1
        _ ≤ N n / Λ n * a n ^ (1 / Exps.p (γ n)) := by
            gcongr
        _ ≤ N n / Λ n * (a n + γ n) := by gcongr
    have e2 : ∫ x in (cellAnnulus (γ n) v 0)ᶜ, freeKernel 1 x * Z n x ≤
        (1 - c / 2) * (q n / Λ n) * (b n + γ n) :=
      calc _ ≤ _ := h2
        _ ≤ (1 - c / 2) * q n / Λ n * b n ^ (1 / Exps.p (γ n)) := by
            gcongr
            all_goals first | exact Real.rpow_nonneg (hb0 n) _ | exact hoff
        _ ≤ (1 - c / 2) * q n / Λ n * (b n + γ n) := by gcongr
        _ = _ := by ring
    linarith
  have hlim : Tendsto (fun n => N n / Λ n * (a n + γ n) + (1 - c / 2) * (q n / Λ n) * (b n + γ n))
      (𝔘 : Filter ℕ) (𝓝 (1 * (1 - β + 0) + (1 - c / 2) * 1 * (β + 0))) :=
    (hNΛ.mul (haβ.add hγ0)).add ((tendsto_const_nhds.mul hqΛ).mul (hbβ.add hγ0))
  have hge : ∀ ε > 0, 1 - ε ≤ 1 * (1 - β + 0) + (1 - c / 2) * 1 * (β + 0) := fun ε hε =>
    ge_of_tendsto hlim (by filter_upwards [hrow ε hε, key] with n h1 h2; linarith)
  have hβ : β = 0 := by
    have : c / 2 * β ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hge ε hε; nlinarith
    nlinarith
  rw [hβ] at hbβ
  exact hbβ

include hγ hγ0 hZ hprice hrow in
/-- The full row tends to one. -/
lemma tendsto_row : Tendsto (fun n => ∫ x, freeKernel 1 x * Z n x) (𝔘 : Filter ℕ) (𝓝 1) := by
  have hP := tendsto_price hprice
  have hU : Tendsto (fun n => (∫ x, freeKernel 1 x ^ Exps.Q (γ n)) ^ (1 / Exps.Q (γ n)) /
      L1 (γ n) ^ (1 / Exps.p (γ n)) * price (γ n) (Z n) Set.univ ^ (1 / Exps.p (γ n)))
      (𝔘 : Filter ℕ) (𝓝 (1 * 1 ^ (1 / (1 : ℝ)))) :=
    (tendsto_N_Lam hγ hγ0).mul (hP.rpow (tendsto_const_nhds.div (tendsto_p hγ hγ0) one_ne_zero)
      (Or.inl one_ne_zero))
  simp only [div_one, Real.one_rpow, mul_one] at hU
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hrow ((1 - a) / 2) (by linarith)] with n hn
    linarith
  · filter_upwards [(tendsto_order.1 hU).2 a ha, eventually_L1_pos hγ hγ0] with n hn hL
    refine lt_of_le_of_lt ?_ hn
    have := holder_price (hγ n) (hZ n) hL Set.univ
    simpa only [Measure.restrict_univ] using this

section Annulus

variable {v : ℕ → ℝ} (hv0 : ∀ n, 0 < v n) (hv4 : ∀ n, v n ≤ 1 / 4)
  (hvlim : Tendsto v (𝔘 : Filter ℕ) (𝓝 0))
  (hbout : Tendsto (fun n => price (γ n) (Z n) (cellAnnulus (γ n) (v n) 0)ᶜ) (𝔘 : Filter ℕ) (𝓝 0))

include hγ hγ0 hZ hprice hrow hbout in
/-- The row on the annulus tends to one. -/
lemma tendsto_row_ann :
    Tendsto (fun n => ∫ x in cellAnnulus (γ n) (v n) 0, freeKernel 1 x * Z n x) (𝔘 : Filter ℕ)
      (𝓝 1) := by
  have hR := tendsto_row hγ hγ0 hZ hprice hrow
  have hU : Tendsto (fun n => (∫ x, freeKernel 1 x ^ Exps.Q (γ n)) ^ (1 / Exps.Q (γ n)) /
      L1 (γ n) ^ (1 / Exps.p (γ n)) *
        price (γ n) (Z n) (cellAnnulus (γ n) (v n) 0)ᶜ ^ (1 / Exps.p (γ n)))
      (𝔘 : Filter ℕ) (𝓝 (1 * 0 ^ (1 / (1 : ℝ)))) :=
    (tendsto_N_Lam hγ hγ0).mul (hbout.rpow (tendsto_const_nhds.div (tendsto_p hγ hγ0) one_ne_zero)
      (Or.inr (by norm_num)))
  simp only [div_one, Real.zero_rpow one_ne_zero, mul_zero] at hU
  have hout : Tendsto (fun n => ∫ x in (cellAnnulus (γ n) (v n) 0)ᶜ, freeKernel 1 x * Z n x)
      (𝔘 : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall fun n => setIntegral_nonneg_of_ae (Eventually.of_forall fun x =>
        mul_nonneg (freeKernel_nonneg _ _) ((hZ n).2.1 x))) ?_
    filter_upwards [eventually_L1_pos hγ hγ0] with n hL
    refine (holder_price (hγ n) (hZ n) hL _).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (norm_set_le_norm (hγ n) _)
      (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg (price_nonneg' (hZ n).2.1 _) _)
  have := hR.sub hout
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [← integral_add_compl (measurableSet_cellAnnulus _ _ _)
    (integrable_freeKernel_mul (hγ n) (hZ n))]
  ring

include hγ hγ0 hZ hprice hrow hv4 hvlim hbout in
/-- The mass ratio `m/(4πγ)` tends to one. -/
lemma tendsto_massRatio :
    Tendsto (fun n => mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * π * γ n)) (𝔘 : Filter ℕ)
      (𝓝 1) := by
  have hRA := tendsto_row_ann hγ hγ0 hZ hprice hrow hbout
  set θ := fun n => 2 * v n + 4 * γ n
  have hθ : Tendsto θ (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using (hvlim.const_mul 2).add (hγ0.const_mul 4)
  -- `(1 - θ) X ≤ R_A ≤ (1 + θ) X`
  have hb : ∀ n, (1 - θ n) * (mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * π * γ n)) ≤
      ∫ x in cellAnnulus (γ n) (v n) 0, freeKernel 1 x * Z n x ∧
      ∫ x in cellAnnulus (γ n) (v n) 0, freeKernel 1 x * Z n x ≤
      (1 + θ n) * (mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * π * γ n)) := by
    intro n
    set A := cellAnnulus (γ n) (v n) 0
    have hA := measurableSet_cellAnnulus (γ n) (v n) 0
    have hZA := integrableOn_of_finite (hγ n) (hZ n) (volume_cellAnnulus_ne_top (γ n) (v n))
    have hGZ := (integrable_freeKernel_mul (hγ n) (hZ n)).integrableOn (s := A)
    have hc : 0 < 4 * π * γ n := by have := hγ n; positivity
    have e : ∫ x in A, freeKernel 1 x * Z n x =
        (∫ x in A, (4 * π * γ n * freeKernel 1 x) * Z n x) / (4 * π * γ n) := by
      rw [eq_div_iff hc.ne', mul_comm, ← integral_const_mul]
      congr 1; ext x; ring
    have hpt : ∀ x ∈ A, |4 * π * γ n * freeKernel 1 x - 1| ≤ θ n := fun x hx =>
      freeKernel_on_cellAnnulus (hγ n) (hv4 n) hx
    have hGZ' : IntegrableOn (fun x => (4 * π * γ n * freeKernel 1 x) * Z n x) A :=
      (hGZ.const_mul (4 * π * γ n)).congr (Eventually.of_forall fun x => by ring)
    rw [e, mass]
    constructor
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hc, ← integral_const_mul]
      refine setIntegral_mono_on (hZA.const_mul _) hGZ' hA fun x hx => ?_
      have := (abs_le.1 (hpt x hx)).1
      exact mul_le_mul_of_nonneg_right (by linarith) ((hZ n).2.1 x)
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hc, ← integral_const_mul]
      refine setIntegral_mono_on hGZ' (hZA.const_mul _) hA fun x hx => ?_
      have := (abs_le.1 (hpt x hx)).2
      exact mul_le_mul_of_nonneg_right (by linarith) ((hZ n).2.1 x)
  have hlo : Tendsto (fun n => (∫ x in cellAnnulus (γ n) (v n) 0, freeKernel 1 x * Z n x) /
      (1 + θ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
    have := hRA.div (tendsto_const_nhds.add hθ) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at this
    exact this
  have hhi : Tendsto (fun n => (∫ x in cellAnnulus (γ n) (v n) 0, freeKernel 1 x * Z n x) /
      (1 - θ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
    have := hRA.div (tendsto_const_nhds.sub hθ) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [(tendsto_order.1 hθ).1 (-1) (by norm_num)] with n hn
    rw [div_le_iff₀ (by linarith)]
    linarith [(hb n).2]
  · filter_upwards [(tendsto_order.1 hθ).2 1 (by norm_num)] with n hn
    rw [le_div_iff₀ (by linarith)]
    linarith [(hb n).1]

include hγ hγ0 hZ hprice hrow hv4 hvlim hbout in
/-- The small-disc bound with constant `2`. -/
lemma small_disc_two : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane, ∀ t : ℝ, 0 ≤ t →
    mass (Z n) (cellAnnulus (γ n) (v n) 0 ∩ ball z (refRadius (γ n) * exp (-(t / γ n)))) ≤
      2 * exp (-(2 * t / Exps.p (γ n))) * mass (Z n) (cellAnnulus (γ n) (v n) 0) := by
  have hX := tendsto_massRatio hγ hγ0 hZ hprice hrow hv4 hvlim hbout
  have hP := tendsto_price hprice
  have hp := tendsto_p hγ hγ0
  have hΛ := tendsto_Lam hγ hγ0
  set F := fun n => π ^ (γ n / (1 + γ n)) * exp (-(1 / Exps.p (γ n))) *
    price (γ n) (Z n) Set.univ ^ (1 / Exps.p (γ n)) /
    (L1 (γ n) ^ (1 / Exps.p (γ n)) / (Exps.Q (γ n) / (4 * π * exp 1)) * Exps.p (γ n) / exp 1)
  have hF : Tendsto F (𝔘 : Filter ℕ) (𝓝 1) := by
    have h1 : Tendsto (fun n => π ^ (γ n / (1 + γ n))) (𝔘 : Filter ℕ) (𝓝 (π ^ ((0 : ℝ) / (1 + 0)))) :=
      tendsto_const_nhds.rpow (hγ0.div (tendsto_const_nhds.add hγ0) (by norm_num))
        (Or.inl pi_ne_zero)
    have h2 : Tendsto (fun n => exp (-(1 / Exps.p (γ n)))) (𝔘 : Filter ℕ) (𝓝 (exp (-(1 / 1)))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.div hp one_ne_zero).neg)
    have h3 : Tendsto (fun n => price (γ n) (Z n) Set.univ ^ (1 / Exps.p (γ n))) (𝔘 : Filter ℕ)
        (𝓝 (1 ^ (1 / (1 : ℝ)))) :=
      hP.rpow (tendsto_const_nhds.div hp one_ne_zero) (Or.inl one_ne_zero)
    have h4 := ((hΛ.mul hp).div_const (exp 1))
    have := ((h1.mul h2).mul h3).div h4 (by simp)
    convert this using 2
    simp [Real.exp_neg]
  filter_upwards [(tendsto_order.1 hF).2 (3 / 2) (by norm_num),
    (tendsto_order.1 hX).1 (3 / 4) (by norm_num), eventually_L1_pos hγ hγ0] with n hFn hXn hL
  intro z t ht
  have hγn := hγ n
  have hb := mass_ball_le hγn (hZ n) hL (cellAnnulus (γ n) (v n) 0) z (t := t)
  set m := mass (Z n) (cellAnnulus (γ n) (v n) 0)
  set Y := π ^ (1 / Exps.Q (γ n)) * exp (-(1 / Exps.p (γ n))) *
    price (γ n) (Z n) Set.univ ^ (1 / Exps.p (γ n)) / L1 (γ n) ^ (1 / Exps.p (γ n))
  have hQ : 1 / Exps.Q (γ n) = γ n / (1 + γ n) := by rw [Exps.Q, one_div_div]
  have hc : 0 < 4 * π * γ n := by positivity
  have hYF : Y = F n * (4 * π * γ n) := by
    have hΛ0 : 0 < L1 (γ n) ^ (1 / Exps.p (γ n)) := Real.rpow_pos_of_pos hL _
    have hγQ : γ n * Exps.Q (γ n) = Exps.p (γ n) := Exps.gamma_mul_Q hγn
    have hQ0 := Exps.Q_pos hγn
    have key : L1 (γ n) ^ (1 / Exps.p (γ n)) / (Exps.Q (γ n) / (4 * π * exp 1)) * Exps.p (γ n) /
        exp 1 = 4 * π * γ n * L1 (γ n) ^ (1 / Exps.p (γ n)) := by
      rw [← hγQ]; field_simp
    simp only [Y, F, hQ, key]
    field_simp
  have hY : Y ≤ 2 * m := by
    have : m = m / (4 * π * γ n) * (4 * π * γ n) := by field_simp
    rw [hYF, this]
    nlinarith
  calc _ ≤ exp (-(2 * t / Exps.p (γ n))) * Y := hb
    _ ≤ exp (-(2 * t / Exps.p (γ n))) * (2 * m) := by gcongr
    _ = _ := by ring

include hγ hγ0 hZ hprice hrow hv4 hvlim hbout in
/-- For fixed `s > 0` no disc of radius `ρ e^{-s/γ}` carries a fixed fraction of the mass. -/
lemma small_fraction {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane,
      mass (Z n) (cellAnnulus (γ n) (v n) 0 ∩ ball z (refRadius (γ n) * exp (-(s / γ n)))) ≤
        δ * mass (Z n) (cellAnnulus (γ n) (v n) 0) := by
  classical
  set A := fun n => cellAnnulus (γ n) (v n) 0
  set m := fun n => mass (Z n) (A n)
  set E := fun n (z : Plane) => A n ∩ ball z (refRadius (γ n) * exp (-(s / γ n)))
  by_contra hcon
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), ∃ z, δ * m n < mass (Z n) (E n z) := by
    have := (Ultrafilter.eventually_not (f := 𝔘)).2 hcon
    filter_upwards [this] with n hn
    push Not at hn
    exact hn
  set zf : ℕ → Plane := fun n => if h : ∃ z, δ * m n < mass (Z n) (E n z) then h.choose else 0
  have hz : ∀ᶠ n in (𝔘 : Filter ℕ), δ * m n < mass (Z n) (E n (zf n)) := by
    filter_upwards [hev] with n hn
    simp only [zf, dif_pos hn]
    exact hn.choose_spec
  have hX := tendsto_massRatio hγ hγ0 hZ hprice hrow hv4 hvlim hbout
  have hm : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < m n := by
    filter_upwards [(tendsto_order.1 hX).1 0 one_pos] with n hn
    have hc : 0 < 4 * π * γ n := by have := hγ n; positivity
    exact (div_pos_iff_of_pos_right hc).1 hn
  set μ := fun n => mass (Z n) (E n (zf n)) / m n
  have hEm : ∀ n, mass (Z n) (E n (zf n)) ≤ m n := fun n =>
    setIntegral_mono_set (integrableOn_of_finite (hγ n) (hZ n) (volume_cellAnnulus_ne_top _ _))
      (Eventually.of_forall fun x => (hZ n).2.1 x) (Eventually.of_forall Set.inter_subset_left)
  have hμ : ∀ᶠ n in (𝔘 : Filter ℕ), δ ≤ μ n ∧ μ n ≤ 1 := by
    filter_upwards [hz, hm] with n h1 h2
    exact ⟨(le_div_iff₀ h2).2 h1.le, (div_le_one h2).2 (hEm n)⟩
  have hμB : IsBdd μ := ⟨1, by
    filter_upwards [hμ] with n hn
    rw [abs_le]; constructor <;> linarith [hn.1, hn.2]⟩
  set μs := ulim μ
  have hμs : Tendsto μ (𝔘 : Filter ℕ) (𝓝 μs) := hμB.tendsto_ulim
  have hμδ : δ ≤ μs := ge_of_tendsto hμs (hμ.mono fun n hn => hn.1)
  -- the two-region inequality
  set Λ := fun n => L1 (γ n) ^ (1 / Exps.p (γ n))
  set P := fun n => price (γ n) (Z n) Set.univ
  have hineq : ∀ᶠ n in (𝔘 : Filter ℕ), (Λ n * m n) ^ Exps.p (γ n) *
      (exp (2 * s) * μ n ^ Exps.p (γ n) + exp (-(2 * v n)) * (1 - μ n) ^ Exps.p (γ n)) ≤
      π ^ γ n * exp (-1) * P n := by
    filter_upwards [hm, eventually_L1_pos hγ hγ0, hμ] with n hmn hL hμn
    have hγn := hγ n
    have hp := Exps.p_pos hγn
    have h := potInt_ann_ge (s := s) hγn (hZ n) (zf n) (v := v n)
    have e1 : mass (Z n) (E n (zf n)) = μ n * m n := by simp only [μ]; field_simp
    simp only [A, m, E] at e1 h
    rw [e1] at h
    rw [show mass (Z n) (cellAnnulus (γ n) (v n) 0) - μ n * mass (Z n) (cellAnnulus (γ n) (v n) 0)
      = (1 - μ n) * mass (Z n) (cellAnnulus (γ n) (v n) 0) by ring] at h
    rw [Real.mul_rpow (by linarith [hμn.1]) hmn.le,
      Real.mul_rpow (by linarith [hμn.2]) hmn.le] at h
    have hρ : (π * refRadius (γ n) ^ 2) ^ γ n = π ^ γ n * exp (-1) := by
      rw [Real.mul_rpow pi_pos.le (by positivity), refRadius_sq hγn, ← Real.exp_mul]
      congr 2; field_simp
    have hpr : price (γ n) (Z n) (A n) ≤ P n :=
      mul_le_mul_of_nonneg_left (potInt_mono hγn (hZ n) (Set.subset_univ _)) ENNReal.toReal_nonneg
    have hΛp : Λ n ^ Exps.p (γ n) = L1 (γ n) := by
      simp only [Λ]; rw [← Real.rpow_mul hL.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) hmn.le, hΛp]
    have hmp : 0 ≤ m n ^ Exps.p (γ n) := Real.rpow_nonneg hmn.le _
    calc L1 (γ n) * m n ^ Exps.p (γ n) * (exp (2 * s) * μ n ^ Exps.p (γ n) +
          exp (-(2 * v n)) * (1 - μ n) ^ Exps.p (γ n))
        = L1 (γ n) * (exp (2 * s) * (μ n ^ Exps.p (γ n) * m n ^ Exps.p (γ n)) +
          exp (-(2 * v n)) * ((1 - μ n) ^ Exps.p (γ n) * m n ^ Exps.p (γ n))) := by ring
      _ ≤ L1 (γ n) * ((π * refRadius (γ n) ^ 2) ^ γ n * potInt (γ n) (Z n) (A n)) := by
          gcongr
      _ = (π * refRadius (γ n) ^ 2) ^ γ n * price (γ n) (Z n) (A n) := by rw [price]; ring
      _ ≤ (π * refRadius (γ n) ^ 2) ^ γ n * P n := by gcongr
      _ = _ := by rw [hρ]
  -- limits
  have hp := tendsto_p hγ hγ0
  have hΛm : Tendsto (fun n => Λ n * m n) (𝔘 : Filter ℕ) (𝓝 (exp (-1))) := by
    have := ((tendsto_Lam hγ hγ0).mul (hp.div_const (exp 1))).mul hX
    rw [one_mul, mul_one, one_div, ← Real.exp_neg] at this
    refine this.congr fun n => ?_
    have hγn := hγ n
    have hγQ : γ n * Exps.Q (γ n) = Exps.p (γ n) := Exps.gamma_mul_Q hγn
    have hQ0 := Exps.Q_pos hγn
    simp only [Λ, m, A]
    field_simp
    rw [← hγQ]; ring
  have hL : Tendsto (fun n => (Λ n * m n) ^ Exps.p (γ n) *
      (exp (2 * s) * μ n ^ Exps.p (γ n) + exp (-(2 * v n)) * (1 - μ n) ^ Exps.p (γ n)))
      (𝔘 : Filter ℕ) (𝓝 (exp (-1) ^ (1 : ℝ) * (exp (2 * s) * μs ^ (1 : ℝ) +
        exp (-(2 * 0)) * (1 - μs) ^ (1 : ℝ)))) :=
    (hΛm.rpow hp (Or.inl (exp_pos _).ne')).mul
      ((tendsto_const_nhds.mul (hμs.rpow hp (Or.inr one_pos))).add
        (((Real.continuous_exp.tendsto _).comp ((hvlim.const_mul 2).neg)).mul
          ((tendsto_const_nhds.sub hμs).rpow hp (Or.inr one_pos))))
  have hR : Tendsto (fun n => π ^ γ n * exp (-1) * P n) (𝔘 : Filter ℕ)
      (𝓝 (π ^ (0 : ℝ) * exp (-1) * 1)) :=
    ((tendsto_const_nhds.rpow hγ0 (Or.inl pi_ne_zero)).mul tendsto_const_nhds).mul
      (tendsto_price hprice)
  have hle := le_of_tendsto_of_tendsto hL hR hineq
  simp only [Real.rpow_one, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.rpow_zero,
    mul_one] at hle
  have he : 1 < exp (2 * s) := Real.one_lt_exp_iff.2 (by linarith)
  have he1 : 0 < exp (-1) := exp_pos _
  have : exp (2 * s) * μs + (1 - μs) ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  nlinarith

include hγ hγ0 hZ hprice hrow hv4 hvlim hbout in
/-- The layer profile of the disc masses: for `0 < δ ≤ T`, `ε' > 0`, eventually for all `z` and
`t > 0`, `∫_{A ∩ B(z, ρe^{-t})} Z ≤ m (1_{t ≤ δ/γ} + ε' 1_{t ≤ T/γ} + 2 e^{-T/p} e^{-γt/p})`. -/
lemma mass_profile {δ T ε' : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hε' : 0 < ε') :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane, ∀ t : ℝ, 0 < t →
      mass (Z n) (cellAnnulus (γ n) (v n) 0 ∩ ball z (refRadius (γ n) * exp (-t))) ≤
        mass (Z n) (cellAnnulus (γ n) (v n) 0) * (Set.Iic (δ / γ n)).indicator 1 t +
        ε' * mass (Z n) (cellAnnulus (γ n) (v n) 0) * (Set.Iic (T / γ n)).indicator 1 t +
        2 * exp (-(T / Exps.p (γ n))) * mass (Z n) (cellAnnulus (γ n) (v n) 0) *
          exp (-(γ n / Exps.p (γ n) * t)) := by
  filter_upwards [small_fraction hγ hγ0 hZ hprice hrow hv4 hvlim hbout (s := δ) hδ hε',
    small_disc_two hγ hγ0 hZ hprice hrow hv4 hvlim hbout] with n hfr hsd
  intro z t ht
  have hγn := hγ n
  have hp := Exps.p_pos hγn
  set A := cellAnnulus (γ n) (v n) 0
  set m := mass (Z n) A
  have hZA := integrableOn_of_finite hγn (hZ n) (volume_cellAnnulus_ne_top (γ n) (v n))
  have hmono : ∀ r r', r ≤ r' → mass (Z n) (A ∩ ball z r) ≤ mass (Z n) (A ∩ ball z r') :=
    fun r r' h => setIntegral_mono_set (hZA.mono_set Set.inter_subset_left)
      (Eventually.of_forall fun x => (hZ n).2.1 x)
      (Eventually.of_forall (Set.inter_subset_inter_right _ (ball_subset_ball h)))
  have hm0 : 0 ≤ m := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => (hZ n).2.1 x)
  have hmA : mass (Z n) (A ∩ ball z (refRadius (γ n) * exp (-t))) ≤ m :=
    setIntegral_mono_set hZA (Eventually.of_forall fun x => (hZ n).2.1 x)
      (Eventually.of_forall Set.inter_subset_left)
  have hi0 : ∀ a : ℝ, 0 ≤ (Set.Iic a).indicator (1 : ℝ → ℝ) t :=
    fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h3 : 0 ≤ 2 * exp (-(T / Exps.p (γ n))) * m * exp (-(γ n / Exps.p (γ n) * t)) := by positivity
  rcases le_or_gt t (δ / γ n) with h1 | h1
  · have : (Set.Iic (δ / γ n)).indicator (1 : ℝ → ℝ) t = 1 := by simp [h1]
    rw [this]
    have := hi0 (T / γ n)
    nlinarith [mul_nonneg (mul_nonneg hε'.le hm0) this]
  rcases le_or_gt t (T / γ n) with h2 | h2
  · have : (Set.Iic (T / γ n)).indicator (1 : ℝ → ℝ) t = 1 := by simp [h2]
    rw [this]
    have hr : refRadius (γ n) * exp (-t) ≤ refRadius (γ n) * exp (-(δ / γ n)) := by
      gcongr; exact refRadius_pos _ |>.le
    have := (hmono _ _ hr).trans (hfr z)
    have := mul_nonneg hm0 (hi0 (δ / γ n))
    nlinarith
  · have hsd' := hsd z (γ n * t) (by positivity)
    rw [show γ n * t / γ n = t by field_simp] at hsd'
    have hexp : exp (-(2 * (γ n * t) / Exps.p (γ n))) ≤
        exp (-(T / Exps.p (γ n))) * exp (-(γ n / Exps.p (γ n) * t)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : T ≤ γ n * t := by rw [div_lt_iff₀ hγn] at h2; linarith
      rw [show -(T / Exps.p (γ n)) + -(γ n / Exps.p (γ n) * t) = -((T + γ n * t) / Exps.p (γ n)) by
        field_simp; ring]
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ hp.le
      linarith
    have : mass (Z n) (A ∩ ball z (refRadius (γ n) * exp (-t))) ≤
        2 * exp (-(T / Exps.p (γ n))) * m * exp (-(γ n / Exps.p (γ n) * t)) := by
      calc _ ≤ 2 * exp (-(2 * (γ n * t) / Exps.p (γ n))) * m := hsd'
        _ ≤ 2 * (exp (-(T / Exps.p (γ n))) * exp (-(γ n / Exps.p (γ n) * t))) * m := by gcongr
        _ = _ := by ring
    have := mul_nonneg hm0 (hi0 (δ / γ n))
    have := mul_nonneg (mul_nonneg hε'.le hm0) (hi0 (T / γ n))
    linarith

lemma exists_T {η : ℝ} (hη : 0 < η) : ∃ T : ℝ, 1 ≤ T ∧ exp (-(T / 2)) ≤ η := by
  refine ⟨2 * max 1 (1 / η), by have := le_max_left 1 (1 / η); linarith, ?_⟩
  rw [show 2 * max 1 (1 / η) / 2 = max 1 (1 / η) by ring]
  have hM : 0 ≤ max 1 (1 / η) := le_trans zero_le_one (le_max_left _ _)
  calc exp (-max 1 (1 / η)) ≤ 1 / (1 + max 1 (1 / η)) := Bessel.exp_neg_le_inv_one_add hM
    _ ≤ 1 / (1 / η) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith [le_max_right 1 (1 / η)]
    _ = η := by field_simp

lemma measurable_logPlus (ρ : ℝ) (z : Plane) :
    Measurable fun x : Plane => max 0 (log (ρ / ‖x - z‖)) :=
  measurable_const.max (Real.measurable_log.comp
    (measurable_const.div (measurable_norm.comp (measurable_id.sub_const z))))

include hγ hγ0 hZ hprice hrow hv4 hvlim hbout in
/-- Vanishing logarithmic moment, uniformly in the centre. -/
lemma log_moment_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z : Plane,
      ∫⁻ x in cellAnnulus (γ n) (v n) 0,
        ENNReal.ofReal (Z n x * max 0 (log (refRadius (γ n) / ‖x - z‖))) ≤ ENNReal.ofReal ε := by
  obtain ⟨T, hT1, hT⟩ := exists_T (η := ε / (96 * π)) (by positivity)
  set δ := min T (ε / (24 * π))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  set ε' := ε / (24 * π * T)
  have hε' : 0 < ε' := by positivity
  have hX := tendsto_massRatio hγ hγ0 hZ hprice hrow hv4 hvlim hbout
  filter_upwards [mass_profile hγ hγ0 hZ hprice hrow hv4 hvlim hbout hδ (min_le_left _ _) hε',
    (tendsto_order.1 hX).2 2 (by norm_num), (tendsto_order.1 hγ0).2 1 one_pos] with n hprof hXn hγ1
  intro z
  have hγn := hγ n
  have hp := Exps.p_pos hγn
  set A := cellAnnulus (γ n) (v n) 0
  set m := mass (Z n) A
  set ρ := refRadius (γ n)
  have hm0 : 0 ≤ m := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => (hZ n).2.1 x)
  have hZA := integrableOn_of_finite hγn (hZ n) (volume_cellAnnulus_ne_top (γ n) (v n))
  have hc : 0 < γ n / Exps.p (γ n) := div_pos hγn hp
  have hlc := layer_cake_le (hZ n).1 (hZ n).2.1 (measurable_logPlus ρ z)
    (fun x => le_max_left _ _) (measurableSet_cellAnnulus _ _ _) hZA
    (fun t => ball z (ρ * exp (-t))) (fun t ht => levelSet_subset (refRadius_pos _) ht z)
    (fun t => measurableSet_ball) (fun _ => 1) (fun s => s) (fun _ _ => zero_le_one)
    (fun t _ => intervalIntegrable_const) (fun s _ => by simp) measurable_id
  refine hlc.trans ?_
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans
    (le_of_eq (lintegral_profile (α := m) (β := ε' * m) (a := δ / γ n) (b := T / γ n)
      (K := 2 * exp (-(T / Exps.p (γ n))) * m) (c := γ n / Exps.p (γ n)) hm0 (by positivity)
      (by positivity) (by positivity) (by positivity) hc)) |>.trans ?_
  · rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (by have := hprof z t ht; linarith)
  · apply ENNReal.ofReal_le_ofReal
    -- `(m/γ)(δ + ε' T + 2p e^{-T/p}) ≤ ε`
    have hmγ : m / γ n ≤ 8 * π := by
      have := hXn; rw [div_lt_iff₀ (by positivity)] at this
      rw [div_le_iff₀ hγn]; linarith
    have hp2 : Exps.p (γ n) ≤ 2 := by simp only [Exps.p]; linarith
    have heT : exp (-(T / Exps.p (γ n))) ≤ exp (-(T / 2)) := by
      apply Real.exp_le_exp.2; apply neg_le_neg
      exact div_le_div_of_nonneg_left (by linarith) hp hp2
    have e : m * (δ / γ n) + ε' * m * (T / γ n) +
        2 * exp (-(T / Exps.p (γ n))) * m / (γ n / Exps.p (γ n)) =
        m / γ n * (δ + ε' * T + 2 * Exps.p (γ n) * exp (-(T / Exps.p (γ n)))) := by
      field_simp
    rw [e]
    have hδ' : δ ≤ ε / (24 * π) := min_le_right _ _
    have hε'T : ε' * T = ε / (24 * π) := by simp only [ε']; field_simp
    have hmγ0 : 0 ≤ m / γ n := div_nonneg hm0 hγn.le
    have h3 : 2 * Exps.p (γ n) * exp (-(T / Exps.p (γ n))) ≤ 4 * (ε / (96 * π)) := by
      have := exp_pos (-(T / Exps.p (γ n)))
      nlinarith
    calc m / γ n * (δ + ε' * T + 2 * Exps.p (γ n) * exp (-(T / Exps.p (γ n))))
        ≤ 8 * π * (ε / (24 * π) + ε / (24 * π) + 4 * (ε / (96 * π))) := by
          have := exp_pos (-(T / Exps.p (γ n)))
          exact mul_le_mul hmγ (by linarith) (by positivity) (by positivity)
      _ = ε := by field_simp; ring

lemma mul_indicator_le {t a : ℝ} :
    t * (Set.Iic a).indicator (1 : ℝ → ℝ) t ≤ a * (Set.Iic a).indicator (1 : ℝ → ℝ) t := by
  by_cases h : t ≤ a
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

include hγ hγ0 hZ hprice hrow hv0 hv4 hvlim hbout in
set_option maxHeartbeats 1000000 in
/-- Vanishing squared logarithmic pair moment. -/
lemma log_pair_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ),
      ∫⁻ x in cellAnnulus (γ n) (v n) 0, ∫⁻ y in cellAnnulus (γ n) (v n) 0,
        ENNReal.ofReal (Z n x * Z n y * log (‖x - y‖ / refRadius (γ n)) ^ 2) ≤
          ENNReal.ofReal ε := by
  set K0 := 64 * π ^ 2
  have hK0 : 0 < K0 := by positivity
  obtain ⟨T, hT1, hT⟩ := exists_T (η := ε / (6 * 64 * K0)) (by positivity)
  set δ := min T (√(ε / (12 * K0)))
  have hδ : 0 < δ := lt_min (by linarith) (Real.sqrt_pos.2 (by positivity))
  have hδ2 : 2 * δ ^ 2 * K0 ≤ ε / 6 := by
    have : δ ^ 2 ≤ ε / (12 * K0) := by
      calc δ ^ 2 ≤ √(ε / (12 * K0)) ^ 2 := by
            gcongr; exact min_le_right _ _
        _ = ε / (12 * K0) := Real.sq_sqrt (by positivity)
    calc 2 * δ ^ 2 * K0 ≤ 2 * (ε / (12 * K0)) * K0 := by gcongr
      _ = ε / 6 := by field_simp; ring
  set ε' := ε / (12 * K0 * T ^ 2)
  have hε' : 0 < ε' := by positivity
  have hε'2 : 2 * ε' * T ^ 2 * K0 = ε / 6 := by simp only [ε']; field_simp; ring
  have hX := tendsto_massRatio hγ hγ0 hZ hprice hrow hv4 hvlim hbout
  have hsmall : Tendsto (fun n => (γ n * log 2 + v n) ^ 2) (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using ((hγ0.mul_const (log 2)).add hvlim).pow 2
  filter_upwards [mass_profile hγ hγ0 hZ hprice hrow hv4 hvlim hbout hδ (min_le_left _ _) hε',
    (tendsto_order.1 hX).2 2 (by norm_num), (tendsto_order.1 hγ0).2 1 one_pos,
    (tendsto_order.1 hsmall).2 (ε / (2 * K0)) (by positivity)] with n hprof hXn hγ1 hsm
  have hγn := hγ n
  have hp := Exps.p_pos hγn
  set A := cellAnnulus (γ n) (v n) 0
  set m := mass (Z n) A
  set ρ := refRadius (γ n)
  have hρ := refRadius_pos (γ n)
  set M := log 2 + v n / γ n
  have hM0 : 0 ≤ M := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := hv0 n; positivity
  set a := δ / γ n
  set b := T / γ n
  set c := γ n / Exps.p (γ n)
  have hc : 0 < c := div_pos hγn hp
  set B := 2 * a * a + 2 * b * ε' * b + 8 * exp (-(T / Exps.p (γ n))) / c / (c / 2)
  have hm0 : 0 ≤ m := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => (hZ n).2.1 x)
  have hZA := integrableOn_of_finite hγn (hZ n) (volume_cellAnnulus_ne_top (γ n) (v n))
  have hA := measurableSet_cellAnnulus (γ n) (v n) 0
  have hZm : Measurable fun y => ENNReal.ofReal (Z n y) := ENNReal.measurable_ofReal.comp (hZ n).1
  -- the squared layer cake around a centre `x`
  have hsq : ∀ x : Plane, ∫⁻ y in A, ENNReal.ofReal (Z n y * max 0 (log (ρ / ‖y - x‖)) ^ 2) ≤
      ENNReal.ofReal (m * B) := by
    intro x
    have hlc := layer_cake_le (hZ n).1 (hZ n).2.1 (measurable_logPlus ρ x)
      (fun y => le_max_left _ _) hA hZA
      (fun t => ball x (ρ * exp (-t))) (fun t ht => levelSet_subset hρ ht x)
      (fun t => measurableSet_ball) (fun t => 2 * t) (fun s => s ^ 2)
      (fun t ht => by positivity)
      (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
      (fun s _ => by rw [intervalIntegral.integral_const_mul, integral_id]; ring)
      (continuous_pow 2).measurable
    refine hlc.trans ?_
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans
      (le_of_eq (lintegral_profile (α := 2 * a * m) (β := 2 * b * ε' * m) (a := a) (b := b)
        (K := 8 * exp (-(T / Exps.p (γ n))) * m / c) (c := c / 2) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity))) |>.trans ?_
    · apply ENNReal.ofReal_le_ofReal
      have ht0 : 0 < t := ht
      have hpr := hprof x t ht0
      have h1 := mul_indicator_le (t := t) (a := a)
      have h2 := mul_indicator_le (t := t) (a := b)
      have hte : t * exp (-(c * t)) ≤ 2 / c * exp (-(c / 2 * t)) := by
        have := Bessel.mul_exp_neg_le (a := c / 2) (x := t) (by positivity)
        have e : exp (-(c * t)) = exp (-(c / 2 * t)) * exp (-(c / 2 * t)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e, ← mul_assoc]
        have := exp_pos (-(c / 2 * t))
        calc t * exp (-(c / 2 * t)) * exp (-(c / 2 * t)) ≤ 1 / (c / 2) * exp (-(c / 2 * t)) := by
              gcongr
          _ = 2 / c * exp (-(c / 2 * t)) := by field_simp
      have hi1 : 0 ≤ (Set.Iic a).indicator (1 : ℝ → ℝ) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hi2 : 0 ≤ (Set.Iic b).indicator (1 : ℝ → ℝ) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hE := exp_pos (-(T / Exps.p (γ n)))
      calc mass (Z n) (A ∩ ball x (ρ * exp (-t))) * (2 * t)
          ≤ (m * (Set.Iic a).indicator 1 t + ε' * m * (Set.Iic b).indicator 1 t +
              2 * exp (-(T / Exps.p (γ n))) * m * exp (-(c * t))) * (2 * t) := by
            gcongr
        _ = 2 * m * (t * (Set.Iic a).indicator 1 t) + 2 * ε' * m * (t * (Set.Iic b).indicator 1 t) +
              4 * exp (-(T / Exps.p (γ n))) * m * (t * exp (-(c * t))) := by ring
        _ ≤ 2 * m * (a * (Set.Iic a).indicator 1 t) + 2 * ε' * m * (b * (Set.Iic b).indicator 1 t) +
              4 * exp (-(T / Exps.p (γ n))) * m * (2 / c * exp (-(c / 2 * t))) := by
            gcongr
        _ = _ := by ring
    · apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      simp only [B]
      ring
  -- the inner integral for `x ∈ A`
  have hinner : ∀ x ∈ A, ∫⁻ y in A, ENNReal.ofReal (Z n x * Z n y * log (‖x - y‖ / ρ) ^ 2) ≤
      ENNReal.ofReal (Z n x) * ENNReal.ofReal (m * M ^ 2 + m * B) := by
    intro x hx
    have hZx := (hZ n).2.1 x
    calc ∫⁻ y in A, ENNReal.ofReal (Z n x * Z n y * log (‖x - y‖ / ρ) ^ 2)
        ≤ ∫⁻ y in A, ENNReal.ofReal (Z n x) * (ENNReal.ofReal (Z n y * M ^ 2) +
            ENNReal.ofReal (Z n y * max 0 (log (ρ / ‖y - x‖)) ^ 2)) := by
          refine setLIntegral_mono' hA fun y hy => ?_
          have hZy := (hZ n).2.1 y
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hZx]
          apply ENNReal.ofReal_le_ofReal
          have hd : log (‖x - y‖ / ρ) ≤ M := by
            rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
            · rw [← h0, zero_div, Real.log_zero]; exact hM0
            · have hxr : ‖x‖ ≤ ρ * exp (v n / γ n) := by simpa [A, cellAnnulus] using hx.2
              have hyr : ‖y‖ ≤ ρ * exp (v n / γ n) := by simpa [A, cellAnnulus] using hy.2
              have : ‖x - y‖ / ρ ≤ 2 * exp (v n / γ n) := by
                rw [div_le_iff₀ hρ]; linarith [norm_sub_le x y]
              calc log (‖x - y‖ / ρ) ≤ log (2 * exp (v n / γ n)) :=
                    Real.log_le_log (by positivity) this
                _ = M := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
          have hls := log_sq_le (norm_nonneg (x - y)) hρ hd hM0
          rw [norm_sub_rev x y] at hls
          rw [norm_sub_rev y x]
          calc Z n x * Z n y * log (‖x - y‖ / ρ) ^ 2
              = Z n x * (Z n y * log (‖x - y‖ / ρ) ^ 2) := by ring
            _ ≤ Z n x * (Z n y * (M ^ 2 + max 0 (log (ρ / ‖x - y‖)) ^ 2)) := by
                gcongr
                rw [norm_sub_rev x y]; exact hls
            _ = _ := by ring
      _ = ENNReal.ofReal (Z n x) * ((∫⁻ y in A, ENNReal.ofReal (Z n y * M ^ 2)) +
            ∫⁻ y in A, ENNReal.ofReal (Z n y * max 0 (log (ρ / ‖y - x‖)) ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left]
          exact ENNReal.measurable_ofReal.comp ((hZ n).1.mul_const _)
      _ ≤ ENNReal.ofReal (Z n x) * (ENNReal.ofReal (m * M ^ 2) + ENNReal.ofReal (m * B)) := by
          gcongr
          · rw [← ofReal_integral_eq_lintegral_ofReal (hZA.mul_const _)
              (Eventually.of_forall fun y => mul_nonneg ((hZ n).2.1 y) (sq_nonneg _)),
              integral_mul_const]
            exact le_rfl
          · exact hsq x
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (Z n x * Z n y * log (‖x - y‖ / ρ) ^ 2)
      ≤ ∫⁻ x in A, ENNReal.ofReal (Z n x) * ENNReal.ofReal (m * M ^ 2 + m * B) :=
        setLIntegral_mono' hA hinner
    _ = ENNReal.ofReal m * ENNReal.ofReal (m * M ^ 2 + m * B) := by
        rw [lintegral_mul_const _ hZm, ← ofReal_integral_eq_lintegral_ofReal hZA
          (Eventually.of_forall fun y => (hZ n).2.1 y)]
        rfl
    _ = ENNReal.ofReal (m * (m * M ^ 2 + m * B)) := by
        rw [← ENNReal.ofReal_mul hm0]
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have hmγ : m / γ n ≤ 8 * π := by
          have := hXn; rw [div_lt_iff₀ (by positivity)] at this
          rw [div_le_iff₀ hγn]; linarith
        have hmγ0 : 0 ≤ m / γ n := div_nonneg hm0 hγn.le
        have hmγ2 : (m / γ n) ^ 2 ≤ K0 := by
          calc (m / γ n) ^ 2 ≤ (8 * π) ^ 2 := by gcongr
            _ = K0 := by ring
        have hp2 : Exps.p (γ n) ≤ 2 := by simp only [Exps.p]; linarith
        have heT : exp (-(T / Exps.p (γ n))) ≤ exp (-(T / 2)) := by
          apply Real.exp_le_exp.2; apply neg_le_neg
          exact div_le_div_of_nonneg_left (by linarith) hp hp2
        have e : m * (m * M ^ 2 + m * B) = (m / γ n) ^ 2 * ((γ n * log 2 + v n) ^ 2 +
            (2 * δ ^ 2 + 2 * ε' * T ^ 2 + 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n))))) := by
          simp only [M, B, a, b, c]
          field_simp
          ring
        rw [e]
        have hE : 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n))) * K0 ≤ ε / 6 := by
          have h1 : Exps.p (γ n) ^ 2 ≤ 4 := by nlinarith
          have h2 : exp (-(T / Exps.p (γ n))) ≤ ε / (6 * 64 * K0) := heT.trans hT
          have := exp_pos (-(T / Exps.p (γ n)))
          calc 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n))) * K0
              ≤ 16 * 4 * (ε / (6 * 64 * K0)) * K0 := by gcongr
            _ = ε / 6 := by field_simp; ring
        have hS0 : 0 ≤ (γ n * log 2 + v n) ^ 2 +
            (2 * δ ^ 2 + 2 * ε' * T ^ 2 + 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n)))) := by
          have := exp_pos (-(T / Exps.p (γ n))); positivity
        calc (m / γ n) ^ 2 * ((γ n * log 2 + v n) ^ 2 +
              (2 * δ ^ 2 + 2 * ε' * T ^ 2 + 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n)))))
            ≤ K0 * ((γ n * log 2 + v n) ^ 2 +
              (2 * δ ^ 2 + 2 * ε' * T ^ 2 + 16 * Exps.p (γ n) ^ 2 * exp (-(T / Exps.p (γ n))))) :=
              mul_le_mul_of_nonneg_right hmγ2 hS0
          _ ≤ ε := by
              have : K0 * (γ n * log 2 + v n) ^ 2 ≤ ε / 2 := by
                rw [lt_div_iff₀ (by positivity)] at hsm; linarith
              nlinarith

include hγ hγ0 hZ hprice hrow hv0 hv4 hvlim hbout in
/-- Hilbert–Schmidt rank-one approximation of the annular cell, uniformly in the momentum. -/
lemma hs_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((cellAnnulus (γ n) (v n) 0).indicator (Z n) x *
        (cellAnnulus (γ n) (v n) 0).indicator (Z n) y *
        (freeKernel u (x - y) - (2 * π)⁻¹ * besselK0 (u * refRadius (γ n))) ^ 2) ≤
          ENNReal.ofReal ε := by
  filter_upwards [log_pair_small hγ hγ0 hZ hprice hrow hv0 hv4 hvlim hbout hε] with n hn
  intro u hu
  have hA := measurableSet_cellAnnulus (γ n) (v n) 0
  have hρ := refRadius_pos (γ n)
  refine le_trans ?_ hn
  rw [← lintegral_indicator hA]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ cellAnnulus (γ n) (v n) 0
  · rw [Set.indicator_of_mem (f := fun x => ∫⁻ y in cellAnnulus (γ n) (v n) 0,
      ENNReal.ofReal (Z n x * Z n y * log (‖x - y‖ / refRadius (γ n)) ^ 2)) hx,
      Set.indicator_of_mem hx, ← lintegral_indicator hA]
    refine lintegral_mono_ae ?_
    have hne : ∀ᵐ y : Plane, y ≠ x := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
      exact hy
    filter_upwards [hne] with y hy
    by_cases hyA : y ∈ cellAnnulus (γ n) (v n) 0
    · simp only [Set.indicator_of_mem hyA]
      apply ENNReal.ofReal_le_ofReal
      have := hs_kernel_le hu hρ (Ne.symm hy)
      have h0 := mul_nonneg ((hZ n).2.1 x) ((hZ n).2.1 y)
      exact mul_le_mul_of_nonneg_left this h0
    · simp [Set.indicator_of_notMem hyA]
  · simp [Set.indicator_of_notMem hx]

end Annulus

include hγ hγ0 hZ hprice hrow in
/-- Assembly: the diagonal choice of `v` and the one-scale conclusion. -/
theorem exists_oneScale : ∃ v : ℕ → ℝ, OneScale γ Z v := by
  set vk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 4)
  have hvk0 : ∀ k, 0 < vk k := fun k => by positivity
  have hvk4 : ∀ k, vk k ≤ 1 / 4 := fun k => by
    apply one_div_le_one_div_of_le (by norm_num); have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hdiag : ∀ k, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (γ n) (Z n) (cellAnnulus (γ n) (vk k) 0)ᶜ < 1 / ((k : ℝ) + 1) := fun k =>
    (tendsto_order.1 (tendsto_price_off hγ hγ0 hZ hprice hrow (hvk0 k) (hvk4 k))).2 _
      (by positivity)
  obtain ⟨κ, hκ, hκP⟩ := exists_diagonal hdiag
  have hκt : Tendsto (fun n => ((κ n : ℝ))) (𝔘 : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 hκ)
  have hinv : ∀ c : ℝ, 0 < c → Tendsto (fun n => 1 / ((κ n : ℝ) + c)) (𝔘 : Filter ℕ) (𝓝 0) :=
    fun c _ => by
      exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ c hκt)).congr
        fun n => by simp [one_div]
  set v : ℕ → ℝ := fun n => vk (κ n)
  have hv0 : ∀ n, 0 < v n := fun n => hvk0 _
  have hv4 : ∀ n, v n ≤ 1 / 4 := fun n => hvk4 _
  have hvlim : Tendsto v (𝔘 : Filter ℕ) (𝓝 0) := hinv 4 (by norm_num)
  have hbout : Tendsto (fun n => price (γ n) (Z n) (cellAnnulus (γ n) (v n) 0)ᶜ)
      (𝔘 : Filter ℕ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hinv 1 one_pos)
      (Eventually.of_forall fun n => price_nonneg' (hZ n).2.1 _) (hκP.mono fun n hn => hn.le)
  exact ⟨v,
    { v_pos := hv0
      v_lim := hvlim
      int_ann := fun n => integrableOn_of_finite (hγ n) (hZ n) (volume_cellAnnulus_ne_top _ _)
      price_out := hbout
      mass_ann := tendsto_sub_nhds_zero_iff.2
        (tendsto_massRatio hγ hγ0 hZ hprice hrow hv4 hvlim hbout)
      small_disc := ⟨2, small_disc_two hγ hγ0 hZ hprice hrow hv4 hvlim hbout⟩
      log_moment := fun ε hε => log_moment_small hγ hγ0 hZ hprice hrow hv4 hvlim hbout hε
      log_pair := fun ε hε => log_pair_small hγ hγ0 hZ hprice hrow hv0 hv4 hvlim hbout hε
      hs := fun ε hε => hs_small hγ hγ0 hZ hprice hrow hv0 hv4 hvlim hbout hε }⟩


end Seq

end OneScaleAux

end Aux

theorem one_scale (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (Z : ℕ → Plane → ℝ) (hZ : ∀ n, Admissible (γ n) (Z n))
    (hprice : IsO1 fun n => price (γ n) (Z n) Set.univ - 1)
    (hrow : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 1 - ε ≤ ∫ x, freeKernel 1 x * Z n x) :
    ∃ v : ℕ → ℝ, OneScale γ Z v :=
  OneScaleAux.exists_oneScale hγ hγ0 hZ hprice hrow

end LTFixedRank
