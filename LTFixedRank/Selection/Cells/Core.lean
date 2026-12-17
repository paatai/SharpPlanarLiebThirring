import LTFixedRank.Selection.DropLemma
import LTFixedRank.Selection.Cells.CoreCount

/-!
# One selection step in ground units

Paper, Section 2.1, second and third paragraphs. In ground units (`‖B_Z(1)‖ = 1`, row at the
origin `∫ G₁ Z ≥ 1 - b`, `b = γ^{1/5}`, price `≤ C_*`) choose a dyadic shell
`R < |x| ≤ 2R` with `e^{-4b/γ} ≤ R`, `2R ≤ e^{-2b/γ}`, of price `O(γ/b)`. The inner disc
`|x| ≤ R` keeps row and price `1 - o(1)`, and at every remaining momentum `σ ≤ 1` with
`σ^r ≥ c'` removal of the inner disc lowers the `n`-th count eigenvalue to the `(n-1)`-st one
by `o(1)` only (shell removal in the additive representation, neutral block bounded through the
drop lemma, mixed block `O(γ^{1/2})`, codimension-one interlacing).

All errors are written in `t = γ^{1/10}`: `b = t²`, `γ/b = t⁸`, `e^{-b/γ} ≤ t⁸`; the row error is
`O(t)` and the count error `O(t⁴) = o(b)`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Cells

theorem setIntegral_mul_eq_integral_indicator (A : Set Plane) (hA : MeasurableSet A)
    (g V : Plane → ℝ) : ∫ x in A, g x * V x = ∫ x, g x * A.indicator V x := by
  rw [← integral_indicator hA]
  congr 1; ext x
  by_cases hx : x ∈ A <;> simp [hx]

theorem rpow_inv_p_le_sqrt {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : x ^ (1 / Exps.p γ) ≤ √x := by
  rw [Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num) ?_
  exact one_div_le_one_div_of_le (Exps.p_pos hγ) (by simp only [Exps.p]; linarith)

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

theorem le_rpow_inv_of_rpow_le {x y p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (h : x ^ p ≤ y) :
    x ≤ y ^ (1 / p) := by
  have := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one] at this

theorem sqrt_mul_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √a * √b ≤ (a + b) / 2 := by
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem integrableOn_closedBall {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ}
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) (ρ : ℝ) : IntegrableOn Z (closedBall 0 ρ) := by
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : Plane) ρ)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  exact (hZp.restrict _).integrable (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))

/-- The constant `∫ (1 + |x|)^{-4}`. -/
def cFour : ℝ := ∫ x : Plane, (1 + ‖x‖) ^ (-(4 : ℝ))

theorem cFour_nonneg : 0 ≤ cFour := integral_nonneg fun x => by positivity

/-- `θ(γ) = L₁^{1/p} / ‖G₁‖_Q`, which tends to one. -/
def thetaRatio (γ : ℝ) : ℝ := L1 γ ^ (1 / Exps.p γ) / normG1 (Exps.Q γ)

theorem thetaRatio_nonneg (γ : ℝ) : 0 ≤ thetaRatio γ :=
  div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (normG1_nonneg _)

theorem thetaRatio_le_one {γ : ℝ} (hγ : 0 < γ) : thetaRatio γ ≤ 1 := by
  rcases eq_or_lt_of_le (normG1_nonneg (Exps.Q γ)) with h | h
  · rw [thetaRatio, ← h, div_zero]; exact zero_le_one
  · exact div_le_one_of_le₀ (L1_rpow_le_normG1 hγ) h.le

theorem tendsto_thetaRatio : Tendsto thetaRatio (𝓝[>] 0) (𝓝 1) := by
  have h1 := L1_asymp
  have h2 := tendsto_norm_freeKernel_one.comp tendsto_Q_nhdsGT
  have h := h1.div h2 one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ : 0 < γ := hγ
  have hc : Exps.Q γ / (4 * π * Real.exp 1) ≠ 0 := (div_pos (Exps.Q_pos hγ) (by positivity)).ne'
  simp only [Pi.div_apply, Function.comp, thetaRatio, normG1]
  rw [div_div_div_cancel_right₀ hc]

section Constants

variable (Cs c' c0 : ℝ)

/-- `C₁ = max(C_*, 1)/c₀`: `∫ Z^p ≤ C₁ γ`. -/
def kC1 : ℝ := max Cs 1 / c0
/-- `C₂ = 2 max(C_*, 1)/c'`: the shell error is `≤ √C₂ t⁴`. -/
def kC2 : ℝ := 2 * max Cs 1 / c'
/-- `R² ∫_{|x|>2R} Z/|x|² ≤ C₅ t⁵`. -/
def kC5 : ℝ := √(kC1 Cs c0) + 1 + 16 * cFour
/-- The count error is `≤ C₇ t⁴`. -/
def kC7 : ℝ := √(kC2 Cs c') + 8 * √(kC1 Cs c0) + kC5 Cs c0
/-- The row and count errors are `≤ A t`. -/
def kA : ℝ := 1 + √(kC1 Cs c0) + kC7 Cs c' c0

end Constants

theorem core_at {Cs c' c0 cstar : ℝ} (hc' : 0 < c') (hc0 : 0 < c0) {γ : ℝ} (hγ : 0 < γ)
    (hL1 : c0 / γ ≤ L1 γ)
    (hdrop : ∀ Z : Plane → ℝ, Admissible γ Z → ‖bsMul Z 1‖ = 1 → price γ Z Set.univ ≤ Cs →
      ‖bsMul Z (Real.exp (selB γ / γ))‖ ≤ 1 - cstar * selB γ)
    {t : ℝ} (ht : 0 < t) (hγt : γ = t ^ 10) (ht2 : t ≤ 1 / 2) (htK1 : t ≤ 1 / (kC1 Cs c0 + 1))
    (htK2 : t ≤ 1 / (kC2 Cs c' + 1)) (htK7 : t < cstar / (kC7 Cs c' c0 + 1))
    (Z : Plane → ℝ) (hZ : Admissible γ Z) (hnorm : ‖bsMul Z 1‖ = 1)
    (hprice : price γ Z Set.univ ≤ Cs) (hrow : 1 - selB γ ≤ ∫ x, freeKernel 1 x * Z x) :
    ∃ R : ℝ, 0 < R ∧
      1 - kA Cs c' c0 * t ≤ ∫ x in closedBall 0 R, freeKernel 1 x * Z x ∧
      (thetaRatio γ * max 0 (1 - kA Cs c' c0 * t)) ^ Exps.p γ ≤ price γ Z (closedBall 0 R) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 → c' ≤ σ ^ Exps.r γ → ∀ n : ℕ, 2 ≤ n →
        1 ≤ eig (bsMul Z σ) n →
        1 - kA Cs c' c0 * t ≤ eig (bsMul ((closedBall 0 R)ᶜ.indicator Z) σ) (n - 1) := by
  have hZadm := hZ
  obtain ⟨hZm, hZ0, hZp, -⟩ := hZ
  set K1 := kC1 Cs c0 with hK1def
  set K2 := kC2 Cs c' with hK2def
  set K5 := kC5 Cs c0 with hK5def
  set K7 := kC7 Cs c' c0 with hK7def
  set A := kA Cs c' c0 with hAdef
  set Cs' := max Cs 1
  have hCs' : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK1 : 0 ≤ K1 := div_nonneg hCs'.le hc0.le
  have hK2 : 0 ≤ K2 := div_nonneg (by positivity) hc'.le
  have hK5 : 0 ≤ K5 := by
    simp only [hK5def, kC5]; have := cFour_nonneg; positivity
  have hK7 : 0 ≤ K7 := by simp only [hK7def, kC7]; positivity
  have hA1 : 1 + √K1 ≤ A := by simp only [hAdef, kA]; linarith
  have ht1 : t ≤ 1 := by linarith
  have hγ1 : γ ≤ 1 := by rw [hγt]; exact pow_le_one₀ ht.le ht1
  have hpow : ∀ {m k : ℕ}, m ≤ k → t ^ k ≤ t ^ m := fun h => pow_le_pow_of_le_one ht.le ht1 h
  -- powers of `t`
  have hb : selB γ = t ^ 2 := by
    rw [selB, hγt, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have hbγ : selB γ / γ = (t ^ 8)⁻¹ := by
    rw [hb, hγt]; field_simp
  have hbγpos : 0 < selB γ / γ := by rw [hbγ]; positivity
  have ht8 : (selB γ / γ)⁻¹ = t ^ 8 := by rw [hbγ, inv_inv]
  -- the potential integral
  set N := ∫ x, Z x ^ Exps.p γ with hNdef
  have hZi := integrable_rpow_p hγ hZ0 hZp
  have hN0 : 0 ≤ N := integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) _
  have hpriceN : price γ Z Set.univ = L1 γ * N := by rw [price, potInt, setIntegral_univ]
  have hLN : L1 γ * N ≤ Cs' := by rw [← hpriceN]; exact hprice.trans (le_max_left _ _)
  have hNle : N ≤ K1 * γ := by
    have h1 : c0 / γ * N ≤ L1 γ * N := mul_le_mul_of_nonneg_right hL1 hN0
    have := h1.trans hLN
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at this
    rw [hK1def, kC1, div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  have hK1t : K1 * t ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at htK1
    have : t * (K1 + 1) = K1 * t + t := by ring
    linarith
  have hN1 : N ≤ 1 := by
    calc N ≤ K1 * γ := hNle
      _ = K1 * t ^ 10 := by rw [hγt]
      _ ≤ K1 * t := mul_le_mul_of_nonneg_left (by simpa using hpow (show 1 ≤ 10 by norm_num)) hK1
      _ ≤ 1 := hK1t
  -- the shell
  set M := ⌊selB γ / γ⌋₊ with hMdef
  have hbγ2 : 2 ≤ selB γ / γ := by
    rw [hbγ, le_inv_comm₀ (by norm_num) (by positivity)]
    calc t ^ 8 ≤ t := by simpa using hpow (show 1 ≤ 8 by norm_num)
      _ ≤ 2⁻¹ := by linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hMge : selB γ / γ / 2 ≤ M := by
    have := Nat.lt_floor_add_one (selB γ / γ)
    linarith
  have hMle : (M : ℝ) ≤ selB γ / γ := Nat.floor_le hbγpos.le
  set r0 := Real.exp (-(4 * (selB γ / γ))) with hr0def
  have hr0 : 0 < r0 := Real.exp_pos _
  obtain ⟨k, hk, hlight⟩ := exists_light_shell (fun x => Real.rpow_nonneg (hZ0 x) (Exps.p γ))
    hZi hr0 hM1
  set R := 2 ^ k * r0 with hRdef
  have hR : 0 < R := by positivity
  have hr0R : r0 ≤ R := le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
  have h2M : (2 : ℝ) ^ M ≤ Real.exp (selB γ / γ) := by
    calc (2 : ℝ) ^ M ≤ Real.exp 1 ^ M :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
      _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (selB γ / γ) := Real.exp_le_exp.2 hMle
  have h2R : 2 * R ≤ Real.exp (-(3 * (selB γ / γ))) := by
    calc 2 * R = 2 ^ (k + 1) * r0 := by rw [hRdef, pow_succ]; ring
      _ ≤ 2 ^ M * r0 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hr0.le
      _ ≤ Real.exp (selB γ / γ) * r0 := mul_le_mul_of_nonneg_right h2M hr0.le
      _ = Real.exp (-(3 * (selB γ / γ))) := by rw [hr0def, ← Real.exp_add]; ring_nf
  have hexpb : Real.exp (-(selB γ / γ)) ≤ t ^ 8 := by
    rw [← ht8]; exact exp_neg_le_inv hbγpos
  have hexp3 : Real.exp (-(3 * (selB γ / γ))) ≤ Real.exp (-(selB γ / γ)) :=
    Real.exp_le_exp.2 (by linarith)
  have hR1 : R ≤ 1 := by
    have : Real.exp (-(selB γ / γ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hRt : R ≤ t ^ 8 := by linarith
  have hKR : Real.exp (selB γ / γ) * R ≤ t ^ 8 := by
    have h1 : Real.exp (selB γ / γ) * (2 * R) ≤ Real.exp (-(2 * (selB γ / γ))) := by
      calc Real.exp (selB γ / γ) * (2 * R)
          ≤ Real.exp (selB γ / γ) * Real.exp (-(3 * (selB γ / γ))) :=
            mul_le_mul_of_nonneg_left h2R (Real.exp_pos _).le
        _ = Real.exp (-(2 * (selB γ / γ))) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(2 * (selB γ / γ))) ≤ Real.exp (-(selB γ / γ)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (selB γ / γ) * R ≤ Real.exp (selB γ / γ) * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith
  have hlogR : Real.log R⁻¹ ≤ 4 * (selB γ / γ) := by
    calc Real.log R⁻¹ ≤ Real.log r0⁻¹ :=
          Real.log_le_log (inv_pos.2 hR) (inv_anti₀ hr0 hr0R)
      _ = 4 * (selB γ / γ) := by rw [hr0def, Real.log_inv, Real.log_exp]; ring
  have hlog0 : 0 ≤ Real.log R⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hR, hR1⟩)
  -- the inner row
  have hGZi : Integrable fun x => freeKernel 1 x * Z x := by
    have := integrable_row hγ hZ0 hZp hZm one_pos 0
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [freeKernel]
  have hrowsplit : ∫ x, freeKernel 1 x * Z x = (∫ x in closedBall 0 R, freeKernel 1 x * Z x) +
      ∫ x, freeKernel 1 x * (closedBall (0 : Plane) R)ᶜ.indicator Z x := by
    rw [← setIntegral_mul_eq_integral_indicator _ measurableSet_closedBall.compl,
      integral_add_compl measurableSet_closedBall hGZi]
  have htail := tail_row_le hγ hZm hZ0 hZi hR hR1
  have hM0N : (2 * π)⁻¹ * (Real.log R⁻¹ + 2) * N ≤ K1 * t ^ 2 := by
    have h1 : (Real.log R⁻¹ + 2) * N ≤ (4 * (selB γ / γ) + 2) * (K1 * γ) :=
      mul_le_mul (by linarith) hNle hN0 (by positivity)
    have h2 : (4 * (selB γ / γ) + 2) * (K1 * γ) = K1 * (4 * t ^ 2 + 2 * t ^ 10) := by
      rw [hb, hγt]; field_simp
    have h3 : 4 * t ^ 2 + 2 * t ^ 10 ≤ 6 * t ^ 2 := by
      have := hpow (show 2 ≤ 10 by norm_num); linarith
    have hπ : (2 * π)⁻¹ ≤ 1 / 6 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have h4 : (Real.log R⁻¹ + 2) * N ≤ K1 * (6 * t ^ 2) :=
      (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 hK1)
    calc (2 * π)⁻¹ * (Real.log R⁻¹ + 2) * N = (2 * π)⁻¹ * ((Real.log R⁻¹ + 2) * N) := by ring
      _ ≤ (1 / 6) * (K1 * (6 * t ^ 2)) := mul_le_mul hπ h4 (by positivity) (by norm_num)
      _ = K1 * t ^ 2 := by ring
  have htail' : ∫ x, freeKernel 1 x * (closedBall (0 : Plane) R)ᶜ.indicator Z x ≤ √K1 * t := by
    have hx0 : 0 ≤ (2 * π)⁻¹ * (Real.log R⁻¹ + 2) * N := by positivity
    have hK1t2 : K1 * t ^ 2 ≤ 1 := by
      have := hpow (show 1 ≤ 2 by norm_num)
      simp only [pow_one] at this
      exact (mul_le_mul_of_nonneg_left this hK1).trans hK1t
    calc _ ≤ ((2 * π)⁻¹ * (Real.log R⁻¹ + 2) * N) ^ (1 / Exps.p γ) := htail
      _ ≤ (K1 * t ^ 2) ^ (1 / Exps.p γ) :=
          Real.rpow_le_rpow hx0 hM0N (by have := Exps.p_pos hγ; positivity)
      _ ≤ √(K1 * t ^ 2) := rpow_inv_p_le_sqrt hγ hγ1 (by positivity) hK1t2
      _ = √K1 * t := by rw [Real.sqrt_mul hK1, Real.sqrt_sq ht.le]
  have hrowin : 1 - A * t ≤ ∫ x in closedBall 0 R, freeKernel 1 x * Z x := by
    have hb' : selB γ ≤ t := by
      rw [hb]; simpa using hpow (show 1 ≤ 2 by norm_num)
    have := mul_le_mul_of_nonneg_right hA1 ht.le
    linarith
  refine ⟨R, hR, hrowin, ?_, ?_⟩
  · -- the inner price
    set Zin := (closedBall (0 : Plane) R).indicator Z
    have hZinm : Measurable Zin := hZm.indicator measurableSet_closedBall
    have hZin0 : ∀ x, 0 ≤ Zin x := fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
    have hZini : Integrable fun x => Zin x ^ Exps.p γ :=
      integrable_rpow_p hγ hZin0 (hZp.indicator measurableSet_closedBall.nullMeasurableSet)
    have hhold := holder_real hγ (measurable_freeKernel 1) (freeKernel_nonneg 1)
      (integrable_freeKernel_rpow one_pos (Exps.one_lt_Q hγ).le) hZinm hZin0 hZini
    have hPin : ∫ x, Zin x ^ Exps.p γ = potInt γ Z (closedBall 0 R) := by
      rw [← potInt_indicator hγ measurableSet_closedBall, potInt, setIntegral_univ]
    rw [← setIntegral_mul_eq_integral_indicator _ measurableSet_closedBall, hPin] at hhold
    set P := potInt γ Z (closedBall 0 R)
    have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_closedBall fun x _ =>
      Real.rpow_nonneg (hZ0 x) _
    have hrow0 : 0 ≤ ∫ x in closedBall 0 R, freeKernel 1 x * Z x :=
      setIntegral_nonneg measurableSet_closedBall fun x _ =>
        mul_nonneg (freeKernel_nonneg 1 x) (hZ0 x)
    have hm : max 0 (1 - A * t) ≤ ∫ x in closedBall 0 R, freeKernel 1 x * Z x :=
      max_le hrow0 hrowin
    have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
    have hθ : thetaRatio γ * max 0 (1 - A * t) ≤ L1 γ ^ (1 / Exps.p γ) * P ^ (1 / Exps.p γ) := by
      rcases eq_or_lt_of_le (normG1_nonneg (Exps.Q γ)) with h | h
      · rw [thetaRatio, ← h, div_zero, zero_mul]; positivity
      · rw [thetaRatio, div_mul_eq_mul_div, div_le_iff₀ h]
        unfold normG1 at h ⊢
        calc L1 γ ^ (1 / Exps.p γ) * max 0 (1 - A * t)
            ≤ L1 γ ^ (1 / Exps.p γ) * ((∫ x, freeKernel 1 x ^ Exps.Q γ) ^ (1 / Exps.Q γ) *
                P ^ (1 / Exps.p γ)) :=
              mul_le_mul_of_nonneg_left (hm.trans hhold) (Real.rpow_nonneg hL0 _)
          _ = _ := by ring
    have hθ0 : 0 ≤ thetaRatio γ * max 0 (1 - A * t) :=
      mul_nonneg (thetaRatio_nonneg γ) (le_max_left _ _)
    calc (thetaRatio γ * max 0 (1 - A * t)) ^ Exps.p γ
        ≤ (L1 γ ^ (1 / Exps.p γ) * P ^ (1 / Exps.p γ)) ^ Exps.p γ :=
          Real.rpow_le_rpow hθ0 hθ (Exps.p_pos hγ).le
      _ = price γ Z (closedBall 0 R) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hP0 _),
            ← Real.rpow_mul hL0, ← Real.rpow_mul hP0, one_div_mul_cancel (Exps.p_pos hγ).ne',
            Real.rpow_one, Real.rpow_one, price]
  · -- the counts
    intro σ hσ hσ1 hσr n hn heig
    have hK : 1 ≤ Real.exp (selB γ / γ) := Real.one_le_exp hbγpos.le
    have hσK : σ ≤ Real.exp (selB γ / γ) := hσ1.trans hK
    have hmI := integrableOn_closedBall hγ hZp R
    have hmIfin : ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x) ≠ ⊤ := by
      have hi := (integrable_indicator_iff measurableSet_closedBall).2 hmI
      exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
        Set.indicator_nonneg (fun y _ => hZ0 y) x)).1 hi.2).ne
    have hwOb := lintegral_outer_le hγ hγ1 hZm hZ0 hZi (integrableOn_closedBall hγ hZp 1) hR
    have hwOfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwOb
    -- the shell norm
    set Zsh := (dyShell R).indicator Z
    have hτ : ‖bsMul Zsh σ‖ ≤ √K2 * t ^ 4 := by
      have hZshm : Measurable Zsh := hZm.indicator (measurableSet_dyShell R)
      have hZsh0 : ∀ x, 0 ≤ Zsh x := fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
      have hZshp : MemLp Zsh (ENNReal.ofReal (1 + γ)) :=
        hZp.indicator (measurableSet_dyShell R).nullMeasurableSet
      by_cases h0 : Zsh =ᵐ[volume] 0
      · rw [bsMul_eq_zero_of_ae h0, norm_zero]; positivity
      have hsb := scalar_bound hγ ⟨hZshm, hZsh0, hZshp, h0⟩ hσ
      have hpsh : price γ Zsh Set.univ ≤ K2 * c' * t ^ 8 := by
        rw [price_indicator hγ (measurableSet_dyShell R), price]
        have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
        have h1 : potInt γ Z (dyShell R) ≤ N / M := hlight
        have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
        calc L1 γ * potInt γ Z (dyShell R) ≤ L1 γ * (N / M) := mul_le_mul_of_nonneg_left h1 hL0
          _ = L1 γ * N / M := by ring
          _ ≤ Cs' / M := div_le_div_of_nonneg_right hLN hM0.le
          _ ≤ Cs' / (selB γ / γ / 2) := div_le_div_of_nonneg_left hCs'.le (by positivity) hMge
          _ = K2 * c' * t ^ 8 := by
              rw [hK2def, kC2, ← ht8]; field_simp; rfl
      have hσr0 : 0 < σ ^ Exps.r γ := Real.rpow_pos_of_pos hσ _
      have hnp : ‖bsMul Zsh σ‖ ^ Exps.p γ ≤ K2 * t ^ 8 := by
        have h3 := hsb.trans hpsh
        have h4 : 0 ≤ ‖bsMul Zsh σ‖ ^ Exps.p γ := Real.rpow_nonneg (norm_nonneg _) _
        have h6 := mul_le_mul_of_nonneg_right hσr h4
        have h7 : c' * ‖bsMul Zsh σ‖ ^ Exps.p γ ≤ c' * (K2 * t ^ 8) := by linarith
        exact le_of_mul_le_mul_left h7 hc'
      have hK2t : K2 * t ^ 8 ≤ 1 := by
        rw [le_div_iff₀ (by linarith)] at htK2
        have := hpow (show 1 ≤ 8 by norm_num)
        simp only [pow_one] at this
        have h9 : t * (K2 + 1) = K2 * t + t := by ring
        have h10 := mul_le_mul_of_nonneg_left this hK2
        linarith
      calc ‖bsMul Zsh σ‖ ≤ (K2 * t ^ 8) ^ (1 / Exps.p γ) :=
            le_rpow_inv_of_rpow_le (norm_nonneg _) (Exps.p_pos hγ) hnp
        _ ≤ √(K2 * t ^ 8) := rpow_inv_p_le_sqrt hγ hγ1 (by positivity) hK2t
        _ = √K2 * t ^ 4 := by
            rw [Real.sqrt_mul hK2, show t ^ 8 = (t ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    -- the block error
    set mI := (∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x)).toReal
    set wO := (∫⁻ x, ENNReal.ofReal
      ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2)).toReal
    have hmIeq : mI = ∫ x, (closedBall (0 : Plane) R).indicator Z x :=
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
        Set.indicator_nonneg (fun y _ => hZ0 y) x)
        (hZm.indicator measurableSet_closedBall).aestronglyMeasurable).symm
    have hmI0 : 0 ≤ mI := ENNReal.toReal_nonneg
    have hwO0 : 0 ≤ wO := ENNReal.toReal_nonneg
    have hNp : N ^ (1 / Exps.p γ) ≤ √K1 * t ^ 5 := by
      refine (rpow_inv_p_le_sqrt hγ hγ1 hN0 hN1).trans ?_
      calc √N ≤ √(K1 * t ^ 10) := Real.sqrt_le_sqrt (by rw [← hγt]; exact hNle)
        _ = √K1 * t ^ 5 := by
            rw [Real.sqrt_mul hK1, show t ^ 10 = (t ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hmIle : mI ≤ 4 * √K1 * t ^ 5 := by
      rw [hmIeq]
      have := integral_ball_le hγ hZm hZ0 hZi hR1
      linarith
    have hI1 : (∫ x, (closedBall (0 : Plane) 1).indicator Z x) ≤ 4 * √K1 * t ^ 5 := by
      have := integral_ball_le hγ hZm hZ0 hZi (le_refl (1 : ℝ))
      linarith
    have hwOle : wO ≤ (4 * R ^ 2)⁻¹ * (∫ x, (closedBall (0 : Plane) 1).indicator Z x) +
        N + 16 * cFour := by
      have hI0 : 0 ≤ ∫ x, (closedBall (0 : Plane) 1).indicator Z x :=
        integral_nonneg fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
      have hnn : 0 ≤ (4 * R ^ 2)⁻¹ * (∫ x, (closedBall (0 : Plane) 1).indicator Z x) +
          N + 16 * cFour := by
        have := cFour_nonneg
        positivity
      exact ENNReal.toReal_le_of_le_ofReal hnn hwOb
    have hR2wO : R ^ 2 * wO ≤ K5 * t ^ 5 := by
      have hR2 : R ^ 2 ≤ t ^ 5 := by
        have := hpow (show 5 ≤ 8 by norm_num)
        have : R ^ 2 ≤ R := by rw [sq]; exact mul_le_of_le_one_left hR.le hR1
        linarith
      have hC4 := cFour_nonneg
      calc R ^ 2 * wO ≤ R ^ 2 * ((4 * R ^ 2)⁻¹ * (∫ x, (closedBall (0 : Plane) 1).indicator Z x) +
            N + 16 * cFour) := mul_le_mul_of_nonneg_left hwOle (by positivity)
        _ = (∫ x, (closedBall (0 : Plane) 1).indicator Z x) / 4 + R ^ 2 * (N + 16 * cFour) := by
            field_simp; ring
        _ ≤ √K1 * t ^ 5 + t ^ 5 * (1 + 16 * cFour) := by
            have h1 : (∫ x, (closedBall (0 : Plane) 1).indicator Z x) / 4 ≤ √K1 * t ^ 5 := by
              linarith
            have h2 : R ^ 2 * (N + 16 * cFour) ≤ t ^ 5 * (1 + 16 * cFour) :=
              mul_le_mul hR2 (by linarith) (by positivity) (by positivity)
            linarith
        _ = K5 * t ^ 5 := by simp only [hK5def, kC5]; ring
    have hD : (Real.exp (selB γ / γ) * R / π) * mI + 2 * (R / π) * √mI * √wO ≤
        (8 * √K1 + K5) * t ^ 4 := by
      have hπ1 : 1 ≤ π := by linarith [Real.pi_gt_three]
      have h1 : (Real.exp (selB γ / γ) * R / π) * mI ≤ 4 * √K1 * t ^ 4 := by
        have h0 : Real.exp (selB γ / γ) * R / π ≤ t ^ 8 :=
          (div_le_self (by positivity) hπ1).trans hKR
        have h13 : t ^ 13 ≤ t ^ 4 := hpow (show 4 ≤ 13 by norm_num)
        calc (Real.exp (selB γ / γ) * R / π) * mI ≤ t ^ 8 * (4 * √K1 * t ^ 5) :=
              mul_le_mul h0 hmIle hmI0 (by positivity)
          _ = 4 * √K1 * t ^ 13 := by ring
          _ ≤ 4 * √K1 * t ^ 4 := mul_le_mul_of_nonneg_left h13 (by positivity)
      have hRw : R * √wO = √(R ^ 2 * wO) := by
        rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
      have h2 : 2 * (R / π) * √mI * √wO ≤ (4 * √K1 + K5) * t ^ 4 := by
        have hAM := sqrt_mul_sqrt_le hmI0 (mul_nonneg (sq_nonneg R) hwO0)
        have h2π : 2 / π ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        have hs0 : 0 ≤ √mI * √(R ^ 2 * wO) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have h45 : t ^ 5 ≤ t ^ 4 := hpow (show 4 ≤ 5 by norm_num)
        calc 2 * (R / π) * √mI * √wO = (2 / π) * (√mI * (R * √wO)) := by ring
          _ = (2 / π) * (√mI * √(R ^ 2 * wO)) := by rw [hRw]
          _ ≤ 1 * (√mI * √(R ^ 2 * wO)) := mul_le_mul_of_nonneg_right h2π hs0
          _ ≤ (mI + R ^ 2 * wO) / 2 := by linarith
          _ ≤ (4 * √K1 * t ^ 5 + K5 * t ^ 5) / 2 := by linarith
          _ ≤ (4 * √K1 + K5) * t ^ 4 := by
              have h6 := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ 4 * √K1 + K5)
              have h7 : 0 ≤ (4 * √K1 + K5) * t ^ 5 := by positivity
              have h8 : (4 * √K1 * t ^ 5 + K5 * t ^ 5) / 2 = (4 * √K1 + K5) * t ^ 5 / 2 := by ring
              linarith
      linarith
    have hα := hdrop Z hZadm hnorm hprice
    have h7 : K7 = √K2 + 8 * √K1 + K5 := rfl
    have hgap : 1 - cstar * selB γ + (8 * √K1 + K5) * t ^ 4 < 1 - √K2 * t ^ 4 := by
      rw [hb]
      rw [lt_div_iff₀ (by linarith)] at htK7
      have h12 : t ^ 2 ≤ t := by simpa using hpow (show 1 ≤ 2 by norm_num)
      have h9 : t * (K7 + 1) = K7 * t + t := by ring
      have h10 := mul_le_mul_of_nonneg_left h12 hK7
      have hK7t : K7 * t ^ 2 < cstar := by linarith
      have ht2pos : 0 < t ^ 2 := by positivity
      have : K7 * t ^ 4 < cstar * t ^ 2 := by
        have : K7 * t ^ 4 = (K7 * t ^ 2) * t ^ 2 := by ring
        rw [this]; exact mul_lt_mul_of_pos_right hK7t ht2pos
      rw [h7] at this
      linarith
    have hcount := core_count hγ hZm hZ0 hZp hR hσ hσK hn heig hmIfin hwOfin hα hτ hD hgap
    have hfin : √K2 * t ^ 4 + (8 * √K1 + K5) * t ^ 4 ≤ A * t := by
      have h41 : t ^ 4 ≤ t := by simpa using hpow (show 1 ≤ 4 by norm_num)
      have hA7 : K7 ≤ A := by simp only [hAdef, kA]; linarith [Real.sqrt_nonneg K1]
      have : (√K2 + 8 * √K1 + K5) * t ^ 4 ≤ A * t := by
        rw [← h7]
        exact mul_le_mul hA7 h41 (by positivity) (by linarith)
      linarith
    linarith

theorem core_step (Cs c' : ℝ) (hc' : 0 < c') :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ Z : Plane → ℝ, Admissible γ Z → ‖bsMul Z 1‖ = 1 → price γ Z Set.univ ≤ Cs →
        1 - selB γ ≤ ∫ x, freeKernel 1 x * Z x →
        ∃ R : ℝ, 0 < R ∧
          1 - e γ ≤ ∫ x in closedBall 0 R, freeKernel 1 x * Z x ∧
          1 - e γ ≤ price γ Z (closedBall 0 R) ∧
          ∀ σ : ℝ, 0 < σ → σ ≤ 1 → c' ≤ σ ^ Exps.r γ → ∀ n : ℕ, 2 ≤ n →
            1 ≤ eig (bsMul Z σ) n →
            1 - e γ ≤ eig (bsMul ((closedBall 0 R)ᶜ.indicator Z) σ) (n - 1) := by
  obtain ⟨cstar, hcstar, hdrop⟩ := drop_lemma Cs
  obtain ⟨c0, C0, hc0, -, hL1⟩ := L1_bounds
  set A := kA Cs c' c0 with hAdef
  have hA0 : 0 ≤ A := by
    simp only [hAdef, kA, kC7, kC5]; have := cFour_nonneg; positivity
  set u : ℝ → ℝ := fun γ => A * γ ^ (1 / 10 : ℝ) with hudef
  have hroot : Tendsto (fun γ : ℝ => γ ^ (1 / 10 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 10) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have := hroot.const_mul A
    rw [mul_zero] at this
    exact this
  have hp : Tendsto (fun γ => Exps.p γ) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun γ : ℝ => 1 + γ) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
    simpa [Exps.p] using this.mono_left nhdsWithin_le_nhds
  have hmax : Tendsto (fun γ => max 0 (1 - u γ)) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max this
  have hbase := tendsto_thetaRatio.mul hmax
  rw [one_mul] at hbase
  have hpow := hbase.rpow hp (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  refine ⟨fun γ => u γ + (1 - (thetaRatio γ * max 0 (1 - u γ)) ^ Exps.p γ), ?_, ?_⟩
  · have := hu.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
    simpa using this
  · set K1 := kC1 Cs c0
    set K2 := kC2 Cs c'
    set K7 := kC7 Cs c' c0
    have hK1 : 0 ≤ K1 := div_nonneg (lt_of_lt_of_le one_pos (le_max_right _ _)).le hc0.le
    have hK2 : 0 ≤ K2 := div_nonneg (by have := le_max_right Cs 1; positivity) hc'.le
    have hK7 : 0 ≤ K7 := by
      simp only [K7, kC7, kC5]; have := cFour_nonneg; positivity
    set τ0 := min (1 / 2) (min (1 / (K1 + 1)) (min (1 / (K2 + 1)) (cstar / (K7 + 1))))
    have hτ0 : 0 < τ0 :=
      lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hsmall := hroot.eventually (Iio_mem_nhds hτ0)
    have h1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hdrop, self_mem_nhdsWithin, hsmall, h1] with γ hdropγ hγ hτ hγ1
    have hγ : 0 < γ := hγ
    intro Z hZ hnorm hprice hrow
    set t := γ ^ (1 / 10 : ℝ) with htdef
    have ht : 0 < t := Real.rpow_pos_of_pos hγ _
    have hγt : γ = t ^ 10 := by
      rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num
    have hτ' : t < τ0 := hτ
    obtain ⟨R, hR, hrowR, hpriceR, hcountR⟩ := core_at hc' hc0 hγ (hL1 γ hγ hγ1).1 hdropγ ht hγt
      (le_of_lt (lt_of_lt_of_le hτ' (min_le_left _ _)))
      (le_of_lt (lt_of_lt_of_le hτ' ((min_le_right _ _).trans (min_le_left _ _))))
      (le_of_lt (lt_of_lt_of_le hτ' ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))))
      (lt_of_lt_of_le hτ' ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))) Z hZ hnorm hprice hrow
    have hut : u γ = A * t := rfl
    rw [← hAdef] at hrowR hpriceR hcountR
    have hpow1 : (thetaRatio γ * max 0 (1 - u γ)) ^ Exps.p γ ≤ 1 := by
      have hu0 : 0 ≤ u γ := by rw [hut]; positivity
      refine Real.rpow_le_one (mul_nonneg (thetaRatio_nonneg γ) (le_max_left _ _)) ?_
        (Exps.p_pos hγ).le
      calc thetaRatio γ * max 0 (1 - u γ) ≤ 1 * 1 :=
            mul_le_mul (thetaRatio_le_one hγ) (max_le zero_le_one (by linarith))
              (le_max_left _ _) zero_le_one
        _ = 1 := one_mul 1
    rw [hut] at hpow1 ⊢
    have hAt : 0 ≤ A * t := by positivity
    refine ⟨R, hR, by linarith, by linarith, ?_⟩
    intro σ hσ hσ1 hσr n hn heig
    have := hcountR σ hσ hσ1 hσr n hn heig
    linarith

end Cells

end LTFixedRank
