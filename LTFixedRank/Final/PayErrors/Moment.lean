import LTFixedRank.Final.PayErrors.Roots
import LTFixedRank.Bessel.Norms

/-!
# The moment part of `(discard)`

Paper, Section 7, second half of `(discard)`: for the far addition `T_k = (U - Y_k) 𝟙_{E_k}` and
`0 ≤ β ≤ a v_k/(2γ)`, `∫ T_k(z) e^{β|z - x_k|} dz ≤ e^{-a/(2γ)}` eventually (`discard_moment`,
in `lintegral` form). On `E_k` outside the cores the metric minimum in `(fieldtail)` is
`v_k |z - x_k|` (every competing distance is at least `7X/8`), so
`T_k e^{β|z-x_k|} ≤ e^{-a/γ} e^{-a v_k |z - x_k|/(2γ)}`, and `∫ e^{-c|z|} dz = 2π/c²`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

theorem integrable_exp_neg_mul_norm {c : ℝ} (hc : 0 < c) :
    Integrable fun z : Plane => Real.exp (-(c * ‖z‖)) := by
  rw [integrable_radial_iff (f := fun r => Real.exp (-(c * r)))]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := c) (by norm_num)
    one_pos hc
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

theorem integral_exp_neg_mul_norm {c : ℝ} (hc : 0 < c) :
    ∫ z : Plane, Real.exp (-(c * ‖z‖)) = 2 * Real.pi / c ^ 2 := by
  rw [integral_radial (fun r => Real.exp (-(c * r)))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := c) one_pos (by norm_num) hc
  have e : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(c * r)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-c * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    simp [Real.rpow_one, neg_mul]
  rw [e, h]
  norm_num
  field_simp

theorem lintegral_exp_neg_mul_norm_sub {c : ℝ} (hc : 0 < c) (y : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (Real.exp (-(c * ‖z - y‖))) =
      ENNReal.ofReal (2 * Real.pi / c ^ 2) := by
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (Real.exp (-(c * ‖z‖)))) y,
    ← integral_exp_neg_mul_norm hc,
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm hc)
      (Eventually.of_forall fun z => (Real.exp_pos _).le)]

namespace TreeAccount

variable (A : TreeAccount C)

/-- The far addition `T_k = (U - Y_k) 𝟙_{E_k}`. -/
def Tk (n : ℕ) (k : Fin F.q) : Plane → ℝ := (A.cell n k).indicator fun z => F.U n z - C.Y n k z

/-- On `E_k` the metric minimum of `(fieldtail)` is attained at `k`. -/
theorem inf_ge_of_mem_cell (n : ℕ) (k : Fin F.q) {z : Plane} (hz : z ∈ A.cell n k) :
    A.v n k * ‖z - C.x n k‖ ≤ ⨅ i, A.v n i * ‖z - C.x n i‖ := by
  have hzk : ‖z - C.x n k‖ < A.X n / (8 * A.v n k) := by
    have := hz.2; rwa [mem_ball, dist_eq_norm] at this
  have hvk := A.v_pos n k
  have hX0 := A.X_nonneg n
  have hk8 : A.v n k * ‖z - C.x n k‖ < A.X n / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hzk
    nlinarith
  have : Nonempty (Fin F.q) := ⟨k⟩
  refine le_ciInf fun i => ?_
  by_cases hik : i = k
  · rw [hik]
  have hvi := A.v_pos n i
  have hXle := A.X_le n hik
  have htri : C.D n i k ≤ ‖z - C.x n i‖ + ‖z - C.x n k‖ := by
    unfold ShallowCells.D
    calc ‖C.x n i - C.x n k‖ = ‖(z - C.x n k) - (z - C.x n i)‖ := by congr 1; abel
      _ ≤ ‖z - C.x n k‖ + ‖z - C.x n i‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hD0 : 0 ≤ C.D n i k := norm_nonneg _
  rcases le_total (A.v n i) (A.v n k) with hv | hv
  · have hm : min (A.v n i) (A.v n k) = A.v n i := min_eq_left hv
    rw [hm] at hXle
    have : A.v n i * ‖z - C.x n k‖ ≤ A.v n k * ‖z - C.x n k‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    nlinarith
  · have hm : min (A.v n i) (A.v n k) = A.v n k := min_eq_right hv
    rw [hm] at hXle
    have h8 : 8 * A.v n k * ‖z - C.x n k‖ < A.X n := by linarith
    have h7 : A.v n k * C.D n i k ≤ 8 / 7 * (A.v n k * ‖z - C.x n i‖) := by nlinarith
    have : A.v n k * ‖z - C.x n i‖ ≤ A.v n i * ‖z - C.x n i‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    nlinarith

/-- The pointwise tail of the far additions. -/
theorem Tk_le (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ z ∂volume, ∀ k,
    A.Tk n k z ≤ Real.exp (-(A.a / T.γ n)) * Real.exp (-(A.a * A.v n k / T.γ n) * ‖z - C.x n k‖) := by
  filter_upwards [A.tail, A.core_subset hq] with n htail hsub
  filter_upwards [htail] with z hz k
  have hγ := T.γ_pos n
  have hpos : 0 < Real.exp (-(A.a / T.γ n)) * Real.exp (-(A.a * A.v n k / T.γ n) * ‖z - C.x n k‖) :=
    by positivity
  unfold Tk
  by_cases hzk : z ∈ A.cell n k
  · rw [Set.indicator_of_mem hzk]
    by_cases hcore : ∀ i, 2 * C.rad n < ‖z - C.x n i‖
    · have hY : 0 ≤ C.Y n k z := C.Y_nonneg n k z
      refine (sub_le_self _ hY).trans ((hz hcore).trans ?_)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hinf := A.inf_ge_of_mem_cell n k hzk
      have : A.a * (1 + A.v n k * ‖z - C.x n k‖) / T.γ n ≤
          A.a * (1 + ⨅ i, A.v n i * ‖z - C.x n i‖) / T.γ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) A.a_pos.le) hγ.le
      have e : -(A.a / T.γ n) + -(A.a * A.v n k / T.γ n) * ‖z - C.x n k‖ =
          -(A.a * (1 + A.v n k * ‖z - C.x n k‖) / T.γ n) := by ring
      rw [e]; linarith
    · simp only [not_forall, not_lt] at hcore
      obtain ⟨i, hi⟩ := hcore
      by_cases hzΩ : z ∈ F.Ω n
      · have hzi : z ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n :=
          ⟨by rw [mem_closedBall, dist_eq_norm]; exact hi, hzΩ⟩
        have hik : i = k := by
          by_contra hik
          exact Set.disjoint_left.1 (A.cell_disjoint n hik) (hsub i hzi) hzk
        subst hik
        have : C.Y n i z = F.U n z := by rw [C.Y_eq]; exact Set.indicator_of_mem hzi _
        rw [this, sub_self]; exact hpos.le
      · rw [U_eq_zero_of_notMem n hzΩ]
        have := C.Y_nonneg n k z
        linarith
  · rw [Set.indicator_of_notMem hzk]; exact hpos.le

/-- The moment part of `(discard)`. -/
theorem discard_moment (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k (β : ℝ), 0 ≤ β →
    β ≤ A.a * A.v n k / (2 * T.γ n) →
    ∫⁻ z, ENNReal.ofReal (A.Tk n k z * Real.exp (β * ‖z - C.x n k‖)) ≤
      ENNReal.ofReal (Real.exp (-(A.a / (2 * T.γ n)))) := by
  have hγB := (gamma_mul_B F).eventually (Iio_mem_nhds (show (0 : ℝ) < A.a / 8 by
    have := A.a_pos; positivity))
  have hsmall := T.eventually_mul_γ_lt (32 * Real.pi / A.a ^ 3) (ε := 1) one_pos
  have hsmall2 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := T.γ_lim.eventually (Iio_mem_nhds one_pos)
  filter_upwards [A.Tk_le hq, hγB, hsmall, hsmall2] with n hT hγB hsm hγ1 k β hβ0 hβ
  have hγ := T.γ_pos n
  have ha := A.a_pos
  have hvk := A.v_pos n k
  set c := A.a * A.v n k / (2 * T.γ n) with hc_def
  have hc : 0 < c := by positivity
  have hpt : ∀ᵐ z ∂volume, ENNReal.ofReal (A.Tk n k z * Real.exp (β * ‖z - C.x n k‖)) ≤
      ENNReal.ofReal (Real.exp (-(A.a / T.γ n)) * Real.exp (-(c * ‖z - C.x n k‖))) := by
    filter_upwards [hT] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    have hz' := hz k
    have he := Real.exp_pos (β * ‖z - C.x n k‖)
    rcases le_or_gt (A.Tk n k z) 0 with h0 | h0
    · have : A.Tk n k z * Real.exp (β * ‖z - C.x n k‖) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 he.le
      exact this.trans (by positivity)
    calc A.Tk n k z * Real.exp (β * ‖z - C.x n k‖) ≤
        Real.exp (-(A.a / T.γ n)) * Real.exp (-(A.a * A.v n k / T.γ n) * ‖z - C.x n k‖) *
          Real.exp (β * ‖z - C.x n k‖) := mul_le_mul_of_nonneg_right hz' he.le
      _ = Real.exp (-(A.a / T.γ n)) * Real.exp ((β - A.a * A.v n k / T.γ n) * ‖z - C.x n k‖) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(A.a / T.γ n)) * Real.exp (-(c * ‖z - C.x n k‖)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          have hn := norm_nonneg (z - C.x n k)
          have : β - A.a * A.v n k / T.γ n ≤ -c := by
            rw [hc_def]
            have : A.a * A.v n k / T.γ n = 2 * (A.a * A.v n k / (2 * T.γ n)) := by
              field_simp
            linarith
          nlinarith
  refine (lintegral_mono_ae hpt).trans ?_
  have hsplit : (fun z => ENNReal.ofReal (Real.exp (-(A.a / T.γ n)) *
      Real.exp (-(c * ‖z - C.x n k‖)))) = fun z => ENNReal.ofReal (Real.exp (-(A.a / T.γ n))) *
      ENNReal.ofReal (Real.exp (-(c * ‖z - C.x n k‖))) := by
    funext z; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hsplit, lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_norm_sub hc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `e^{-a/γ} 2π/c² ≤ e^{-a/(2γ)}`
  have hh := F.h_pos n
  have hvh : F.h n ≤ A.v n k := (A.v_le n k).1
  have hB : F.B n < A.a / (8 * T.γ n) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hhB : 1 / F.h n ^ 2 = Real.exp (2 * F.B n) := F.inv_h_sq n
  have hc2 : 1 / c ^ 2 ≤ 4 * T.γ n ^ 2 / A.a ^ 2 * Real.exp (2 * F.B n) := by
    rw [← hhB, hc_def]
    have hv2 : F.h n ^ 2 ≤ A.v n k ^ 2 := pow_le_pow_left₀ hh.le hvh 2
    rw [div_pow, one_div_div, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv2 (by positivity : (0 : ℝ) ≤ 4 * T.γ n ^ 2 * A.a ^ 2)]
  have hexpB : Real.exp (2 * F.B n) ≤ Real.exp (A.a / (4 * T.γ n)) :=
    Real.exp_le_exp.2 (by
      have : A.a / (8 * T.γ n) * 2 = A.a / (4 * T.γ n) := by field_simp; ring
      linarith)
  have hexp4 : Real.exp (-(A.a / (4 * T.γ n))) ≤ 4 * T.γ n / A.a := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    rw [show (4 * T.γ n / A.a)⁻¹ = A.a / (4 * T.γ n) by field_simp]
    linarith [Real.add_one_le_exp (A.a / (4 * T.γ n))]
  have hsplitE : Real.exp (-(A.a / T.γ n)) = Real.exp (-(A.a / (2 * T.γ n))) *
      Real.exp (-(A.a / (4 * T.γ n))) * Real.exp (-(A.a / (4 * T.γ n))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  set E2 := Real.exp (-(A.a / (2 * T.γ n)))
  set E4 := Real.exp (-(A.a / (4 * T.γ n)))
  have hE2 : 0 < E2 := Real.exp_pos _
  have hE4 : 0 < E4 := Real.exp_pos _
  have hE4' : E4 * Real.exp (A.a / (4 * T.γ n)) = 1 := by
    rw [← Real.exp_add]; simp
  have hkey : 2 * Real.pi * (E4 * E4) / c ^ 2 ≤ 1 := by
    have h1 : 2 * Real.pi * (E4 * E4) / c ^ 2 ≤
        2 * Real.pi * (E4 * E4) * (4 * T.γ n ^ 2 / A.a ^ 2 * Real.exp (A.a / (4 * T.γ n))) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (hc2.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left hexpB (by positivity)
    have h2 : 2 * Real.pi * (E4 * E4) * (4 * T.γ n ^ 2 / A.a ^ 2 * Real.exp (A.a / (4 * T.γ n))) =
        8 * Real.pi * T.γ n ^ 2 / A.a ^ 2 * E4 := by
      have : E4 * E4 * Real.exp (A.a / (4 * T.γ n)) = E4 := by rw [mul_assoc, hE4', mul_one]
      calc _ = 8 * Real.pi * T.γ n ^ 2 / A.a ^ 2 * (E4 * E4 * Real.exp (A.a / (4 * T.γ n))) := by
            ring
        _ = _ := by rw [this]
    have h3 : 8 * Real.pi * T.γ n ^ 2 / A.a ^ 2 * E4 ≤
        8 * Real.pi * T.γ n ^ 2 / A.a ^ 2 * (4 * T.γ n / A.a) :=
      mul_le_mul_of_nonneg_left hexp4 (by positivity)
    have h4 : 8 * Real.pi * T.γ n ^ 2 / A.a ^ 2 * (4 * T.γ n / A.a) =
        32 * Real.pi / A.a ^ 3 * T.γ n * T.γ n ^ 2 := by field_simp; ring
    have h5 : 32 * Real.pi / A.a ^ 3 * T.γ n * T.γ n ^ 2 ≤ 1 := by
      have hg2 : T.γ n ^ 2 ≤ 1 := by nlinarith
      have h0 : 0 ≤ 32 * Real.pi / A.a ^ 3 * T.γ n := by positivity
      nlinarith
    linarith
  calc Real.exp (-(A.a / T.γ n)) * (2 * Real.pi / c ^ 2) =
      E2 * (2 * Real.pi * (E4 * E4) / c ^ 2) := by rw [hsplitE]; ring
    _ ≤ E2 * 1 := mul_le_mul_of_nonneg_left hkey hE2.le
    _ = E2 := mul_one _

end TreeAccount

end LTFixedRank
