import LTSmallExp.Comparison.Reduction.OffsumPCDefs
import LTSmallExp.Selection.Hyp.Price.Core

/-!
# Section 10: (offsum), the slow receivers of a configuration: tools for the assigned tails

(paper, lines 1765–1775.) Bounds for `OffsumPC.eventually_integral_recvWeight_tail_le`. Let `τ`
be a density with `τ ≤ e^{−1/(2g)} t_j² e^{−10⁴ t_j|y − x_j|}`, on whose support the profile of
`j` dominates every other profile. Each term `p_i^r L(q_ij|y − x_i|)²` of the receiving weight
`Γ_j`, times `τ`, is dominated by an explicit exponential (`OffsumPC.domFun`):

* every sender: `q_ij ≥ e^d p_j` and the triangle inequality give
  `e^{−1/(2g)} p_i^r t_j² e^{−2e^d v_ij} e^{−9997 t_j|y − x_j|}`;
* `p_i > 3p_j`: on the support of `τ` the profile comparison gives `p_i|y − x_i| ≥ 10⁻⁵ s_ij`,
  and with `q_ij ≥ e^{−3d} p_i` this gives
  `e^{−1/(2g)} p_i^r t_j² e^{−δ₀ s_ij} e^{−5v_ij/2} e^{−p_i|y − x_i|}`, `δ₀ = 6·10⁻⁷`.

Integrating, `∫ τ Γ_j ≤ Σ_{p_i > p_j} B_i` (`OffsumPC.integral_tau_mul_recvWeight_le`), with
`B_i = e^{−1/(2g)} p_i^r e^{−2e^d v_ij}` for `s_ij ≤ log 3` and
`B_i = e^{−1/(2g)} p_i^r t_j² e^{−δ₀ s_ij} e^{−5v_ij/2} 2π/p_i²` otherwise.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)
open Selection.HypEst (integrable_exp_neg_dist integral_exp_neg_dist)

namespace OffsumPC

namespace Tail

variable {ι : Type*} {g cw : ℝ} {p t : ι → ℝ} {x : ι → Plane} {e : ι → ℝ}

/-! ### Poles, momenta and profiles -/

theorem exp_one_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 :=
  calc Real.exp (1 / 10) ≤ 1 / (1 - 1 / 10) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 10 / 9 := by norm_num

/-- `t_i ≤ (10/9) p_i`. -/
theorem mom_le (h : RecvHyp g cw p t x e) (i : ι) : t i ≤ 10 / 9 * p i := by
  have hp := h.p_pos i
  have ht := h.t_pos i
  have hlog : Real.log (t i / p i) ≤ 1 / 10 := by
    rw [← inv_div, Real.log_inv]
    linarith [(abs_le.1 (h.pole_close i)).1]
  have : t i / p i ≤ 10 / 9 :=
    calc t i / p i = Real.exp (Real.log (t i / p i)) := (Real.exp_log (div_pos ht hp)).symm
      _ ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 hlog
      _ ≤ 10 / 9 := exp_one_tenth_le
  rwa [div_le_iff₀ hp] at this

/-- `p_i ≤ (10/9) t_i`. -/
theorem pole_le (h : RecvHyp g cw p t x e) (i : ι) : p i ≤ 10 / 9 * t i := by
  have hp := h.p_pos i
  have ht := h.t_pos i
  have : p i / t i ≤ 10 / 9 :=
    calc p i / t i = Real.exp (Real.log (p i / t i)) := (Real.exp_log (div_pos hp ht)).symm
      _ ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 (abs_le.1 (h.pole_close i)).2
      _ ≤ 10 / 9 := exp_one_tenth_le
  rwa [div_le_iff₀ ht] at this

/-- The gap of the momenta: `log(t_i/t_j) ≥ s_ij − 1/5` for `p_i > p_j`. -/
theorem log_mom_ge (h : RecvHyp g cw p t x e) {i j : ι} (hij : p j < p i) :
    sgap p i j - 1 / 5 ≤ Real.log (t i / t j) := by
  have hpi := h.p_pos i
  have hpj := h.p_pos j
  have hti := h.t_pos i
  have htj := h.t_pos j
  have hs : sgap p i j = Real.log (p i / p j) :=
    abs_of_pos (Real.log_pos ((one_lt_div hpj).2 hij))
  have h1 := abs_le.1 (h.pole_close i)
  have h2 := abs_le.1 (h.pole_close j)
  rw [Real.log_div hpi.ne' hti.ne'] at h1
  rw [Real.log_div hpj.ne' htj.ne'] at h2
  rw [hs, Real.log_div hpi.ne' hpj.ne', Real.log_div hti.ne' htj.ne']
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The witness bound in the form `L(v_ij)² ≤ (g⁻¹ + s_ij) e_j / cw`. -/
theorem Lfun_sq_le (h : RecvHyp g cw p t x e) (hcw : 0 < cw) (hg : 0 < g) {i j : ι}
    (hij : Real.exp (4 * Scales.d₀' g) * p j < p i) :
    Lfun (vdist p x i j) ^ 2 ≤ (g⁻¹ + sgap p i j) / cw * e j := by
  have hw := h.witness i j hij
  rw [OffsumP.vdist_swap, OffsumP.sgap_swap] at hw
  have hpos : 0 < g⁻¹ + sgap p i j :=
    add_pos_of_pos_of_nonneg (inv_pos.2 hg) (OffsumP.sgap_nonneg p i j)
  rw [div_le_iff₀ hpos] at hw
  rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
  linarith

/-- The separation of (i): `K/M ≤ |x_i − x_{i'}|` for `i ≠ i'` with `t_i, t_{i'} ≤ M`. -/
theorem K_div_le_dist (h : RecvHyp g cw p t x e) (hg : 0 < g) {i i' : ι} (hne : i ≠ i')
    {M : ℝ} (hM : max (t i) (t i') ≤ M) : Scales.K g / M ≤ dist (x i) (x i') := by
  have hmax : Scales.K g / max (t i) (t i') ≤ dist (x i) (x i') := by
    rcases le_total (t i) (t i') with hle | hle
    · rw [max_eq_right hle]
      exact h.sep i i' hne hle
    · rw [max_eq_left hle, dist_comm]
      exact h.sep i' i hne.symm hle
  have hpos : 0 < max (t i) (t i') := lt_max_of_lt_left (h.t_pos i)
  exact (div_le_div_of_nonneg_left (Scales.K_pos hg).le hpos hM).trans hmax

theorem log_profile {t : ℝ} (ht : 0 < t) (x y : Plane) :
    Real.log (profile g t x y) = -(1 / g) + 2 * Real.log t - 10 ^ 5 * t * dist y x := by
  unfold profile
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos ht 2)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (pow_pos ht 2).ne', Real.log_exp, Real.log_pow,
    Real.log_exp]
  push_cast
  ring

/-- The profile comparison: `H_i(y) ≤ H_j(y)` gives `2 log(t_i/t_j) ≤ 10⁵ t_i|y − x_i|`. -/
theorem log_mom_le_of_profile_le {ti tj : ℝ} (hti : 0 < ti) (htj : 0 < tj) {xi xj y : Plane}
    (hP : profile g ti xi y ≤ profile g tj xj y) :
    2 * Real.log (ti / tj) ≤ 10 ^ 5 * (ti * dist y xi) := by
  have hPi : 0 < profile g ti xi y := by unfold profile; positivity
  have hl := Real.log_le_log hPi hP
  rw [log_profile hti, log_profile htj] at hl
  rw [Real.log_div hti.ne' htj.ne']
  have : 0 ≤ tj * dist y xj := by positivity
  nlinarith

/-! ### The dominating functions -/

section Dominate

variable {d : ℝ} {τ : Plane → ℝ} {j : ι}

/-- Every sender: `τ(y) p_i^r L(q_ij|y − x_i|)² ≤
e^{−1/(2g)} p_i^r t_j² e^{−2e^d v_ij} e^{−9997 t_j|y − x_j|}`. -/
theorem tau_mul_recvTerm_le_near (h : RecvHyp g cw p t x e) (hd : d ≤ 1 / 100)
    (hτ : ∀ y, τ y ≤
      Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j))))
    (i : ι) (y : Plane) :
    τ y * OffsumP.recvTerm g d p x j y i ≤
      p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
        Real.exp (-(2 * Real.exp d * vdist p x i j)) *
          Real.exp (-(9997 * t j * dist y (x j))) := by
  have hpj := h.p_pos j
  have htj := h.t_pos j
  have hed : Real.exp d ≤ 10 / 9 := (Real.exp_le_exp.2 (by linarith)).trans exp_one_tenth_le
  have hpt : p j ≤ 10 / 9 * t j := pole_le h j
  have hDj : 0 ≤ dist y (x j) := dist_nonneg
  have hv : vdist p x i j ≤ p j * (dist y (x i) + dist y (x j)) := by
    have h1 : vdist p x i j ≤ p j * dist (x i) (x j) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    have h2 : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
      calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
        _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hpj.le)
  have hu : Real.exp d * p j * dist y (x i) ≤
      max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  have hu0 : 0 ≤ Real.exp d * p j * dist y (x i) := by positivity
  have hL : Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i)) ^ 2 ≤
      Real.exp (-(2 * (Real.exp d * p j * dist y (x i)))) :=
    (OffsumP.Lfun_sq_le_exp_neg (hu0.trans hu)).trans (Real.exp_le_exp.2 (by linarith))
  have hexp : Real.exp (-(10 ^ 4 * t j * dist y (x j))) *
      Real.exp (-(2 * (Real.exp d * p j * dist y (x i)))) ≤
      Real.exp (-(2 * Real.exp d * vdist p x i j)) *
        Real.exp (-(9997 * t j * dist y (x j))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : 2 * Real.exp d * p j ≤ 3 * t j := by
      nlinarith [mul_le_mul_of_nonneg_right hed hpj.le]
    have h4 := mul_le_mul_of_nonneg_right h3 hDj
    have h5 : 2 * Real.exp d * vdist p x i j ≤
        2 * Real.exp d * (p j * (dist y (x i) + dist y (x j))) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    nlinarith
  have hpi : 0 ≤ p i ^ r g := Real.rpow_nonneg (h.p_pos i).le _
  unfold OffsumP.recvTerm
  calc τ y * (p i ^ r g *
        Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i)) ^ 2)
      ≤ (Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j)))) *
          (p i ^ r g * Real.exp (-(2 * (Real.exp d * p j * dist y (x i))))) :=
        mul_le_mul (hτ y) (mul_le_mul_of_nonneg_left hL hpi) (mul_nonneg hpi (sq_nonneg _))
          (by positivity)
    _ = p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          (Real.exp (-(10 ^ 4 * t j * dist y (x j))) *
            Real.exp (-(2 * (Real.exp d * p j * dist y (x i))))) := by ring
    _ ≤ p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          (Real.exp (-(2 * Real.exp d * vdist p x i j)) *
            Real.exp (-(9997 * t j * dist y (x j)))) := by gcongr
    _ = _ := by ring

/-- A sender with `p_i > 3p_j`: on the support of `τ`, `p_i|y − x_i| ≥ 10⁻⁵ s_ij` by the
profile comparison, and `τ(y) p_i^r L(q_ij|y − x_i|)² ≤
e^{−1/(2g)} p_i^r t_j² e^{−δ₀ s_ij} e^{−5v_ij/2} e^{−p_i|y − x_i|}`, `δ₀ = 6·10⁻⁷`. -/
theorem tau_mul_recvTerm_le_far (h : RecvHyp g cw p t x e) (hd : d ≤ 1 / 100)
    (hτ : ∀ y, τ y ≤
      Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j))))
    (hprof : ∀ y, τ y ≠ 0 → ∀ i, profile g (t i) (x i) y ≤ profile g (t j) (x j) y)
    {i : ι} (hij : 3 * p j < p i) (y : Plane) :
    τ y * OffsumP.recvTerm g d p x j y i ≤
      p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
        Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
          Real.exp (-(p i * dist y (x i))) := by
  have hpj := h.p_pos j
  have hpi := h.p_pos i
  have hti := h.t_pos i
  have htj := h.t_pos j
  have hpi0 : 0 ≤ p i ^ r g := Real.rpow_nonneg hpi.le _
  by_cases hτy : τ y = 0
  · rw [hτy, zero_mul]
    have hrest : 0 ≤ Real.exp (-(1 / (2 * g))) * t j ^ 2 *
        Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
          Real.exp (-(p i * dist y (x i))) := by positivity
    calc (0 : ℝ) ≤ p i ^ r g * (Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
            Real.exp (-(p i * dist y (x i)))) := mul_nonneg hpi0 hrest
      _ = _ := by ring
  have hlt : p j < p i := by linarith
  have hD : 0 ≤ dist y (x i) := dist_nonneg
  have hDj : 0 ≤ dist y (x j) := dist_nonneg
  have h2 := log_mom_le_of_profile_le hti htj (hprof y hτy i)
  have h3 := log_mom_ge h hlt
  have hs : sgap p i j = Real.log (p i / p j) :=
    abs_of_pos (Real.log_pos ((one_lt_div hpj).2 hlt))
  have hs1 : 1 ≤ sgap p i j := by
    rw [hs]
    have h3' : 3 < p i / p j := by rw [lt_div_iff₀ hpj]; linarith
    linarith [OffsumP.one_lt_log_three, Real.log_lt_log (by norm_num) h3']
  have htD : t i * dist y (x i) ≤ 10 / 9 * (p i * dist y (x i)) := by
    have := mul_le_mul_of_nonneg_right (mom_le h i) hD
    linarith
  have hT : sgap p i j ≤ 10 ^ 5 * (p i * dist y (x i)) := by linarith
  have he3 : 97 / 100 ≤ Real.exp (-(3 * d)) := by
    linarith [Real.one_sub_le_exp_neg (3 * d)]
  have hu : 97 / 100 * (p i * dist y (x i)) ≤
      max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i) := by
    have hpD : 0 ≤ p i * dist y (x i) := mul_nonneg hpi.le hD
    calc 97 / 100 * (p i * dist y (x i)) ≤ Real.exp (-(3 * d)) * (p i * dist y (x i)) :=
          mul_le_mul_of_nonneg_right he3 hpD
      _ = Real.exp (-(3 * d)) * p i * dist y (x i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD
  have hL : Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i)) ^ 2 ≤
      Real.exp (-(194 / 100 * (p i * dist y (x i)))) := by
    have hu0 : 0 ≤ 97 / 100 * (p i * dist y (x i)) := by positivity
    exact (OffsumP.Lfun_sq_le_exp_neg (hu0.trans hu)).trans (Real.exp_le_exp.2 (by linarith))
  have hv : vdist p x i j ≤ p j * (dist y (x i) + dist y (x j)) := by
    have h1 : vdist p x i j ≤ p j * dist (x i) (x j) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    have h2 : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
      calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
        _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hpj.le)
  have hexp : Real.exp (-(10 ^ 4 * t j * dist y (x j))) *
      Real.exp (-(194 / 100 * (p i * dist y (x i)))) ≤
      Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
        Real.exp (-(p i * dist y (x i))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : 3 * p j * dist y (x i) ≤ p i * dist y (x i) :=
      mul_le_mul_of_nonneg_right hij.le hD
    have h5 : p j * dist y (x j) ≤ 10 / 9 * (t j * dist y (x j)) := by
      have := mul_le_mul_of_nonneg_right (pole_le h j) hDj
      linarith
    have h6 : 5 / 2 * vdist p x i j ≤ 5 / 2 * (p j * (dist y (x i) + dist y (x j))) :=
      mul_le_mul_of_nonneg_left hv (by norm_num)
    have h7 : 0 ≤ t j * dist y (x j) := mul_nonneg htj.le hDj
    nlinarith
  unfold OffsumP.recvTerm
  calc τ y * (p i ^ r g *
        Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i)) ^ 2)
      ≤ (Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j)))) *
          (p i ^ r g * Real.exp (-(194 / 100 * (p i * dist y (x i))))) :=
        mul_le_mul (hτ y) (mul_le_mul_of_nonneg_left hL hpi0) (mul_nonneg hpi0 (sq_nonneg _))
          (by positivity)
    _ = p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          (Real.exp (-(10 ^ 4 * t j * dist y (x j))) *
            Real.exp (-(194 / 100 * (p i * dist y (x i))))) := by ring
    _ ≤ p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          (Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
            Real.exp (-(p i * dist y (x i)))) := by gcongr
    _ = _ := by ring

end Dominate

/-- The function dominating `τ` times the term of the sender `i` in `Γ_j`. -/
def domFun (g d : ℝ) (p t : ι → ℝ) (x : ι → Plane) (j i : ι) (y : Plane) : ℝ :=
  if sgap p i j ≤ Real.log 3 then
    p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
      Real.exp (-(2 * Real.exp d * vdist p x i j)) * Real.exp (-(9997 * t j * dist y (x j)))
  else
    p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
      Real.exp (-(5 / 2 * vdist p x i j)) * Real.exp (-(p i * dist y (x i)))

/-- The bound of the integral of `domFun`. -/
def domBound (g d : ℝ) (p t : ι → ℝ) (x : ι → Plane) (j i : ι) : ℝ :=
  if sgap p i j ≤ Real.log 3 then
    Real.exp (-(1 / (2 * g))) * (p i ^ r g * Real.exp (-(2 * Real.exp d * vdist p x i j)))
  else
    Real.exp (-(1 / (2 * g))) * (p i ^ r g * t j ^ 2 * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
      Real.exp (-(5 / 2 * vdist p x i j)) * (2 * Real.pi / p i ^ 2))

theorem integrable_domFun (h : RecvHyp g cw p t x e) (d : ℝ) (j i : ι) :
    Integrable (domFun g d p t x j i) := by
  have htj := h.t_pos j
  by_cases hc : sgap p i j ≤ Real.log 3
  · unfold domFun
    simp only [hc, ↓reduceIte]
    exact (integrable_exp_neg_dist (by positivity) (x j)).const_mul _
  · unfold domFun
    simp only [hc, ↓reduceIte]
    exact (integrable_exp_neg_dist (h.p_pos i) (x i)).const_mul _

theorem integral_domFun_le (h : RecvHyp g cw p t x e) (d : ℝ) (j i : ι) :
    ∫ y, domFun g d p t x j i y ≤ domBound g d p t x j i := by
  have htj := h.t_pos j
  have hpi0 : 0 ≤ p i ^ r g := Real.rpow_nonneg (h.p_pos i).le _
  by_cases hc : sgap p i j ≤ Real.log 3
  · simp only [domFun, domBound, hc, ↓reduceIte]
    rw [integral_const_mul, integral_exp_neg_dist (by positivity) (x j)]
    have e1 : t j ^ 2 * (2 * Real.pi / (9997 * t j) ^ 2) = 2 * Real.pi / 9997 ^ 2 := by
      field_simp
    have e2 : 2 * Real.pi / 9997 ^ 2 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      linarith [Real.pi_le_four]
    have hA : 0 ≤ Real.exp (-(1 / (2 * g))) *
        (p i ^ r g * Real.exp (-(2 * Real.exp d * vdist p x i j))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hpi0 (Real.exp_pos _).le)
    calc p i ^ r g * Real.exp (-(1 / (2 * g))) * t j ^ 2 *
          Real.exp (-(2 * Real.exp d * vdist p x i j)) * (2 * Real.pi / (9997 * t j) ^ 2)
        = Real.exp (-(1 / (2 * g))) *
            (p i ^ r g * Real.exp (-(2 * Real.exp d * vdist p x i j))) *
            (t j ^ 2 * (2 * Real.pi / (9997 * t j) ^ 2)) := by ring
      _ = Real.exp (-(1 / (2 * g))) *
            (p i ^ r g * Real.exp (-(2 * Real.exp d * vdist p x i j))) *
            (2 * Real.pi / 9997 ^ 2) := by rw [e1]
      _ ≤ Real.exp (-(1 / (2 * g))) *
            (p i ^ r g * Real.exp (-(2 * Real.exp d * vdist p x i j))) * 1 :=
          mul_le_mul_of_nonneg_left e2 hA
      _ = _ := mul_one _
  · simp only [domFun, domBound, hc, ↓reduceIte]
    rw [integral_const_mul, integral_exp_neg_dist (h.p_pos i) (x i)]
    ring_nf
    exact le_rfl

/-- `τ(y)` times the term of a sender is dominated by `domFun`. -/
theorem tau_mul_recvTerm_le_domFun (h : RecvHyp g cw p t x e) {d : ℝ} (hd : d ≤ 1 / 100)
    {τ : Plane → ℝ} {j : ι}
    (hτ : ∀ y, τ y ≤
      Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j))))
    (hprof : ∀ y, τ y ≠ 0 → ∀ i, profile g (t i) (x i) y ≤ profile g (t j) (x j) y)
    {i : ι} (hij : p j < p i) (y : Plane) :
    τ y * OffsumP.recvTerm g d p x j y i ≤ domFun g d p t x j i y := by
  by_cases hc : sgap p i j ≤ Real.log 3
  · simp only [domFun, hc, ↓reduceIte]
    exact tau_mul_recvTerm_le_near h hd hτ i y
  · simp only [domFun, hc, ↓reduceIte]
    exact tau_mul_recvTerm_le_far h hd hτ hprof
      (OffsumP.mul_lt_of_lt_sgap (h.p_pos j) hij (by norm_num) (not_le.1 hc)) y

/-- **The integral against a tail, sender by sender**: `∫ τ Γ_j ≤ Σ_{p_i > p_j} B_i`. -/
theorem integral_tau_mul_recvWeight_le [Fintype ι] (h : RecvHyp g cw p t x e) {d : ℝ}
    (hd : d ≤ 1 / 100) {τ : Plane → ℝ} (hτ0 : ∀ y, 0 ≤ τ y) {j : ι}
    (hτ : ∀ y, τ y ≤
      Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j))))
    (hprof : ∀ y, τ y ≠ 0 → ∀ i, profile g (t i) (x i) y ≤ profile g (t j) (x j) y) :
    ∫ y, τ y * OffsumP.recvWeight g d p x j y ≤
      ∑ i ∈ Finset.univ.filter (fun i => p j < p i), domBound g d p t x j i := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => p j < p i) := ⟨_, rfl⟩
  rw [← hS]
  have hmem : ∀ i, i ∈ S ↔ p j < p i := by intro i; rw [hS]; simp
  have hW : ∀ y, OffsumP.recvWeight g d p x j y = ∑ i ∈ S, OffsumP.recvTerm g d p x j y i := by
    intro y; rw [hS]; rfl
  have hint : Integrable (fun y => ∑ i ∈ S, domFun g d p t x j i y) :=
    integrable_finsetSum S fun i _ => integrable_domFun h d j i
  calc ∫ y, τ y * OffsumP.recvWeight g d p x j y
      ≤ ∫ y, ∑ i ∈ S, domFun g d p t x j i y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hint
          (Eventually.of_forall fun y => ?_)
        · refine mul_nonneg (hτ0 y) ?_
          rw [hW y]
          exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (Real.rpow_nonneg (h.p_pos i).le _) (sq_nonneg _)
        · change τ y * OffsumP.recvWeight g d p x j y ≤ ∑ i ∈ S, domFun g d p t x j i y
          rw [hW y, Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi =>
            tau_mul_recvTerm_le_domFun h hd hτ hprof ((hmem i).1 hi) y
    _ = ∑ i ∈ S, ∫ y, domFun g d p t x j i y :=
        integral_finsetSum S fun i _ => integrable_domFun h d j i
    _ ≤ ∑ i ∈ S, domBound g d p t x j i :=
        Finset.sum_le_sum fun i _ => integral_domFun_le h d j i

/-! ### Elementary bounds -/

/-- `e^{−2e^d v} ≤ (2/d) e^{−dv} L(v)²` for `0 < d ≤ 1`, `v ≥ 0`. -/
theorem exp_neg_two_exp_mul_le {d v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hv : 0 ≤ v) :
    Real.exp (-(2 * Real.exp d * v)) ≤ 2 / d * Real.exp (-(d * v)) * Lfun v ^ 2 := by
  rw [OffsumP.Lfun_sq_eq_exp_div hv]
  have h1 := OffsumP.one_add_mul_exp_neg_le (v := v) hd hd1
  have hed : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have h2 : Real.exp (-(2 * Real.exp d * v)) ≤
      Real.exp (-(2 * v)) * Real.exp (-(d * v)) * Real.exp (-(d * v / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (1 + d) * v ≤ Real.exp d * v := mul_le_mul_of_nonneg_right hed hv
    nlinarith
  have h3 : Real.exp (-(d * v / 2)) ≤ 2 / d / (1 + v) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  calc Real.exp (-(2 * Real.exp d * v))
      ≤ Real.exp (-(2 * v)) * Real.exp (-(d * v)) * Real.exp (-(d * v / 2)) := h2
    _ ≤ Real.exp (-(2 * v)) * Real.exp (-(d * v)) * (2 / d / (1 + v)) := by gcongr
    _ = 2 / d * Real.exp (-(d * v)) * (Real.exp (-(2 * v)) / (1 + v)) := by ring

/-- `e^{−5v/2} ≤ 4 e^{−v/4} L(v)²` for `v ≥ 0`. -/
theorem exp_neg_five_halves_le {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-(5 / 2 * v)) ≤ 4 * Real.exp (-(v / 4)) * Lfun v ^ 2 := by
  rw [OffsumP.Lfun_sq_eq_exp_div hv]
  have h1 := OffsumP.one_add_mul_exp_neg_le (d := 1 / 2) (v := v) (by norm_num) (by norm_num)
  have e1 : -(1 / 2 * v / 2) = -(v / 4) := by ring
  rw [e1] at h1
  have h3 : Real.exp (-(v / 4)) ≤ 4 / (1 + v) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have e2 : Real.exp (-(5 / 2 * v)) =
      Real.exp (-(2 * v)) * Real.exp (-(v / 4)) * Real.exp (-(v / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e2]
  calc Real.exp (-(2 * v)) * Real.exp (-(v / 4)) * Real.exp (-(v / 4))
      ≤ Real.exp (-(2 * v)) * Real.exp (-(v / 4)) * (4 / (1 + v)) := by gcongr
    _ = 4 * Real.exp (-(v / 4)) * (Real.exp (-(2 * v)) / (1 + v)) := by ring

/-- `(a + s) e^{−δs} ≤ a + 1/δ` for `a, s ≥ 0` and `δ > 0`. -/
theorem add_mul_exp_neg_le {a s δ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hδ : 0 < δ) :
    (a + s) * Real.exp (-(δ * s)) ≤ a + 1 / δ := by
  have hE := Real.exp_pos (-(δ * s))
  have h1 : Real.exp (-(δ * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e : Real.exp (δ * s) * Real.exp (-(δ * s)) = 1 := by rw [← Real.exp_add]; simp
  have h2 : δ * s * Real.exp (-(δ * s)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ * s)) hE.le
    nlinarith
  have h3 : s * Real.exp (-(δ * s)) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha]

/-- `M/(1 − e^{−x}) ≤ M(1 + 1/x)` for `M ≥ 0` and `x > 0`. -/
theorem div_one_sub_exp_neg_le {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x) :
    M / (1 - Real.exp (-x)) ≤ M * (1 + 1 / x) := by
  have hq : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : (1 + x) * Real.exp (-x) ≤ 1 := by
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    nlinarith
  have h2 : 1 ≤ (1 + 1 / x) * (1 - Real.exp (-x)) := by
    have e : (1 + 1 / x) * (1 - Real.exp (-x)) = 1 + (1 - (1 + x) * Real.exp (-x)) / x := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (1 - (1 + x) * Real.exp (-x)) / x := div_nonneg (by linarith) hx.le
    linarith
  rw [div_le_iff₀ (by linarith)]
  calc M = M * 1 := (mul_one M).symm
    _ ≤ M * ((1 + 1 / x) * (1 - Real.exp (-x))) := mul_le_mul_of_nonneg_left h2 hM
    _ = M * (1 + 1 / x) * (1 - Real.exp (-x)) := by ring

theorem packHalf_ge_one : 1 ≤ OffsumP.packHalf := by
  unfold OffsumP.packHalf
  have h1 : 1 ≤ Real.exp (1 / 2 / 4) := Real.one_le_exp (by norm_num)
  have h2 : 0 < 1 - Real.exp (-(3 * (1 / 2) / 4)) := by
    have : Real.exp (-(3 * (1 / 2) / 4) : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  have h3 : 1 - Real.exp (-(3 * (1 / 2) / 4)) ≤ 1 := by
    linarith [Real.exp_pos (-(3 * (1 / 2) / 4))]
  rw [le_div_iff₀ h2]
  have e : 32 * Real.exp (1 / 2 / 4) / (1 / 2) ^ 2 = 128 * Real.exp (1 / 2 / 4) := by ring
  rw [e]
  linarith

/-! ### The numerical conditions -/

/-- The constant of the tails. -/
def tailConst (cw : ℝ) : ℝ :=
  3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 * (1 + 1 / cw)

theorem tailConst_ge_far :
    3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 / cw ≤
      tailConst cw := by
  have hP := OffsumP.packHalf_pos
  unfold tailConst
  rw [div_eq_mul_one_div _ cw]
  have h0 : 0 ≤ 3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 := by
    positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem tailConst_ge_comp (hcw : 0 < cw) : 432 * OffsumP.packHalf / cw ≤ tailConst cw := by
  have hP := OffsumP.packHalf_pos
  refine le_trans ?_ tailConst_ge_far
  refine div_le_div_of_nonneg_right ?_ hcw.le
  have h1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ (1 + 1 / (6 / 10 ^ 7 / 4) : ℝ) ^ 2 := by norm_num
  have h3 : 432 * OffsumP.packHalf ≤ 3200 * OffsumP.packHalf := by linarith
  calc 432 * OffsumP.packHalf ≤ 3200 * OffsumP.packHalf * 1 * 1 := by linarith
    _ ≤ 3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 := by
        rw [mul_assoc 3200 (Real.exp 4)]
        nlinarith

theorem tailConst_ge_six (hcw : 0 < cw) : 6 ≤ tailConst cw := by
  have hP := packHalf_ge_one
  have h1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ (1 + 1 / (6 / 10 ^ 7 / 4) : ℝ) ^ 2 := by norm_num
  have h3 : 1 ≤ 1 + 1 / cw := by have := one_div_pos.2 hcw; linarith
  unfold tailConst
  have h4 : 1 ≤ Real.exp 4 * OffsumP.packHalf := by nlinarith
  have h5 : 1 ≤ Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 := by nlinarith
  have h6 : 1 ≤ Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 * (1 + 1 / cw) := by
    nlinarith
  nlinarith

theorem tailConst_pos (hcw : 0 < cw) : 0 < tailConst cw := by
  linarith [tailConst_ge_six hcw]

/-- The conditions on `g` used for the tails (`d = d₀'`). -/
structure TailNum (g cw : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1 / 10 ^ 7
  g_le_d : g ≤ Scales.d₀' g
  d_le : Scales.d₀' g ≤ 1 / 100
  K_ge : 1 ≤ Scales.K g
  dK_ge : 2 ≤ Scales.d₀' g * Scales.K g
  small : tailConst cw * Real.exp (-(1 / (2 * g))) ≤
    g ^ 2 * Real.exp (-(Scales.d₀' g * Scales.K g))

theorem TailNum.d_pos (hn : TailNum g cw) : 0 < Scales.d₀' g := hn.g_pos.trans_le hn.g_le_d

/-- The conditions `TailNum` hold for small `g`. -/
theorem eventually_tailNum (hcw : 0 < cw) : ∀ᶠ g in 𝓝[>] 0, TailNum g cw := by
  have hC := tailConst_pos hcw
  have hd0 : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Ioo 0 (min (1 / 10 ^ 7) (1 / tailConst cw)) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (by positivity))
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (30 / 1000 : ℝ) ≤ 1 / 100 :=
    hd0.eventually (eventually_le_nhds (by norm_num))
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 2 ≤ g ^ (-(9 / 1000 : ℝ)) :=
    (Scales.tendsto_rpow_neg_atTop (by norm_num)).eventually_ge_atTop 2
  have h4 := Squares.eventually_exp_neg_rpow_le (t := 1 / 2) (p := 1) (q := 9 / 1000) 1 3
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h1, h2, h3, h4] with g hg hd hdK hexp
  obtain ⟨hg0, hg1⟩ := hg
  have hg7 : g ≤ 1 / 10 ^ 7 := hg1.le.trans (min_le_left _ _)
  have hgC : g * tailConst cw ≤ 1 := by
    have := hg1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have edK : Scales.d₀' g * Scales.K g = g ^ (-(9 / 1000 : ℝ)) := by
    rw [Scales.d₀', Scales.K, ← Real.rpow_add hg0]
    norm_num
  have hgd : g ≤ Scales.d₀' g := by
    calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
      _ ≤ g ^ (30 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg0 (by linarith) (by norm_num)
  have hK : 1 ≤ Scales.K g := (Scales.one_lt_K hg0 (by linarith)).le
  refine ⟨hg0, hg7, hgd, hd, hK, by rw [edK]; exact hdK, ?_⟩
  have e1 : 1 / 2 * g ^ (-(1 : ℝ)) = 1 / (2 * g) := by
    rw [Real.rpow_neg_one]
    field_simp
  rw [e1, one_mul] at hexp
  rw [edK]
  calc tailConst cw * Real.exp (-(1 / (2 * g)))
      ≤ tailConst cw * (g ^ 3 * Real.exp (-g ^ (-(9 / 1000 : ℝ)))) := by gcongr
    _ = (g * tailConst cw) * (g ^ 2 * Real.exp (-g ^ (-(9 / 1000 : ℝ)))) := by ring
    _ ≤ 1 * (g ^ 2 * Real.exp (-g ^ (-(9 / 1000 : ℝ)))) := by gcongr
    _ = _ := one_mul _

/-! ### The three classes of senders -/

section Classes

variable {j : ι}

/-- `p_i^r ≤ 3 p_j^r` for `s_ij ≤ log 3`. -/
theorem near_rpow_le (hn : TailNum g cw) (h : RecvHyp g cw p t x e) {i : ι} (hij : p j < p i)
    (hs : sgap p i j ≤ Real.log 3) : p i ^ r g ≤ 3 * p j ^ r g := by
  rw [OffsumP.rpow_eq_exp_sgap_mul (h.p_pos j) hij (r g)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (h.p_pos j).le _)
  have h1 : r g * sgap p i j ≤ 1 := by
    simp only [LTFixedRank.Exps.r]
    have := OffsumP.log_three_le_two
    have := OffsumP.sgap_nonneg p i j
    have := hn.g_le
    have := hn.g_pos
    nlinarith
  calc Real.exp (r g * sgap p i j) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- The senders with `s_ij ≤ 4d`, termwise: `B_i ≤ e^{−dK} p_j^r L(v_ij)²`. -/
theorem domBound_le_close (hn : TailNum g cw) (hcw : 0 < cw) (h : RecvHyp g cw p t x e) {i : ι}
    (hij : p j < p i) (hs : sgap p i j ≤ 4 * Scales.d₀' g) :
    domBound g (Scales.d₀' g) p t x j i ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) * (p j ^ r g * Lfun (vdist p x i j) ^ 2) := by
  have hd := hn.d_pos
  have hg := hn.g_pos
  have hpj := h.p_pos j
  have hs3 : sgap p i j ≤ Real.log 3 :=
    hs.trans (by linarith [OffsumP.one_lt_log_three, hn.d_le])
  simp only [domBound, hs3, ↓reduceIte]
  have hv0 : 0 ≤ vdist p x i j := by rw [OffsumP.vdist_of_lt x hij]; positivity
  have hr := near_rpow_le hn h hij hs3
  have hL := exp_neg_two_exp_mul_le hd (by linarith [hn.d_le]) hv0
  have hexp1 : Real.exp (-(Scales.d₀' g * vdist p x i j)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hE : 6 * Real.exp (-(1 / (2 * g))) / Scales.d₀' g ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) := by
    have h6 := tailConst_ge_six hcw
    have h1 : 6 * Real.exp (-(1 / (2 * g))) ≤ g ^ 2 * Real.exp (-(Scales.d₀' g * Scales.K g)) :=
      (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans hn.small
    rw [div_le_iff₀ hd]
    have h2 : g ^ 2 ≤ Scales.d₀' g := by nlinarith [hn.g_le_d, hn.g_le]
    nlinarith [Real.exp_pos (-(Scales.d₀' g * Scales.K g))]
  have hpj0 : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
  have hL0 : 0 ≤ Lfun (vdist p x i j) ^ 2 := sq_nonneg _
  calc Real.exp (-(1 / (2 * g))) *
        (p i ^ r g * Real.exp (-(2 * Real.exp (Scales.d₀' g) * vdist p x i j)))
      ≤ Real.exp (-(1 / (2 * g))) * (3 * p j ^ r g * (2 / Scales.d₀' g * 1 *
          Lfun (vdist p x i j) ^ 2)) := by
        gcongr
        exact hL.trans (by gcongr)
    _ = 6 * Real.exp (-(1 / (2 * g))) / Scales.d₀' g * (p j ^ r g * Lfun (vdist p x i j) ^ 2) := by
        ring
    _ ≤ _ := by gcongr

/-- The senders with `4d < s_ij ≤ log 3`: (gain), and packing of their centers at the scale
`K/(4p_j)` with the weight `e^{−dv_ij}`. -/
theorem sum_domBound_le_comp (hcw : 0 < cw) (hn : TailNum g cw) (h : RecvHyp g cw p t x e)
    (S : Finset ι)
    (hS : ∀ i ∈ S, p j < p i ∧ 4 * Scales.d₀' g < sgap p i j ∧ sgap p i j ≤ Real.log 3) :
    ∑ i ∈ S, domBound g (Scales.d₀' g) p t x j i ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 * (p j ^ r g * e j) := by
  have hpj := h.p_pos j
  have hg := hn.g_pos
  have hd := hn.d_pos
  have hej := h.e_nonneg j
  have hP := OffsumP.packHalf_pos
  obtain ⟨M, hM⟩ : ∃ M, M = 12 * Real.exp (-(1 / (2 * g))) / (Scales.d₀' g * g * cw) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hpt : ∀ i ∈ S, domBound g (Scales.d₀' g) p t x j i ≤
      M * (p j ^ r g * e j) * Real.exp (-(2 * Scales.d₀' g * p j * dist (x j) (x i) / 2)) := by
    intro i hi
    obtain ⟨hij, hs4, hs3⟩ := hS i hi
    simp only [domBound, hs3, ↓reduceIte]
    have hv : vdist p x i j = p j * dist (x i) (x j) := OffsumP.vdist_of_lt x hij
    have hv0 : 0 ≤ vdist p x i j := by rw [hv]; positivity
    have hr := near_rpow_le hn h hij hs3
    have hL := exp_neg_two_exp_mul_le hd (by linarith [hn.d_le]) hv0
    have hwit : Real.exp (4 * Scales.d₀' g) * p j < p i :=
      OffsumP.mul_lt_of_lt_sgap hpj hij (Real.exp_pos _) (by rw [Real.log_exp]; exact hs4)
    have hW := Lfun_sq_le h hcw hg hwit
    have hW' : Lfun (vdist p x i j) ^ 2 ≤ 2 / g / cw * e j := by
      refine hW.trans (mul_le_mul_of_nonneg_right ?_ hej)
      refine div_le_div_of_nonneg_right ?_ hcw.le
      have h4 : 2 ≤ g⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hg]
        linarith [hn.g_le]
      have := OffsumP.log_three_le_two
      have e2 : 2 / g = g⁻¹ + g⁻¹ := by ring
      rw [e2]
      linarith
    have hexp : Real.exp (-(2 * Scales.d₀' g * p j * dist (x j) (x i) / 2)) =
        Real.exp (-(Scales.d₀' g * vdist p x i j)) := by
      rw [hv, dist_comm]
      ring_nf
    rw [hexp]
    have hpj0 : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
    calc Real.exp (-(1 / (2 * g))) *
          (p i ^ r g * Real.exp (-(2 * Real.exp (Scales.d₀' g) * vdist p x i j)))
        ≤ Real.exp (-(1 / (2 * g))) * (3 * p j ^ r g * (2 / Scales.d₀' g *
            Real.exp (-(Scales.d₀' g * vdist p x i j)) * (2 / g / cw * e j))) := by
          gcongr
          exact hL.trans (by gcongr)
      _ = M * (p j ^ r g * e j) * Real.exp (-(Scales.d₀' g * vdist p x i j)) := by
          rw [hM]
          field_simp
          ring
  have hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      Scales.d₀' g * Scales.K g / 2 / (2 * Scales.d₀' g * p j) ≤ dist (x i) (x i') := by
    intro i hi i' hi' hne
    have ht : ∀ k ∈ S, t k ≤ 4 * p j := by
      intro k hk
      have h3 : p k ≤ 3 * p j :=
        OffsumP.le_mul_of_sgap_le hpj (hS k hk).1 (by norm_num) (hS k hk).2.2
      linarith [mom_le h k]
    have hK := K_div_le_dist h hg hne (max_le (ht i hi) (ht i' hi'))
    have e : Scales.d₀' g * Scales.K g / 2 / (2 * Scales.d₀' g * p j) = Scales.K g / (4 * p j) := by
      field_simp
      ring
    rw [e]
    exact hK
  have hpack := OffsumP.sum_exp_half_le_of_sep S x (x j) (lam := 2 * Scales.d₀' g * p j)
    (σ := Scales.d₀' g * Scales.K g / 2) (by positivity) (by linarith [hn.dK_ge]) hsep
  have hnum : M * (9 * OffsumP.packHalf) ≤ Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 := by
    have hc := tailConst_ge_comp hcw
    have hE0 := Real.exp_pos (-(1 / (2 * g)))
    have h1 : 432 * OffsumP.packHalf / cw * Real.exp (-(1 / (2 * g))) ≤
        g ^ 2 * Real.exp (-(Scales.d₀' g * Scales.K g)) :=
      (mul_le_mul_of_nonneg_right hc hE0.le).trans hn.small
    have h2 : g ^ 2 ≤ Scales.d₀' g * g := by nlinarith [hn.g_le_d]
    have h3 : 432 * OffsumP.packHalf * Real.exp (-(1 / (2 * g))) ≤
        Scales.d₀' g * g * cw * Real.exp (-(Scales.d₀' g * Scales.K g)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcw] at h1
      have := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (Real.exp_pos (-(Scales.d₀' g * Scales.K g))).le hcw.le)
      nlinarith
    rw [hM, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ∑ i ∈ S, domBound g (Scales.d₀' g) p t x j i
      ≤ ∑ i ∈ S, M * (p j ^ r g * e j) *
          Real.exp (-(2 * Scales.d₀' g * p j * dist (x j) (x i) / 2)) := Finset.sum_le_sum hpt
    _ = M * (p j ^ r g * e j) *
          ∑ i ∈ S, Real.exp (-(2 * Scales.d₀' g * p j * dist (x j) (x i) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ M * (p j ^ r g * e j) * (9 * OffsumP.packHalf) := by
        have : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
        gcongr
    _ = M * (9 * OffsumP.packHalf) * (p j ^ r g * e j) := by ring
    _ ≤ _ := by
        have : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
        gcongr

/-- A sender with `s_ij > log 3`, by (gain):
`p_i^r t_j² e^{−δ₀ s_ij} e^{−5v_ij/2} 2π/p_i² ≤
32 (g⁻¹ + 4/δ₀)/cw · e^{−(2 + δ₀/4)s_ij} e^{−v_ij/4} · p_j^r e_j`. -/
theorem far_term_le (hcw : 0 < cw) (hn : TailNum g cw) (h : RecvHyp g cw p t x e) {i : ι}
    (hij : p j < p i) (hs : Real.log 3 < sgap p i j) :
    p i ^ r g * t j ^ 2 * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
        Real.exp (-(5 / 2 * vdist p x i j)) * (2 * Real.pi / p i ^ 2) ≤
      32 * (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) / cw *
        (Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) * Real.exp (-(vdist p x i j / 4))) *
          (p j ^ r g * e j) := by
  have hpj := h.p_pos j
  have htj := h.t_pos j
  have hg := hn.g_pos
  have hej := h.e_nonneg j
  have hs0 : 0 ≤ sgap p i j := OffsumP.sgap_nonneg p i j
  have hv0 : 0 ≤ vdist p x i j := by rw [OffsumP.vdist_of_lt x hij]; positivity
  have hpi_eq : p i = Real.exp (sgap p i j) * p j := OffsumP.eq_exp_sgap_mul hpj hij
  have hrp : p i ^ r g = Real.exp (r g * sgap p i j) * p j ^ r g :=
    OffsumP.rpow_eq_exp_sgap_mul hpj hij (r g)
  have h1 : t j ^ 2 * (2 * Real.pi / p i ^ 2) ≤
      200 * Real.pi / 81 * Real.exp (-(2 * sgap p i j)) := by
    have ht2 : t j ^ 2 ≤ (10 / 9 * p j) ^ 2 := pow_le_pow_left₀ htj.le (mom_le h j) 2
    have hpi2 : p i ^ 2 = Real.exp (2 * sgap p i j) * p j ^ 2 := by
      rw [hpi_eq, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [hpi2, Real.exp_neg]
    calc t j ^ 2 * (2 * Real.pi / (Real.exp (2 * sgap p i j) * p j ^ 2))
        ≤ (10 / 9 * p j) ^ 2 * (2 * Real.pi / (Real.exp (2 * sgap p i j) * p j ^ 2)) := by
          gcongr
      _ = 200 * Real.pi / 81 * (Real.exp (2 * sgap p i j))⁻¹ := by
          field_simp
          ring
  have h2 : Real.exp (r g * sgap p i j) * Real.exp (-(2 * sgap p i j)) *
      Real.exp (-(6 / 10 ^ 7 * sgap p i j)) ≤
      Real.exp (-(6 / 10 ^ 7 / 4 * sgap p i j)) *
        Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : r g ≤ 3 / 10 ^ 7 := by
      simp only [LTFixedRank.Exps.r]
      linarith [hn.g_le]
    nlinarith
  have h3 := exp_neg_five_halves_le hv0
  have hwit : Real.exp (4 * Scales.d₀' g) * p j < p i :=
    OffsumP.mul_lt_of_lt_sgap hpj hij (Real.exp_pos _)
      (by rw [Real.log_exp]; linarith [OffsumP.one_lt_log_three, hn.d_le])
  have h4 := Lfun_sq_le h hcw hg hwit
  have h5 := add_mul_exp_neg_le (a := g⁻¹) (s := sgap p i j) (δ := 6 / 10 ^ 7 / 4)
    (inv_nonneg.2 hg.le) hs0 (by norm_num)
  have hpj0 : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
  have hW0 : 0 ≤ (g⁻¹ + sgap p i j) / cw * e j := by positivity
  calc p i ^ r g * t j ^ 2 * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
          Real.exp (-(5 / 2 * vdist p x i j)) * (2 * Real.pi / p i ^ 2)
      = p j ^ r g * Real.exp (r g * sgap p i j) * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
          Real.exp (-(5 / 2 * vdist p x i j)) * (t j ^ 2 * (2 * Real.pi / p i ^ 2)) := by
        rw [hrp]
        ring
    _ ≤ p j ^ r g * Real.exp (r g * sgap p i j) * Real.exp (-(6 / 10 ^ 7 * sgap p i j)) *
          (4 * Real.exp (-(vdist p x i j / 4)) * ((g⁻¹ + sgap p i j) / cw * e j)) *
          (200 * Real.pi / 81 * Real.exp (-(2 * sgap p i j))) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = 800 * Real.pi / 81 / cw * (p j ^ r g * e j) * Real.exp (-(vdist p x i j / 4)) *
          (g⁻¹ + sgap p i j) * (Real.exp (r g * sgap p i j) * Real.exp (-(2 * sgap p i j)) *
            Real.exp (-(6 / 10 ^ 7 * sgap p i j))) := by
        ring
    _ ≤ 800 * Real.pi / 81 / cw * (p j ^ r g * e j) * Real.exp (-(vdist p x i j / 4)) *
          (g⁻¹ + sgap p i j) * (Real.exp (-(6 / 10 ^ 7 / 4 * sgap p i j)) *
            Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j))) := by
        gcongr
    _ = 800 * Real.pi / 81 / cw * (p j ^ r g * e j) * Real.exp (-(vdist p x i j / 4)) *
          Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          ((g⁻¹ + sgap p i j) * Real.exp (-(6 / 10 ^ 7 / 4 * sgap p i j))) := by
        ring
    _ ≤ 800 * Real.pi / 81 / cw * (p j ^ r g * e j) * Real.exp (-(vdist p x i j / 4)) *
          Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) := by
        gcongr
    _ ≤ 32 / cw * (p j ^ r g * e j) * Real.exp (-(vdist p x i j / 4)) *
          Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) := by
        gcongr
        linarith [Real.pi_lt_d2]
    _ = _ := by ring

/-- The senders above `j`, summed by the levels `⌊s_ij⌋ = n`: the centers of a level are
`K/(e^{n+2}p_j)`-separated, so `Σ e^{−v_ij/4} ≤ 25 e^{2n+4} packHalf` on a level, and the factor
`e^{−(2 + δ₀/4)s_ij}` makes the levels decay geometrically. -/
theorem sum_far_le (hn : TailNum g cw) (h : RecvHyp g cw p t x e) (S : Finset ι)
    (hS : ∀ i ∈ S, p j < p i) :
    ∑ i ∈ S, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) * Real.exp (-(vdist p x i j / 4)) ≤
      25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) := by
  have hpj := h.p_pos j
  have hg := hn.g_pos
  have hK1 := hn.K_ge
  have hK0 := Scales.K_pos hg
  have hP := OffsumP.packHalf_pos
  have hδ : (0 : ℝ) < 6 / 10 ^ 7 / 4 := by norm_num
  have hq0 : 0 ≤ Real.exp (-(6 / 10 ^ 7 / 4 : ℝ)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(6 / 10 ^ 7 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hM : (0 : ℝ) ≤ 25 * Real.exp 4 * OffsumP.packHalf := by positivity
  have hlev : ∀ n : ℕ, ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
      Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) * Real.exp (-(vdist p x i j / 4)) ≤
        25 * Real.exp 4 * OffsumP.packHalf * Real.exp (-(6 / 10 ^ 7 / 4 : ℝ)) ^ n := by
    intro n
    obtain ⟨C, hC⟩ : ∃ C : Finset ι, C = S.filter (fun i => ⌊sgap p i j⌋₊ = n) := ⟨_, rfl⟩
    rw [← hC]
    have hmemC : ∀ i ∈ C, p j < p i ∧ (n : ℝ) ≤ sgap p i j ∧ sgap p i j < n + 1 := by
      intro i hi
      rw [hC, Finset.mem_filter] at hi
      have hs0 := OffsumP.sgap_nonneg p i j
      refine ⟨hS i hi.1, ?_, ?_⟩
      · have := Nat.floor_le hs0
        rwa [hi.2] at this
      · have := Nat.lt_floor_add_one (sgap p i j)
        rwa [hi.2] at this
    have ht : ∀ i ∈ C, t i ≤ Real.exp ((n : ℝ) + 2) * p j := by
      intro i hi
      obtain ⟨hij, -, hs1⟩ := hmemC i hi
      have h1 : p i ≤ Real.exp ((n : ℝ) + 1) * p j :=
        OffsumP.le_mul_of_sgap_le hpj hij (Real.exp_pos _) (by rw [Real.log_exp]; exact hs1.le)
      have h2 : Real.exp ((n : ℝ) + 2) = Real.exp 1 * Real.exp ((n : ℝ) + 1) := by
        rw [← Real.exp_add]
        ring_nf
      have h3 : (10 / 9 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc t i ≤ 10 / 9 * p i := mom_le h i
        _ ≤ 10 / 9 * (Real.exp ((n : ℝ) + 1) * p j) := by gcongr
        _ ≤ Real.exp 1 * (Real.exp ((n : ℝ) + 1) * p j) := by gcongr
        _ = Real.exp ((n : ℝ) + 2) * p j := by rw [h2]; ring
    have hsep : ∀ i ∈ C, ∀ i' ∈ C, i ≠ i' →
        Scales.K g / (2 * Real.exp ((n : ℝ) + 2)) / (p j / 2) ≤ dist (x i) (x i') := by
      intro i hi i' hi' hne
      have hK := K_div_le_dist h hg hne (max_le (ht i hi) (ht i' hi'))
      have e : Scales.K g / (2 * Real.exp ((n : ℝ) + 2)) / (p j / 2) =
          Scales.K g / (Real.exp ((n : ℝ) + 2) * p j) := by
        field_simp
      rw [e]
      exact hK
    have hpack := sum_exp_le_of_sep C x (x j) (lam := p j / 2)
      (σ := Scales.K g / (2 * Real.exp ((n : ℝ) + 2))) (b := 1 / 2) (by positivity)
      (by positivity) (by norm_num) hsep
    have hσ : (1 + 2 / (Scales.K g / (2 * Real.exp ((n : ℝ) + 2)))) ^ 2 ≤
        25 * Real.exp (2 * (n : ℝ) + 4) := by
      have hE1 : 1 ≤ Real.exp ((n : ℝ) + 2) := Real.one_le_exp (by positivity)
      have e : 2 / (Scales.K g / (2 * Real.exp ((n : ℝ) + 2))) =
          4 * Real.exp ((n : ℝ) + 2) / Scales.K g := by
        field_simp
        ring
      have h1 : 4 * Real.exp ((n : ℝ) + 2) / Scales.K g ≤ 4 * Real.exp ((n : ℝ) + 2) := by
        rw [div_le_iff₀ hK0]
        nlinarith [Real.exp_pos ((n : ℝ) + 2)]
      have h2 : 0 ≤ 4 * Real.exp ((n : ℝ) + 2) / Scales.K g := by positivity
      have e2 : Real.exp (2 * (n : ℝ) + 4) = Real.exp ((n : ℝ) + 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      rw [e, e2]
      nlinarith
    have hpt : ∀ i ∈ C, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
        Real.exp (-(vdist p x i j / 4)) ≤
        Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
          Real.exp (-(1 / 2 * (p j / 2 * dist (x j) (x i)))) := by
      intro i hi
      obtain ⟨hij, hn1, -⟩ := hmemC i hi
      have hv : vdist p x i j = p j * dist (x i) (x j) := OffsumP.vdist_of_lt x hij
      have e : -(vdist p x i j / 4) = -(1 / 2 * (p j / 2 * dist (x j) (x i))) := by
        rw [hv, dist_comm]
        ring
      rw [e]
      gcongr
    have e3 : Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) * Real.exp (2 * (n : ℝ) + 4) =
        Real.exp 4 * Real.exp (-(6 / 10 ^ 7 / 4 : ℝ)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc ∑ i ∈ C, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          Real.exp (-(vdist p x i j / 4))
        ≤ ∑ i ∈ C, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            Real.exp (-(1 / 2 * (p j / 2 * dist (x j) (x i)))) := Finset.sum_le_sum hpt
      _ = Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            ∑ i ∈ C, Real.exp (-(1 / 2 * (p j / 2 * dist (x j) (x i)))) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            ((1 + 2 / (Scales.K g / (2 * Real.exp ((n : ℝ) + 2)))) ^ 2 *
              (32 * Real.exp (1 / 2 / 4) / (1 / 2) ^ 2) /
                (1 - Real.exp (-(3 * (1 / 2) / 4)))) := by
          gcongr
      _ = Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            ((1 + 2 / (Scales.K g / (2 * Real.exp ((n : ℝ) + 2)))) ^ 2 * OffsumP.packHalf) := by
          unfold OffsumP.packHalf
          ring
      _ ≤ Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            (25 * Real.exp (2 * (n : ℝ) + 4) * OffsumP.packHalf) := by
          gcongr
      _ = 25 * OffsumP.packHalf * (Real.exp (-((2 + 6 / 10 ^ 7 / 4) * (n : ℝ))) *
            Real.exp (2 * (n : ℝ) + 4)) := by ring
      _ = 25 * OffsumP.packHalf * (Real.exp 4 * Real.exp (-(6 / 10 ^ 7 / 4 : ℝ)) ^ n) := by
          rw [e3]
      _ = _ := by ring
  calc ∑ i ∈ S, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
        Real.exp (-(vdist p x i j / 4))
      ≤ 25 * Real.exp 4 * OffsumP.packHalf / (1 - Real.exp (-(6 / 10 ^ 7 / 4 : ℝ))) :=
        sum_le_of_level_sum S (fun i => ⌊sgap p i j⌋₊) _ hq0 hq1 hM hlev
    _ ≤ _ := div_one_sub_exp_neg_le hM hδ

/-- The senders with `s_ij > log 3`: the levels `⌊s_ij⌋ = n` decay like `e^{−δ₀ n/4}`, and
`e^{−1/(2g)}` absorbs the constants. -/
theorem sum_domBound_le_far (hcw : 0 < cw) (hn : TailNum g cw) (h : RecvHyp g cw p t x e)
    (S : Finset ι) (hS : ∀ i ∈ S, p j < p i ∧ Real.log 3 < sgap p i j) :
    ∑ i ∈ S, domBound g (Scales.d₀' g) p t x j i ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 * (p j ^ r g * e j) := by
  have hpj := h.p_pos j
  have hg := hn.g_pos
  have hej := h.e_nonneg j
  have hP := OffsumP.packHalf_pos
  have hE0 := Real.exp_pos (-(1 / (2 * g)))
  have hpj0 : 0 ≤ p j ^ r g := Real.rpow_nonneg hpj.le _
  obtain ⟨C, hC⟩ : ∃ C, C =
      Real.exp (-(1 / (2 * g))) * (32 * (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) / cw) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpt : ∀ i ∈ S, domBound g (Scales.d₀' g) p t x j i ≤
      C * (p j ^ r g * e j) * (Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
        Real.exp (-(vdist p x i j / 4))) := by
    intro i hi
    obtain ⟨hij, hs⟩ := hS i hi
    simp only [domBound, not_le.2 hs, ↓reduceIte]
    have := far_term_le hcw hn h hij hs
    calc Real.exp (-(1 / (2 * g))) * (p i ^ r g * t j ^ 2 *
          Real.exp (-(6 / 10 ^ 7 * sgap p i j)) * Real.exp (-(5 / 2 * vdist p x i j)) *
            (2 * Real.pi / p i ^ 2))
        ≤ Real.exp (-(1 / (2 * g))) * (32 * (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) / cw *
          (Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) * Real.exp (-(vdist p x i j / 4))) *
            (p j ^ r g * e j)) := mul_le_mul_of_nonneg_left this hE0.le
      _ = _ := by rw [hC]; ring
  have hsum := sum_far_le hn h S (fun i hi => (hS i hi).1)
  have hnum : C * (25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4))) ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 := by
    have hD1 : (1 : ℝ) ≤ 1 + 1 / (6 / 10 ^ 7 / 4) := by norm_num
    have hg1 : 1 ≤ g⁻¹ := by rw [one_le_inv₀ hg]; linarith [hn.g_le]
    have hgD : g⁻¹ + 1 / (6 / 10 ^ 7 / 4) ≤ g⁻¹ * (1 + 1 / (6 / 10 ^ 7 / 4)) := by nlinarith
    have h1 : 3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 / cw *
        Real.exp (-(1 / (2 * g))) ≤ g ^ 2 * Real.exp (-(Scales.d₀' g * Scales.K g)) :=
      (mul_le_mul_of_nonneg_right tailConst_ge_far hE0.le).trans hn.small
    have hX := Real.exp_pos (-(Scales.d₀' g * Scales.K g))
    rw [hC]
    calc Real.exp (-(1 / (2 * g))) * (32 * (g⁻¹ + 1 / (6 / 10 ^ 7 / 4)) / cw) *
          (25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)))
        ≤ Real.exp (-(1 / (2 * g))) * (32 * (g⁻¹ * (1 + 1 / (6 / 10 ^ 7 / 4))) / cw) *
            (25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4))) := by
          gcongr
      _ = 3200 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4)) ^ 2 / cw *
            Real.exp (-(1 / (2 * g))) / (4 * g) := by
          field_simp
          ring
      _ ≤ g ^ 2 * Real.exp (-(Scales.d₀' g * Scales.K g)) / (4 * g) := by gcongr
      _ = g * Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 := by
          field_simp
      _ ≤ Real.exp (-(Scales.d₀' g * Scales.K g)) / 4 :=
          div_le_div_of_nonneg_right
            (mul_le_of_le_one_left hX.le (by linarith [hn.g_le])) (by norm_num)
  calc ∑ i ∈ S, domBound g (Scales.d₀' g) p t x j i
      ≤ ∑ i ∈ S, C * (p j ^ r g * e j) * (Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          Real.exp (-(vdist p x i j / 4))) := Finset.sum_le_sum hpt
    _ = C * (p j ^ r g * e j) * ∑ i ∈ S, Real.exp (-((2 + 6 / 10 ^ 7 / 4) * sgap p i j)) *
          Real.exp (-(vdist p x i j / 4)) := by
        rw [Finset.mul_sum]
    _ ≤ C * (p j ^ r g * e j) *
          (25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4))) := by
        gcongr
    _ = C * (25 * Real.exp 4 * OffsumP.packHalf * (1 + 1 / (6 / 10 ^ 7 / 4))) *
          (p j ^ r g * e j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mul_nonneg hpj0 hej)

end Classes

/-- The three classes `s_ij ≤ 4d`, `4d < s_ij ≤ log 3` and `s_ij > log 3` together:
`Σ_{p_i > p_j} B_i ≤ e^{−dK} (p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²)`. -/
theorem sum_domBound_le [Fintype ι] (hcw : 0 < cw) (hn : TailNum g cw)
    (h : RecvHyp g cw p t x e) (j : ι) :
    ∑ i ∈ Finset.univ.filter (fun i => p j < p i), domBound g (Scales.d₀' g) p t x j i ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) * OffsumP.recvShare g (Scales.d₀' g) p x e j := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => p j < p i) := ⟨_, rfl⟩
  rw [← hS]
  have hmem : ∀ i, i ∈ S ↔ p j < p i := by intro i; rw [hS]; simp
  have hR : OffsumP.recvShare g (Scales.d₀' g) p x e j = p j ^ r g * e j +
      ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
        p j ^ r g * Lfun (vdist p x i j) ^ 2 := by
    rw [OffsumP.recvShare, hS, Finset.filter_filter]
  rw [hR, ← Finset.sum_filter_add_sum_filter_not S (fun i => sgap p i j ≤ 4 * Scales.d₀' g)]
  obtain ⟨T1, hT1⟩ : ∃ T1 : Finset ι,
      T1 = S.filter (fun i => ¬ sgap p i j ≤ 4 * Scales.d₀' g) := ⟨_, rfl⟩
  rw [← hT1, ← Finset.sum_filter_add_sum_filter_not T1 (fun i => sgap p i j ≤ Real.log 3)]
  have hmem1 : ∀ i ∈ T1, p j < p i ∧ 4 * Scales.d₀' g < sgap p i j := by
    intro i hi
    rw [hT1, Finset.mem_filter, hmem, not_le] at hi
    exact hi
  have h1 : ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
      domBound g (Scales.d₀' g) p t x j i ≤
        Real.exp (-(Scales.d₀' g * Scales.K g)) *
          ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
            p j ^ r g * Lfun (vdist p x i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter, hmem] at hi
    exact domBound_le_close hn hcw h hi.1 hi.2
  have h2 := sum_domBound_le_comp hcw hn h (T1.filter (fun i => sgap p i j ≤ Real.log 3))
    (fun i hi => by
      rw [Finset.mem_filter] at hi
      exact ⟨(hmem1 i hi.1).1, (hmem1 i hi.1).2, hi.2⟩)
  have h3 := sum_domBound_le_far hcw hn h (T1.filter (fun i => ¬ sgap p i j ≤ Real.log 3))
    (fun i hi => by
      rw [Finset.mem_filter, not_le] at hi
      exact ⟨(hmem1 i hi.1).1, hi.2⟩)
  have hA : 0 ≤ Real.exp (-(Scales.d₀' g * Scales.K g)) * (p j ^ r g * e j) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg (h.p_pos j).le _) (h.e_nonneg j))
  rw [mul_add]
  linarith

/-- **The receiving weight against an assigned tail**, for a fixed `g` satisfying `TailNum`. -/
theorem integral_recvWeight_tail_le_of_tailNum [Fintype ι] (hcw : 0 < cw) (hn : TailNum g cw)
    (h : RecvHyp g cw p t x e) {j : ι} {τ : Plane → ℝ} (hτ0 : ∀ y, 0 ≤ τ y)
    (hτ : ∀ y, τ y ≤
      Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j))))
    (hprof : ∀ y, τ y ≠ 0 → ∀ i, profile g (t i) (x i) y ≤ profile g (t j) (x j) y) :
    ∫ y, τ y * OffsumP.recvWeight g (Scales.d₀' g) p x j y ≤
      Real.exp (-(Scales.d₀' g * Scales.K g)) * OffsumP.recvShare g (Scales.d₀' g) p x e j :=
  (integral_tau_mul_recvWeight_le h hn.d_le hτ0 hτ hprof).trans (sum_domBound_le hcw hn h j)

end Tail

end OffsumPC

end LTSmallExp.Comparison
