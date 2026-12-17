import LTSmallExp.Comparison.TraceExp.PairEntryBilinear

/-!
# Pair entries: differentiation in the log-momentum (paper, lines 1738–1740)

For real source families `u_x, v_x` the coupling `Q(x) = ∬ u_x(y) K₀(eˣ|y − w|) v_x(w) dy dw` is
differentiated under both integrals, with `d/dx K₀(eˣρ) = −P(eˣρ)`, `P(t) = tK₁(t)`:
`Q'(x) = ∬ ∂u_x K₀ v_x + ∬ u_x K₀ ∂v_x − ∬ u_x P v_x`.
The domination uses a common majorant `F` of the sources and their derivatives near `x` and a
uniform bound for the kernel potential `∫ K₀(c|y − w|) F(w) dw` with `c ≤ eˣ`; `0 ≤ P ≤ 1`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP)

namespace PairEntry

/-- The real coupling `∬ u(y) 𝒦(|y − w|) v(w) dy dw` of two sources through a radial kernel. -/
def couplingK (𝒦 : ℝ → ℝ) (u v : Plane → ℝ) : ℝ := ∫ y, u y * ∫ w, 𝒦 (dist y w) * v w

/-- The coupling at momentum `k`, `∬ u(y) K₀(k|y − w|) v(w) dy dw`. -/
def coupling (k : ℝ) (u v : Plane → ℝ) : ℝ := couplingK (fun ρ => besselK0 (k * ρ)) u v

/-- The derivative of `x ↦ coupling (eˣ) u_x v_x` at momentum `k = eˣ`:
`∬ ∂u K₀ v + ∬ u (K₀ ∂v − P v)`. -/
def couplingDeriv (k : ℝ) (u v du dv : Plane → ℝ) : ℝ :=
  (∫ y, du y * ∫ w, besselK0 (k * dist y w) * v w) +
    ∫ y, u y * ∫ w, (besselK0 (k * dist y w) * dv w - besselP (k * dist y w) * v w)

lemma besselP_le_one' {t : ℝ} (ht : 0 ≤ t) : besselP t ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [besselP_zero]; norm_num
  · exact LTFixedRank.besselP_le_one ht

/-- `d/dx K₀(eˣρ) = −P(eˣρ)` for `ρ ≥ 0` (both sides vanish at `ρ = 0`). -/
lemma hasDerivAt_besselK0_exp_mul {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    HasDerivAt (fun x => besselK0 (Real.exp x * ρ)) (-besselP (Real.exp x * ρ)) x := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [mul_zero, besselK0_zero, besselP_zero, neg_zero]
    exact hasDerivAt_const _ _
  · have hpos : 0 < Real.exp x * ρ := mul_pos (Real.exp_pos x) hρ
    have h1 := LTFixedRank.hasDerivAt_besselK0_P hpos
    have h2 := (Real.hasDerivAt_exp x).mul_const ρ
    have h3 := h1.comp x h2
    refine h3.congr_deriv ?_
    field_simp

lemma measurable_besselK0_dist (k : ℝ) (y : Plane) :
    Measurable fun w : Plane => besselK0 (k * dist y w) :=
  LTFixedRank.measurable_besselK0.comp (measurable_const.mul (measurable_const.dist measurable_id))

lemma measurable_besselP_dist (k : ℝ) (y : Plane) :
    Measurable fun w : Plane => besselP (k * dist y w) :=
  measurable_besselP.comp (measurable_const.mul (measurable_const.dist measurable_id))

lemma besselK0_exp_mul_le {c x ρ : ℝ} (hc : 0 < c) (hcx : c ≤ Real.exp x) (hρ : 0 ≤ ρ) :
    besselK0 (Real.exp x * ρ) ≤ besselK0 (c * ρ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  · exact LTFixedRank.besselK0_antitoneOn (mul_pos hc hρ) (mul_pos (Real.exp_pos x) hρ)
      (mul_le_mul_of_nonneg_right hcx hρ.le)

/-- Differentiation of the inner integral `x ↦ ∫ K₀(eˣ|y − w|) v_x(w) dw`. -/
lemma hasDerivAt_inner {U : Set ℝ} (hU : IsOpen U) {x₀ c : ℝ} (hx₀ : x₀ ∈ U) (hc : 0 < c)
    (hcU : ∀ x ∈ U, c ≤ Real.exp x) {v dv : ℝ → Plane → ℝ} {F : Plane → ℝ}
    (hvm : ∀ x ∈ U, Measurable (v x)) (hdvm : Measurable (dv x₀))
    (hvd : ∀ x ∈ U, ∀ w, HasDerivAt (fun x => v x w) (dv x w) x)
    (hb : ∀ x ∈ U, ∀ w, |v x w| ≤ F w ∧ |dv x w| ≤ F w) (hFi : Integrable F) (y : Plane)
    (hpot : Integrable fun w => besselK0 (c * dist y w) * F w) :
    HasDerivAt (fun x => ∫ w, besselK0 (Real.exp x * dist y w) * v x w)
      (∫ w, (besselK0 (Real.exp x₀ * dist y w) * dv x₀ w -
        besselP (Real.exp x₀ * dist y w) * v x₀ w)) x₀ := by
  have hK : ∀ x ∈ U, ∀ w, besselK0 (Real.exp x * dist y w) ≤ besselK0 (c * dist y w) :=
    fun x hx w => besselK0_exp_mul_le hc (hcU x hx) dist_nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hx₀)
    (F := fun x w => besselK0 (Real.exp x * dist y w) * v x w)
    (F' := fun x w => besselK0 (Real.exp x * dist y w) * dv x w -
      besselP (Real.exp x * dist y w) * v x w)
    (bound := fun w => besselK0 (c * dist y w) * F w + F w) ?_ ?_ ?_ ?_ (hpot.add hFi) ?_).2
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact ((measurable_besselK0_dist _ y).mul (hvm x hx)).aestronglyMeasurable
  · refine hpot.mono' ((measurable_besselK0_dist _ y).mul (hvm x₀ hx₀)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (LTFixedRank.besselK0_nonneg _)]
    exact mul_le_mul (hK x₀ hx₀ w) (hb x₀ hx₀ w).1 (abs_nonneg _) (LTFixedRank.besselK0_nonneg _)
  · exact (((measurable_besselK0_dist _ y).mul hdvm).sub
      ((measurable_besselP_dist _ y).mul (hvm x₀ hx₀))).aestronglyMeasurable
  · refine Eventually.of_forall fun w x hx => ?_
    have hP0 := besselP_nonneg (mul_nonneg (Real.exp_pos x).le (dist_nonneg (x := y) (y := w)))
    have hP1 := besselP_le_one' (mul_nonneg (Real.exp_pos x).le (dist_nonneg (x := y) (y := w)))
    have hK0 := LTFixedRank.besselK0_nonneg (Real.exp x * dist y w)
    have hF0 : 0 ≤ F w := (abs_nonneg _).trans (hb x hx w).1
    rw [Real.norm_eq_abs]
    calc |besselK0 (Real.exp x * dist y w) * dv x w - besselP (Real.exp x * dist y w) * v x w|
        ≤ |besselK0 (Real.exp x * dist y w) * dv x w| +
            |besselP (Real.exp x * dist y w) * v x w| := abs_sub _ _
      _ = besselK0 (Real.exp x * dist y w) * |dv x w| +
            besselP (Real.exp x * dist y w) * |v x w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg hP0]
      _ ≤ besselK0 (c * dist y w) * F w + 1 * F w :=
          add_le_add (mul_le_mul (hK x hx w) (hb x hx w).2 (abs_nonneg _)
            (LTFixedRank.besselK0_nonneg _)) (mul_le_mul hP1 (hb x hx w).1 (abs_nonneg _)
            zero_le_one)
      _ = besselK0 (c * dist y w) * F w + F w := by ring
  · refine Eventually.of_forall fun w x hx => ?_
    have h1 := (hasDerivAt_besselK0_exp_mul (dist_nonneg (x := y) (y := w)) x).mul (hvd x hx w)
    convert h1 using 1
    ring

/-- **Differentiation of the coupling** (paper, lines 1738–1740): under a common majorant `F` of
`u_x, v_x, ∂u_x, ∂v_x` for `x` in an open set `U` and a uniform bound `B` for the kernel potential
`∫ K₀(c|y − w|) F(w) dw` with `c ≤ eˣ` on `U`, `x ↦ ∬ u_x(y) K₀(eˣ|y − w|) v_x(w)` has derivative
`∬ ∂u K₀ v + ∬ u (K₀ ∂v − P v)` on `U`. -/
theorem hasDerivAt_coupling {U : Set ℝ} (hU : IsOpen U) {x₀ c B : ℝ} (hx₀ : x₀ ∈ U) (hc : 0 < c)
    (hcU : ∀ x ∈ U, c ≤ Real.exp x) {u v du dv : ℝ → Plane → ℝ} {F : Plane → ℝ}
    (hum : ∀ x ∈ U, Measurable (u x)) (hvm : ∀ x ∈ U, Measurable (v x))
    (hdum : ∀ x ∈ U, Measurable (du x)) (hdvm : ∀ x ∈ U, Measurable (dv x))
    (hud : ∀ x ∈ U, ∀ y, HasDerivAt (fun x => u x y) (du x y) x)
    (hvd : ∀ x ∈ U, ∀ w, HasDerivAt (fun x => v x w) (dv x w) x)
    (hb : ∀ x ∈ U, ∀ y, |u x y| ≤ F y ∧ |v x y| ≤ F y ∧ |du x y| ≤ F y ∧ |dv x y| ≤ F y)
    (hFi : Integrable F)
    (hpot : ∀ y, Integrable fun w => besselK0 (c * dist y w) * F w)
    (hpotB : ∀ y, ∫ w, besselK0 (c * dist y w) * F w ≤ B) :
    HasDerivAt (fun x => coupling (Real.exp x) (u x) (v x))
      (couplingDeriv (Real.exp x₀) (u x₀) (v x₀) (du x₀) (dv x₀)) x₀ := by
  set G : ℝ → Plane → ℝ := fun x y => ∫ w, besselK0 (Real.exp x * dist y w) * v x w with hG
  set G' : ℝ → Plane → ℝ := fun x y => ∫ w, (besselK0 (Real.exp x * dist y w) * dv x w -
    besselP (Real.exp x * dist y w) * v x w) with hG'
  have hF0 : ∀ y, 0 ≤ F y := fun y => (abs_nonneg _).trans (hb x₀ hx₀ y).1
  have hK : ∀ x ∈ U, ∀ (y w : Plane), besselK0 (Real.exp x * dist y w) ≤
      besselK0 (c * dist y w) :=
    fun x hx y w => besselK0_exp_mul_le hc (hcU x hx) dist_nonneg
  have hdiff : ∀ x ∈ U, ∀ y, HasDerivAt (fun x => G x y) (G' x y) x := fun x hx y =>
    hasDerivAt_inner hU hx hc hcU hvm (hdvm x hx) hvd (fun x hx w => ⟨(hb x hx w).2.1,
      (hb x hx w).2.2.2⟩) hFi y (hpot y)
  have hGb : ∀ x ∈ U, ∀ y, |G x y| ≤ B := by
    intro x hx y
    have hi : Integrable fun w => besselK0 (Real.exp x * dist y w) * |v x w| :=
      (hpot y).mono' ((measurable_besselK0_dist _ y).mul (hvm x hx).abs).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (LTFixedRank.besselK0_nonneg _), abs_abs]
          exact mul_le_mul (hK x hx y w) (hb x hx w).2.1 (abs_nonneg _)
            (LTFixedRank.besselK0_nonneg _))
    calc |G x y| ≤ ∫ w, |besselK0 (Real.exp x * dist y w) * v x w| :=
          abs_integral_le_integral_abs
      _ = ∫ w, besselK0 (Real.exp x * dist y w) * |v x w| := by
          congr 1; funext w; rw [abs_mul, abs_of_nonneg (LTFixedRank.besselK0_nonneg _)]
      _ ≤ ∫ w, besselK0 (c * dist y w) * F w :=
          integral_mono hi (hpot y) fun w =>
            mul_le_mul (hK x hx y w) (hb x hx w).2.1 (abs_nonneg _)
              (LTFixedRank.besselK0_nonneg _)
      _ ≤ B := hpotB y
  have hG'b : ∀ x ∈ U, ∀ y, |G' x y| ≤ B + ∫ w, F w := by
    intro x hx y
    have hbd : ∀ w, |besselK0 (Real.exp x * dist y w) * dv x w -
        besselP (Real.exp x * dist y w) * v x w| ≤ besselK0 (c * dist y w) * F w + F w := by
      intro w
      have hP0 := besselP_nonneg (mul_nonneg (Real.exp_pos x).le (dist_nonneg (x := y) (y := w)))
      have hP1 := besselP_le_one' (mul_nonneg (Real.exp_pos x).le (dist_nonneg (x := y) (y := w)))
      have hK0 := LTFixedRank.besselK0_nonneg (Real.exp x * dist y w)
      calc |besselK0 (Real.exp x * dist y w) * dv x w - besselP (Real.exp x * dist y w) * v x w|
          ≤ |besselK0 (Real.exp x * dist y w) * dv x w| +
              |besselP (Real.exp x * dist y w) * v x w| := abs_sub _ _
        _ = besselK0 (Real.exp x * dist y w) * |dv x w| +
              besselP (Real.exp x * dist y w) * |v x w| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg hP0]
        _ ≤ besselK0 (c * dist y w) * F w + 1 * F w :=
            add_le_add (mul_le_mul (hK x hx y w) (hb x hx w).2.2.2 (abs_nonneg _)
              (LTFixedRank.besselK0_nonneg _)) (mul_le_mul hP1 (hb x hx w).2.1 (abs_nonneg _)
              zero_le_one)
        _ = besselK0 (c * dist y w) * F w + F w := by ring
    have hm : Measurable fun w => besselK0 (Real.exp x * dist y w) * dv x w -
        besselP (Real.exp x * dist y w) * v x w :=
      ((measurable_besselK0_dist _ y).mul (hdvm x hx)).sub
        ((measurable_besselP_dist _ y).mul (hvm x hx))
    calc |G' x y| ≤ ∫ w, |besselK0 (Real.exp x * dist y w) * dv x w -
          besselP (Real.exp x * dist y w) * v x w| := abs_integral_le_integral_abs
      _ ≤ ∫ w, (besselK0 (c * dist y w) * F w + F w) := by
          have hI : Integrable fun w => besselK0 (Real.exp x * dist y w) * dv x w -
              besselP (Real.exp x * dist y w) * v x w :=
            ((hpot y).add hFi).mono' hm.aestronglyMeasurable
              (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hbd w)
          exact integral_mono hI.abs ((hpot y).add hFi) hbd
      _ = (∫ w, besselK0 (c * dist y w) * F w) + ∫ w, F w := integral_add (hpot y) hFi
      _ ≤ B + ∫ w, F w := by linarith [hpotB y]
  have hGm : ∀ x ∈ U, Measurable (G x) := by
    intro x hx
    have : Measurable (Function.uncurry fun (y w : Plane) =>
        besselK0 (Real.exp x * dist y w) * v x w) :=
      (LTFixedRank.measurable_besselK0.comp (measurable_const.mul
        (measurable_fst.dist measurable_snd))).mul ((hvm x hx).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hG'm : ∀ x ∈ U, Measurable (G' x) := by
    intro x hx
    have : Measurable (Function.uncurry fun (y w : Plane) =>
        besselK0 (Real.exp x * dist y w) * dv x w - besselP (Real.exp x * dist y w) * v x w) :=
      ((LTFixedRank.measurable_besselK0.comp (measurable_const.mul
        (measurable_fst.dist measurable_snd))).mul ((hdvm x hx).comp measurable_snd)).sub
      ((measurable_besselP.comp (measurable_const.mul
        (measurable_fst.dist measurable_snd))).mul ((hvm x hx).comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hB0 : 0 ≤ B := le_trans (integral_nonneg fun w => mul_nonneg
    (LTFixedRank.besselK0_nonneg _) (hF0 w)) (hpotB 0)
  have hA : Integrable fun y => du x₀ y * G x₀ y := by
    refine (hFi.mul_const B).mono' ((hdum x₀ hx₀).mul (hGm x₀ hx₀)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb x₀ hx₀ y).2.2.1 (hGb x₀ hx₀ y) (abs_nonneg _) (hF0 y)
  have hA' : Integrable fun y => u x₀ y * G' x₀ y := by
    refine (hFi.mul_const (B + ∫ w, F w)).mono' ((hum x₀ hx₀).mul (hG'm x₀ hx₀)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb x₀ hx₀ y).1 (hG'b x₀ hx₀ y) (abs_nonneg _) (hF0 y)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hx₀)
    (F := fun x y => u x y * G x y) (F' := fun x y => du x y * G x y + u x y * G' x y)
    (bound := fun y => F y * B + F y * (B + ∫ w, F w)) ?_ ?_ ?_ ?_
    ((hFi.mul_const B).add (hFi.mul_const _)) ?_).2
  · have e : couplingDeriv (Real.exp x₀) (u x₀) (v x₀) (du x₀) (dv x₀) =
        ∫ y, (du x₀ y * G x₀ y + u x₀ y * G' x₀ y) := by
      rw [integral_add hA hA']; rfl
    rw [e]
    exact key
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact ((hum x hx).mul (hGm x hx)).aestronglyMeasurable
  · refine (hFi.mul_const B).mono' ((hum x₀ hx₀).mul (hGm x₀ hx₀)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb x₀ hx₀ y).1 (hGb x₀ hx₀ y) (abs_nonneg _) (hF0 y)
  · exact (((hdum x₀ hx₀).mul (hGm x₀ hx₀)).add
      ((hum x₀ hx₀).mul (hG'm x₀ hx₀))).aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => ?_
    rw [Real.norm_eq_abs]
    calc |du x y * G x y + u x y * G' x y| ≤ |du x y * G x y| + |u x y * G' x y| :=
          abs_add_le _ _
      _ = |du x y| * |G x y| + |u x y| * |G' x y| := by rw [abs_mul, abs_mul]
      _ ≤ F y * B + F y * (B + ∫ w, F w) :=
          add_le_add (mul_le_mul (hb x hx y).2.2.1 (hGb x hx y) (abs_nonneg _) (hF0 y))
            (mul_le_mul (hb x hx y).1 (hG'b x hx y) (abs_nonneg _) (hF0 y))
  · refine Eventually.of_forall fun y x hx => ?_
    exact (hud x hx y).mul (hdiff x hx y)

end PairEntry

end LTSmallExp.Comparison
