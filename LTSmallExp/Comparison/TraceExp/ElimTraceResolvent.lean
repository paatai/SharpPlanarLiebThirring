import LTSmallExp.Comparison.TraceExp.ElimTraceInv
import LTSmallExp.Comparison.TraceExp.ElimTraceSpectral

/-!
# Section 10: the poles of the potential resolvent in the band

(paper, lines 1790–1797, 1812–1820.) For a bounded compactly supported potential `W ≥ 0`, on
`|Re z|, |Im z| < 1` the resolvent `G_W(e^{2z})` is the sum of its finitely many poles
`P_k/(e^{2z} − e^{2x_k})`, with orthogonal projections `P_k` onto orthogonal subspaces, and of a
part `R(e^{2z})` holomorphic on the whole rectangle, with `R(s)^* = R(s̄)` and `‖R(e^{2x})‖ ≤ 14`
for `|x| ≤ 7/10`.

This is the window decomposition (`selfAdjoint_window_decomp`) of the self-adjoint operator
`T = G_W(s₀)` at a large real `s₀`, for the window of the `μ = 1/(s₀ − s)`, `s ∈ (e^{−2}, e²)`:
by the resolvent identity, `1 + (s − s₀)T` is invertible, with inverse `1 − (s − s₀)G_W(s)`, when
`1 − K_W(s)` is, so the spectrum of `T` in the window is finite (`finite_real_poles`); and
`G_W(s) = T(1 + (s − s₀)T)⁻¹` (`isUnit_one_sub_bsOpC_of_shift`), where
`μ_k/(1 + (s − s₀)μ_k) = 1/(s − s_k)`, `s_k = s₀ − 1/μ_k = e^{2x_k}`.

We also record `‖G_W(s)‖ ≤ 1/Im s` for `Im s > 0`, from `Im ⟨h, G_W(s)h⟩ = −Im s ‖G_W(s)h‖²`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

variable {W : Plane → ℝ}

/-- `1 + (s − s₀) G_W(s₀)` is invertible, with inverse `1 − (s − s₀) G_W(s)`, when `1 − K_W` is
invertible at `s` and at `s₀`. -/
theorem isUnit_one_add_smul_potResC {s s₀ : ℂ} (hs : 0 < s.re) (hs₀ : 0 < s₀.re)
    (hu : IsUnit (1 - bsOpC W s)) (hu₀ : IsUnit (1 - bsOpC W s₀)) :
    IsUnit (1 + (s - s₀) • potResC W s₀) := by
  have h1 := potResC_sub_potResC_of_isUnit hs₀ hs hu₀ hu
  have h2 := potResC_sub_potResC_of_isUnit hs hs₀ hu hu₀
  set T := potResC W s₀
  set G := potResC W s
  set c := s - s₀ with hcdef
  have e1 : T - G = c • (T * G) := h1
  have e2 : T - G = c • (G * T) := by
    have h3 : T - G = -(G - T) := (neg_sub G T).symm
    have h4 : G - T = (s₀ - s) • (G * T) := h2
    rw [h3, h4, hcdef]
    module
  refine ⟨⟨1 + c • T, 1 - c • G, ?_, ?_⟩, rfl⟩
  · have k1 : (1 + c • T) * (1 - c • G) = 1 - c • G + c • (T - c • (T * G)) := by
      rw [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm]
    rw [k1, ← e1, sub_sub_cancel, sub_add_cancel]
  · have k2 : (1 - c • G) * (1 + c • T) = 1 + c • T - c • (G + c • (G * T)) := by
      rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm]
    have k3 : G + (T - G) = T := by abel
    rw [k2, ← e2, k3, add_sub_cancel_right]

/-- A spectral point `μ ≠ 0` of `G_W(s₀)` is a point `s₀ − 1/μ` of non-invertibility of
`1 − K_W`. -/
theorem not_isUnit_one_sub_bsOpC_of_mem_spectrum {s₀ : ℂ} (hs₀ : 0 < s₀.re)
    (hu₀ : IsUnit (1 - bsOpC W s₀)) {μ : ℂ} (hμ0 : μ ≠ 0) (hre : 0 < (s₀ - 1 / μ).re)
    (hμ : μ ∈ spectrum ℂ (potResC W s₀)) : ¬IsUnit (1 - bsOpC W (s₀ - 1 / μ)) := by
  intro hu
  have h := isUnit_one_add_smul_potResC hre hs₀ hu hu₀
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have hc : s₀ - 1 / μ - s₀ = -(1 / μ) := by ring
  have hm : μ * -(1 / μ) = -1 := by field_simp
  have e : algebraMap ℂ (L2C →L[ℂ] L2C) μ - potResC W s₀ =
      algebraMap ℂ (L2C →L[ℂ] L2C) μ * (1 + (s₀ - 1 / μ - s₀) • potResC W s₀) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul, hc, hm]
    module
  rw [e]
  exact ((isUnit_iff_ne_zero.2 hμ0).map _).mul h

/-- `‖G_W(s)‖ ≤ 1/Im s` for `Re s > 0`, `Im s > 0`. -/
theorem norm_potResC_le_of_im_pos (hW : Measurable W) (hb : BddAbove (range W)) {s : ℂ}
    (hs : 0 < s.re) (him : 0 < s.im) : ‖potResC W s‖ ≤ 1 / s.im := by
  have hu := isUnit_one_sub_bsOpC_of_im_ne hW hb hs him.ne'
  have hu' : IsUnit (1 - bsOpC W (conj s)) :=
    isUnit_one_sub_bsOpC_of_im_ne hW hb (by rwa [Complex.conj_re])
      (by rw [Complex.conj_im]; exact neg_ne_zero.2 him.ne')
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hid := im_inner_potResC hs hu hu' h
  have h1 : s.im * ‖potResC W s h‖ ^ 2 ≤ ‖h‖ * ‖potResC W s h‖ := by
    have h2 : s.im * ‖potResC W s h‖ ^ 2 = -(⟪h, potResC W s h⟫_ℂ).im := by rw [hid]; ring
    rw [h2]
    calc -(⟪h, potResC W s h⟫_ℂ).im ≤ ‖⟪h, potResC W s h⟫_ℂ‖ :=
          (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ ≤ ‖h‖ * ‖potResC W s h‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg (potResC W s h)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ him]
    have h3 : s.im * ‖potResC W s h‖ ^ 2 = (‖potResC W s h‖ * s.im) * ‖potResC W s h‖ := by ring
    rw [h3] at h1
    exact le_of_mul_le_mul_right h1 h0

/-- `Im e^{2z} ≠ 0` for `|Im z| < 1`, `Im z ≠ 0`. -/
theorem im_exp_two_mul_ne_zero {z : ℂ} (hy : |z.im| < 1) (hy0 : z.im ≠ 0) :
    (Complex.exp (2 * z)).im ≠ 0 := by
  rw [Complex.exp_im]
  have h2 : (2 * z).im = 2 * z.im := by simp
  rw [h2]
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  have hpi := Real.pi_gt_three
  have hy' := abs_lt.1 hy
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- `e² < 8`. -/
theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [h]
  nlinarith

theorem differentiableAt_comp_sub_const {R : ℂ → L2C →L[ℂ] L2C} {c s : ℂ}
    (h : DifferentiableAt ℂ R (s - c)) : DifferentiableAt ℂ (fun t => R (t - c)) s :=
  h.comp s (differentiableAt_id.sub_const c)

/-- **The poles of `G_W` in the band rectangle** (lines 1790–1797, 1812–1820). -/
theorem exists_potResC_decomp (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (range W)) (hc : HasCompactSupport W) :
    ∃ (m : ℕ) (xk : Fin m → ℝ) (P : Fin m → L2C →L[ℂ] L2C) (R : ℂ → L2C →L[ℂ] L2C),
      (∀ k, ContinuousLinearMap.adjoint (P k) = P k) ∧
      (∀ k, P k ∘L P k = P k) ∧
      (∀ b : L2C, ∑ k, ‖P k b‖ ^ 2 ≤ ‖b‖ ^ 2) ∧
      (∀ z : ℂ, |z.re| < 1 → |z.im| < 3 / 4 → (∀ k, z ≠ (xk k : ℂ)) →
        potResC W (Complex.exp (2 * z)) =
          (∑ k, (1 / (Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ))) • P k) +
            R (Complex.exp (2 * z))) ∧
      (∀ z : ℂ, |z.re| < 1 → |z.im| < 3 / 4 → DifferentiableAt ℂ R (Complex.exp (2 * z))) ∧
      (∀ s : ℂ, ContinuousLinearMap.adjoint (R s) = R (conj s)) ∧
      (∀ x : ℝ, |x| ≤ 7 / 10 → ‖R (Real.exp (2 * x))‖ ≤ 14) := by
  classical
  obtain ⟨M, hM⟩ := hb
  set B : ℝ := |M| + 1 with hBdef
  have hB0 : 0 < B := by positivity
  have hWB : ∀ y, W y ≤ B := fun y =>
    (hM ⟨y, rfl⟩).trans ((le_abs_self M).trans (by linarith))
  set r₀ : ℝ := 2 * B + 9 with hr₀def
  have hr₀ : 10 < r₀ := by rw [hr₀def, hBdef]; linarith [abs_nonneg M]
  set s₀ : ℂ := (r₀ : ℂ) with hs₀def
  have hs₀re : s₀.re = r₀ := Complex.ofReal_re _
  have hs₀ : 0 < s₀.re := by rw [hs₀re]; linarith
  have hK : ‖bsOpC W s₀‖ < 1 := by
    calc ‖bsOpC W s₀‖ ≤ B / s₀.re := norm_bsOpC_le hW hB0.le hWB hs₀
      _ < 1 := by rw [hs₀re, div_lt_one (by linarith)]; linarith
  have hu₀ : IsUnit (1 - bsOpC W s₀) := by
    have := (Units.oneSub _ hK).isUnit
    rwa [Units.val_oneSub] at this
  set T := potResC W s₀ with hTdef
  have hsa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hTdef, adjoint_potResC, hs₀def,
      Complex.conj_ofReal]
  -- the window `s ∈ (e^{−2}, e²)`, `μ = 1/(s₀ − s)`
  set a : ℝ := Real.exp (-2) with hadef
  set b : ℝ := Real.exp 2 with hbdef
  have ha0 : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.2 (by norm_num)
  have hb8 : b < 8 := exp_two_lt_eight
  set α : ℝ := 1 / (r₀ - a) with hαdef
  set β : ℝ := 1 / (r₀ - b) with hβdef
  have hα : 0 < α := one_div_pos.2 (by linarith)
  have hαβ : α < β := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hαinv : -1 / α = a - r₀ := by rw [hαdef]; field_simp; ring
  have hβinv : -1 / β = b - r₀ := by rw [hβdef]; field_simp; ring
  have hfin : {μ : ℝ | (μ : ℂ) ∈ spectrum ℂ T ∧ μ ∈ Ioo α β}.Finite := by
    refine ((finite_real_poles hW h0 ⟨M, hM⟩ hc (-1) 1).image
      fun x => 1 / (r₀ - Real.exp (2 * x))).subset ?_
    rintro μ ⟨hμS, hμα, hμβ⟩
    have hμ0 : 0 < μ := hα.trans hμα
    have h1 : 1 / μ < r₀ - a := by
      have := one_div_lt_one_div_of_lt hα hμα
      rwa [hαdef, one_div_one_div] at this
    have h2 : r₀ - b < 1 / μ := by
      have := one_div_lt_one_div_of_lt hμ0 hμβ
      rwa [hβdef, one_div_one_div] at this
    set s : ℝ := r₀ - 1 / μ with hsdef
    have hsa' : a < s := by linarith
    have hsb : s < b := by linarith
    have hs0 : 0 < s := ha0.trans hsa'
    refine ⟨Real.log s / 2, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := Real.log_lt_log ha0 hsa'
      rw [hadef, Real.log_exp] at this
      linarith
    · have := Real.log_lt_log hs0 hsb
      rw [hbdef, Real.log_exp] at this
      linarith
    · have hexp : Complex.exp (2 * ((Real.log s / 2 : ℝ) : ℂ)) = s₀ - 1 / (μ : ℂ) := by
        rw [show (2 : ℂ) * ((Real.log s / 2 : ℝ) : ℂ) = ((Real.log s : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_log hs0, hsdef, hs₀def]
        push_cast
        ring
      rw [hexp]
      refine not_isUnit_one_sub_bsOpC_of_mem_spectrum hs₀ hu₀ (by exact_mod_cast hμ0.ne') ?_ hμS
      rw [← hexp, Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (by
        rw [show (2 * ((Real.log s / 2 : ℝ) : ℂ)).im = 0 by simp, Real.cos_zero]; norm_num)
    · show 1 / (r₀ - Real.exp (2 * (Real.log s / 2))) = μ
      rw [show 2 * (Real.log s / 2) = Real.log s by ring, Real.exp_log hs0, hsdef]
      field_simp
      ring
  obtain ⟨m, μ, P, R, hμ, hPadj, hPP, hPsum, hdec, hunit, hRdiff, hRadj, hRbd⟩ :=
    selfAdjoint_window_decomp T hsa hα hαβ hfin
  have hμ0 : ∀ k, 0 < μ k := fun k => hα.trans (hμ k).1
  have hsk : ∀ k, a < r₀ - 1 / μ k ∧ r₀ - 1 / μ k < b := by
    intro k
    have h1 : 1 / μ k < r₀ - a := by
      have := one_div_lt_one_div_of_lt hα (hμ k).1
      rwa [hαdef, one_div_one_div] at this
    have h2 : r₀ - b < 1 / μ k := by
      have := one_div_lt_one_div_of_lt (hμ0 k) (hμ k).2
      rwa [hβdef, one_div_one_div] at this
    constructor <;> linarith
  set xk : Fin m → ℝ := fun k => Real.log (r₀ - 1 / μ k) / 2 with hxkdef
  have hexpk : ∀ k, Real.exp (2 * xk k) = r₀ - 1 / μ k := by
    intro k
    rw [hxkdef, show 2 * (Real.log (r₀ - 1 / μ k) / 2) = Real.log (r₀ - 1 / μ k) by ring,
      Real.exp_log (ha0.trans (hsk k).1)]
  -- the condition of the window decomposition on `c = e^{2z} − s₀`
  have hcond : ∀ z : ℂ, |z.re| < 1 → |z.im| < 3 / 4 →
      ((Complex.exp (2 * z) - s₀).im ≠ 0 ∨
        (-1 / α < (Complex.exp (2 * z) - s₀).re ∧ (Complex.exp (2 * z) - s₀).re < -1 / β)) := by
    intro z hx hy
    by_cases hzi : z.im = 0
    · right
      have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzi])
      have hre : (Complex.exp (2 * z) - s₀).re = Real.exp (2 * z.re) - r₀ := by
        rw [hz, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          Complex.ofReal_re, hs₀re]
        simp
      rw [hre, hαinv, hβinv]
      have hx' := abs_lt.1 hx
      constructor
      · have := Real.exp_lt_exp.2 (show -2 < 2 * z.re by linarith)
        linarith
      · have := Real.exp_lt_exp.2 (show 2 * z.re < 2 by linarith)
        linarith
    · left
      rw [Complex.sub_im, hs₀def, Complex.ofReal_im, sub_zero]
      exact im_exp_two_mul_ne_zero (hy.trans (by norm_num)) hzi
  have hunit' : ∀ z : ℂ, |z.re| < 1 → |z.im| < 3 / 4 → (∀ k, z ≠ (xk k : ℂ)) →
      (∀ k, 1 + (Complex.exp (2 * z) - s₀) * μ k ≠ 0) := by
    intro z hx hy hzk k hk
    rcases hcond z hx hy with him | ⟨-, -⟩
    · apply him
      have h := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re, zero_add, Complex.zero_im] at h
      exact (mul_eq_zero.1 h).resolve_right (hμ0 k).ne'
    · -- `e^{2z} = s₀ − 1/μ_k = e^{2x_k}`, so `z = x_k`
      have hμk : (μ k : ℂ) ≠ 0 := by exact_mod_cast (hμ0 k).ne'
      have he : Complex.exp (2 * z) = ((Real.exp (2 * xk k) : ℝ) : ℂ) := by
        rw [hexpk k, hs₀def] at *
        push_cast
        field_simp at hk ⊢
        linear_combination hk
      have hzi : z.im = 0 := by
        by_contra hzi
        apply im_exp_two_mul_ne_zero (hy.trans (by norm_num)) hzi
        rw [he, Complex.ofReal_im]
      have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzi])
      apply hzk k
      rw [hz] at he ⊢
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at he
      have he' := Complex.ofReal_injective he
      have := Real.exp_injective he'
      rw [show z.re = xk k by linarith]
  refine ⟨m, xk, P, fun s => R (s - s₀), hPadj, fun k => by simpa using hPP k k, hPsum, ?_, ?_,
    ?_, ?_⟩
  · intro z hx hy hz
    have hne := hunit' z hx hy hz
    have hU := hunit _ (hcond z hx hy) hne
    have hs : 0 < (Complex.exp (2 * z)).re := by
      rw [Complex.exp_re]
      have h2 : (2 * z).im = 2 * z.im := by simp
      have hy' := abs_lt.1 hy
      have hpi := Real.pi_gt_three
      rw [h2]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    obtain ⟨-, hG⟩ := isUnit_one_sub_bsOpC_of_shift hs hs₀ hu₀ hU
    obtain ⟨-, hD⟩ := hdec _ hU
    have hcoef : ∀ k, (μ k : ℂ) / (1 + (Complex.exp (2 * z) - s₀) * μ k) =
        1 / (Complex.exp (2 * z) - ((Real.exp (2 * xk k) : ℝ) : ℂ)) := by
      intro k
      have hμk : (μ k : ℂ) ≠ 0 := by exact_mod_cast (hμ0 k).ne'
      have hne' := hne k
      have hden : Complex.exp (2 * z) - ((Real.exp (2 * xk k) : ℝ) : ℂ) =
          (1 + (Complex.exp (2 * z) - s₀) * μ k) / μ k := by
        rw [hexpk k, hs₀def]
        push_cast
        field_simp
        ring
      rw [hden, one_div_div]
    have hsum : (∑ k, ((μ k : ℂ) / (1 + (Complex.exp (2 * z) - s₀) * μ k)) • P k) =
        ∑ k, (1 / (Complex.exp (2 * z) - ((Real.exp (2 * xk k) : ℝ) : ℂ))) • P k :=
      Finset.sum_congr rfl fun k _ => by rw [hcoef k]
    have hG' : potResC W (Complex.exp (2 * z)) =
        T ∘L Ring.inverse (1 + (Complex.exp (2 * z) - s₀) • T) := hG
    rw [hG', hD, hsum]
  · intro z hx hy
    exact differentiableAt_comp_sub_const (hRdiff _ (hcond z hx hy))
  · intro s
    simp only
    rw [hRadj, map_sub, hs₀def, Complex.conj_ofReal]
  · intro x hx
    have hx' := abs_le.1 hx
    have hc : ((Real.exp (2 * x) : ℝ) : ℂ) - s₀ = ((Real.exp (2 * x) - r₀ : ℝ) : ℂ) := by
      rw [hs₀def]; push_cast; ring
    simp only
    rw [hc]
    have he1 : Real.exp (-(7 / 5)) ≤ Real.exp (2 * x) := Real.exp_le_exp.2 (by linarith)
    have he2 : Real.exp (2 * x) ≤ Real.exp (7 / 5) := Real.exp_le_exp.2 (by linarith)
    have hlo : a < Real.exp (2 * x) := by
      rw [hadef]
      exact (Real.exp_lt_exp.2 (by norm_num)).trans_le he1
    have hhi : Real.exp (2 * x) < b := by
      rw [hbdef]
      exact he2.trans_lt (Real.exp_lt_exp.2 (by norm_num))
    have h1 : -1 / α < Real.exp (2 * x) - r₀ := by rw [hαinv]; linarith
    have h2 : Real.exp (2 * x) - r₀ < -1 / β := by rw [hβinv]; linarith
    refine (hRbd _ h1 h2).trans ?_
    have hα' : 1 / α = r₀ - a := by rw [hαdef, one_div_one_div]
    have hβ' : 1 / β = r₀ - b := by rw [hβdef, one_div_one_div]
    rw [hα', hβ']
    -- `min (e^{2x} − e^{−2}) (e² − e^{2x}) ≥ 1/14`
    have h35 : 8 / 5 ≤ Real.exp (3 / 5) := by linarith [Real.add_one_le_exp (3 / 5 : ℝ)]
    have ha8 : 1 / 8 ≤ a := by
      rw [hadef, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) hb8.le
    have hm1 : 1 / 14 ≤ r₀ - a + (Real.exp (2 * x) - r₀) := by
      have e : Real.exp (-(7 / 5)) = a * Real.exp (3 / 5) := by
        rw [hadef, ← Real.exp_add]; norm_num
      nlinarith
    have hm2 : 1 / 14 ≤ -(Real.exp (2 * x) - r₀) - (r₀ - b) := by
      have e : b = Real.exp (7 / 5) * Real.exp (3 / 5) := by
        rw [hbdef, ← Real.exp_add]; norm_num
      have h75 : 1 ≤ Real.exp (7 / 5) := Real.one_le_exp (by norm_num)
      nlinarith
    have hmin : 1 / 14 ≤
        min (r₀ - a + (Real.exp (2 * x) - r₀)) (-(Real.exp (2 * x) - r₀) - (r₀ - b)) :=
      le_min hm1 hm2
    rw [div_le_iff₀ (by linarith)]
    linarith

end LTSmallExp.Comparison
