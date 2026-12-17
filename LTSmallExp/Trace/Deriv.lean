import LTSmallExp.Trace.Gap

/-!
# The derivative of `H`

Blueprint `docs/blueprint/trace.md`, §7. For marks `s`, points `x` and `U ≥ 0`:

* every entry of `z ↦ M^c(z)` is `1`-Lipschitz (`|d/dz K₀(e^z d)| = P(e^z d) ≤ 1`), hence `H` is
  Lipschitz (`lipschitzWith_traceGap`);
* away from the finitely many breakpoints `z = s_i` and `z = s_i + 2U`, the entries of `M^c` are
  differentiable with derivative `clipDeriv`: `-1` or `0` on the diagonal (unclipped or clipped
  row) and `-e^z d_ij K₁(e^z d_ij) = -β(e^z d_ij) K₀(e^z d_ij)` off the diagonal;
* wherever `H` is differentiable (and `z` is not a breakpoint), the variational formula
  `tr Y₊ ≥ tr(J Y)` with equality at `Y = M^c(z)`, `J = J(M^c(z))`, identifies the derivative:
  `H'(z) = #{s_i > z} - Σ_{unclipped} J_ii - tr(J(β ⊙ M^c(z)))` (`deriv_traceGap_eq`);
* with (pin) and `M^c(z) ⪰ -3U`, row by row (blueprint 7.4), and `n₊ M(e^z) ≤ tr J` (7.6):
  `H'(z) ≤ #{s_i > z} - n₊ M(e^z) - (c/(6U)) H(z)` (`deriv_traceGap_le`).
-/

open Matrix Filter Topology Set

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0 besselK1 besselP)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Regularity of the entries -/

theorem hasDerivAt_besselK0_exp_mul {d : ℝ} (hd : 0 < d) (z : ℝ) :
    HasDerivAt (fun w => besselK0 (Real.exp w * d)) (-besselP (Real.exp z * d)) z := by
  have e : ∀ w, Real.exp (w + Real.log d) = Real.exp w * d := fun w => by
    rw [Real.exp_add, Real.exp_log hd]
  have h := (LTFixedRank.hasDerivAt_besselK0_exp (z + Real.log d)).comp z
    ((hasDerivAt_id' z).add_const (Real.log d))
  simp only [Function.comp_def, e, mul_one] at h
  exact h

theorem lipschitzWith_besselK0_exp_mul {d : ℝ} (hd : 0 ≤ d) :
    LipschitzWith 1 (fun w => besselK0 (Real.exp w * d)) := by
  rcases hd.eq_or_lt with h | h
  · subst h
    simpa using (LipschitzWith.const (α := ℝ) (besselK0 0)).weaken zero_le_one
  · refine lipschitzWith_of_nnNorm_deriv_le
      (fun w => (hasDerivAt_besselK0_exp_mul h w).differentiableAt) fun w => ?_
    have hp := mul_pos (Real.exp_pos w) h
    rw [(hasDerivAt_besselK0_exp_mul h w).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_eq_abs, abs_neg, NNReal.coe_one, abs_of_pos (LTFixedRank.besselP_pos hp)]
    exact LTFixedRank.besselP_le_one hp

omit [Fintype ι] [DecidableEq ι] in
theorem abs_clipDiag_sub_le (U : ℝ) (s : ι → ℝ) (z w : ℝ) (i : ι) :
    |clipDiag U s z i - clipDiag U s w i| ≤ |z - w| := by
  have h := abs_max_sub_max_le_abs (s i - z) (s i - w) (-(2 * U))
  rw [show s i - z - (s i - w) = -(z - w) by ring, abs_neg] at h
  exact h

theorem lipschitzWith_clipMatrix_apply (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (i j : ι) :
    LipschitzWith 1 (fun z => clipMatrix U s x z i j) := by
  by_cases h : i = j
  · subst h
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simp only [clipMatrix, yukawaMatrix_apply_self, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_clipDiag_sub_le U s z w i
  · simp only [clipMatrix, yukawaMatrix_apply_of_ne _ _ _ h]
    exact lipschitzWith_besselK0_exp_mul (norm_nonneg _)

theorem abs_clipMatrix_sub_le (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z w : ℝ) (i j : ι) :
    |clipMatrix U s x z i j - clipMatrix U s x w i j| ≤ |z - w| := by
  have h := (lipschitzWith_clipMatrix_apply U s x i j).dist_le_mul z w
  simpa [Real.dist_eq] using h

/-- `H` is Lipschitz, with constant `n² + n`. -/
theorem lipschitzWith_traceGap (U : ℝ) (s : ι → ℝ) (x : ι → Plane) :
    LipschitzWith ⟨(Fintype.card ι : ℝ) ^ 2 + Fintype.card ι, by positivity⟩
      (traceGap U s x) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simp only [Real.dist_eq, traceGap]
  have h1 := abs_posTrace_sub_le (clipMatrix_isHermitian U s x z) (clipMatrix_isHermitian U s x w)
  have h2 : ∑ i, ∑ j, |clipMatrix U s x z i j - clipMatrix U s x w i j| ≤
      (Fintype.card ι : ℝ) ^ 2 * |z - w| := by
    calc ∑ i, ∑ j, |clipMatrix U s x z i j - clipMatrix U s x w i j|
        ≤ ∑ _i : ι, ∑ _j : ι, |z - w| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_clipMatrix_sub_le U s x z w i j
      _ = (Fintype.card ι : ℝ) ^ 2 * |z - w| := by simp [Finset.card_univ]; ring
  have h3 : |∑ i, max (clipDiag U s z i) 0 - ∑ i, max (clipDiag U s w i) 0| ≤
      (Fintype.card ι : ℝ) * |z - w| := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (max (clipDiag U s z i) 0 - max (clipDiag U s w i) 0)|
        ≤ ∑ i, |max (clipDiag U s z i) 0 - max (clipDiag U s w i) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, |z - w| := Finset.sum_le_sum fun i _ =>
          (abs_max_sub_max_le_abs _ _ _).trans (abs_clipDiag_sub_le U s z w i)
      _ = (Fintype.card ι : ℝ) * |z - w| := by simp [Finset.card_univ]
  calc |posTrace (clipMatrix U s x z) - ∑ i, max (clipDiag U s z i) 0 -
        (posTrace (clipMatrix U s x w) - ∑ i, max (clipDiag U s w i) 0)|
      ≤ |posTrace (clipMatrix U s x z) - posTrace (clipMatrix U s x w)| +
        |∑ i, max (clipDiag U s z i) 0 - ∑ i, max (clipDiag U s w i) 0| := by
        rw [show posTrace (clipMatrix U s x z) - ∑ i, max (clipDiag U s z i) 0 -
            (posTrace (clipMatrix U s x w) - ∑ i, max (clipDiag U s w i) 0) =
            (posTrace (clipMatrix U s x z) - posTrace (clipMatrix U s x w)) -
            (∑ i, max (clipDiag U s z i) 0 - ∑ i, max (clipDiag U s w i) 0) by ring]
        exact abs_sub _ _
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 + Fintype.card ι) * |z - w| := by linarith

/-! ### The derivative of `M^c` -/

theorem hasDerivAt_max_sub {a b z : ℝ} (h : a - z ≠ b) :
    HasDerivAt (fun w => max (a - w) b) (if b < a - z then -1 else 0) z := by
  split_ifs with hb
  · have hev : (fun w => max (a - w) b) =ᶠ[𝓝 z] fun w => a - w := by
      filter_upwards [continuousAt_const.eventually_lt
        (continuousAt_const.sub (continuousAt_id' z)) hb] with w hw using max_eq_left hw.le
    exact ((hasDerivAt_id' z).const_sub a).congr_of_eventuallyEq hev
  · have hlt : a - z < b := lt_of_le_of_ne (not_lt.1 hb) h
    have hev : (fun w => max (a - w) b) =ᶠ[𝓝 z] fun _ => b := by
      filter_upwards [(continuousAt_const.sub (continuousAt_id' z)).eventually_lt
        continuousAt_const hlt] with w hw using max_eq_right hw.le
    exact (hasDerivAt_const z b).congr_of_eventuallyEq hev

/-- The derivative of `z ↦ M^c(z)` away from the breakpoints `z = s_i + 2U`: `-1` (unclipped
row) or `0` (clipped row) on the diagonal, `-P(e^z |x_i - x_j|)` off the diagonal. -/
def clipDeriv (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then (if -(2 * U) < s i - z then -1 else 0)
    else -besselP (Real.exp z * ‖x i - x j‖)

omit [Fintype ι] in
theorem hasDerivAt_clipMatrix_apply {x : ι → Plane} (hx : Function.Injective x) (U : ℝ)
    (s : ι → ℝ) {z : ℝ} (hz : ∀ i, s i - z ≠ -(2 * U)) (i j : ι) :
    HasDerivAt (fun w => clipMatrix U s x w i j) (clipDeriv U s x z i j) z := by
  by_cases h : i = j
  · subst h
    simp only [clipMatrix, yukawaMatrix_apply_self, clipDiag, clipDeriv, of_apply, ite_true]
    exact hasDerivAt_max_sub (hz i)
  · simp only [clipMatrix, yukawaMatrix_apply_of_ne _ _ _ h, clipDeriv, of_apply, h, ite_false]
    exact hasDerivAt_besselK0_exp_mul (norm_pos_iff.2 (sub_ne_zero.2 (hx.ne h))) z

theorem hasDerivAt_trace_mul_clipMatrix {x : ι → Plane} (hx : Function.Injective x) (U : ℝ)
    (s : ι → ℝ) {z : ℝ} (hz : ∀ i, s i - z ≠ -(2 * U)) (Q : Matrix ι ι ℝ) :
    HasDerivAt (fun w => (Q * clipMatrix U s x w).trace)
      (∑ i, ∑ j, Q i j * clipDeriv U s x z j i) z := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_clipMatrix_apply hx U s hz j i).const_mul (Q i j)

omit [Fintype ι] [DecidableEq ι] in
theorem max_clipDiag_zero {U : ℝ} (hU : 0 ≤ U) (s : ι → ℝ) (z : ℝ) (i : ι) :
    max (clipDiag U s z i) 0 = max (s i - z) 0 := by
  unfold clipDiag
  rw [max_assoc, max_eq_right (by linarith : -(2 * U) ≤ 0)]

theorem hasDerivAt_sum_max_clipDiag {U : ℝ} (hU : 0 ≤ U) (s : ι → ℝ) {z : ℝ}
    (hz : ∀ i, s i ≠ z) :
    HasDerivAt (fun w => ∑ i, max (clipDiag U s w i) 0) (-(markCount s z : ℝ)) z := by
  simp only [max_clipDiag_zero hU]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_max_sub (a := s i) (b := 0) (z := z) (sub_ne_zero.2 (hz i))
  convert h using 1
  simp only [sub_pos, markCount, ← Finset.sum_boole, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

/-! ### The derivative of `H` -/

/-- Wherever `H` is differentiable away from the breakpoints,
`H'(z) = #{s_i > z} + tr(J (M^c)'(z))` with `J = J(M^c(z))`. -/
theorem deriv_traceGap_eq {x : ι → Plane} (hx : Function.Injective x) {U : ℝ} (hU : 0 ≤ U)
    (s : ι → ℝ) {z : ℝ} (hz : ∀ i, s i ≠ z ∧ s i - z ≠ -(2 * U))
    (hd : DifferentiableAt ℝ (traceGap U s x) z) :
    deriv (traceGap U s x) z = markCount s z +
      ∑ i, ∑ j, posProj (clipMatrix U s x z) i j * clipDeriv U s x z j i := by
  set J := posProj (clipMatrix U s x z) with hJ
  have hP := clipMatrix_isHermitian U s x z
  have hφ : IsLocalMin
      (fun w => posTrace (clipMatrix U s x w) - (J * clipMatrix U s x w).trace) z := by
    refine Filter.Eventually.of_forall fun w => ?_
    simp only
    rw [hJ, trace_posProj_mul hP, sub_self]
    exact sub_nonneg.2 (trace_mul_le_posTrace (clipMatrix_isHermitian U s x w)
      (posProj_posSemidef hP) (one_sub_posProj_posSemidef hP))
  have hf : HasDerivAt (fun w => posTrace (clipMatrix U s x w))
      (deriv (traceGap U s x) z - markCount s z) z := by
    have h := hd.hasDerivAt.add (hasDerivAt_sum_max_clipDiag hU s fun i => (hz i).1)
    convert h using 1
    funext w; simp [traceGap]
  have h0 := hφ.hasDerivAt_eq_zero
    (hf.sub (hasDerivAt_trace_mul_clipMatrix hx U s (fun i => (hz i).2) J))
  linarith

theorem betaRatio_mul_besselK0 {t : ℝ} (ht : 0 < t) : betaRatio t * besselK0 t = besselP t := by
  rw [betaRatio, div_mul_cancel₀ _ (LTFixedRank.besselK0_pos ht).ne']
  rfl

/-- `tr(J (M^c)') = -Σ_{unclipped} J_ii - tr(J(β ⊙ M^c))`, with the points `y_i = e^z x_i`. -/
theorem sum_mul_clipDeriv {x : ι → Plane} (hx : Function.Injective x) (U : ℝ) (s : ι → ℝ)
    (z : ℝ) (J : Matrix ι ι ℝ) :
    ∑ i, ∑ j, J i j * clipDeriv U s x z j i =
      -(∑ i, if -(2 * U) < s i - z then J i i else 0) -
        (J * Matrix.of fun i j => betaRatio ‖Real.exp z • x i - Real.exp z • x j‖ *
          clipMatrix U s x z i j).trace := by
  have key : ∀ i j, J i j * clipDeriv U s x z j i =
      (if i = j then -(if -(2 * U) < s i - z then J i i else 0) else 0) -
        J i j * (betaRatio ‖Real.exp z • x j - Real.exp z • x i‖ * clipMatrix U s x z j i) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [clipDeriv, of_apply, ite_true, sub_self, norm_zero, betaRatio, zero_mul,
        zero_div, mul_zero, sub_zero]
      split_ifs <;> ring
    · have hne : j ≠ i := Ne.symm h
      have hd : 0 < Real.exp z * ‖x j - x i‖ :=
        mul_pos (Real.exp_pos z) (norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hne)))
      simp only [clipDeriv, of_apply, hne, h, ite_false, clipMatrix,
        yukawaMatrix_apply_of_ne _ _ _ hne]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z),
        betaRatio_mul_besselK0 hd]
      ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_neg_distrib]

/-! ### The differential inequality (blueprint 7.4–7.6) -/

/-- One row of Claim 7.4: with `p = (P₊)_ii`, `q = (P₋)_ii`, `b = P_ii = b_i(z)`, `J = J_ii`,
`E = p - bJ` the defect and `den` the denominator of (pin) for `δ_i = e^{z - s_i - U + U₀}`. -/
theorem row_bound {cp U b p q J den : ℝ} (hcp : 0 < cp) (hU1 : 1 ≤ U) (hUcp : 1 ≤ 2 * cp * U)
    (hpq : p - q = b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hJ0 : 0 ≤ J) (hqJ : q ≤ 3 * U * (1 - J))
    (cl : Prop) [Decidable cl] (hcl : cl → b = -(2 * U) ∧ den = 1)
    (hun : ¬ cl → -(2 * U) < b ∧ 1 ≤ den ∧ den ≤ 1 + U + max b 0) :
    cp / 6 / U * (p - max b 0) + (if cl then J else 0) ≤ cp * ((p - b * J) / den) := by
  have hU : 0 < U := by linarith
  by_cases h : cl
  · obtain ⟨hb, hden⟩ := hcl h
    simp only [h, ite_true]
    rw [hden, div_one, hb, max_eq_right (by linarith : -(2 * U) ≤ 0), sub_zero]
    have h1 : cp / 6 / U * p ≤ cp * p := by
      rw [div_div]
      exact mul_le_mul_of_nonneg_right (div_le_self hcp.le (by linarith)) hp
    nlinarith
  · obtain ⟨hb, hden1, hden⟩ := hun h
    simp only [h, ite_false, add_zero]
    have hden0 : 0 < den := by linarith
    rcases lt_or_ge b 0 with hb0 | hb0
    · rw [max_eq_right hb0.le, sub_zero]
      have hE : p ≤ p - b * J := by nlinarith
      have h2 : p / (2 * U) ≤ (p - b * J) / den :=
        div_le_div₀ (by linarith) hE hden0 (by rw [max_eq_right hb0.le] at hden; linarith)
      have h3 : cp / 6 / U * p ≤ cp * (p / (2 * U)) := by
        have e1 : cp / 6 / U * p = cp * p / (6 * U) := by field_simp
        have e2 : cp * (p / (2 * U)) = cp * p / (2 * U) := by ring
        rw [e1, e2]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact h3.trans (mul_le_mul_of_nonneg_left h2 hcp.le)
    · rw [max_eq_left hb0] at hden ⊢
      have key : (p - b) * den ≤ 6 * U * (p - b * J) := by
        have e1 : p - b = q := by linarith
        rw [e1]
        nlinarith [mul_le_mul_of_nonneg_left hqJ hb0, mul_le_mul_of_nonneg_left hden hq]
      have h4 : (p - b) / (6 * U) ≤ (p - b * J) / den := by
        rw [div_le_div_iff₀ (by positivity) hden0]; linarith
      have e1 : cp / 6 / U * (p - b) = cp * ((p - b) / (6 * U)) := by field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_left h4 hcp.le

theorem quadForm_yukawa_mono {ℓ ℓ' : ι → ℝ} (h : ∀ i, ℓ i ≤ ℓ' i) (x : ι → Plane) (t : ℝ)
    (v : ι → ℝ) : v ⬝ᵥ yukawaMatrix ℓ x t *ᵥ v ≤ v ⬝ᵥ yukawaMatrix ℓ' x t *ᵥ v := by
  have e : yukawaMatrix ℓ' x t = yukawaMatrix ℓ x t + diagonal (ℓ' - ℓ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [yukawaMatrix_apply_self]
    · simp [yukawaMatrix_apply_of_ne _ _ _ hij, hij]
  rw [e, add_mulVec, dotProduct_add, le_add_iff_nonneg_right]
  simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
  exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (v i), h i]

/-- `n₊ M(e^z) ≤ n₊ M^c(z) = tr J(M^c(z))` (blueprint 7.6). -/
theorem posIndex_markMatrix_le (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) :
    ((posIndex (markMatrix s x z)).toNat : ℝ) ≤ (posProj (clipMatrix U s x z)).trace := by
  have hmono : posIndex (markMatrix s x z) ≤ posIndex (clipMatrix U s x z) :=
    posIndex_mono fun v => quadForm_yukawa_mono (fun i => le_max_left _ _) x z v
  rw [← posIndex_toNat_eq_trace (clipMatrix_isHermitian U s x z)]
  rw [posIndex_eq_card (markMatrix_isHermitian s x z),
    posIndex_eq_card (clipMatrix_isHermitian U s x z)] at hmono ⊢
  rw [ENat.toNat_natCast, ENat.toNat_natCast]
  exact_mod_cast hmono

/-- `tr M₊ = Σ_i (M₊)_ii`. -/
theorem posTrace_eq_sum_posPartM {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posTrace A = ∑ i, posPartM A i i := by
  rw [← trace_posProj_mul hA, trace_mul_comm]
  rfl

/-- **The differential inequality** (blueprint 7.5): wherever `H` is differentiable away from the
breakpoints, `H'(z) ≤ #{s_i > z} - n₊ M(e^z) - (c/(6U)) H(z)`, where `c` is the constant of (pin). -/
theorem deriv_traceGap_le {cp U U₀ : ℝ} (hcp : 0 < cp) (hU₀ : 0 ≤ U₀) (hU1 : 1 ≤ U)
    (hUcp : 1 ≤ 2 * cp * U)
    (hpin : ∀ (y : ι → Plane) (δ : ι → ℝ), (∀ i, 0 < δ i) → (∀ i j, i ≠ j → δ i ≤ ‖y i - y j‖) →
      ∀ P : Matrix ι ι ℝ, P.IsHermitian →
        cp * ∑ i, pinDefect P i / (1 + max 0 (Real.log (1 / δ i))) ≤
          (posProj P * Matrix.of fun i j => betaRatio ‖y i - y j‖ * P i j).trace)
    {x : ι → Plane} (hx : Function.Injective x) (s : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U) {z : ℝ}
    (hlow : (clipMatrix U s x z + (3 * U) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hz : ∀ i, s i ≠ z ∧ s i - z ≠ -(2 * U)) (hd : DifferentiableAt ℝ (traceGap U s x) z) :
    deriv (traceGap U s x) z ≤ markCount s z - ((posIndex (markMatrix s x z)).toNat : ℝ) -
      cp / 6 / U * traceGap U s x z := by
  have hU : 0 < U := by linarith
  set P := clipMatrix U s x z with hPdef
  have hP : P.IsHermitian := clipMatrix_isHermitian U s x z
  set J := posProj P with hJdef
  rw [deriv_traceGap_eq hx hU.le s hz hd, sum_mul_clipDeriv hx U s z J]
  set y : ι → Plane := fun i => Real.exp z • x i with hy
  set δ : ι → ℝ := fun i => Real.exp (z - s i - U + U₀) with hδ
  have hδpos : ∀ i, 0 < δ i := fun i => Real.exp_pos _
  have hδy : ∀ i j, i ≠ j → δ i ≤ ‖y i - y j‖ := by
    intro i j hij
    have hd0 : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
    have h1 := hsep i j hij
    rw [Real.log_div (Real.exp_pos _).ne' hd0.ne', Real.log_exp] at h1
    have h2 : Real.exp (-s i - U + U₀) ≤ ‖x i - x j‖ := by
      rw [← Real.exp_log hd0]; exact Real.exp_le_exp.2 (by linarith)
    simp only [hy, hδ, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    rw [show z - s i - U + U₀ = z + (-s i - U + U₀) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos z).le
  have hpin' : cp * ∑ i, pinDefect P i / (1 + max 0 (Real.log (1 / δ i))) ≤
      (J * Matrix.of fun i j => betaRatio ‖Real.exp z • x i - Real.exp z • x j‖ *
        clipMatrix U s x z i j).trace := hpin y δ hδpos hδy P hP
  have hlog : ∀ i, Real.log (1 / δ i) = s i - z + U - U₀ := fun i => by
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hrow : ∀ i, cp / 6 / U * (posPartM P i i - max (clipDiag U s z i) 0) +
      (if -(2 * U) < s i - z then 0 else J i i) ≤
        cp * (pinDefect P i / (1 + max 0 (Real.log (1 / δ i)))) := by
    intro i
    have hPii : P i i = clipDiag U s z i := yukawaMatrix_apply_self _ _ _ _
    have hpq := congrFun (congrFun (posPartM_sub_negPartM (A := P)) i) i
    simp only [Matrix.sub_apply] at hpq
    have hE : pinDefect P i = posPartM P i i - clipDiag U s z i * J i i := by
      rw [← hPii]; rfl
    have hq := negPartM_diag_le hP hlow i
    have hite : (if -(2 * U) < s i - z then 0 else J i i) =
        if ¬ (-(2 * U) < s i - z) then J i i else 0 := by
      split_ifs <;> rfl
    rw [hite, hE, hlog i]
    refine row_bound hcp hU1 hUcp (by rw [hpq, hPii]) (posPartM_posSemidef hP).diag_nonneg
      (negPartM_posSemidef hP).diag_nonneg (posProj_diag_nonneg hP i) hq _ ?_ ?_
    · intro hcl
      push Not at hcl
      refine ⟨max_eq_right hcl, ?_⟩
      rw [max_eq_left (by linarith)]; ring
    · intro hun
      push Not at hun
      have hb : clipDiag U s z i = s i - z := max_eq_left hun.le
      refine ⟨by rw [hb]; exact hun, by linarith [le_max_left 0 (s i - z + U - U₀)], ?_⟩
      rw [hb]
      have : max 0 (s i - z + U - U₀) ≤ U + max (s i - z) 0 :=
        max_le (by linarith [le_max_right (s i - z) 0])
          (by linarith [le_max_left (s i - z) 0])
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  have hH : traceGap U s x z = posTrace P - ∑ i, max (clipDiag U s z i) 0 := rfl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← posTrace_eq_sum_posPartM hP, ← hH] at hsum
  have hn : ((posIndex (markMatrix s x z)).toNat : ℝ) ≤ J.trace := posIndex_markMatrix_le U s x z
  have htr : J.trace = ∑ i, ((if -(2 * U) < s i - z then J i i else 0) +
      (if -(2 * U) < s i - z then 0 else J i i)) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_add_distrib] at htr
  linarith

end LTSmallExp.Trace
