import LTSmallExp.Comparison.Fields.Response
import LTFixedRank.Screen.Component.Exterior.Cutoff

/-!
# Section 10: (fastF), the diagonal: the cutoff competitor

(paper, lines 1589–1593.) For the lower bound of `F_ii(z_i)` the minimizer `w` of `E_{1,q}` is
replaced by the field `u` near `ℬ₀`: the competitor is `w + χ(u − w)` for a cutoff `χ`. If
`(−Δ + a²)u = f` weakly, the localized energy of `u` is `∫ χ² f u + ∫ |∇χ|² u²`
(`FastF.innerU_mulH1_self`); the error `(1 − χ)(u − w)` vanishes where `χ = 1`, in particular on
the omitted supports, and decreases pointwise elsewhere (`FastF.cutoff_competitor_le`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (H1 L2 toL2 grad innerU)
open LTFixedRank.ExteriorBound (Cutoff mulH1)
open LTFixedRank.ExteriorBound (coeFn_toL2_mulH1 coeFn_grad_mulH1)

/-! ### Auxiliary estimates -/

/-- `|∇χ|² g²` is integrable for `g ∈ L²`, since `|∇χ| ≤ B`. -/
private lemma integrable_norm_fderiv_sq_mul_sq {A B : ℝ} {χ : Plane → ℝ} (hc : Cutoff χ A B)
    (g : L2) : Integrable fun y => ‖fderiv ℝ χ y‖ ^ 2 * g y ^ 2 := by
  refine Integrable.bdd_mul (c := B ^ 2) (Lp.memLp g).integrable_sq
    ((hc.smooth.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc.grad_bdd y) 2

/-- Testing with `χ² u = χ(χu)`: `⟪∇u, ∇(χ(χu))⟫ = ‖∇(χu)‖² − ∫ |∇χ|² u²`, the integrated
form of the pointwise identity `∇u · ∇(χ²u) = |∇(χu)|² − |∇χ|² u²`. -/
private lemma inner_grad_mulH1_mulH1 {A B : ℝ} {χ : Plane → ℝ} (hc : Cutoff χ A B) (u : H1) :
    ⟪grad u, grad (mulH1 hc (mulH1 hc u))⟫_ℝ =
      ‖grad (mulH1 hc u)‖ ^ 2 - ∫ y, ‖fderiv ℝ χ y‖ ^ 2 * toL2 u y ^ 2 := by
  rw [LTFixedRank.norm_sq_L2, ← integral_sub (Lp.memLp _).norm.integrable_sq
    (integrable_norm_fderiv_sq_mul_sq hc (toL2 u)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2_mulH1 hc u, coeFn_grad_mulH1 hc u,
    coeFn_grad_mulH1 hc (mulH1 hc u)] with y h1 h2 h3
  rw [h3, h2, h1, ← LTFixedRank.norm_gradient]
  simp only [inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  ring

/-- `‖P + Q‖² ≤ 2‖P‖² + 2‖Q‖²` in `H¹`. -/
private lemma innerU_one_add_self_le (P Q : H1) :
    innerU 1 (P + Q) (P + Q) ≤ 2 * innerU 1 P P + 2 * innerU 1 Q Q := by
  simp only [LTFixedRank.innerU_one, real_inner_self_eq_norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le P Q) 2, sq_nonneg (‖P‖ - ‖Q‖)]

/-- For `0 ≤ χ ≤ 1` with `|∇χ| ≤ B`: `‖(1 − χ) w‖²_{H¹} ≤ (2 + 2B²) ‖w‖²_{H¹}`, from
`∇((1 − χ) w) = (1 − χ) ∇w − w ∇χ`. -/
private lemma innerU_one_sub_mulH1_le {B : ℝ} {χ : Plane → ℝ} (hc : Cutoff χ 1 B)
    (hχ0 : ∀ y, 0 ≤ χ y) (w : H1) :
    innerU 1 (w - mulH1 hc w) (w - mulH1 hc w) ≤ (2 + 2 * B ^ 2) * innerU 1 w w := by
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => (abs_le.1 (hc.bdd y)).2
  have hg : ‖grad (w - mulH1 hc w)‖ ^ 2 ≤ 2 * ‖grad w‖ ^ 2 + 2 * B ^ 2 * ‖toL2 w‖ ^ 2 := by
    have hi1 : Integrable fun y => 2 * ‖grad w y‖ ^ 2 :=
      (Lp.memLp (grad w)).norm.integrable_sq.const_mul 2
    have hi2 : Integrable fun y => 2 * B ^ 2 * ‖toL2 w y‖ ^ 2 :=
      (Lp.memLp (toL2 w)).norm.integrable_sq.const_mul _
    have e : grad (w - mulH1 hc w) = grad w - grad (mulH1 hc w) := map_sub _ _ _
    rw [LTFixedRank.norm_sq_L2 (grad (w - mulH1 hc w)), LTFixedRank.norm_sq_L2 (grad w),
      LTFixedRank.norm_sq_L2 (toL2 w), ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi1 hi2]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hi1.add hi2) ?_
    filter_upwards [Lp.coeFn_sub (grad w) (grad (mulH1 hc w)), coeFn_grad_mulH1 hc w]
      with y h1 h2
    rw [e, h1, Pi.sub_apply, h2]
    have e2 : grad w y - (χ y • grad w y + toL2 w y • gradient χ y) =
        (1 - χ y) • grad w y - toL2 w y • gradient χ y := by
      rw [sub_smul, one_smul]; abel
    have h3 : ‖(1 - χ y) • grad w y - toL2 w y • gradient χ y‖ ≤
        ‖grad w y‖ + ‖toL2 w y‖ * B := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχ1 y))]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 y])
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hc.norm_gradient_le y) (norm_nonneg _)
    rw [e2]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg (‖grad w y‖ - ‖toL2 w y‖ * B)]
  have ht : ‖toL2 (w - mulH1 hc w)‖ ^ 2 ≤ ‖toL2 w‖ ^ 2 := by
    have e : toL2 (w - mulH1 hc w) = toL2 w - toL2 (mulH1 hc w) := map_sub _ _ _
    refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2
    filter_upwards [Lp.coeFn_sub (toL2 w) (toL2 (mulH1 hc w)), coeFn_toL2_mulH1 hc w]
      with y h1 h2
    rw [e, h1, Pi.sub_apply, h2, ← one_sub_mul, norm_mul,
      Real.norm_of_nonneg (sub_nonneg.2 (hχ1 y))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 y])
  rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]
  linarith [mul_nonneg (sq_nonneg B) (sq_nonneg ‖grad w‖), sq_nonneg ‖toL2 w‖]

/-- The potential term of the competitor: `u − (w + χ(u − w)) = (1 − χ)(u − w)` vanishes where
`χ = 1`, and `W₀ = 0` elsewhere, so `(q + W₀) |u − (w + χ(u − w))|² ≤ q |u − w|²`. -/
private lemma integral_weight_competitor_le {B : ℝ} {χ : Plane → ℝ} (hc : Cutoff χ 1 B)
    (hχ0 : ∀ y, 0 ≤ χ y) (u w : H1) {q W₀ : Plane → ℝ} (hqm : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (range q)) (hWm : Measurable W₀)
    (hW0 : ∀ y, 0 ≤ W₀ y) (hWb : BddAbove (range W₀)) (hWχ : ∀ y, χ y ≠ 1 → W₀ y = 0) :
    ∫ y, (q y + W₀ y) * (toL2 u y - toL2 (w + mulH1 hc (u - w)) y) ^ 2 ≤
      ∫ y, q y * (toL2 u y - toL2 w y) ^ 2 := by
  obtain ⟨Mq, hMq⟩ := hqb
  obtain ⟨MW, hMW⟩ := hWb
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => (abs_le.1 (hc.bdd y)).2
  have hv : ∀ᵐ y, toL2 (w + mulH1 hc (u - w)) y = toL2 w y + χ y * (toL2 u y - toL2 w y) := by
    have e1 : toL2 (w + mulH1 hc (u - w)) = toL2 w + toL2 (mulH1 hc (u - w)) := map_add _ _ _
    have e2 : toL2 (u - w) = toL2 u - toL2 w := map_sub _ _ _
    filter_upwards [Lp.coeFn_add (toL2 w) (toL2 (mulH1 hc (u - w))),
      coeFn_toL2_mulH1 hc (u - w), Lp.coeFn_sub (toL2 u) (toL2 w)] with y h1 h2 h3
    rw [e1, h1, Pi.add_apply, h2, e2, h3, Pi.sub_apply]
  refine integral_mono_ae ?_ ?_ ?_
  · refine Integrable.bdd_mul (c := Mq + MW)
      ((Lp.memLp (toL2 u)).sub (Lp.memLp (toL2 (w + mulH1 hc (u - w))))).integrable_sq
      (hqm.add hWm).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (add_nonneg (hq0 y) (hW0 y))]
    exact add_le_add (hMq ⟨y, rfl⟩) (hMW ⟨y, rfl⟩)
  · refine Integrable.bdd_mul (c := Mq)
      ((Lp.memLp (toL2 u)).sub (Lp.memLp (toL2 w))).integrable_sq
      hqm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hq0 y)]
    exact hMq ⟨y, rfl⟩
  · filter_upwards [hv] with y hy
    rw [hy]
    by_cases h : χ y = 1
    · have e : toL2 u y - (toL2 w y + χ y * (toL2 u y - toL2 w y)) = 0 := by rw [h]; ring
      rw [e, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (hq0 y) (sq_nonneg _)
    · rw [hWχ y h, add_zero]
      have e : toL2 u y - (toL2 w y + χ y * (toL2 u y - toL2 w y)) =
          (1 - χ y) * (toL2 u y - toL2 w y) := by ring
      have h1 : (1 - χ y) ^ 2 ≤ 1 := by nlinarith [hχ0 y, hχ1 y]
      rw [e, mul_pow]
      linarith [mul_le_mul_of_nonneg_left h1
        (mul_nonneg (hq0 y) (sq_nonneg (toL2 u y - toL2 w y)))]

/-! ### The localized energy and the cutoff competitor -/

/-- **The localized energy of a solution**: if `(−Δ + a²)u = f` weakly, then
`‖∇(χu)‖² + a²‖χu‖² = ∫ χ² f u + ∫ |∇χ|² u²`. -/
theorem innerU_mulH1_self {a B : ℝ} {χ : Plane → ℝ} (hc : Cutoff χ 1 B) {u : H1} {f : L2}
    (hu : ∀ φ : H1, innerU a u φ = ⟪f, toL2 φ⟫_ℝ) :
    innerU a (mulH1 hc u) (mulH1 hc u) =
      (∫ y, χ y ^ 2 * f y * toL2 u y) + ∫ y, ‖fderiv ℝ χ y‖ ^ 2 * toL2 u y ^ 2 := by
  have hw := coeFn_toL2_mulH1 hc u
  have hw2 := coeFn_toL2_mulH1 hc (mulH1 hc u)
  have hC : ⟪toL2 u, toL2 (mulH1 hc (mulH1 hc u))⟫_ℝ = ‖toL2 (mulH1 hc u)‖ ^ 2 := by
    rw [LTFixedRank.norm_sq_L2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw2] with y h1 h2
    rw [h2, h1, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hF : ⟪f, toL2 (mulH1 hc (mulH1 hc u))⟫_ℝ = ∫ y, χ y ^ 2 * f y * toL2 u y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw2] with y h1 h2
    rw [h2, h1, RCLike.inner_apply, conj_trivial]
    ring
  have heq := hu (mulH1 hc (mulH1 hc u))
  rw [LTFixedRank.innerU_apply, inner_grad_mulH1_mulH1, hC, hF] at heq
  rw [LTFixedRank.innerU_self]
  linarith

/-- **The cutoff competitor** (lines 1589–1593): for `0 ≤ χ ≤ 1`, a weight `W₀` supported in
`{χ = 1}` and a solution `(−Δ + a²)u = f` with `2a² ≥ 1`, the competitor `w + χ(u − w)` of
`E_{1, q + W₀}(u)` costs at most a multiple of the energy of `w` in `E_{1,q}(u)` plus the
localized energy of `u`. -/
theorem cutoff_competitor_le {a B : ℝ} (ha : 1 ≤ 2 * a ^ 2) {χ : Plane → ℝ} (hc : Cutoff χ 1 B)
    (hχ0 : ∀ y, 0 ≤ χ y) {u w : H1} {f : L2} (hu : ∀ φ : H1, innerU a u φ = ⟪f, toL2 φ⟫_ℝ)
    {q W₀ : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (range q))
    (hWm : Measurable W₀) (hW0 : ∀ y, 0 ≤ W₀ y) (hWb : BddAbove (range W₀))
    (hWχ : ∀ y, χ y ≠ 1 → W₀ y = 0) :
    innerU 1 (w + mulH1 hc (u - w)) (w + mulH1 hc (u - w)) +
        ∫ y, (q y + W₀ y) * (toL2 u y - toL2 (w + mulH1 hc (u - w)) y) ^ 2 ≤
      (4 + 4 * B ^ 2) * innerU 1 w w + (∫ y, q y * (toL2 u y - toL2 w y) ^ 2) +
        4 * ((∫ y, χ y ^ 2 * f y * toL2 u y) + ∫ y, ‖fderiv ℝ χ y‖ ^ 2 * toL2 u y ^ 2) := by
  have hv : w + mulH1 hc (u - w) = (w - mulH1 hc w) + mulH1 hc u := by rw [map_sub]; abel
  have hY : innerU 1 (mulH1 hc u) (mulH1 hc u) ≤ 2 * innerU a (mulH1 hc u) (mulH1 hc u) := by
    rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖toL2 (mulH1 hc u)‖),
      sq_nonneg ‖grad (mulH1 hc u)‖]
  have hE : innerU 1 (w + mulH1 hc (u - w)) (w + mulH1 hc (u - w)) ≤
      (4 + 4 * B ^ 2) * innerU 1 w w + 4 * innerU a (mulH1 hc u) (mulH1 hc u) := by
    rw [hv]
    linarith [innerU_one_add_self_le (w - mulH1 hc w) (mulH1 hc u),
      innerU_one_sub_mulH1_le hc hχ0 w, hY]
  rw [innerU_mulH1_self hc hu] at hE
  linarith [integral_weight_competitor_le hc hχ0 u w hqm hq0 hqb hWm hW0 hWb hWχ]

end LTSmallExp.Comparison.FastF
