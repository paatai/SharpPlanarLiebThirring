import LTFixedRank.Scalar.UpperBound
import LTFixedRank.Analysis.Dilation

/-!
# `(scalar)`: `u^r ‖B_Y(u)‖^p ≤ L₁ ∫ Y^p`

Normalize `Y` by `μ = ‖B_Y(u)‖ = eig (B_Y(u)) 1` (`eig_one_eq_norm`): the top Birman–Schwinger
eigenvalue of `μ⁻¹ Y` at `u` is one (homogeneity of `formEig` in `Y`), so `k₁(μ⁻¹ Y) ≥ u`
(`bs_count`), and the definition of `L₁` gives `u^r ≤ L₁ μ^{-p} ∫ Y^p`.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {γ : ℝ}

lemma integrable_rpow_of_admissible (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) :
    Integrable (fun x => Y x ^ (1 + γ)) := by
  have h := hY.2.2.1.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hY.2.1 x),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + γ)]

lemma potentialNorm_eq_ofReal (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) :
    potentialNorm γ Y = ENNReal.ofReal (potInt γ Y univ) := by
  unfold potentialNorm potInt
  rw [Measure.restrict_univ]
  simp only [Exps.p]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow_of_admissible hγ hY)
    (Eventually.of_forall fun x => rpow_nonneg (hY.2.1 x) _)]

lemma potentialNorm_ne_zero' (_hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) :
    potentialNorm γ Y ≠ 0 := by
  intro h0
  apply hY.2.2.2
  unfold potentialNorm at h0
  rw [lintegral_eq_zero_iff (hY.1.pow_const _).ennreal_ofReal] at h0
  filter_upwards [h0] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
  by_contra hne
  have : 0 < Y x ^ (1 + γ) := rpow_pos_of_pos (lt_of_le_of_ne (hY.2.1 x) (Ne.symm hne)) _
  linarith

lemma admissible_const_mul (_hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) {c : ℝ}
    (hc : 0 < c) : Admissible γ (fun x => c * Y x) := by
  refine ⟨measurable_const.mul hY.1, fun x => mul_nonneg hc.le (hY.2.1 x),
    hY.2.2.1.const_mul c, fun h => hY.2.2.2 ?_⟩
  filter_upwards [h] with x hx
  simp only [Pi.zero_apply, mul_eq_zero, hc.ne', false_or] at hx ⊢
  exact hx

/-- `formEig (c Y) u n = c · formEig Y u n` for `c ≥ 0` and form-bounded `Y`. -/
lemma formEig_const_mul (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) {c : ℝ}
    (hc : 0 < c) (u : ℝ) (n : ℕ) :
    formEig (fun x => c * Y x) u n = c * formEig Y u n := by
  have hB := formBounded_of_memLp hγ hY.1 hY.2.2.1
  have hcY := admissible_const_mul hγ hY hc
  have hB' := formBounded_of_memLp hγ hcY.1 hcY.2.2.1
  have hf : ∀ f : H1, formV (fun x => c * Y x) f f = c * formV Y f f := by
    intro f
    rw [formV_apply hB', formV_apply hB, ← integral_const_mul]
    congr 1; ext x; ring
  unfold formEig
  rw [Real.mul_iSup_of_nonneg hc.le]
  congr 1; ext F
  rw [Real.mul_iInf_of_nonneg hc.le]
  congr 1; ext f
  rw [hf, mul_div_assoc]

/-- **`(scalar)`**: `u^r ‖B_Y(u)‖^p ≤ 𝒫(Y)`. -/
theorem scalar_bound_proof (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) {u : ℝ}
    (hu : 0 < u) : u ^ Exps.r γ * ‖bsMul Y u‖ ^ Exps.p γ ≤ price γ Y Set.univ := by
  set p := Exps.p γ
  have hp : 0 < p := Exps.p_pos hγ
  set μ := ‖bsMul Y u‖
  have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ potInt γ Y univ :=
    setIntegral_nonneg MeasurableSet.univ fun x _ => rpow_nonneg (hY.2.1 x) _
  rcases (norm_nonneg (bsMul Y u)).eq_or_lt with h0 | hμ
  · have : μ = 0 := h0.symm
    rw [this, zero_rpow hp.ne', mul_zero]
    exact mul_nonneg hL0 hP0
  -- the normalized potential `μ⁻¹ Y`
  set Y' : Plane → ℝ := fun x => μ⁻¹ * Y x
  have hY' := admissible_const_mul hγ hY (inv_pos.2 hμ)
  have heig : eig (bsMul Y u) 1 = μ := eig_one_eq_norm (bsMul_isPositive hγ hY hu)
  have heig' : eig (bsMul Y' u) 1 = 1 := by
    rw [eig_bsMul_eq_formEig hγ hY' hu le_rfl, formEig_const_mul hγ hY (inv_pos.2 hμ),
      ← eig_bsMul_eq_formEig hγ hY hu le_rfl, heig, inv_mul_cancel₀ hμ.ne']
  have hk : ENNReal.ofReal (u ^ 2) ≤ kSq Y' 1 := (bs_count hγ hY' hu le_rfl).2 heig'.ge
  -- `∫ Y'^p = μ^{-p} ∫ Y^p`
  have hpot' : potInt γ Y' univ = μ⁻¹ ^ p * potInt γ Y univ := by
    unfold potInt
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [Y']
    rw [mul_rpow (inv_nonneg.2 hμ.le) (hY.2.1 x)]
  -- `momentSum ≤ L * potentialNorm`
  have hm : momentSum 1 γ Y' ≤ L 1 γ * potentialNorm γ Y' := by
    have h1 : momentSum 1 γ Y' / potentialNorm γ Y' ≤ L 1 γ := le_iSup₂_of_le Y' hY' le_rfl
    have hne := potentialNorm_ne_zero' hγ hY'
    have hnt : potentialNorm γ Y' ≠ ⊤ := by
      rw [potentialNorm_eq_ofReal hγ hY']; exact ENNReal.ofReal_ne_top
    exact (ENNReal.div_le_iff hne hnt).1 h1
  have hm2 : ENNReal.ofReal (u ^ (2 * γ)) ≤ momentSum 1 γ Y' := by
    simp only [momentSum, Finset.sum_range_one, zero_add]
    calc ENNReal.ofReal (u ^ (2 * γ)) = ENNReal.ofReal (u ^ 2) ^ γ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ.le, ← rpow_natCast,
            ← rpow_mul hu.le]; push_cast; ring_nf
      _ ≤ kSq Y' 1 ^ γ := ENNReal.rpow_le_rpow hk hγ.le
  have hreal : u ^ (2 * γ) ≤ L1 γ * potInt γ Y' univ := by
    have h := hm2.trans hm
    rw [potentialNorm_eq_ofReal hγ hY'] at h
    have hLt := L_one_ne_top hγ
    rw [← ENNReal.ofReal_toReal hLt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (setIntegral_nonneg MeasurableSet.univ fun x _ => rpow_nonneg (hY'.2.1 x) _))).1 h
  rw [hpot'] at hreal
  have hμp : 0 < μ ^ p := rpow_pos_of_pos hμ p
  have hinv : μ⁻¹ ^ p * μ ^ p = 1 := by
    rw [inv_rpow hμ.le, inv_mul_cancel₀ hμp.ne']
  change u ^ (2 * γ) * μ ^ p ≤ L1 γ * potInt γ Y univ
  calc u ^ (2 * γ) * μ ^ p ≤ L1 γ * (μ⁻¹ ^ p * potInt γ Y univ) * μ ^ p :=
        mul_le_mul_of_nonneg_right hreal hμp.le
    _ = L1 γ * potInt γ Y univ * (μ⁻¹ ^ p * μ ^ p) := by ring
    _ = L1 γ * potInt γ Y univ := by rw [hinv, mul_one]

lemma potInt_pos (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) : 0 < potInt γ Y univ := by
  have h := potentialNorm_ne_zero' hγ hY
  rw [potentialNorm_eq_ofReal hγ hY, Ne, ENNReal.ofReal_eq_zero, not_le] at h
  exact h

lemma lpNorm_pos (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) : 0 < lpNorm γ Y :=
  rpow_pos_of_pos (potInt_pos hγ hY) _

/-- Each Birman–Schwinger ratio is at most `L₁^{1/p}`. -/
theorem norm_bsMul_div_lpNorm_le (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Admissible γ Y) :
    ‖bsMul Y 1‖ / lpNorm γ Y ≤ L1 γ ^ (1 / Exps.p γ) := by
  set p := Exps.p γ
  have hp : 0 < p := Exps.p_pos hγ
  have h := scalar_bound_proof hγ hY one_pos
  rw [one_rpow, one_mul] at h
  have hP := potInt_pos hγ hY
  have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have h2 := rpow_le_rpow (rpow_nonneg (norm_nonneg _) _) h (show 0 ≤ 1 / p by positivity)
  rw [← rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', rpow_one, price,
    mul_rpow hL0 hP.le] at h2
  rw [div_le_iff₀ (lpNorm_pos hγ hY)]
  exact h2

/-- **The variational formula** `L₁^{1/p} = sup_Y ‖B_Y(1)‖ / ‖Y‖_p`. -/
theorem L1_eq_sup_bs_proof (hγ : 0 < γ) :
    L1 γ ^ (1 / Exps.p γ) =
      ⨆ (Y : {Y : Plane → ℝ // Admissible γ Y}), ‖bsMul Y.1 1‖ / lpNorm γ Y.1 := by
  set p := Exps.p γ
  have hp : 0 < p := Exps.p_pos hγ
  set S := ⨆ (Y : {Y : Plane → ℝ // Admissible γ Y}), ‖bsMul Y.1 1‖ / lpNorm γ Y.1
  have hbdd : BddAbove (range fun (Y : {Y : Plane → ℝ // Admissible γ Y}) =>
      ‖bsMul Y.1 1‖ / lpNorm γ Y.1) :=
    ⟨L1 γ ^ (1 / p), by rintro _ ⟨Y, rfl⟩; exact norm_bsMul_div_lpNorm_le hγ Y.2⟩
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun Y =>
    div_nonneg (norm_nonneg _) (lpNorm_pos hγ Y.2).le
  refine le_antisymm ?_ (Real.iSup_le (fun Y => norm_bsMul_div_lpNorm_le hγ Y.2)
    (rpow_nonneg ENNReal.toReal_nonneg _))
  -- `L₁ ≤ S^p`
  have hL : L 1 γ ≤ ENNReal.ofReal (S ^ p) := by
    refine iSup₂_le fun V hV => ?_
    by_cases hk0 : kSq V 1 = 0
    · simp [momentSum, hk0, ENNReal.zero_rpow_of_pos hγ]
    have hktop := kSq_ne_top hγ hV le_rfl
    set κ := (kSq V 1).toReal
    have hκ : 0 < κ := ENNReal.toReal_pos hk0 hktop
    set s := (√κ)⁻¹
    have hs : 0 < s := inv_pos.2 (sqrt_pos.2 hκ)
    set V' := dilate s V
    have hV' := admissible_dilate hs hγ hV
    have hk' : kSq V' 1 = 1 := by
      rw [kSq_dilate hs, ← ENNReal.ofReal_toReal hktop, ← ENNReal.ofReal_mul (by positivity)]
      simp only [s, inv_pow, sq_sqrt hκ.le]
      rw [inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
    rw [← quotient_dilate hs 1 hγ.le hV.1 hV.2.1]
    have hb : 1 ≤ ‖bsMul V' 1‖ := by
      have h := (bs_count hγ hV' one_pos le_rfl).1 (by rw [hk']; simp)
      exact h.trans (eig_le_norm _ 1)
    have hr : ‖bsMul V' 1‖ / lpNorm γ V' ≤ S :=
      le_ciSup hbdd (⟨V', hV'⟩ : {Y : Plane → ℝ // Admissible γ Y})
    have hlp := lpNorm_pos hγ hV'
    have h1 : 1 ≤ S * lpNorm γ V' := hb.trans ((div_le_iff₀ hlp).1 hr)
    have h2 : 1 ≤ S ^ p * potInt γ V' univ := by
      have := rpow_le_rpow zero_le_one h1 hp.le
      rwa [one_rpow, mul_rpow hS0 hlp.le, lpNorm, ← rpow_mul (potInt_pos hγ hV').le,
        one_div_mul_cancel hp.ne', rpow_one] at this
    simp only [momentSum, Finset.sum_range_one, zero_add]
    rw [potentialNorm_eq_ofReal hγ hV']
    refine ENNReal.div_le_of_le_mul ?_
    rw [show kSq (dilate s V) 1 = 1 from hk', ENNReal.one_rpow,
      ← ENNReal.ofReal_mul (rpow_nonneg hS0 _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h2
  have hL1 : L1 γ ≤ S ^ p := ENNReal.toReal_le_of_le_ofReal (rpow_nonneg hS0 _) hL
  have := rpow_le_rpow ENNReal.toReal_nonneg hL1 (show 0 ≤ 1 / p by positivity)
  rwa [← rpow_mul hS0, mul_one_div_cancel hp.ne', rpow_one] at this

end LTFixedRank
