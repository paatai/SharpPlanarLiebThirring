import LTFixedRank.Scalar.UpperBound
import LTSmallExp.Comparison.Fields.Affine.SharpGN

/-!
# The sharp Gagliardo–Nirenberg inequality

`∫ |u|^q ≤ (A q)^{q/2} ‖u‖₂² ‖∇u‖₂^{q-2}` for `q ≥ 2` and test functions `u` (`exists_sharpGN`),
i.e. `‖u‖_q ≤ √(A q) ‖u‖₂^{2/q} ‖∇u‖₂^{1-2/q}`: the rescaled Sobolev inequality of paper
lines 1300–1311.

Proof by duality from the Birman–Schwinger bound. For `V ≥ 0` in `Lᵖ`, `p = 1 + γ`,
`Q = p/γ`, and `κ > 0`, `∫ V f² ≤ ‖B_V(κ)‖ (‖∇f‖² + κ²‖f‖²)` and
`‖B_V(κ)‖ ≤ ‖G_κ‖_Q ‖V‖_p = κ^{-2/Q} ‖G₁‖_Q ‖V‖_p` (`integral_mul_sq_le_form`). With
`V = |f|^{q-2}` (so `p = q/(q-2)`, `Q = q/2`) this gives
`‖f‖_q² ≤ κ^{-4/q} ‖G₁‖_{q/2} (‖∇f‖² + κ²‖f‖²)`; take `κ = ‖∇f‖₂/‖f‖₂` and use
`‖G₁‖_Q ≤ C Q` (`normG1_le`).
-/

open MeasureTheory LTFixedRank
open scoped ENNReal

namespace LTSmallExp.Comparison.AffineApprox

theorem formV_le_norm_bsMul {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {κ : ℝ} (hκ : 0 < κ) (x : H1) : formV V x x ≤ ‖bsMul V κ‖ * innerU κ x x := by
  have hxy : toH1 κ ((toH1 κ).symm x) = x := (toH1 κ).apply_symm_apply x
  have h1 : inner ℝ (bsAdd V κ ((toH1 κ).symm x)) ((toH1 κ).symm x) = formV V x x := by
    rw [bsAdd_spec, hxy]
  have h3 : ‖(toH1 κ).symm x‖ ^ 2 = innerU κ x x := by rw [norm_sq_H1u hκ.ne', hxy]
  have h4 : ‖bsAdd V κ‖ ≤ ‖bsMul V κ‖ := by
    rw [← eig_one_eq_norm (bsAdd_isPositive (Admissible.sqrtMulOK hγ hV)),
      ← eig_bsMul_eq_eig_bsAdd hγ (Admissible.bsData hV) hκ]
    exact eig_le_norm _ _
  rw [← h1, ← h3]
  exact (inner_le_norm_mul_sq _ _).trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))

/-- The Birman–Schwinger form bound for test functions:
`∫ V f² ≤ κ^{-2/Q} ‖G₁‖_Q ‖V‖_p (‖∇f‖² + κ² ‖f‖²)`. -/
theorem integral_mul_sq_le_form {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {κ : ℝ} (hκ : 0 < κ) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ∫ x, V x * f x ^ 2 ≤ ((κ ^ 2)⁻¹) ^ (1 / Exps.Q γ) * normG1 (Exps.Q γ) * LTFixedRank.lpNorm γ V *
      (LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f) := by
  have hE := energyH1_ofTest hγ hV ⟨f, hf⟩
  have hG := norm_grad_ofTest_sq ⟨f, hf⟩
  have hM := norm_toL2_ofTest_sq ⟨f, hf⟩
  have hform : formV V (ofTest ⟨f, hf⟩) (ofTest ⟨f, hf⟩) = ∫ x, V x * f x ^ 2 := by
    simp only [energyH1, LTFixedRank.energy] at hE
    simp only [LTFixedRank.gradSq] at hG
    linarith
  have hinner : innerU κ (ofTest ⟨f, hf⟩) (ofTest ⟨f, hf⟩) =
      LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f := by
    rw [innerU_self, hG, hM]
  have h1 := formV_le_norm_bsMul hγ hV hκ (ofTest ⟨f, hf⟩)
  rw [hform, hinner] at h1
  have h2 := norm_bsMul_le hγ hV hκ
  rw [integral_freeKernel_rpow_scale _ hκ, Real.mul_rpow (by positivity)
    (integral_nonneg fun x => Real.rpow_nonneg
      (show 0 ≤ freeKernel 1 x from mul_nonneg (by positivity) (besselK0_nonneg _)) _)] at h2
  have hE0 : 0 ≤ LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f :=
    add_nonneg (gradSq_nonneg f) (mul_nonneg (sq_nonneg _) (massSq_nonneg f))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hE0)

/-- Duality with `V = |f|^{q-2}`: `‖f‖_q² ≤ κ^{-4/q} ‖G₁‖_{q/2} (‖∇f‖² + κ²‖f‖²)`. -/
theorem rpow_two_div_le_of_form {q : ℝ} (hq : 2 < q) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {κ : ℝ} (hκ : 0 < κ) :
    (∫ x, |f x| ^ q) ^ (2 / q) ≤
      ((κ ^ 2)⁻¹) ^ (2 / q) * normG1 (q / 2) *
        (LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f) := by
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  set γ := 2 / (q - 2) with hγdef
  have hγ : 0 < γ := div_pos two_pos hq2
  have hp : Exps.p γ = q / (q - 2) := by
    simp only [Exps.p, hγdef]; field_simp; ring
  have hQ : Exps.Q γ = q / 2 := by
    simp only [Exps.Q, hγdef]; field_simp; ring
  set V : Plane → ℝ := fun x => |f x| ^ (q - 2) with hVdef
  have hne : (q - 2) + ((2 : ℕ) : ℝ) ≠ 0 := by push_cast; exact ne_of_gt (by linarith)
  have hVf : ∀ x, V x * f x ^ 2 = |f x| ^ q := fun x => by
    simp only [hVdef]
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add' (abs_nonneg _) hne]
    congr 1; push_cast; ring
  have hI : ∫ x, |f x| ^ q = ∫ x, V x * f x ^ 2 := by simp only [hVf]
  have hE0 : 0 ≤ LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f :=
    add_nonneg (gradSq_nonneg f) (mul_nonneg (sq_nonneg _) (massSq_nonneg f))
  have hR0 : 0 ≤ ((κ ^ 2)⁻¹) ^ (2 / q) * normG1 (q / 2) *
      (LTFixedRank.gradSq f + κ ^ 2 * LTFixedRank.massSq f) := by
    have := normG1_nonneg (q / 2); positivity
  have hI0 : 0 ≤ ∫ x, |f x| ^ q := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rcases hI0.eq_or_lt with hI0' | hIpos
  · rw [← hI0', Real.zero_rpow (by positivity)]; exact hR0
  have hVc : Continuous V := hf.1.continuous.abs.rpow_const fun _ => Or.inr hq2.le
  have hVs : HasCompactSupport V :=
    hf.2.comp_left (g := fun t : ℝ => |t| ^ (q - 2)) (by simp [Real.zero_rpow hq2.ne'])
  have hV0 : ∀ x, 0 ≤ V x := fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hVnz : ¬ (V =ᵐ[volume] 0) := by
    intro h
    have : ∫ x, |f x| ^ q = 0 := by
      rw [hI]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [h] with x hx
      simp [hx]
    linarith
  have hV : Admissible γ V := ⟨hVc.measurable, hV0, hVc.memLp_of_hasCompactSupport hVs, hVnz⟩
  have h1 := integral_mul_sq_le_form hγ hV hκ hf
  rw [← hI, hQ] at h1
  have hlp : LTFixedRank.lpNorm γ V = (∫ x, |f x| ^ q) ^ ((q - 2) / q) := by
    simp only [LTFixedRank.lpNorm, potInt, Measure.restrict_univ]
    have : ∀ x, V x ^ Exps.p γ = |f x| ^ q := fun x => by
      simp only [hVdef]
      rw [← Real.rpow_mul (abs_nonneg _), hp]
      congr 1; field_simp
    simp only [this]
    rw [hp]
    congr 1; field_simp
  rw [hlp, show 1 / (q / 2) = 2 / q by field_simp] at h1
  have hsplit : (∫ x, |f x| ^ q) ^ (2 / q) * (∫ x, |f x| ^ q) ^ ((q - 2) / q) =
      ∫ x, |f x| ^ q := by
    rw [← Real.rpow_add hIpos, show 2 / q + (q - 2) / q = 1 by field_simp; ring, Real.rpow_one]
  have hIp : 0 < (∫ x, |f x| ^ q) ^ ((q - 2) / q) := Real.rpow_pos_of_pos hIpos _
  refine le_of_mul_le_mul_right ?_ hIp
  rw [hsplit]
  calc ∫ x, |f x| ^ q ≤ _ := h1
    _ = _ := by ring

/-- `‖∇f‖₂ > 0` for a nonzero test function. -/
theorem gradSq_pos_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) :
    0 < LTFixedRank.gradSq f := by
  rcases (gradSq_nonneg f).eq_or_lt with h | h
  · exfalso
    have hc : Continuous fun y => ‖fderiv ℝ f y‖ ^ 2 :=
      (hf.1.continuous_fderiv (by simp)).norm.pow 2
    have hs : HasCompactSupport fun y => ‖fderiv ℝ f y‖ ^ 2 :=
      (hf.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
    have hint := hc.integrable_of_hasCompactSupport (μ := volume) hs
    have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hint).1 h.symm
    have heq := (hc.ae_eq_iff_eq volume continuous_zero).1 hae
    have hd : ∀ y, fderiv ℝ f y = 0 := fun y => by
      have := congrFun heq y
      simpa using this
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ tsupport f := by
      by_contra hne
      simp only [not_exists, not_not] at hne
      exact hf.2.isCompact.ne_univ (Set.eq_univ_of_forall hne)
    apply h0
    funext y
    rw [is_const_of_fderiv_eq_zero (hf.1.differentiable (by simp)) hd y y₀,
      image_eq_zero_of_notMem_tsupport hy₀]
    rfl
  · exact h

/-- **The sharp Gagliardo–Nirenberg inequality** (rescaled Sobolev, paper lines 1300–1311). -/
theorem exists_sharpGN : ∃ A : ℝ, 0 < A ∧ SharpGN A := by
  obtain ⟨C, hC1, hC⟩ := normG1_le
  refine ⟨C, by linarith, fun q hq f hf => ?_⟩
  have hM0 : 0 ≤ ∫ y, f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hG0 : 0 ≤ ∫ y, ‖fderiv ℝ f y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  rcases hq.eq_or_lt with hq2 | hq2
  · subst hq2
    have e1 : ∀ y, |f y| ^ (2 : ℝ) = f y ^ 2 := fun y => by rw [Real.rpow_two, sq_abs]
    simp only [e1]
    norm_num
    nlinarith
  have hq0 : 0 < q := by linarith
  by_cases hf0 : f = 0
  · subst hf0
    have : ∫ y, |(0 : Plane → ℝ) y| ^ q = 0 := by
      simp [Real.zero_rpow hq0.ne']
    rw [this]
    positivity
  have hMpos : 0 < ∫ y, f y ^ 2 := massSq_pos_of_mem hf hf0
  have hGpos : 0 < ∫ y, ‖fderiv ℝ f y‖ ^ 2 := gradSq_pos_of_mem hf hf0
  set M := ∫ y, f y ^ 2 with hM
  set G := ∫ y, ‖fderiv ℝ f y‖ ^ 2 with hG
  have hκ : 0 < Real.sqrt (G / M) := Real.sqrt_pos.2 (div_pos hGpos hMpos)
  have hκ2 : Real.sqrt (G / M) ^ 2 = G / M := Real.sq_sqrt (div_nonneg hG0 hM0)
  have h1 := rpow_two_div_le_of_form hq2 hf hκ
  have e0 : LTFixedRank.gradSq f = G := rfl
  have e0' : LTFixedRank.massSq f = M := rfl
  rw [hκ2, e0, e0', inv_div, show G + G / M * M = 2 * G by field_simp; ring] at h1
  have h2 : (∫ y, |f y| ^ q) ^ (2 / q) ≤ C * q * ((M / G) ^ (2 / q) * G) := by
    calc _ ≤ (M / G) ^ (2 / q) * normG1 (q / 2) * (2 * G) := h1
      _ ≤ (M / G) ^ (2 / q) * (C * (q / 2)) * (2 * G) := by
          gcongr; exact hC _ (by linarith)
      _ = C * q * ((M / G) ^ (2 / q) * G) := by ring
  have hI0 : 0 ≤ ∫ y, |f y| ^ q := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) h2 (by linarith : 0 ≤ q / 2)
  rw [← Real.rpow_mul hI0, show 2 / q * (q / 2) = 1 by field_simp, Real.rpow_one] at h3
  refine h3.trans (le_of_eq ?_)
  have hMG : 0 ≤ M / G := div_nonneg hM0 hG0
  have hGq : G ^ (q / 2) = G ^ ((q - 2) / 2) * G := by
    rw [← Real.rpow_add_one hGpos.ne']; congr 1; ring
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hG0,
    ← Real.rpow_mul hMG, show 2 / q * (q / 2) = 1 by field_simp, Real.rpow_one, hGq]
  field_simp

end LTSmallExp.Comparison.AffineApprox
