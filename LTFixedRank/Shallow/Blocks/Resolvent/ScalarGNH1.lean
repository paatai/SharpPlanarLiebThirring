import LTFixedRank.Scalar.RankOne

/-!
# `(scalar)` on `H¹` at momentum `1/A`

For `V ∈ Lᵖ`, `p = 1 + γ`, and `g ∈ H¹`, Hölder with `(p, Q)` and the sharp
Gagliardo–Nirenberg form of `(scalar)` (`scalar_gn`) at momentum `u = 1/A` give

`∫ |V| g² ≤ ‖V‖_p (L₁ A^r)^{1/p} (‖∇g‖² + A⁻² ‖g‖²)`,

first for test functions and then on `H¹` by density (Fatou along an a.e. convergent
subsequence). `formV_le_scalar_gn` is the resulting bound on `formV V g g`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {γ : ℝ} {V : Plane → ℝ}

/-- Weighted `L²` bounds pass from test functions to `H¹` for any continuous right side. -/
theorem lintegral_le_of_test_cont {W : Plane → ℝ≥0∞} (hW : Measurable W) (hWtop : ∀ x, W x ≠ ⊤)
    {Φ : H1 → ℝ} (hΦ : Continuous Φ)
    (h : ∀ φ : testFunctions,
      ∫⁻ x, W x * ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2) ≤ ENNReal.ofReal (Φ (ofTest φ)))
    (f : H1) :
    ∫⁻ x, W x * ENNReal.ofReal (toL2 f x ^ 2) ≤ ENNReal.ofReal (Φ f) := by
  obtain ⟨u, hu⟩ := exists_seq_ofTest_tendsto f
  have hL2 : Tendsto (fun n => toL2 (ofTest (u n))) atTop (nhds (toL2 f)) :=
    (toL2.continuous.tendsto f).comp hu
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hL2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂volume, ∀ n, (toL2 (ofTest (u n)) : Plane → ℝ) x = (u n : Plane → ℝ) x := by
    rw [ae_all_iff]
    intro n
    rw [toL2_ofTest]
    exact MemLp.coeFn_toLp _
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun i => W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2))
      atTop (nhds (W x * ENNReal.ofReal (toL2 f x ^ 2))) := by
    filter_upwards [hae, hcoe] with x hx hc
    simp only [hc] at hx
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp hx)
      (Or.inr (hWtop x))
  have hnorm : Tendsto (fun i => ENNReal.ofReal (Φ (ofTest (u (ns i))))) atTop
      (nhds (ENNReal.ofReal (Φ f))) :=
    (ENNReal.continuous_ofReal.comp hΦ).continuousAt.tendsto.comp (hu.comp hns.tendsto_atTop)
  calc ∫⁻ x, W x * ENNReal.ofReal (toL2 f x ^ 2)
      = ∫⁻ x, liminf (fun i => W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2)) atTop :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ x, W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2)) atTop :=
        lintegral_liminf_le fun i => hW.mul
          ((u (ns i)).2.1.continuous.pow 2).measurable.ennreal_ofReal
    _ ≤ liminf (fun i => ENNReal.ofReal (Φ (ofTest (u (ns i))))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => h (u (ns i)))
    _ = ENNReal.ofReal (Φ f) := hnorm.liminf_eq

/-- The constant `‖V‖_p (L₁ A^r)^{1/p}` of the form bound at momentum `1/A`. -/
def gnFormConst (γ : ℝ) (V : Plane → ℝ) (A : ℝ) : ℝ :=
  (eLpNorm V (ENNReal.ofReal (Exps.p γ)) volume).toReal * (L1 γ * A ^ Exps.r γ) ^ (1 / Exps.p γ)

theorem gnFormConst_nonneg {A : ℝ} (hA : 0 < A) : 0 ≤ gnFormConst γ V A := by
  unfold gnFormConst
  have : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  positivity

/-- The test-function case: `∫ |V| φ² ≤ ‖V‖_p (L₁ A^r)^{1/p} (∫ |∇φ|² + A⁻² ∫ φ²)`. -/
theorem integral_absV_sq_le_test (hγ : 0 < γ)
    (hV : MemLp V (ENNReal.ofReal (Exps.p γ))) {A : ℝ} (hA : 0 < A) {φ : Plane → ℝ}
    (hφ : φ ∈ testFunctions) :
    ∫ x, |V x| * φ x ^ 2 ≤ gnFormConst γ V A * (gradSq φ + massSq φ / A ^ 2) := by
  have hp := Exps.p_pos hγ
  have hQ := Exps.Q_pos hγ
  have hφc : Continuous φ := hφ.1.continuous
  have hA' : MemLp (fun x => |V x|) (ENNReal.ofReal (Exps.p γ)) := by
    simpa [Real.norm_eq_abs] using hV.norm
  have h2 : HasCompactSupport (fun x => φ x ^ 2) :=
    hφ.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hB : MemLp (fun x => φ x ^ 2) (ENNReal.ofReal (Exps.Q γ)) :=
    Continuous.memLp_of_hasCompactSupport (f := fun x => φ x ^ 2) (hφc.pow 2) h2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (Exps.holderConjugate hγ)
    (Eventually.of_forall fun x => abs_nonneg (V x))
    (Eventually.of_forall fun x => sq_nonneg (φ x)) hA' hB
  have e1 : (∫ x, |V x| ^ Exps.p γ) ^ (1 / Exps.p γ) =
      (eLpNorm V (ENNReal.ofReal (Exps.p γ)) volume).toReal := by
    rw [hV.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp.le, one_div]
    rfl
  have e2 : ∫ x, (φ x ^ 2) ^ Exps.Q γ = ∫ x, |φ x| ^ (2 * Exps.Q γ) := by
    congr 1; ext x
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [e1, e2] at hH
  have hgn := scalar_gn hγ (inv_pos.2 hA) hφ
  have e3 : L1 γ / (A⁻¹) ^ Exps.r γ = L1 γ * A ^ Exps.r γ := by
    rw [Real.inv_rpow hA.le, div_inv_eq_mul]
  rw [e3, inv_pow, ← div_eq_inv_mul] at hgn
  calc ∫ x, |V x| * φ x ^ 2
      ≤ (eLpNorm V (ENNReal.ofReal (Exps.p γ)) volume).toReal *
          (∫ x, |φ x| ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) := hH
    _ ≤ (eLpNorm V (ENNReal.ofReal (Exps.p γ)) volume).toReal *
          ((L1 γ * A ^ Exps.r γ) ^ (1 / Exps.p γ) * (gradSq φ + massSq φ / A ^ 2)) :=
        mul_le_mul_of_nonneg_left hgn ENNReal.toReal_nonneg
    _ = _ := by unfold gnFormConst; ring

/-- `(scalar)` on `H¹` at momentum `1/A`, in lintegral form:
`∫ |V| g² ≤ ‖V‖_p (L₁ A^r)^{1/p} (‖∇g‖² + A⁻² ‖g‖²)`. -/
theorem lintegral_absV_sq_le_scalar_gn (hγ : 0 < γ) (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (Exps.p γ))) {A : ℝ} (hA : 0 < A) (g : H1) :
    ∫⁻ x, ENNReal.ofReal |V x| * ENNReal.ofReal (toL2 g x ^ 2) ≤
      ENNReal.ofReal (gnFormConst γ V A * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2)) := by
  refine lintegral_le_of_test_cont hVm.abs.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
    (Φ := fun f => gnFormConst γ V A * (‖grad f‖ ^ 2 + ‖toL2 f‖ ^ 2 / A ^ 2))
    (continuous_const.mul (((continuous_norm.comp grad.continuous).pow 2).add
      (((continuous_norm.comp toL2.continuous).pow 2).div_const _))) (fun φ => ?_) g
  show _ ≤ ENNReal.ofReal (gnFormConst γ V A *
    (‖grad (ofTest φ)‖ ^ 2 + ‖toL2 (ofTest φ)‖ ^ 2 / A ^ 2))
  have hA' : MemLp (fun x => |V x|) (ENNReal.ofReal (Exps.p γ)) := by
    simpa [Real.norm_eq_abs] using hV.norm
  have hloc := hA'.locallyIntegrable (by simp [Exps.p]; linarith)
  have hint : Integrable (fun x => |V x| * (φ : Plane → ℝ) x ^ 2) := by
    have h2 : HasCompactSupport (fun x => (φ : Plane → ℝ) x ^ 2) :=
      φ.2.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    simpa [smul_eq_mul] using
      hloc.integrable_smul_right_of_hasCompactSupport (φ.2.1.continuous.pow 2) h2
  have e : ∫⁻ x, ENNReal.ofReal |V x| * ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2) =
      ENNReal.ofReal (∫ x, |V x| * (φ : Plane → ℝ) x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (abs_nonneg _)).symm
  rw [e, norm_grad_ofTest_sq, norm_toL2_ofTest_sq]
  exact ENNReal.ofReal_le_ofReal (integral_absV_sq_le_test hγ hV hA φ.2)

/-- `(scalar)` on `H¹` at momentum `1/A`:
`|∫ V g²| ≤ ‖V‖_p (L₁ A^r)^{1/p} (‖∇g‖² + A⁻² ‖g‖²)`. -/
theorem abs_formV_le_scalar_gn (hγ : 0 < γ) (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (Exps.p γ))) {A : ℝ} (hA : 0 < A) (g : H1) :
    |formV V g g| ≤ gnFormConst γ V A * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2) := by
  have hFB : FormBounded V := formBounded_of_memLp hγ hVm hV
  rw [formV_apply hFB]
  have hL := lintegral_absV_sq_le_scalar_gn hγ hVm hV hA g
  have hK : 0 ≤ gnFormConst γ V A * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2) :=
    mul_nonneg (gnFormConst_nonneg hA) (by positivity)
  have hint : Integrable fun x => |V x| * toL2 g x ^ 2 := by
    refine ⟨hVm.abs.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt hL ENNReal.ofReal_lt_top)
    exact lintegral_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)
  calc |∫ x, V x * toL2 g x * toL2 g x| ≤ ∫ x, |V x * toL2 g x * toL2 g x| :=
        abs_integral_le_integral_abs
    _ = ∫ x, |V x| * toL2 g x ^ 2 := by
        congr 1; ext x; rw [mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (toL2 g x))]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_le_ofReal_iff hK,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
        refine le_trans (le_of_eq ?_) hL
        exact lintegral_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)

theorem formV_le_scalar_gn (hγ : 0 < γ) (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (Exps.p γ))) {A : ℝ} (hA : 0 < A) (g : H1) :
    formV V g g ≤ gnFormConst γ V A * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2) :=
  (le_abs_self _).trans (abs_formV_le_scalar_gn hγ hVm hV hA g)

end LTFixedRank
