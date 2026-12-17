import LTSmallExp.Comparison.Cubes.BqCut
import LTSmallExp.Comparison.Cubes.BqTest
import LTSmallExp.Comparison.Cubes.Weighted

/-!
# The pieces of a column and their competitors

(paper, lines 1404–1414.) A column in band units is a Lipschitz field `U` about the centre `x` of
its site, with the bounds `ColBounds`: `|U| ≤ B L(a|y − x|)`, the bound of `|U|^{2+g} + |∇U|^{2+g}`
on unit squares, and, for the pole field `P`, the bound of `|∇P|^{2+g}` on unit squares and the
lower bound `P ≥ B⁻¹ L(a'|y − x|)`. The piece `f_m = χ_m U` on the annulus of radius `m` has
the competitor `f_m` itself, of cost `‖f_m‖² + ‖∇f_m‖² ≤ 130 (2m + 5)² B² e^{−2a(m − 5/2)}`
(`cost₁_le`): almost everywhere `|∇f_m| ≤ 4|U| + |∇U|` on the annulus, Hölder on unit squares
and the summation over squares.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

open LTFixedRank (L2C)

/-! ### Hölder on unit squares -/

theorem lintegral_unitSquare_sq_le {G : Plane → ℝ} (hG : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    {p : ℝ} (hp : 2 < p) (n : Fin 2 → ℤ) :
    ∫⁻ y in unitSquare n, ENNReal.ofReal (G y ^ 2) ≤
      (∫⁻ y in unitSquare n, ENNReal.ofReal (G y ^ p)) ^ (2 / p) := by
  have hp2 : 1 < p / 2 := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp2
  have hfm : AEMeasurable (fun y => ENNReal.ofReal (G y) ^ (2 : ℝ))
      (volume.restrict (unitSquare n)) :=
    (ENNReal.measurable_ofReal.comp hG).pow_const _ |>.aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (unitSquare n)) hpq hfm
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∀ y, ENNReal.ofReal (G y) ^ (2 : ℝ) = ENNReal.ofReal (G y ^ 2) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (hG0 y) (by norm_num), Real.rpow_two]
  have e2 : ∀ y, ENNReal.ofReal (G y ^ 2) ^ (p / 2) = ENNReal.ofReal (G y ^ p) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith), ← Real.rpow_natCast,
      ← Real.rpow_mul (hG0 y)]
    norm_num
    ring_nf
  simp only [Pi.mul_apply, mul_one, e1, e2, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Oneside.volume_unitSquare,
    ENNReal.one_rpow] at h
  rw [one_div_div] at h
  simpa using h

/-! ### Derivatives of products -/

theorem norm_fderiv_smul_le {χ : Plane → ℝ} {U : Plane → ℂ} {y : Plane}
    (hχ : DifferentiableAt ℝ χ y) (hU : DifferentiableAt ℝ U y) :
    ‖fderiv ℝ (fun y => χ y • U y) y‖ ≤ |χ y| * ‖fderiv ℝ U y‖ + ‖fderiv ℝ χ y‖ * ‖U y‖ := by
  have h : HasFDerivAt (fun y => χ y • U y) _ y := hχ.hasFDerivAt.smul hU.hasFDerivAt
  rw [h.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]

theorem isClosed_annulus (x : Plane) (r R : ℝ) : IsClosed (annulus x r R) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

theorem tsupport_subset_annulus {w : Plane → ℂ} {x : Plane} {r R : ℝ}
    (h : ∀ y, y ∉ annulus x r R → w y = 0) : tsupport w ⊆ annulus x r R :=
  closure_minimal (fun y hy => by by_contra h'; exact hy (h y h')) (isClosed_annulus x r R)

theorem norm_pd_sq_sum_le (w : Plane → ℂ) (y : Plane) :
    ∑ j : Fin 2, ‖pd w j y‖ ^ 2 ≤ 2 * ‖fderiv ℝ w y‖ ^ 2 := by
  rw [Fin.sum_univ_two]
  have h := fun j => norm_pd_le w j y
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h 1) 2
  linarith

/-! ### Column bounds -/

/-- **Bounds of a column** in band units, with centre `x`, rates `a, a'`, constant `B` and the
exponent `2 + g`: a Lipschitz field `U` and a Lipschitz pole field `P`. -/
structure ColBounds (g a a' B : ℝ) (x : Plane) (U : Plane → ℂ) (P : Plane → ℝ) : Prop where
  rate_nonneg : 0 ≤ a
  rate'_nonneg : 0 ≤ a'
  B_pos : 0 < B
  lip_U : ∃ K : ℝ≥0, LipschitzWith K U
  lip_P : ∃ K : ℝ≥0, LipschitzWith K P
  U_le : ∀ y, ‖U y‖ ≤ B * Lfun (a * dist y x)
  U_sq : ∀ n : Fin 2 → ℤ, ∫⁻ y in unitSquare n,
      ENNReal.ofReal (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) ≤
    ENNReal.ofReal ((B * Lfun (a * infDist x (unitSquare n))) ^ (2 + g))
  P_sq : ∀ n : Fin 2 → ℤ, ∫⁻ y in unitSquare n, ENNReal.ofReal (‖fderiv ℝ P y‖ ^ (2 + g)) ≤
    ENNReal.ofReal ((B * Lfun (a' * infDist x (unitSquare n))) ^ (2 + g))
  P_ge : ∀ y, B⁻¹ * Lfun (a' * dist y x) ≤ P y

namespace ColBounds

variable {g a a' B : ℝ} {x : Plane} {U : Plane → ℂ} {P : Plane → ℝ}

theorem norm_U_le (hC : ColBounds g a a' B x U P) (y : Plane) : ‖U y‖ ≤ B :=
  (hC.U_le y).trans (mul_le_of_le_one_right hC.B_pos.le
    (Lfun_le_exp_neg (mul_nonneg hC.rate_nonneg dist_nonneg) |>.trans
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC.rate_nonneg dist_nonneg)))))

theorem norm_U_le_exp (hC : ColBounds g a a' B x U P) {r : ℝ} {y : Plane} (hy : r ≤ dist y x) :
    ‖U y‖ ≤ B * Real.exp (-(a * r)) :=
  (hC.U_le y).trans (mul_le_mul_of_nonneg_left
    ((Lfun_le_exp_neg (mul_nonneg hC.rate_nonneg dist_nonneg)).trans
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hy hC.rate_nonneg))))
    hC.B_pos.le)

theorem measurable_U (hC : ColBounds g a a' B x U P) : Measurable U := by
  obtain ⟨K, hK⟩ := hC.lip_U
  exact hK.continuous.measurable

/-- The squares of `|U|` and `|∇U|` on unit squares: `∫_Q (|U|² + |∇U|²) ≤ (√2 B L)²`. -/
theorem U_sq_two (hC : ColBounds g a a' B x U P) (hg : 0 < g) (n : Fin 2 → ℤ) :
    ∫⁻ y in unitSquare n, ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2) ≤
      ENNReal.ofReal ((Real.sqrt 2 * B * Lfun (a * infDist x (unitSquare n))) ^ (2 : ℝ)) := by
  set G : Plane → ℝ := fun y => max ‖U y‖ ‖fderiv ℝ U y‖
  have hGm : Measurable G :=
    (hC.measurable_U.norm).max (measurable_fderiv ℝ U).norm
  have hG0 : ∀ y, 0 ≤ G y := fun y => (norm_nonneg _).trans (le_max_left _ _)
  have h1 : ∀ y, ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2) ≤
      2 * ENNReal.ofReal (G y ^ 2) := fun y => by
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (G y ^ 2) = ENNReal.ofReal (2 * G y ^ 2) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖U y‖ ‖fderiv ℝ U y‖) 2
    have a2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖U y‖ ‖fderiv ℝ U y‖) 2
    linarith
  have h2 : ∀ y, ENNReal.ofReal (G y ^ (2 + g)) ≤
      ENNReal.ofReal (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) := fun y => by
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total ‖U y‖ ‖fderiv ℝ U y‖ with h | h
    · simp only [G, max_eq_right h]
      linarith [Real.rpow_nonneg (norm_nonneg (U y)) (2 + g)]
    · simp only [G, max_eq_left h]
      linarith [Real.rpow_nonneg (norm_nonneg (fderiv ℝ U y)) (2 + g)]
  have hL : 0 ≤ B * Lfun (a * infDist x (unitSquare n)) :=
    mul_nonneg hC.B_pos.le (OneSiteKernel.Lfun_nonneg _)
  calc ∫⁻ y in unitSquare n, ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2)
      ≤ ∫⁻ y in unitSquare n, 2 * ENNReal.ofReal (G y ^ 2) := lintegral_mono h1
    _ = 2 * ∫⁻ y in unitSquare n, ENNReal.ofReal (G y ^ 2) := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * (∫⁻ y in unitSquare n, ENNReal.ofReal (G y ^ (2 + g))) ^ (2 / (2 + g)) := by
        gcongr
        exact lintegral_unitSquare_sq_le hGm hG0 (by linarith) n
    _ ≤ 2 * (ENNReal.ofReal ((B * Lfun (a * infDist x (unitSquare n))) ^ (2 + g))) ^
          (2 / (2 + g)) := by
        gcongr
        exact (lintegral_mono h2).trans (hC.U_sq n)
    _ = _ := by
        have e3 : (ENNReal.ofReal ((B * Lfun (a * infDist x (unitSquare n))) ^ (2 + g))) ^
            (2 / (2 + g)) =
              ENNReal.ofReal ((B * Lfun (a * infDist x (unitSquare n))) ^ (2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL _) (by positivity),
            ← Real.rpow_mul hL, show (2 + g) * (2 / (2 + g)) = (2 : ℝ) by field_simp]
        have e4 : (Real.sqrt 2 * B * Lfun (a * infDist x (unitSquare n))) ^ (2 : ℝ) =
            2 * (B * Lfun (a * infDist x (unitSquare n))) ^ (2 : ℝ) := by
          rw [Real.rpow_two, Real.rpow_two, mul_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
        rw [e3, e4, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end ColBounds

/-! ### The pieces of a column -/

/-- The piece `f_m = χ_m U` of a column on the annulus of radius `m` about `x`. -/
def pieceFn (x : Plane) (U : Plane → ℂ) (m : ℕ) (y : Plane) : ℂ := piece x m y • U y

/-- The annulus `m − 1/2 ≤ |y − x| ≤ m + 1` carrying the piece of radius `m`. -/
abbrev ann (x : Plane) (m : ℕ) : Set Plane := annulus x ((m : ℝ) - 1 / 2) ((m : ℝ) + 1)

theorem pieceFn_eq_zero {x : Plane} {U : Plane → ℂ} {m : ℕ} {y : Plane} (hy : y ∉ ann x m) :
    pieceFn x U m y = 0 := by
  rw [pieceFn, piece_eq_zero_of_notMem hy, zero_smul]

theorem norm_pieceFn_le (x : Plane) (U : Plane → ℂ) (m : ℕ) (y : Plane) :
    ‖pieceFn x U m y‖ ≤ ‖U y‖ := by
  rw [pieceFn, norm_smul, Real.norm_of_nonneg (piece_nonneg x m y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (piece_le_one x m y)

theorem lipschitz_pieceFn {x : Plane} {U : Plane → ℂ} {K : ℝ≥0} (hU : LipschitzWith K U)
    {M : ℝ} (hM : ∀ y, ‖U y‖ ≤ M) (m : ℕ) : ∃ K', LipschitzWith K' (pieceFn x U m) := by
  have h := lipschitzWith_mul_of_bdd (lipschitzWith_ofReal (lipschitzWith_piece x m)) hU
    (Mf := 1) (fun y => by
      rw [Complex.norm_real, Real.norm_of_nonneg (piece_nonneg x m y)]
      exact piece_le_one x m y) hM
  have e : pieceFn x U m = fun y => (piece x m y : ℂ) * U y := by
    funext y
    rw [pieceFn, Complex.real_smul]
  exact ⟨_, e ▸ h⟩

theorem hasCompactSupport_pieceFn (x : Plane) (U : Plane → ℂ) (m : ℕ) :
    HasCompactSupport (pieceFn x U m) :=
  (hasCompactSupport_piece x m).smul_right

theorem tsupport_pieceFn (x : Plane) (U : Plane → ℂ) (m : ℕ) :
    tsupport (pieceFn x U m) ⊆ ann x m :=
  tsupport_subset_annulus fun _ hy => pieceFn_eq_zero hy

/-- Almost everywhere `|∇f_m| ≤ 4|U| + |∇U|` on the annulus, and `∇f_m = 0` off it. -/
theorem ae_norm_fderiv_pieceFn_le {x : Plane} {U : Plane → ℂ} {K : ℝ≥0}
    (hU : LipschitzWith K U) (m : ℕ) :
    ∀ᵐ y, ‖fderiv ℝ (pieceFn x U m) y‖ ≤
      (ann x m).indicator (fun y => 4 * ‖U y‖ + ‖fderiv ℝ U y‖) y := by
  filter_upwards [hU.ae_differentiableAt (μ := volume),
    (lipschitzWith_piece x m).ae_differentiableAt (μ := volume)] with y hUy hχy
  by_cases hy : y ∈ ann x m
  · rw [indicator_of_mem hy]
    refine (norm_fderiv_smul_le hχy hUy).trans ?_
    have h1 : |piece x m y| ≤ 1 := by
      rw [abs_of_nonneg (piece_nonneg x m y)]
      exact piece_le_one x m y
    have h2 : ‖fderiv ℝ (piece x m) y‖ ≤ 4 := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (lipschitzWith_piece x m)
      exact_mod_cast this
    nlinarith [norm_nonneg (fderiv ℝ U y), norm_nonneg (U y),
      norm_nonneg (fderiv ℝ (piece x m) y), abs_nonneg (piece x m y)]
  · rw [indicator_of_notMem hy,
      fderiv_eq_zero_of_notMem_tsupport fun h => hy (tsupport_pieceFn x U m h), norm_zero]

/-- **The cost of the competitor `f_m`**: `‖f_m‖² + ‖∂₁f_m‖² + ‖∂₂f_m‖² ≤
130 (2m + 5)² B² e^{−2a(m − 5/2)}`. -/
theorem cost₁_le {g a a' B : ℝ} {x : Plane} {U : Plane → ℂ} {P : Plane → ℝ}
    (hC : ColBounds g a a' B x U P) (hg : 0 < g) (m : ℕ) :
    (∫ y, ‖pieceFn x U m y‖ ^ 2) + ∑ j : Fin 2, ∫ y, ‖pd (pieceFn x U m) j y‖ ^ 2 ≤
      130 * ((2 * (m + 2) + 1) ^ 2 : ℕ) *
        (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2)))) ^ 2 := by
  obtain ⟨K, hK⟩ := hC.lip_U
  obtain ⟨K', hK'⟩ := lipschitz_pieceFn (x := x) hK hC.norm_U_le m
  have hc := hasCompactSupport_pieceFn x U m
  have hf2 := memLp_of_lipschitz hK' hc
  have hd2 := fun j => memLp_pd_of_lipschitz hK' hc j
  have hi0 : Integrable fun y => ‖pieceFn x U m y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).1 hf2
  have hi : ∀ j, Integrable fun y => ‖pd (pieceFn x U m) j y‖ ^ 2 := fun j =>
    (memLp_two_iff_integrable_sq_norm (hd2 j).aestronglyMeasurable).1 (hd2 j)
  set F : Plane → ℝ := fun y => ‖pieceFn x U m y‖ ^ 2 + ∑ j : Fin 2, ‖pd (pieceFn x U m) j y‖ ^ 2
  have hFi : Integrable F := hi0.add (integrable_finsetSum _ fun j _ => hi j)
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have eF : (∫ y, ‖pieceFn x U m y‖ ^ 2) + ∑ j : Fin 2, ∫ y, ‖pd (pieceFn x U m) j y‖ ^ 2 =
      ∫ y, F y := by
    rw [integral_add hi0 (integrable_finsetSum _ fun j _ => hi j),
      integral_finsetSum _ fun j _ => hi j]
  have hpt : ∀ᵐ y, ENNReal.ofReal (F y) ≤
      65 * (ann x m).indicator (fun y => ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2)) y := by
    filter_upwards [ae_norm_fderiv_pieceFn_le (x := x) hK m] with y hy
    by_cases hya : y ∈ ann x m
    · rw [indicator_of_mem hya] at hy ⊢
      rw [show (65 : ℝ≥0∞) * ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2) =
          ENNReal.ofReal (65 * (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2)) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := norm_pd_sq_sum_le (pieceFn x U m) y
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_pieceFn_le x U m y) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      simp only [F]
      nlinarith [norm_nonneg (U y), norm_nonneg (fderiv ℝ U y)]
    · rw [indicator_of_notMem hya, mul_zero]
      have h0 : pieceFn x U m y = 0 := pieceFn_eq_zero hya
      have h1 : fderiv ℝ (pieceFn x U m) y = 0 :=
        fderiv_eq_zero_of_notMem_tsupport fun h => hya (tsupport_pieceFn x U m h)
      simp [F, h0, pd, h1]
  have hsq := ColBounds.U_sq_two hC hg
  have hann := lintegral_annulus_le (G := fun y => ENNReal.ofReal (‖U y‖ ^ 2 + ‖fderiv ℝ U y‖ ^ 2))
    hC.rate_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC.B_pos.le) two_pos hsq
    ((m : ℝ) - 1 / 2) m
  have hlin : ∫⁻ y, ENNReal.ofReal (F y) ≤ 65 * (((2 * (m + 2) + 1) ^ 2 : ℕ) *
      ENNReal.ofReal ((Real.sqrt 2 * B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2)))) ^ (2 : ℝ))) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_indicator (measurableSet_annulus _ _ _)]
    gcongr
  rw [eF, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFi.1]
  refine (ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hlin).trans (le_of_eq ?_)
  have hE : 0 ≤ Real.sqrt 2 * B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC.B_pos.le) (Real.exp_pos _).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hE _),
    ENNReal.toReal_natCast, Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num
  ring

end LTSmallExp.Comparison.CubesBq
