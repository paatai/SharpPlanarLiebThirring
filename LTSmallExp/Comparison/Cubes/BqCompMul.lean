import LTSmallExp.Comparison.Cubes.BqPiece

/-!
# The multiplier of the second competitor of a piece

(paper, lines 1410–1414.) For a pole field `P ≥ 2ε` on the annulus `ann x m`, the multiplier
`F = (χ_m / max(P, ε)) U` (`compMul`) of the second competitor `w = F φ` of the piece `f_m = χ_m U`:
* vanishes off the annulus, is Lipschitz of compact support, and `|F| ≤ (2ε)⁻¹ M` if `|U| ≤ M`
  on the annulus;
* `f_m − F φ = F (P − φ)` for every real function `φ`;
* almost everywhere `|∇F| ≤ 1_{ann} ((2ε)⁻¹ (|∇U| + 4|U|) + (2ε)^{−2} |U| |∇P|)`;
* under the column bounds, `∫ |∇F|^{2+g} ≤ (2m + 5)² 2^{2+g} (c₁^{2+g} + c₂^{2+g})` with
  `c₁ = 5 (2ε)⁻¹ B e^{−a(m − 5/2)}` and `c₂ = (2ε)^{−2} B e^{−a(m − 1/2)} B e^{−a'(m − 5/2)}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

/-- The multiplier `F = (χ_m / max(P, ε)) U` of the second competitor of the piece `f_m`. -/
def compMul (x : Plane) (m : ℕ) (P : Plane → ℝ) (ε : ℝ) (U : Plane → ℂ) (y : Plane) : ℂ :=
  ((piece x m y * (max (P y) ε)⁻¹ : ℝ) : ℂ) * U y

variable {x : Plane} {m : ℕ} {P : Plane → ℝ} {ε : ℝ} {U : Plane → ℂ}

theorem compMul_eq_zero {y : Plane} (hy : y ∉ ann x m) : compMul x m P ε U y = 0 := by
  rw [compMul, piece_eq_zero_of_notMem hy, zero_mul, Complex.ofReal_zero, zero_mul]

theorem tsupport_compMul : tsupport (compMul x m P ε U) ⊆ ann x m :=
  tsupport_subset_annulus fun _ hy => compMul_eq_zero hy

theorem hasCompactSupport_compMul : HasCompactSupport (compMul x m P ε U) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ((m : ℝ) + 1))
    fun y hy => by
      by_contra h
      exact hy (compMul_eq_zero fun hya => h (mem_closedBall.2 hya.2))

theorem norm_compMul_le (hε : 0 < ε) (hP : ∀ y ∈ ann x m, 2 * ε ≤ P y) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ y ∈ ann x m, ‖U y‖ ≤ M) (y : Plane) : ‖compMul x m P ε U y‖ ≤ (2 * ε)⁻¹ * M := by
  by_cases hy : y ∈ ann x m
  · have hmax : 2 * ε ≤ max (P y) ε := (hP y hy).trans (le_max_left _ _)
    rw [compMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (piece_nonneg x m y), abs_of_pos (inv_pos.2 (by linarith))]
    have h1 : piece x m y * (max (P y) ε)⁻¹ ≤ (2 * ε)⁻¹ :=
      (mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (piece_le_one x m y)).trans
        (inv_anti₀ (by linarith) hmax)
    exact mul_le_mul h1 (hU y hy) (norm_nonneg _) (by positivity)
  · rw [compMul_eq_zero hy, norm_zero]
    positivity

theorem lipschitz_compMul (hε : 0 < ε) {KP KU : ℝ≥0} (hPl : LipschitzWith KP P)
    (hUl : LipschitzWith KU U) {MU : ℝ} (hUb : ∀ y, ‖U y‖ ≤ MU) :
    ∃ K, LipschitzWith K (compMul x m P ε U) := by
  have hb1 : ∀ y, ‖((piece x m y : ℝ) : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (piece_nonneg x m y)]
    exact piece_le_one x m y
  have hb2 : ∀ y, ‖(((max (P y) ε)⁻¹ : ℝ) : ℂ)‖ ≤ ε⁻¹ := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hε.le.trans (le_max_right _ _)))]
    exact inv_anti₀ hε (le_max_right _ _)
  have h12 := lipschitzWith_mul_of_bdd (lipschitzWith_ofReal (lipschitzWith_piece x m))
    (lipschitzWith_ofReal (lipschitzWith_inv_max hPl hε)) hb1 hb2
  have hb12 : ∀ y, ‖((piece x m y : ℝ) : ℂ) * (((max (P y) ε)⁻¹ : ℝ) : ℂ)‖ ≤ 1 * ε⁻¹ :=
    fun y => by
      rw [norm_mul]
      exact mul_le_mul (hb1 y) (hb2 y) (norm_nonneg _) zero_le_one
  have h := lipschitzWith_mul_of_bdd h12 hUl hb12 hUb
  have e : compMul x m P ε U =
      fun y => ((piece x m y : ℝ) : ℂ) * (((max (P y) ε)⁻¹ : ℝ) : ℂ) * U y := by
    funext y
    rw [compMul, Complex.ofReal_mul]
  exact ⟨_, e ▸ h⟩

/-- **The identity `f_m − F φ = F (P − φ)`**: on the annulus `max(P, ε) = P`. -/
theorem pieceFn_sub_compMul_mul (hε : 0 < ε) (hP : ∀ y ∈ ann x m, 2 * ε ≤ P y)
    (φ : Plane → ℝ) (y : Plane) :
    pieceFn x U m y - compMul x m P ε U y * (φ y : ℂ) =
      compMul x m P ε U y * ((P y - φ y : ℝ) : ℂ) := by
  by_cases hy : y ∈ ann x m
  · have h2 := hP y hy
    have hP0 : (P y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [compMul, max_eq_left (by linarith : ε ≤ P y), pieceFn, Complex.real_smul]
    push_cast
    field_simp
  · rw [pieceFn_eq_zero hy, compMul_eq_zero hy]
    simp

/-- Almost everywhere `|∇F| ≤ (2ε)⁻¹ (|∇U| + 4|U|) + (2ε)^{−2} |U| |∇P|` on the annulus, and
`∇F = 0` off it. -/
theorem ae_norm_fderiv_compMul_le {KP KU : ℝ≥0} (hPl : LipschitzWith KP P)
    (hUl : LipschitzWith KU U) (hε : 0 < ε) (hP : ∀ y ∈ ann x m, 2 * ε ≤ P y) :
    ∀ᵐ y, ‖fderiv ℝ (compMul x m P ε U) y‖ ≤ (ann x m).indicator (fun y =>
      (2 * ε)⁻¹ * (‖fderiv ℝ U y‖ + 4 * ‖U y‖) + ((2 * ε) ^ 2)⁻¹ * ‖U y‖ * ‖fderiv ℝ P y‖) y := by
  filter_upwards [hUl.ae_differentiableAt (μ := volume), hPl.ae_differentiableAt (μ := volume),
    (lipschitzWith_piece x m).ae_differentiableAt (μ := volume)] with y hUy hPy hχy
  by_cases hy : y ∈ ann x m
  · rw [indicator_of_mem hy]
    have h2 := hP y hy
    have hPpos : 0 < P y := by linarith
    have hev : ∀ᶠ y' in 𝓝 y, ε < P y' :=
      (hPl.continuous.tendsto y).eventually (lt_mem_nhds (by linarith))
    set ψ : Plane → ℝ := fun y' => piece x m y' * (P y')⁻¹ with hψ
    have hF : compMul x m P ε U =ᶠ[𝓝 y] fun y' => ψ y' • U y' := by
      filter_upwards [hev] with y' hy'
      rw [compMul, max_eq_left hy'.le, Complex.real_smul]
    rw [hF.fderiv_eq]
    have hinv : HasFDerivAt (fun y' => (P y')⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(P y ^ 2)⁻¹)).comp (fderiv ℝ P y)) y :=
      (hasFDerivAt_inv hPpos.ne').comp y hPy.hasFDerivAt
    have hψd : DifferentiableAt ℝ ψ y := hχy.mul hinv.differentiableAt
    refine (norm_fderiv_smul_le hψd hUy).trans ?_
    have hχ1 : |piece x m y| ≤ 1 := by
      rw [abs_of_nonneg (piece_nonneg x m y)]
      exact piece_le_one x m y
    have hχ4 : ‖fderiv ℝ (piece x m) y‖ ≤ 4 := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (lipschitzWith_piece x m)
      exact_mod_cast this
    have hPi : (P y)⁻¹ ≤ (2 * ε)⁻¹ := inv_anti₀ (by linarith) h2
    have hPi2 : (P y ^ 2)⁻¹ ≤ ((2 * ε) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h2 2)
    have hψ1 : |ψ y| ≤ (2 * ε)⁻¹ := by
      rw [hψ, abs_mul, abs_inv, abs_of_pos hPpos]
      exact (mul_le_of_le_one_left (inv_nonneg.2 hPpos.le) hχ1).trans hPi
    have hψ2 : ‖fderiv ℝ ψ y‖ ≤ ((2 * ε) ^ 2)⁻¹ * ‖fderiv ℝ P y‖ + (2 * ε)⁻¹ * 4 := by
      rw [hψ, fderiv_fun_mul hχy hinv.differentiableAt, hinv.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hPpos]
      refine add_le_add ?_ (mul_le_mul hPi hχ4 (norm_nonneg _) (by positivity))
      refine (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.2 (by positivity))]
      exact mul_le_mul_of_nonneg_right hPi2 (norm_nonneg _)
    have hU0 := norm_nonneg (U y)
    have hdU0 := norm_nonneg (fderiv ℝ U y)
    have hdP0 := norm_nonneg (fderiv ℝ P y)
    have hdψ0 := norm_nonneg (fderiv ℝ ψ y)
    calc |ψ y| * ‖fderiv ℝ U y‖ + ‖fderiv ℝ ψ y‖ * ‖U y‖
        ≤ (2 * ε)⁻¹ * ‖fderiv ℝ U y‖ +
            (((2 * ε) ^ 2)⁻¹ * ‖fderiv ℝ P y‖ + (2 * ε)⁻¹ * 4) * ‖U y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hψ1 hdU0) (mul_le_mul_of_nonneg_right hψ2 hU0)
      _ = (2 * ε)⁻¹ * (‖fderiv ℝ U y‖ + 4 * ‖U y‖) +
            ((2 * ε) ^ 2)⁻¹ * ‖U y‖ * ‖fderiv ℝ P y‖ := by ring
  · rw [indicator_of_notMem hy,
      fderiv_eq_zero_of_notMem_tsupport fun h => hy (tsupport_compMul h), norm_zero]

theorem add_rpow_le_two_rpow {α β p : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 0 ≤ p) :
    (α + β) ^ p ≤ 2 ^ p * (α ^ p + β ^ p) := by
  have hmax : α + β ≤ 2 * max α β := by
    rcases le_total α β with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (α + β) ^ p ≤ (2 * max α β) ^ p := Real.rpow_le_rpow (add_nonneg hα hβ) hmax hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hα)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total α β with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg hα p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hβ p]

theorem rpow_two_div_le {T N c₁ c₂ p : ℝ} (hp : 2 ≤ p) (hT0 : 0 ≤ T) (hN : 1 ≤ N)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hT : T ≤ N * 2 ^ p * (c₁ ^ p + c₂ ^ p)) :
    T ^ (2 / p) ≤ 4 * N * (c₁ ^ 2 + c₂ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ 2 / p := by positivity
  have hq1 : 2 / p ≤ 1 := (div_le_one hp0).2 hp
  have hN0 : 0 ≤ N := by linarith
  have hS0 : 0 ≤ c₁ ^ p + c₂ ^ p := add_nonneg (Real.rpow_nonneg hc₁ _) (Real.rpow_nonneg hc₂ _)
  have e2 : ∀ c : ℝ, 0 ≤ c → (c ^ p) ^ (2 / p) = c ^ 2 := fun c hc => by
    rw [← Real.rpow_mul hc, show p * (2 / p) = 2 by field_simp, Real.rpow_two]
  have h1 : N ^ (2 / p) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN hq1
  have h2 : ((2 : ℝ) ^ p) ^ (2 / p) = 4 := by
    rw [e2 2 (by norm_num)]
    norm_num
  have h3 : (c₁ ^ p + c₂ ^ p) ^ (2 / p) ≤ c₁ ^ 2 + c₂ ^ 2 := by
    rw [← e2 c₁ hc₁, ← e2 c₂ hc₂]
    exact Real.rpow_add_le_add_rpow (Real.rpow_nonneg hc₁ _) (Real.rpow_nonneg hc₂ _) hq0 hq1
  calc T ^ (2 / p) ≤ (N * 2 ^ p * (c₁ ^ p + c₂ ^ p)) ^ (2 / p) := Real.rpow_le_rpow hT0 hT hq0
    _ = N ^ (2 / p) * ((2 : ℝ) ^ p) ^ (2 / p) * (c₁ ^ p + c₂ ^ p) ^ (2 / p) := by
        rw [Real.mul_rpow (by positivity) hS0, Real.mul_rpow hN0 (by positivity)]
    _ ≤ N * 4 * (c₁ ^ 2 + c₂ ^ 2) := by
        rw [h2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) h3
          (Real.rpow_nonneg hS0 _) (by positivity)
    _ = 4 * N * (c₁ ^ 2 + c₂ ^ 2) := by ring

/-- **The `L^{2+g}` norm of `∇F`**: `∫ |∇F|^{2+g} ≤ (2m + 5)² 2^{2+g} (c₁^{2+g} + c₂^{2+g})`,
by the almost everywhere bound of `∇F`, `|U| ≤ B e^{−a(m − 1/2)}` on the annulus, and the
summation of the column bounds over unit squares. -/
theorem integral_norm_fderiv_compMul_rpow_le {g a a' B : ℝ} (hC : ColBounds g a a' B x U P)
    (hg : 0 < g) (hε : 0 < ε) (hP : ∀ y ∈ ann x m, 2 * ε ≤ P y) :
    ∫ y, ‖fderiv ℝ (compMul x m P ε U) y‖ ^ (2 + g) ≤
      ((2 * (m + 2) + 1) ^ 2 : ℕ) * 2 ^ (2 + g) *
        ((5 * (2 * ε)⁻¹ * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))))) ^ (2 + g) +
          (((2 * ε) ^ 2)⁻¹ * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2)))) *
            (B * Real.exp (-(a' * ((m : ℝ) - 1 / 2 - 2))))) ^ (2 + g)) := by
  have hp : 0 < 2 + g := by linarith
  obtain ⟨KU, hKU⟩ := hC.lip_U
  obtain ⟨KP, hKP⟩ := hC.lip_P
  set D := (2 * ε)⁻¹ with hD
  set D2 := ((2 * ε) ^ 2)⁻¹ with hD2
  set um := B * Real.exp (-(a * ((m : ℝ) - 1 / 2))) with hum
  set X₁ := (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2)))) ^ (2 + g) with hX₁
  set X₂ := (B * Real.exp (-(a' * ((m : ℝ) - 1 / 2 - 2)))) ^ (2 + g) with hX₂
  have hD0 : 0 ≤ D := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  have hum0 : 0 ≤ um := mul_nonneg hC.B_pos.le (Real.exp_pos _).le
  have hUm : ∀ y ∈ ann x m, ‖U y‖ ≤ um := fun y hy => hC.norm_U_le_exp hy.1
  have hpt : ∀ᵐ y, ENNReal.ofReal (‖fderiv ℝ (compMul x m P ε U) y‖ ^ (2 + g)) ≤
      (ann x m).indicator (fun y =>
        ENNReal.ofReal (2 ^ (2 + g) * (5 * D) ^ (2 + g)) *
            ENNReal.ofReal (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) +
          ENNReal.ofReal (2 ^ (2 + g) * (D2 * um) ^ (2 + g)) *
            ENNReal.ofReal (‖fderiv ℝ P y‖ ^ (2 + g))) y := by
    filter_upwards [ae_norm_fderiv_compMul_le hKP hKU hε hP] with y hy
    by_cases hya : y ∈ ann x m
    · rw [indicator_of_mem hya] at hy ⊢
      have hU0 := norm_nonneg (U y)
      have hdU0 := norm_nonneg (fderiv ℝ U y)
      have hdP0 := norm_nonneg (fderiv ℝ P y)
      have hα0 : 0 ≤ D * (‖fderiv ℝ U y‖ + 4 * ‖U y‖) := by positivity
      have hβ0 : 0 ≤ D2 * um * ‖fderiv ℝ P y‖ := by positivity
      have h1 : ‖fderiv ℝ (compMul x m P ε U) y‖ ≤
          D * (‖fderiv ℝ U y‖ + 4 * ‖U y‖) + D2 * um * ‖fderiv ℝ P y‖ :=
        hy.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hUm y hya) hD20) hdP0) _)
      have h2 : (D * (‖fderiv ℝ U y‖ + 4 * ‖U y‖)) ^ (2 + g) ≤
          (5 * D) ^ (2 + g) * (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) := by
        have hmax : D * (‖fderiv ℝ U y‖ + 4 * ‖U y‖) ≤ 5 * D * max ‖U y‖ ‖fderiv ℝ U y‖ := by
          have h₁ := le_max_left ‖U y‖ ‖fderiv ℝ U y‖
          have h₂ := le_max_right ‖U y‖ ‖fderiv ℝ U y‖
          nlinarith
        refine (Real.rpow_le_rpow hα0 hmax hp.le).trans ?_
        rw [Real.mul_rpow (by positivity) (le_max_of_le_left hU0)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖U y‖ ‖fderiv ℝ U y‖ with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg hU0 (2 + g)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hdU0 (2 + g)]
      have h3 : ‖fderiv ℝ (compMul x m P ε U) y‖ ^ (2 + g) ≤
          2 ^ (2 + g) * (5 * D) ^ (2 + g) * (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) +
            2 ^ (2 + g) * (D2 * um) ^ (2 + g) * ‖fderiv ℝ P y‖ ^ (2 + g) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) h1 hp.le).trans ?_
        refine (add_rpow_le_two_rpow hα0 hβ0 hp.le).trans ?_
        rw [Real.mul_rpow (by positivity) hdP0]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ (2 + g))
        linarith
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2 ^ (2 + g) * (5 * D) ^ (2 + g)) (by positivity),
        ENNReal.ofReal_mul (p := 2 ^ (2 + g) * (D2 * um) ^ (2 + g)) (by positivity)]
    · rw [indicator_of_notMem hya] at hy ⊢
      rw [le_antisymm hy (norm_nonneg _), Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
  have hG₁m : Measurable fun y => ENNReal.ofReal (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)) :=
    ENNReal.measurable_ofReal.comp ((hC.measurable_U.norm.pow_const _).add
      ((measurable_fderiv ℝ U).norm.pow_const _))
  have hG₂m : Measurable fun y => ENNReal.ofReal (‖fderiv ℝ P y‖ ^ (2 + g)) :=
    ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ P).norm.pow_const _)
  have hann₁ := lintegral_annulus_le
    (G := fun y => ENNReal.ofReal (‖U y‖ ^ (2 + g) + ‖fderiv ℝ U y‖ ^ (2 + g)))
    hC.rate_nonneg hC.B_pos.le hp hC.U_sq ((m : ℝ) - 1 / 2) m
  have hann₂ := lintegral_annulus_le (G := fun y => ENNReal.ofReal (‖fderiv ℝ P y‖ ^ (2 + g)))
    hC.rate'_nonneg hC.B_pos.le hp hC.P_sq ((m : ℝ) - 1 / 2) m
  have hlin : ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (compMul x m P ε U) y‖ ^ (2 + g)) ≤
      ENNReal.ofReal (2 ^ (2 + g) * (5 * D) ^ (2 + g)) *
          (((2 * (m + 2) + 1) ^ 2 : ℕ) * ENNReal.ofReal X₁) +
        ENNReal.ofReal (2 ^ (2 + g) * (D2 * um) ^ (2 + g)) *
          (((2 * (m + 2) + 1) ^ 2 : ℕ) * ENNReal.ofReal X₂) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_indicator (measurableSet_annulus _ _ _),
      lintegral_add_left (hG₁m.const_mul _), lintegral_const_mul _ hG₁m,
      lintegral_const_mul _ hG₂m]
    gcongr
  have hF0 : ∀ y, 0 ≤ ‖fderiv ℝ (compMul x m P ε U) y‖ ^ (2 + g) := fun y =>
    Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0)
    ((measurable_fderiv ℝ _).norm.pow_const _).aestronglyMeasurable]
  refine (ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hlin).trans (le_of_eq ?_)
  have hX₁0 : 0 ≤ X₁ := Real.rpow_nonneg (mul_nonneg hC.B_pos.le (Real.exp_pos _).le) _
  have hX₂0 : 0 ≤ X₂ := Real.rpow_nonneg (mul_nonneg hC.B_pos.le (Real.exp_pos _).le) _
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (2 + g) * (5 * D) ^ (2 + g) by positivity),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (2 + g) * (D2 * um) ^ (2 + g) by positivity),
    ENNReal.toReal_ofReal hX₁0, ENNReal.toReal_ofReal hX₂0, ENNReal.toReal_natCast,
    Real.mul_rpow (x := 5 * D) (by positivity) (mul_nonneg hC.B_pos.le (Real.exp_pos _).le),
    Real.mul_rpow (x := D2 * um) (by positivity) (mul_nonneg hC.B_pos.le (Real.exp_pos _).le),
    hX₁, hX₂]
  ring

/-! ### The constants of the second competitor -/

theorem exp_one_le_three : Real.exp 1 ≤ 3 :=
  calc Real.exp 1 = Real.exp (1 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (1 / (1 - 1 / 8)) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 8
    _ ≤ 3 := by norm_num

theorem exp_le_three_pow {t : ℝ} {n : ℕ} (ht : t ≤ n) : Real.exp t ≤ 3 ^ n :=
  calc Real.exp t ≤ Real.exp n := Real.exp_le_exp.2 ht
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three n

theorem exp_neg_mul_le {b r : ℝ} (m : ℕ) {n : ℕ} (h : b * ((m : ℝ) - r) ≤ n) :
    Real.exp (-(b * r)) ≤ 3 ^ n * Real.exp (-(b * m)) := by
  rw [show -(b * r) = b * ((m : ℝ) - r) + -(b * m) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_three_pow h) (Real.exp_pos _).le

/-- `(2ε_m)⁻¹ ≤ 27 B (m + 1) e^{a'm}` for `ε_m = L(a'(m + 1)) / (2B)`. -/
theorem inv_two_epsm_le {a' B : ℝ} (m : ℕ) (hB : 0 < B) (ha'0 : 0 ≤ a') (ha'2 : a' ≤ 11 / 10) :
    (2 * (Lfun (a' * ((m : ℝ) + 1)) / (2 * B)))⁻¹ ≤
      27 * B * ((m : ℝ) + 1) * Real.exp (a' * m) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set v := a' * ((m : ℝ) + 1) with hv
  have hv0 : 0 ≤ v := by positivity
  have hs : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have he : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
  have e : (2 * (Lfun v / (2 * B)))⁻¹ = B * Real.sqrt (1 + v) * Real.exp v := by
    rw [Lfun, Real.exp_neg]
    field_simp
  rw [e]
  have h1 : Real.sqrt (1 + v) ≤ 3 * ((m : ℝ) + 1) := by
    refine (Real.sqrt_le_sqrt (?_ : 1 + v ≤ (3 * ((m : ℝ) + 1)) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
    have : v ≤ 2 * ((m : ℝ) + 1) := by rw [hv]; nlinarith
    nlinarith
  have h2 : Real.exp v ≤ 9 * Real.exp (a' * m) := by
    rw [show v = a' + a' * m by rw [hv]; ring, Real.exp_add]
    have : Real.exp a' ≤ 3 ^ 2 := exp_le_three_pow (by push_cast; linarith)
    nlinarith [Real.exp_pos (a' * m)]
  calc B * Real.sqrt (1 + v) * Real.exp v ≤ B * (3 * ((m : ℝ) + 1)) * (9 * Real.exp (a' * m)) := by
        gcongr
    _ = 27 * B * ((m : ℝ) + 1) * Real.exp (a' * m) := by ring

/-- With `D ≤ 27 B (m + 1) e^{a'm}` and `E = e^{m/5}`: `D B e^{−a(m − 1/2)} ≤ 81 B² (m + 1) E`,
`5 D B e^{−a(m − 5/2)} ≤ 3645 B² (m + 1) E` and
`D² B e^{−a(m − 1/2)} B e^{−a'(m − 5/2)} ≤ 59049 B⁴ (m + 1)² E`. -/
theorem competitor_consts {a a' B D : ℝ} (m : ℕ) (hB : 0 < B) (ha1 : 9 / 10 ≤ a)
    (ha2 : a ≤ 11 / 10) (ha'2 : a' ≤ 11 / 10) (hD0 : 0 ≤ D)
    (hD : D ≤ 27 * B * ((m : ℝ) + 1) * Real.exp (a' * m)) :
    D * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2)))) ≤
        81 * B ^ 2 * ((m : ℝ) + 1) * Real.exp ((m : ℝ) / 5) ∧
      5 * D * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2)))) ≤
        3645 * B ^ 2 * ((m : ℝ) + 1) * Real.exp ((m : ℝ) / 5) ∧
      D ^ 2 * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2)))) *
          (B * Real.exp (-(a' * ((m : ℝ) - 1 / 2 - 2)))) ≤
        59049 * B ^ 4 * ((m : ℝ) + 1) ^ 2 * Real.exp ((m : ℝ) / 5) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hEa := Real.exp_pos (-(a * m))
  have hEa' := Real.exp_pos (a' * m)
  have hEE : Real.exp (a' * m) * Real.exp (-(a * m)) ≤ Real.exp ((m : ℝ) / 5) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hE1 : Real.exp (a' * m) * Real.exp (-(a' * m)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu : Real.exp (-(a * ((m : ℝ) - 1 / 2))) ≤ 3 * Real.exp (-(a * m)) := by
    simpa using exp_neg_mul_le (b := a) m (n := 1) (by push_cast; linarith)
  have hc : Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))) ≤ 27 * Real.exp (-(a * m)) := by
    have := exp_neg_mul_le (b := a) (r := (m : ℝ) - 1 / 2 - 2) m (n := 3)
      (by push_cast; linarith)
    norm_num at this
    exact this
  have hc' : Real.exp (-(a' * ((m : ℝ) - 1 / 2 - 2))) ≤ 27 * Real.exp (-(a' * m)) := by
    have := exp_neg_mul_le (b := a') (r := (m : ℝ) - 1 / 2 - 2) m (n := 3)
      (by push_cast; linarith)
    norm_num at this
    exact this
  have hY : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hBE := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ B ^ 2) hY) hEa'.le
  refine ⟨?_, ?_, ?_⟩
  · calc D * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2))))
        ≤ (27 * B * ((m : ℝ) + 1) * Real.exp (a' * m)) * (B * (3 * Real.exp (-(a * m)))) := by
          gcongr
      _ = 81 * (B ^ 2 * ((m : ℝ) + 1)) * (Real.exp (a' * m) * Real.exp (-(a * m))) := by ring
      _ ≤ 81 * (B ^ 2 * ((m : ℝ) + 1)) * Real.exp ((m : ℝ) / 5) := by gcongr
      _ = 81 * B ^ 2 * ((m : ℝ) + 1) * Real.exp ((m : ℝ) / 5) := by ring
  · calc 5 * D * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))))
        ≤ 5 * (27 * B * ((m : ℝ) + 1) * Real.exp (a' * m)) * (B * (27 * Real.exp (-(a * m)))) := by
          gcongr
      _ = 3645 * (B ^ 2 * ((m : ℝ) + 1)) * (Real.exp (a' * m) * Real.exp (-(a * m))) := by ring
      _ ≤ 3645 * (B ^ 2 * ((m : ℝ) + 1)) * Real.exp ((m : ℝ) / 5) := by gcongr
      _ = 3645 * B ^ 2 * ((m : ℝ) + 1) * Real.exp ((m : ℝ) / 5) := by ring
  · calc D ^ 2 * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2)))) *
          (B * Real.exp (-(a' * ((m : ℝ) - 1 / 2 - 2))))
        ≤ (27 * B * ((m : ℝ) + 1) * Real.exp (a' * m)) ^ 2 * (B * (3 * Real.exp (-(a * m)))) *
            (B * (27 * Real.exp (-(a' * m)))) := by
          gcongr
      _ = 59049 * (B ^ 4 * ((m : ℝ) + 1) ^ 2) *
            ((Real.exp (a' * m) * Real.exp (-(a' * m))) *
              (Real.exp (a' * m) * Real.exp (-(a * m)))) := by ring
      _ ≤ 59049 * (B ^ 4 * ((m : ℝ) + 1) ^ 2) * Real.exp ((m : ℝ) / 5) := by
          rw [hE1, one_mul]
          gcongr
      _ = 59049 * B ^ 4 * ((m : ℝ) + 1) ^ 2 * Real.exp ((m : ℝ) / 5) := by ring

/-- The final combination of the constants: with the bounds of `competitor_consts`,
`(2m + 5)² ≤ 25 (m + 1)²`, `T ≤ 4 (2m + 5)² (c₁² + c₂²)`, `B ≥ 1` and `G ≥ 1`,
`4 S² + A G T ≤ (26244 + 4·10¹¹ A) B⁸ G (m + 1)⁶ E²`. -/
theorem competitor_final {S T c₁ c₂ N A B Y Z G : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hY : 1 ≤ Y)
    (hG : 1 ≤ G) (hS0 : 0 ≤ S) (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 ≤ c₂)
    (hS : S ≤ 81 * B ^ 2 * Y * Z) (hc₁ : c₁ ≤ 3645 * B ^ 2 * Y * Z)
    (hc₂ : c₂ ≤ 59049 * B ^ 4 * Y ^ 2 * Z) (hN : N ≤ 25 * Y ^ 2)
    (hT : T ≤ 4 * N * (c₁ ^ 2 + c₂ ^ 2)) :
    4 * S ^ 2 + A * G * T ≤ (26244 + 4 * 10 ^ 11 * A) * B ^ 8 * G * Y ^ 6 * Z ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hB48 : B ^ 4 ≤ B ^ 8 := pow_le_pow_right₀ hB (by norm_num)
  have hY26 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ hY (by norm_num)
  have hY46 : Y ^ 4 ≤ Y ^ 6 := pow_le_pow_right₀ hY (by norm_num)
  have hW : 0 ≤ B ^ 8 * Y ^ 6 * Z ^ 2 := by positivity
  have h1 : 4 * S ^ 2 ≤ 26244 * B ^ 8 * G * Y ^ 6 * Z ^ 2 :=
    calc 4 * S ^ 2 ≤ 4 * (81 * B ^ 2 * Y * Z) ^ 2 := by gcongr
      _ = 26244 * (B ^ 4 * Y ^ 2 * Z ^ 2) := by ring
      _ ≤ 26244 * (B ^ 8 * Y ^ 6 * Z ^ 2) := by gcongr
      _ ≤ 26244 * B ^ 8 * G * Y ^ 6 * Z ^ 2 := by nlinarith
  have h2 : T ≤ 4 * 10 ^ 11 * (B ^ 8 * Y ^ 6 * Z ^ 2) :=
    calc T ≤ 4 * N * (c₁ ^ 2 + c₂ ^ 2) := hT
      _ ≤ 4 * (25 * Y ^ 2) * ((3645 * B ^ 2 * Y * Z) ^ 2 + (59049 * B ^ 4 * Y ^ 2 * Z) ^ 2) := by
          gcongr
      _ = 100 * (3645 ^ 2 * (B ^ 4 * Y ^ 4 * Z ^ 2) + 59049 ^ 2 * (B ^ 8 * Y ^ 6 * Z ^ 2)) := by
          ring
      _ ≤ 100 * (3645 ^ 2 * (B ^ 8 * Y ^ 6 * Z ^ 2) + 59049 ^ 2 * (B ^ 8 * Y ^ 6 * Z ^ 2)) := by
          gcongr
      _ ≤ 4 * 10 ^ 11 * (B ^ 8 * Y ^ 6 * Z ^ 2) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ A * G)
  nlinarith

/-- The cost of the competitor: `I₁ ≤ Q M`, `I₃ ≤ S² R`, `S² ≤ Q ≤ K` and `M + R ≤ e` give
`I₁ + I₃ ≤ K e`. -/
theorem cost_combine {I₁ I₃ Q S M R e K : ℝ} (h1 : I₁ ≤ Q * M) (h3 : I₃ ≤ S ^ 2 * R)
    (hSQ : S ^ 2 ≤ Q) (hR0 : 0 ≤ R) (hE : M + R ≤ e) (hQK : Q ≤ K) (he : 0 ≤ e) :
    I₁ + I₃ ≤ K * e := by
  have hQ0 : 0 ≤ Q := (sq_nonneg S).trans hSQ
  calc I₁ + I₃ ≤ Q * M + Q * R := add_le_add h1 (h3.trans (mul_le_mul_of_nonneg_right hSQ hR0))
    _ = Q * (M + R) := by ring
    _ ≤ Q * e := mul_le_mul_of_nonneg_left hE hQ0
    _ ≤ K * e := mul_le_mul_of_nonneg_right hQK he

end LTSmallExp.Comparison.CubesBq
