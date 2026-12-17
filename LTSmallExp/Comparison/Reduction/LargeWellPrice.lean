import LTSmallExp.Comparison.Elementary
import LTSmallExp.Disks.GroundState
import LTSmallExp.Disks.Count
import LTFixedRank.Scalar.UpperBound
import LTFixedRank.Scalar.LowerBound

/-!
# The price of a well without its large part (paper, lines 1758–1764)

* `integral_mul_freeKernel_sq_le`: `∫ Z G₁(x - ·)² ≤ ‖Z‖_p ‖G₁‖_{2Q}²` (Hölder).
* `price_indicator_compl_ge_of_pole_one`: if `k₁(Z) = 1` and `∫ Z G₁(x - ·)² ≤ M` for every `x`,
  then `𝒫(Z 1_{Eᶜ}) ≥ 1 - 2pM ∫_E Z`. Let `φ = B_Z(1) φ`, `‖φ‖ = 1`
  (`exists_fixed_bsMul_one`), `a = 1_E φ` and `b = 1_{Eᶜ} φ`. As `B_Z(1)` is positive,
  `⟪B_Z(1) b, b⟫ ≥ ‖φ‖² - 2⟪φ, a⟫ = 1 - 2‖a‖²`, while
  `⟪B_Z(1) b, b⟫ = ⟪B_{Z 1_{Eᶜ}}(1) b, b⟫ ≤ ‖B_{Z 1_{Eᶜ}}(1)‖ ≤ 𝒫(Z 1_{Eᶜ})^{1/p}`. Writing
  `φ = √Z u` with `u = G₁(√Z φ)`, Cauchy–Schwarz gives `u² ≤ M`, so `‖a‖² = ∫_E Z u² ≤ M ∫_E Z`.
  Finally `(1 - 2s)^p ≥ 1 - 2ps` (Bernoulli).
* `price_indicator_compl_ge`: for `0 < g ≤ 1`, an admissible integrable `Y` of pole `k₁(Y) > 0`
  with `𝒫(Y) ≤ 2 k₁(Y)^r` has `𝒫(Y 1_{Eᶜ}) ≥ k₁(Y)^r (1 - C g⁻¹ ∫_E Y)`. In units of the pole,
  `‖Z‖_p ≤ 3 A g` by `𝒫(Z) ≤ 2` and `L₁ ≥ c_L/g`, and `‖G₁‖_{2Q} ≤ 4 C_N/g`.
* `setIntegral_mul_rpow_le`: for `0 ≤ Y ≤ V` and `C₁ ≥ 4C/c_L`,
  `L₁ ∫_{V^g > C₁ p^r} Y V^g ≤ 2 (𝒫(Y) - p^r + L₁ ∫ Y (V^g - Y^g))`, `p = k₁(Y)`. On
  `E = {2Y^g > C₁ p^r}`, `Y V^g = Y^p + Y (V^g - Y^g)`; elsewhere on `{V^g > C₁ p^r}`,
  `Y^p ≤ Y (V^g - Y^g)`. If `𝒫(Y) ≥ 2p^r` then `L₁ ∫_E Y^p ≤ 𝒫(Y) ≤ 2(𝒫(Y) - p^r)`; otherwise
  `𝒫(Y) = L₁ ∫_E Y^p + 𝒫(Y 1_{Eᶜ})` and `C₁ p^r ∫_E Y ≤ 2 ∫_E Y^p` give
  `L₁ ∫_E Y^p ≤ 𝒫(Y) - p^r + ½ L₁ ∫_E Y^p`.
* `Config.admissible_Y_of_template`: under the template bounds the wells are admissible, and
  `Config.largeWell_le` is `setIntegral_mul_rpow_le` for the wells `Y_j ≤ V`.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 L2 bsMul freeKernel normG1 rescale)
open LTFixedRank.Exps (r)

namespace LargeWell

/-- `I^{1/p} ≤ 3 A g` for `0 ≤ I ≤ A g`, `A ≥ 1`, `0 < g ≤ 1`, since `(1/g)^g ≤ e`. -/
theorem rpow_one_div_p_le {g A I : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hA : 1 ≤ A) (hI0 : 0 ≤ I)
    (hI : I ≤ A * g) : I ^ (1 / LTFixedRank.Exps.p g) ≤ 3 * (A * g) := by
  have hp : 0 < LTFixedRank.Exps.p g := LTFixedRank.Exps.p_pos hg
  have hx : 0 < A * g := mul_pos (by linarith) hg
  have h1 : I ^ (1 / LTFixedRank.Exps.p g) ≤ (A * g) ^ (1 / LTFixedRank.Exps.p g) :=
    Real.rpow_le_rpow hI0 hI (div_nonneg zero_le_one hp.le)
  have e : (A * g) ^ (1 / LTFixedRank.Exps.p g) =
      (A * g) * (A * g) ^ (1 / LTFixedRank.Exps.p g - 1) := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  have hexp : 1 / LTFixedRank.Exps.p g - 1 = -(g / (1 + g)) := by
    simp only [LTFixedRank.Exps.p]
    field_simp
    ring
  have hgg : 0 ≤ g / (1 + g) := div_nonneg hg.le (by linarith)
  have h2 : (A * g) ^ (1 / LTFixedRank.Exps.p g - 1) ≤ 3 := by
    rw [hexp]
    rcases le_or_gt 1 (A * g) with h | h
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (by norm_num)
    · rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
      have hgx : (A * g)⁻¹ ≤ g⁻¹ := (inv_le_inv₀ hx hg).2 (le_mul_of_one_le_left hg.le hA)
      have hg1' : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg1
      have hlog : Real.log g⁻¹ * g ≤ 1 := by
        have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hg)
        have h4 : (g⁻¹ - 1) * g = 1 - g := by field_simp
        nlinarith
      calc ((A * g)⁻¹) ^ (g / (1 + g)) ≤ g⁻¹ ^ (g / (1 + g)) :=
            Real.rpow_le_rpow (inv_pos.2 hx).le hgx hgg
        _ ≤ g⁻¹ ^ g := Real.rpow_le_rpow_of_exponent_le hg1' (div_le_self hg.le (by linarith))
        _ = Real.exp (Real.log g⁻¹ * g) := Real.rpow_def_of_pos (inv_pos.2 hg) _
        _ ≤ Real.exp 1 := Real.exp_le_exp.2 hlog
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  calc I ^ (1 / LTFixedRank.Exps.p g) ≤ (A * g) ^ (1 / LTFixedRank.Exps.p g) := h1
    _ = (A * g) * (A * g) ^ (1 / LTFixedRank.Exps.p g - 1) := e
    _ ≤ (A * g) * 3 := mul_le_mul_of_nonneg_left h2 hx.le
    _ = 3 * (A * g) := by ring

/-- **Hölder's inequality** for the squared kernel: `∫ Z G₁(x - ·)² ≤ ‖Z‖_p ‖G₁‖_{2Q}²`. -/
theorem integral_mul_freeKernel_sq_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z)
    (x : Plane) :
    ∫ y, Z y * freeKernel 1 (x - y) ^ 2 ≤
      (∫ y, Z y ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
        normG1 (2 * LTFixedRank.Exps.Q g) ^ 2 := by
  have hQ1 := LTFixedRank.Exps.one_lt_Q hg
  have hQ0 : 0 < LTFixedRank.Exps.Q g := by linarith
  have hs : 1 ≤ 2 * LTFixedRank.Exps.Q g := by linarith
  have hGm : Measurable fun y : Plane => freeKernel 1 (x - y) :=
    (LTFixedRank.measurable_freeKernel 1).comp (measurable_const.sub measurable_id)
  have hpow : ∀ y : Plane, (freeKernel 1 (x - y) ^ 2) ^ LTFixedRank.Exps.Q g =
      freeKernel 1 (x - y) ^ (2 * LTFixedRank.Exps.Q g) := by
    intro y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (LTFixedRank.freeKernel_nonneg _ _)]
    norm_num
  have hGi : Integrable fun y => freeKernel 1 (x - y) ^ (2 * LTFixedRank.Exps.Q g) :=
    (LTFixedRank.integrable_freeKernel_rpow one_pos hs).comp_sub_left x
  have hG2 : MemLp (fun y => freeKernel 1 (x - y) ^ 2)
      (ENNReal.ofReal (LTFixedRank.Exps.Q g)) := by
    refine (integrable_norm_rpow_iff (hGm.pow_const 2).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hQ0).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hQ0.le]
    refine hGi.congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [Real.norm_of_nonneg (sq_nonneg _), hpow]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (LTFixedRank.Exps.holderConjugate hg)
    (Eventually.of_forall hZ.nonneg)
    (Eventually.of_forall fun y => sq_nonneg (freeKernel 1 (x - y))) hZ.memLp hG2
  have e1 : ∫ y, (freeKernel 1 (x - y) ^ 2) ^ LTFixedRank.Exps.Q g =
      ∫ y, freeKernel 1 y ^ (2 * LTFixedRank.Exps.Q g) := by
    simp_rw [hpow]
    exact integral_sub_left_eq_self (fun y => freeKernel 1 y ^ (2 * LTFixedRank.Exps.Q g))
      volume x
  have e2 : (∫ y, freeKernel 1 y ^ (2 * LTFixedRank.Exps.Q g)) ^ (1 / LTFixedRank.Exps.Q g) =
      normG1 (2 * LTFixedRank.Exps.Q g) ^ 2 := by
    rw [normG1, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun y =>
      Real.rpow_nonneg (LTFixedRank.freeKernel_nonneg _ _) _)]
    congr 1
    field_simp
    norm_num
  rw [e1, e2] at h
  exact h

/-- **Cauchy–Schwarz**: `(G₁(√Z φ)(x))² ≤ (∫ Z G₁(x - ·)²) ‖φ‖²`. -/
theorem sq_integral_freeKernel_mul_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z)
    (φ : L2) (x : Plane) :
    (∫ y, freeKernel 1 (x - y) * (√(Z y) * φ y)) ^ 2 ≤
      (∫ y, Z y * freeKernel 1 (x - y) ^ 2) * ‖φ‖ ^ 2 := by
  have hm := LTFixedRank.ResolventKernel.memLp_sqrtWG hg hZ.memLp hZ.measurable hZ.nonneg
    one_pos x
  have hf := hm.coeFn_toLp
  have e1 : ⟪hm.toLp _, φ⟫_ℝ = ∫ y, freeKernel 1 (x - y) * (√(Z y) * φ y) := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    rw [hy]
    ring
  have e2 : ‖hm.toLp _‖ ^ 2 = ∫ y, Z y * freeKernel 1 (x - y) ^ 2 := by
    rw [Sources.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    rw [hy, mul_pow, Real.sq_sqrt (hZ.nonneg y)]
  rw [← e1, ← e2, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- **Removing a set from a potential of pole one**: if `k₁(Z) = 1` and `∫ Z G₁(x - ·)² ≤ M` for
every `x`, then `𝒫(Z 1_{Eᶜ}) ≥ 1 - 2pM ∫_E Z`. -/
theorem price_indicator_compl_ge_of_pole_one {g M : ℝ} (hg : 0 < g) {Z : Plane → ℝ}
    (hZ : Admissible g Z) (hZ1 : pole Z = 1) (hZi : Integrable Z)
    (hM : ∀ x, ∫ y, Z y * freeKernel 1 (x - y) ^ 2 ≤ M) {E : Set Plane} (hE : MeasurableSet E) :
    1 - 2 * LTFixedRank.Exps.p g * M * massOn Z E ≤ price g (Eᶜ.indicator Z) := by
  have hZp : IsPot g Z := hZ.isPot
  have hp1 : 1 < LTFixedRank.Exps.p g := LTFixedRank.Exps.one_lt_p hg
  have hp0 : 0 < LTFixedRank.Exps.p g := by linarith
  obtain ⟨φ₀, hφ₀, hBφ₀⟩ := Disks.GroundState.exists_fixed_bsMul_one hg hZ hZ1
  obtain ⟨φ, hφdef⟩ : ∃ φ : L2, φ = ‖φ₀‖⁻¹ • φ₀ := ⟨_, rfl⟩
  have hφn : ‖φ‖ = 1 := by rw [hφdef]; exact norm_smul_inv_norm hφ₀
  have hBφ : bsMul Z 1 φ = φ := by rw [hφdef, map_smul, hBφ₀]
  have hBpos : (bsMul Z 1).IsPositive :=
    LTFixedRank.Cells.bsMul_isPositive' hg hZp.measurable hZp.nonneg hZp.memLp one_pos
  obtain ⟨a, ha⟩ : ∃ a : L2, a = Disks.restrictL2 E hE φ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : L2, b = Disks.restrictL2 Eᶜ hE.compl φ := ⟨_, rfl⟩
  have hab : a + b = φ := by rw [ha, hb]; exact Disks.restrictL2_add_compl E hE φ
  have hsplit : ‖φ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [ha, hb]; exact Disks.norm_sq_split E hE φ
  have hab0 : ⟪a, b⟫_ℝ = 0 := by
    have h := norm_add_sq_real a b
    rw [hab] at h
    linarith
  have hφa : ⟪φ, a⟫_ℝ = ‖a‖ ^ 2 := by
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab0
    rw [← hab, inner_add_left, real_inner_self_eq_norm_sq, hba, add_zero]
  have hform : 1 - 2 * ‖a‖ ^ 2 ≤ ⟪bsMul Z 1 b, b⟫_ℝ := by
    have hb' : b = φ - a := by rw [← hab]; abel
    have h1 : ⟪bsMul Z 1 φ, φ⟫_ℝ = 1 := by rw [hBφ, real_inner_self_eq_norm_sq, hφn]; norm_num
    have h2 : ⟪bsMul Z 1 φ, a⟫_ℝ = ‖a‖ ^ 2 := by rw [hBφ, hφa]
    have h3 : ⟪bsMul Z 1 a, φ⟫_ℝ = ‖a‖ ^ 2 := by
      rw [hBpos.inner_left_eq_inner_right, hBφ, real_inner_comm, hφa]
    have h4 : 0 ≤ ⟪bsMul Z 1 a, a⟫_ℝ := hBpos.inner_nonneg_left a
    rw [hb', map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  have hZ'p : IsPot g (Eᶜ.indicator Z) := hZp.indicator hE.compl
  have hbE : (b : Plane → ℝ) =ᵐ[volume] Eᶜ.indicator φ := by
    rw [hb]; exact Disks.coeFn_restrictL2 Eᶜ hE.compl φ
  have hcongr : ⟪bsMul Z 1 b, b⟫_ℝ = ⟪bsMul (Eᶜ.indicator Z) 1 b, b⟫_ℝ := by
    have hsb : (fun y => √(Z y) * b y) =ᵐ[volume] fun y => √(Eᶜ.indicator Z y) * b y := by
      filter_upwards [hbE] with y hy
      rw [hy, Disks.sqrt_indicator_compl_mul]
    have hi : ∀ x, ∫ y, freeKernel 1 (x - y) * (√(Z y) * b y) =
        ∫ y, freeKernel 1 (x - y) * (√(Eᶜ.indicator Z y) * b y) := fun x => by
      refine integral_congr_ae ?_
      filter_upwards [hsb] with y hy
      rw [hy]
    rw [Sources.inner_eq_integral_mul, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hg hZp.memLp hZp.measurable hZp.nonneg
        one_pos b,
      LTFixedRank.ResolventKernel.bsMul_ae hg hZ'p.memLp hZ'p.measurable hZ'p.nonneg one_pos b,
      hbE] with x h1 h2 h3
    rw [h1, h2, h3, hi x, mul_comm (√(Z x)), mul_comm (√(Eᶜ.indicator Z x)), mul_assoc,
      mul_assoc, Disks.sqrt_indicator_compl_mul]
  have hb1 : ‖b‖ ≤ 1 := by
    have h : ‖b‖ ^ 2 ≤ 1 := by
      rw [hφn, one_pow] at hsplit
      nlinarith [sq_nonneg ‖a‖]
    nlinarith [norm_nonneg b]
  have hBZ' : ⟪bsMul (Eᶜ.indicator Z) 1 b, b⟫_ℝ ≤ ‖bsMul (Eᶜ.indicator Z) 1‖ := by
    have hn := norm_nonneg (bsMul (Eᶜ.indicator Z) 1)
    calc ⟪bsMul (Eᶜ.indicator Z) 1 b, b⟫_ℝ ≤ ‖bsMul (Eᶜ.indicator Z) 1 b‖ * ‖b‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖bsMul (Eᶜ.indicator Z) 1‖ * ‖b‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right ((bsMul (Eᶜ.indicator Z) 1).le_opNorm b) (norm_nonneg _)
      _ ≤ ‖bsMul (Eᶜ.indicator Z) 1‖ * 1 * 1 := by gcongr
      _ = ‖bsMul (Eᶜ.indicator Z) 1‖ := by ring
  have hnorm : ‖bsMul (Eᶜ.indicator Z) 1‖ ≤
      price g (Eᶜ.indicator Z) ^ (1 / LTFixedRank.Exps.p g) := by
    have h := norm_bsMul_le_price hg hZ'p.measurable hZ'p.nonneg hZ'p.memLp one_pos
    rwa [Real.one_rpow, div_one] at h
  have hφu : (φ : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * ∫ y, freeKernel 1 (x - y) * (√(Z y) * φ y) := by
    have h := LTFixedRank.ResolventKernel.bsMul_ae hg hZp.memLp hZp.measurable hZp.nonneg one_pos φ
    rwa [hBφ] at h
  have hu2 : ∀ x, (∫ y, freeKernel 1 (x - y) * (√(Z y) * φ y)) ^ 2 ≤ M := fun x => by
    have h := sq_integral_freeKernel_mul_le hg hZp φ x
    rw [hφn, one_pow, mul_one] at h
    exact h.trans (hM x)
  have ha2 : ‖a‖ ^ 2 ≤ M * massOn Z E := by
    have e : M * massOn Z E = ∫ y, E.indicator (fun y => M * Z y) y := by
      rw [integral_indicator hE, integral_const_mul, massOn]
    rw [Sources.norm_sq_eq_integral, e]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      ((hZi.const_mul M).indicator hE) ?_
    have haE : (a : Plane → ℝ) =ᵐ[volume] E.indicator φ := by
      rw [ha]; exact Disks.coeFn_restrictL2 E hE φ
    filter_upwards [haE, hφu] with y h1 h2
    rw [h1]
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy]
      rw [h2, mul_pow, Real.sq_sqrt (hZp.nonneg y)]
      nlinarith [hu2 y, hZp.nonneg y]
    · simp only [Set.indicator_of_notMem hy]
      norm_num
  have hP0 : 0 ≤ price g (Eᶜ.indicator Z) := price_nonneg hZ'p.nonneg
  have hchain : 1 - 2 * ‖a‖ ^ 2 ≤ price g (Eᶜ.indicator Z) ^ (1 / LTFixedRank.Exps.p g) := by
    linarith
  have key : 1 - 2 * LTFixedRank.Exps.p g * ‖a‖ ^ 2 ≤ price g (Eᶜ.indicator Z) := by
    rcases le_or_gt (1 - 2 * ‖a‖ ^ 2) 0 with h | h
    · nlinarith [sq_nonneg ‖a‖]
    · have hB := one_add_mul_self_le_rpow_one_add (s := -(2 * ‖a‖ ^ 2)) (by linarith) hp1.le
      have hx : (1 - 2 * ‖a‖ ^ 2) ^ LTFixedRank.Exps.p g ≤ price g (Eᶜ.indicator Z) := by
        calc (1 - 2 * ‖a‖ ^ 2) ^ LTFixedRank.Exps.p g ≤
              (price g (Eᶜ.indicator Z) ^ (1 / LTFixedRank.Exps.p g)) ^ LTFixedRank.Exps.p g :=
              Real.rpow_le_rpow h.le hchain hp0.le
          _ = price g (Eᶜ.indicator Z) := by
              rw [← Real.rpow_mul hP0, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [show 1 + -(2 * ‖a‖ ^ 2) = 1 - 2 * ‖a‖ ^ 2 by ring] at hB
      linarith
  linarith [mul_le_mul_of_nonneg_left ha2 hp0.le]

/-- **Removing a set from a well**: for `0 < g ≤ 1`, an admissible integrable `Y` of pole
`k₁(Y) > 0` with `𝒫(Y) ≤ 2 k₁(Y)^r` has `𝒫(Y 1_{Eᶜ}) ≥ k₁(Y)^r (1 - C g⁻¹ ∫_E Y)`. -/
theorem price_indicator_compl_ge : ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ}, 0 < g → g ≤ 1 →
    ∀ {Y : Plane → ℝ}, Admissible g Y → Integrable Y → 0 < pole Y →
      price g Y ≤ 2 * pole Y ^ r g → ∀ {E : Set Plane}, MeasurableSet E →
        pole Y ^ r g * (1 - C / g * massOn Y E) ≤ price g (Eᶜ.indicator Y) := by
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  obtain ⟨CN, hCN, hN⟩ := LTFixedRank.normG1_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (2 / cL) 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_right _ _
  have hA2 : 2 / cL ≤ A := hA ▸ le_max_left _ _
  have hCN0 : 0 < CN := by linarith
  refine ⟨192 * A * CN ^ 2, mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hCN0 2),
    fun {g} hg hg1 {Y} hY hYi ht hP {E} hE => ?_⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = pole Y := ⟨_, rfl⟩
  rw [← htdef] at ht hP ⊢
  have hY0 := hY.2.1
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = rescale t 0 Y := ⟨_, rfl⟩
  have hZ : Admissible g Z := by rw [hZdef]; exact admissible_rescale hg ht 0 hY
  have hZ1 : pole Z = 1 := by rw [hZdef, pole_rescale ht, ← htdef, inv_mul_cancel₀ ht.ne']
  have hZi : Integrable Z := by
    have h1 : Integrable fun w : Plane => Y (t⁻¹ • w) := hYi.comp_smul (inv_ne_zero ht.ne')
    refine (h1.const_mul (t⁻¹ ^ 2)).congr (Eventually.of_forall fun w => ?_)
    rw [hZdef]
    simp only [rescale, zero_add]
  have htr : 0 < t ^ r g := Real.rpow_pos_of_pos ht _
  have hPZ : price g Z ≤ 2 := by
    rw [hZdef, price_rescale ht 0 hY0, Real.rpow_neg ht.le, inv_mul_le_iff₀ htr]
    linarith
  have hI0 : 0 ≤ ∫ y, Z y ^ LTFixedRank.Exps.p g :=
    integral_nonneg fun y => Real.rpow_nonneg (hZ.2.1 y) _
  have hI : ∫ y, Z y ^ LTFixedRank.Exps.p g ≤ A * g := by
    have h1 : cL / g * ∫ y, Z y ^ LTFixedRank.Exps.p g ≤ 2 :=
      calc cL / g * ∫ y, Z y ^ LTFixedRank.Exps.p g ≤ L1 g * ∫ y, Z y ^ LTFixedRank.Exps.p g :=
            mul_le_mul_of_nonneg_right (hL1 g hg hg1) hI0
        _ = price g Z := (price_eq g Z).symm
        _ ≤ 2 := hPZ
    have h2 : cL * ∫ y, Z y ^ LTFixedRank.Exps.p g ≤ 2 * g := by
      have e : cL / g * ∫ y, Z y ^ LTFixedRank.Exps.p g =
          (cL * ∫ y, Z y ^ LTFixedRank.Exps.p g) / g := by ring
      rw [e, div_le_iff₀ hg] at h1
      exact h1
    have h3 : ∫ y, Z y ^ LTFixedRank.Exps.p g ≤ 2 / cL * g := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcL]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_right hA2 hg.le)
  have hnorm := rpow_one_div_p_le hg hg1 hA1 hI0 hI
  have hG : normG1 (2 * LTFixedRank.Exps.Q g) ≤ 4 * CN / g := by
    have hQ1 := LTFixedRank.Exps.one_lt_Q hg
    refine (hN _ (by linarith)).trans ?_
    rw [LTFixedRank.Exps.Q, le_div_iff₀ hg]
    have e : CN * (2 * ((1 + g) / g)) * g = 2 * CN * (1 + g) := by field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hg1 hCN0.le]
  have hG0 := LTFixedRank.normG1_nonneg (2 * LTFixedRank.Exps.Q g)
  obtain ⟨M, hMdef⟩ : ∃ M, M = (∫ y, Z y ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
      normG1 (2 * LTFixedRank.Exps.Q g) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; exact mul_nonneg (Real.rpow_nonneg hI0 _) (sq_nonneg _)
  have hM : M ≤ 48 * A * CN ^ 2 / g := by
    rw [hMdef]
    calc (∫ y, Z y ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
          normG1 (2 * LTFixedRank.Exps.Q g) ^ 2 ≤ 3 * (A * g) * (4 * CN / g) ^ 2 :=
          mul_le_mul hnorm (pow_le_pow_left₀ hG0 hG 2) (sq_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hg.le))
      _ = 48 * A * CN ^ 2 / g := by field_simp; ring
  have hMx : ∀ x, ∫ y, Z y * freeKernel 1 (x - y) ^ 2 ≤ M := fun x => by
    rw [hMdef]; exact integral_mul_freeKernel_sq_le hg hZ.isPot x
  obtain ⟨E', hE'def⟩ : ∃ E' : Set Plane, E' = {w | (0 : Plane) + t⁻¹ • w ∈ E} := ⟨_, rfl⟩
  have hE' : MeasurableSet E' := by
    rw [hE'def]
    exact hE.preimage (measurable_const.add (measurable_const_smul _))
  have hcore := price_indicator_compl_ge_of_pole_one hg hZ hZ1 hZi hMx hE'
  have hind : ∀ F G : Set Plane, (∀ w, w ∈ F ↔ (0 : Plane) + t⁻¹ • w ∈ G) →
      F.indicator Z = rescale t 0 (G.indicator Y) := by
    intro F G hFG
    funext w
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw, hZdef]
      simp only [rescale]
      rw [Set.indicator_of_mem ((hFG w).1 hw)]
    · rw [Set.indicator_of_notMem hw]
      simp only [rescale]
      rw [Set.indicator_of_notMem fun h => hw ((hFG w).2 h), mul_zero]
  have hindE : E'.indicator Z = rescale t 0 (E.indicator Y) :=
    hind E' E fun w => by rw [hE'def]; rfl
  have hindEc : E'ᶜ.indicator Z = rescale t 0 (Eᶜ.indicator Y) :=
    hind E'ᶜ Eᶜ fun w => by rw [hE'def]; rfl
  have hmass : massOn Z E' = massOn Y E := by
    rw [massOn, massOn, ← integral_indicator hE', ← integral_indicator hE, hindE]
    exact mass_rescale ht 0 (E.indicator Y)
  have hprice : price g (E'ᶜ.indicator Z) = t ^ (-r g) * price g (Eᶜ.indicator Y) := by
    rw [hindEc]
    exact price_rescale ht 0 fun y => Set.indicator_nonneg (fun y _ => hY0 y) y
  rw [hmass, hprice, Real.rpow_neg ht.le] at hcore
  have hm0 : 0 ≤ massOn Y E := setIntegral_nonneg hE fun y _ => hY0 y
  have hpM : 2 * LTFixedRank.Exps.p g * M * massOn Y E ≤ 192 * A * CN ^ 2 / g * massOn Y E := by
    refine mul_le_mul_of_nonneg_right ?_ hm0
    have hp2 : LTFixedRank.Exps.p g ≤ 2 := by simp only [LTFixedRank.Exps.p]; linarith
    have h1 : 2 * LTFixedRank.Exps.p g * M ≤ 4 * M := by nlinarith
    have e : 4 * (48 * A * CN ^ 2 / g) = 192 * A * CN ^ 2 / g := by ring
    linarith
  have h1 : t ^ r g * (1 - 2 * LTFixedRank.Exps.p g * M * massOn Y E) ≤
      price g (Eᶜ.indicator Y) := by
    have h := mul_le_mul_of_nonneg_left hcore htr.le
    rwa [← mul_assoc, mul_inv_cancel₀ htr.ne', one_mul] at h
  calc t ^ r g * (1 - 192 * A * CN ^ 2 / g * massOn Y E) ≤
        t ^ r g * (1 - 2 * LTFixedRank.Exps.p g * M * massOn Y E) :=
        mul_le_mul_of_nonneg_left (by linarith) htr.le
    _ ≤ price g (Eᶜ.indicator Y) := h1

/-- **The large part of a well**: for `0 ≤ Y ≤ V` and `C₁ ≥ 4C/c_L`,
`L₁ ∫_{V^g > C₁ p^r} Y V^g ≤ 2 (𝒫(Y) - p^r + L₁ ∫ Y (V^g - Y^g))`, `p = k₁(Y)`. -/
theorem setIntegral_mul_rpow_le {g C C₁ cL MV : ℝ} (hg : 0 < g) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hC : 0 < C) (hC₁ : 4 * C / cL ≤ C₁) {V Y : Plane → ℝ}
    (hVm : Measurable V) (hVi : Integrable V) (hV0 : ∀ y, 0 ≤ V y) (hVb : ∀ y, V y ≤ MV)
    (hY : Admissible g Y) (hYV : ∀ y, Y y ≤ V y)
    (hcore : ∀ {E : Set Plane}, MeasurableSet E → 0 < pole Y → price g Y ≤ 2 * pole Y ^ r g →
      pole Y ^ r g * (1 - C / g * massOn Y E) ≤ price g (Eᶜ.indicator Y)) :
    L1 g * ∫ y in {y | C₁ * pole Y ^ r g < V y ^ g}, Y y * V y ^ g ≤
      2 * (price g Y - pole Y ^ r g + L1 g * ∫ y, Y y * (V y ^ g - Y y ^ g)) := by
  have hYm := hY.1
  have hY0 := hY.2.1
  obtain ⟨q, hqdef⟩ : ∃ q, q = pole Y ^ r g := ⟨_, rfl⟩
  rw [← hqdef]
  have hYi : Integrable Y := hVi.mono' hYm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hY0 y)]; exact hYV y)
  have hL0 : 0 < L1 g := lt_of_lt_of_le (div_pos hcL hg) hL1
  have hp : 0 < LTFixedRank.Exps.p g := LTFixedRank.Exps.p_pos hg
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le (by positivity) hC₁
  have hYpow : ∀ y, Y y ^ LTFixedRank.Exps.p g = Y y * Y y ^ g := fun y =>
    Real.rpow_one_add' (hY0 y) (by linarith)
  have hYVi : Integrable fun y => Y y * V y ^ g :=
    hYi.mul_bdd (hVm.pow_const g).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hV0 y) _)]
      exact Real.rpow_le_rpow (hV0 y) (hVb y) hg.le)
  have hYpi : Integrable fun y => Y y ^ LTFixedRank.Exps.p g := integrable_rpow_p hg hY0 hY.2.2.1
  have hDi : Integrable fun y => Y y * (V y ^ g - Y y ^ g) := by
    have e : (fun y => Y y * (V y ^ g - Y y ^ g)) =
        fun y => Y y * V y ^ g - Y y ^ LTFixedRank.Exps.p g := by
      funext y
      rw [hYpow]
      ring
    rw [e]
    exact hYVi.sub hYpi
  have hD0 : ∀ y, 0 ≤ Y y * (V y ^ g - Y y ^ g) := fun y =>
    mul_nonneg (hY0 y) (sub_nonneg.2 (Real.rpow_le_rpow (hY0 y) (hYV y) hg.le))
  have hA : MeasurableSet {y | C₁ * q < V y ^ g} :=
    measurableSet_lt measurable_const (hVm.pow_const g)
  have hE : MeasurableSet {y | C₁ * q < 2 * Y y ^ g} :=
    measurableSet_lt measurable_const (measurable_const.mul (hYm.pow_const g))
  have hpt : ∀ y, {y | C₁ * q < V y ^ g}.indicator (fun y => Y y * V y ^ g) y ≤
      {y | C₁ * q < 2 * Y y ^ g}.indicator (fun y => Y y ^ LTFixedRank.Exps.p g) y +
        2 * (Y y * (V y ^ g - Y y ^ g)) := by
    intro y
    have hD := hD0 y
    by_cases hyA : y ∈ {y | C₁ * q < V y ^ g}
    · simp only [Set.indicator_of_mem hyA]
      by_cases hyE : y ∈ {y | C₁ * q < 2 * Y y ^ g}
      · simp only [Set.indicator_of_mem hyE]
        rw [hYpow]
        linarith
      · simp only [Set.indicator_of_notMem hyE]
        simp only [Set.mem_ofPred_eq, not_lt] at hyA hyE
        have h1 : Y y * Y y ^ g ≤ Y y * (V y ^ g - Y y ^ g) :=
          mul_le_mul_of_nonneg_left (by linarith) (hY0 y)
        linarith
    · simp only [Set.indicator_of_notMem hyA]
      have := Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (hY0 y) (LTFixedRank.Exps.p g))
        (s := {y | C₁ * q < 2 * Y y ^ g}) y
      linarith
  have hint : ∫ y in {y | C₁ * q < V y ^ g}, Y y * V y ^ g ≤
      (∫ y in {y | C₁ * q < 2 * Y y ^ g}, Y y ^ LTFixedRank.Exps.p g) +
        2 * ∫ y, Y y * (V y ^ g - Y y ^ g) := by
    rw [← integral_indicator hA, ← integral_indicator hE, ← integral_const_mul,
      ← integral_add (hYpi.indicator hE) (hDi.const_mul 2)]
    exact integral_mono (hYVi.indicator hA) ((hYpi.indicator hE).add (hDi.const_mul 2)) hpt
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ y in {y | C₁ * q < 2 * Y y ^ g}, Y y ^ LTFixedRank.Exps.p g :=
    ⟨_, rfl⟩
  rw [← hIdef] at hint
  have hI0 : 0 ≤ I := hIdef ▸ setIntegral_nonneg hE fun y _ => Real.rpow_nonneg (hY0 y) _
  have hcompl : ∫ y, ({y | C₁ * q < 2 * Y y ^ g}ᶜ.indicator Y y) ^ LTFixedRank.Exps.p g =
      ∫ y in {y | C₁ * q < 2 * Y y ^ g}ᶜ, Y y ^ LTFixedRank.Exps.p g := by
    rw [← integral_indicator hE.compl]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ {y | C₁ * q < 2 * Y y ^ g}ᶜ
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, Real.zero_rpow hp.ne']
  have hsplit : price g Y = L1 g * I + price g ({y | C₁ * q < 2 * Y y ^ g}ᶜ.indicator Y) := by
    rw [price_eq, price_eq, hcompl, hIdef, ← mul_add, integral_add_compl hE hYpi]
  have hP'0 : 0 ≤ price g ({y | C₁ * q < 2 * Y y ^ g}ᶜ.indicator Y) :=
    price_nonneg fun y => Set.indicator_nonneg (fun y _ => hY0 y) y
  have hstep : L1 g * I ≤ 2 * (price g Y - q) := by
    rcases le_or_gt (2 * q) (price g Y) with h | h
    · linarith
    · have hq0 : 0 < q := by
        rcases (pole_nonneg Y).lt_or_eq with h0 | h0
        · rw [hqdef]; exact Real.rpow_pos_of_pos h0 _
        · exfalso
          rw [hqdef, ← h0, Real.zero_rpow (LTFixedRank.Exps.r_pos hg).ne'] at h
          linarith [price_nonneg (γ := g) hY0]
      have hpole : 0 < pole Y := by
        rcases (pole_nonneg Y).lt_or_eq with h0 | h0
        · exact h0
        · rw [hqdef, ← h0, Real.zero_rpow (LTFixedRank.Exps.r_pos hg).ne'] at hq0
          exact absurd hq0 (lt_irrefl 0)
      have hc := hcore hE hpole (by rw [← hqdef]; exact h.le)
      rw [← hqdef] at hc
      have hm : C₁ * q * massOn Y {y | C₁ * q < 2 * Y y ^ g} ≤ 2 * I := by
        rw [massOn, hIdef, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on (hYi.integrableOn.const_mul _) (hYpi.integrableOn.const_mul _)
          hE fun y hy => ?_
        rw [hYpow]
        have hy' : C₁ * q < 2 * Y y ^ g := hy
        have h' := mul_le_mul_of_nonneg_left hy'.le (hY0 y)
        linarith
      have h4C : 4 * C ≤ C₁ * cL := by rwa [div_le_iff₀ hcL] at hC₁
      have hmg : q * (C / g * massOn Y {y | C₁ * q < 2 * Y y ^ g}) ≤ 1 / 2 * (L1 g * I) := by
        have hgC : 0 ≤ C / (g * C₁) := div_nonneg hC.le (mul_pos hg hC₁0).le
        have e1 : q * (C / g * massOn Y {y | C₁ * q < 2 * Y y ^ g}) =
            C / (g * C₁) * (C₁ * q * massOn Y {y | C₁ * q < 2 * Y y ^ g}) := by
          field_simp
        have eL : C / (g * C₁) * (2 * I) = 2 * C / C₁ * (I / g) := by ring
        have eR : 1 / 2 * (cL / g * I) = cL / 2 * (I / g) := by ring
        have hk : 2 * C / C₁ ≤ cL / 2 := by
          rw [div_le_div_iff₀ hC₁0 two_pos]
          linarith
        have h2 : C / (g * C₁) * (2 * I) ≤ 1 / 2 * (cL / g * I) := by
          rw [eL, eR]
          exact mul_le_mul_of_nonneg_right hk (div_nonneg hI0 hg.le)
        calc q * (C / g * massOn Y {y | C₁ * q < 2 * Y y ^ g})
            = C / (g * C₁) * (C₁ * q * massOn Y {y | C₁ * q < 2 * Y y ^ g}) := e1
          _ ≤ C / (g * C₁) * (2 * I) := mul_le_mul_of_nonneg_left hm hgC
          _ ≤ 1 / 2 * (cL / g * I) := h2
          _ ≤ 1 / 2 * (L1 g * I) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 hI0) (by norm_num)
      linarith
  have hfin := mul_le_mul_of_nonneg_left hint hL0.le
  linarith

end LargeWell

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- Under the template bounds of `C_j` the well `Y_j ≥ C_j` is admissible. -/
theorem admissible_Y_of_template {ν β P₀ : ℝ} (hb : cfg.Basic g) (j : ι)
    (hT : TemplateBounds g ν β P₀ (rescale (cfg.t j) (cfg.x j) (cfg.C g j))) :
    Admissible g (cfg.Y g j) := by
  refine (cfg.isPot_Y g hb j).admissible fun h0 => hT.admissible.2.2.2 ?_
  have hW0 : ∀ y, 0 ≤ cfg.W g y := fun y => le_max_right _ _
  have hWV : ∀ y, cfg.W g y ≤ cfg.V y := fun y => by
    have : 0 ≤ cfg.Hmax g y := Real.iSup_nonneg fun _ => by unfold profile; positivity
    unfold W
    exact max_le (by linarith) (hb.V_nonneg y)
  have hC0 : ∀ y, 0 ≤ cfg.C g j y := fun y => Set.indicator_nonneg (fun y _ => hW0 y) y
  have hCae : cfg.C g j =ᵐ[volume] 0 := by
    filter_upwards [h0] with y hy
    have ht : 0 ≤ cfg.tail g j y :=
      Set.indicator_nonneg (fun y _ => sub_nonneg.2 (hWV y)) y
    have hY : cfg.Y g j y = cfg.C g j y + cfg.tail g j y := rfl
    rw [Pi.zero_apply] at hy ⊢
    linarith [hC0 y]
  exact LTFixedRank.Cells.rescale_ae_zero (hb.t_pos j) (cfg.x j) (cfg.measurable_C g hb j) hC0 hCae

/-- **The large part of a well** for a configuration: with the constant `C` of
`price_indicator_compl_ge` and `C₁ ≥ 4C/c_L`,
`L₁ ∫_{V^g > C₁ p_j^r} Y_j V^g ≤ 2 (d_j + L₁ ∫ Y_j (V^g - Y_j^g))`. -/
theorem largeWell_le {c β ν c₀ C C₁ cL : ℝ} (hg : 0 < g) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hC : 0 < C) (hC₁ : 4 * C / cL ≤ C₁)
    (hcore : ∀ {Y : Plane → ℝ}, Admissible g Y → Integrable Y → 0 < pole Y →
      price g Y ≤ 2 * pole Y ^ r g → ∀ {E : Set Plane}, MeasurableSet E →
        pole Y ^ r g * (1 - C / g * massOn Y E) ≤ price g (Eᶜ.indicator Y))
    (hb : cfg.Basic g) (H : cfg.Hyp g c β ν c₀) (j : ι) :
    L1 g * ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}, cfg.Y g j y * cfg.V y ^ g ≤
      2 * (cfg.dfc g j + L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g)) := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have hVi : Integrable cfg.V := memLp_one_iff_integrable.1
    (hb.V_compact.memLp_of_bound hb.V_meas.aestronglyMeasurable MV
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hb.V_nonneg y)]; exact hMV ⟨y, rfl⟩))
  have hY := cfg.admissible_Y_of_template hb j (H.template j)
  have hYi : Integrable (cfg.Y g j) := hVi.mono' hY.1.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hY.2.1 y)]; exact cfg.Y_le_V g hb.V_nonneg j y)
  exact LargeWell.setIntegral_mul_rpow_le hg hcL hL1 hC hC₁ hb.V_meas hVi hb.V_nonneg
    (fun y => hMV ⟨y, rfl⟩) hY (cfg.Y_le_V g hb.V_nonneg j)
    (fun hE hp hP => hcore hY hYi hp hP hE)

end Config

end LTSmallExp.Comparison
