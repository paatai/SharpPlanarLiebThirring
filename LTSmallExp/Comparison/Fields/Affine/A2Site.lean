import LTSmallExp.Comparison.Fields.Affine.Blocks

/-!
# (A2) at one site

At a site `(x, R)` with `F = ∇f` near `x` and `a_k = R e^{-kh}` (`h = N log 2`), split
`r f = f - P f` as
`(f - φ_{a_{K₀}} * f) + (φ_{a_{K₀}} * f - φ_R * f) + (φ_R * f - P f)` (fine, near, coarse).
* Fine part (`site_fine_le`): Hölder against the core density, the block decomposition
  `f - φ_{a_{K₀}} * f = Σ_{K₀ ≤ k < K₁} B_k + (f - φ_{a_{K₁}} * f)`, Minkowski with the weights
  `e^{-kh/(2Q)}` and the sharp Gagliardo–Nirenberg inequality on each block give
  `g ∫ fine² ρ ≤ 4 C₁ W₀² (4A Σ_k e^{-k c_h/2} γ_k + δ²)`; here `h/Q ≥ c_h/2` is used.
* Near part (`site_near_le`): the neutral bound for `ζ · near` (`ζ = 1` on the core) gives
  `g Var_ρ(near) ≤ C₂ ν K₀ Σ_{k<K₀} γ_k`.
* Coarse part (`site_coarse_le`): Taylor's formula on the core `B(x, ε₀R)`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace LTSmallExp.Comparison.AffineApprox

/-! ### Exponents and weights -/

theorem exps_Q_mul {g : ℝ} (hg : 0 < g) : g * LTFixedRank.Exps.Q g = 1 + g := by
  simp only [LTFixedRank.Exps.Q]; field_simp

theorem half_le_div_exps_Q {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {c_h h : ℝ} (hc0 : 0 ≤ c_h)
    (hch : c_h / g ≤ h) : c_h / 2 ≤ h / LTFixedRank.Exps.Q g := by
  have hQ : LTFixedRank.Exps.Q g = (1 + g) / g := rfl
  rw [hQ, div_div_eq_mul_div, le_div_iff₀ (by linarith)]
  rw [div_le_iff₀ hg] at hch
  nlinarith [mul_nonneg hc0 (sub_nonneg.2 hg1)]

theorem weight_mul_le {Q : ℝ} (hQ : 1 ≤ Q) {c_h h : ℝ} (hc0 : 0 ≤ c_h) (hc : c_h / 2 ≤ h / Q)
    (k : ℕ) :
    Real.exp (-((k : ℝ) * h / (2 * Q))) ^ (Q⁻¹ - 2) * Real.exp (-(2 * ((k : ℝ) * h))) ^ Q⁻¹ ≤
      Real.exp (-((k : ℝ) * c_h / 2)) := by
  have hQ0 : 0 < Q := by linarith
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) * c_h / 2 ≤ (k : ℝ) * h / Q := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hc hk
  have h2 : 0 ≤ (k : ℝ) * h / Q :=
    le_trans (div_nonneg (mul_nonneg hk hc0) (by norm_num)) h1
  have e : -((k : ℝ) * h / (2 * Q)) * (Q⁻¹ - 2) + -(2 * ((k : ℝ) * h)) * Q⁻¹ =
      -((k : ℝ) * h / Q) - ((k : ℝ) * h / Q) * (2 * Q)⁻¹ := by
    field_simp; ring
  rw [e]
  have h3 : 0 ≤ ((k : ℝ) * h / Q) * (2 * Q)⁻¹ := mul_nonneg h2 (by positivity)
  linarith

theorem sum_weight_le {Q : ℝ} (hQ : 1 ≤ Q) {c_h h : ℝ} (hc0 : 0 < c_h) (hc : c_h / 2 ≤ h / Q)
    (s : Finset ℕ) :
    ∑ k ∈ s, Real.exp (-((k : ℝ) * h / (2 * Q))) ≤ (1 - Real.exp (-(c_h / 4)))⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  set r := Real.exp (-(c_h / 4)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hle : ∀ k ∈ s, Real.exp (-((k : ℝ) * h / (2 * Q))) ≤ r ^ k := fun k _ => by
    rw [hr, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) * (c_h / 4) ≤ (k : ℝ) * h / (2 * Q) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hk
      rw [show h / (2 * Q) = (h / Q) / 2 by field_simp]
      linarith
    linarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg hr0 k) (summable_geometric_of_lt_one hr0 hr1)

/-! ### Telescoping -/

theorem sum_blockB_Ico {h R : ℝ} (f : Plane → ℝ) {K₀ K₁ : ℕ} (hK : K₀ ≤ K₁) (y : Plane) :
    ∑ k ∈ Finset.Ico K₀ K₁, blockB h R f k y =
      smoothOp (R * Real.exp (-((K₁ : ℝ) * h))) f y - smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y := by
  have e : ∀ k ∈ Finset.Ico K₀ K₁, blockB h R f k y =
      smoothOp (R * Real.exp (-(((k + 1 : ℕ) : ℝ) * h))) f y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) f y := fun k _ => by
    simp only [blockB, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl e,
    Finset.sum_Ico_sub (fun k : ℕ => smoothOp (R * Real.exp (-((k : ℝ) * h))) f y) hK]

theorem sum_smoothOp_sub_range {h R : ℝ} (G : Plane → ℝ) (K₀ : ℕ) (y : Plane) :
    ∑ k ∈ Finset.range K₀, (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) G y -
      smoothOp (R * Real.exp (-((k : ℝ) * h))) G y) =
      smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) G y - smoothOp R G y := by
  have e : ∀ k ∈ Finset.range K₀, smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) G y -
      smoothOp (R * Real.exp (-((k : ℝ) * h))) G y =
      smoothOp (R * Real.exp (-(((k + 1 : ℕ) : ℝ) * h))) G y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) G y := fun k _ => by
    simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl e,
    Finset.sum_range_sub (fun k : ℕ => smoothOp (R * Real.exp (-((k : ℝ) * h))) G y)]
  simp

/-! ### The fine part -/

/-- **Fine part at one site.** -/
theorem site_fine_le {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    {c_h : ℝ} (hc0 : 0 < c_h) {N : ℕ} {h : ℝ} (hhN : h = N * Real.log 2) (hch : c_h / g ≤ h)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) {R : ℝ} (hR : 0 < R) {x : Plane}
    {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hs : support ρ ⊆ ball x R) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hρp : eLpNorm ρ (ENNReal.ofReal (LTFixedRank.Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / LTFixedRank.Exps.Q g)))
    {K₀ K₁ : ℕ} (hK : K₀ ≤ K₁) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ y ∈ ball x R, |f y - smoothOp (R * Real.exp (-((K₁ : ℝ) * h))) f y| ≤ δ) :
    g * ∫ y, (f y - smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y) ^ 2 * ρ y ≤
      4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 *
        (4 * A * ∑ k ∈ Finset.Ico K₀ K₁, Real.exp (-((k : ℝ) * c_h / 2)) *
          blockGamma M N h R x F k + δ ^ 2) := by
  set Q := LTFixedRank.Exps.Q g with hQdef
  have hQ1 : 1 ≤ Q := one_le_exps_Q hg
  have hQ0 : 0 < Q := by linarith
  have hgQ : g * Q = 1 + g := exps_Q_mul hg
  have hc : c_h / 2 ≤ h / Q := half_le_div_exps_Q hg hg1 hc0.le hch
  have hh0 : 0 ≤ h := by rw [hhN]; exact mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  set a : ℕ → ℝ := fun k => R * Real.exp (-((k : ℝ) * h)) with ha_def
  have ha : ∀ k, 0 < a k := fun k => by positivity
  set Fine : Plane → ℝ := fun y => f y - smoothOp (a K₀) f y with hFine
  have hFc : Continuous Fine := hf.1.continuous.sub (smoothOp_mem (ha K₀) hf).1.continuous
  -- Hölder
  have h1 := integral_sq_mul_le_average hg hFc hρ0 hR hs hC₁ hρp
  -- the block decomposition
  set s := Finset.Ico K₀ K₁ with hs_def
  set w : ℕ → ℝ := fun k => Real.exp (-((k : ℝ) * h / (2 * Q))) with hw_def
  have hw : ∀ k ∈ s, 0 < w k := fun k _ => Real.exp_pos _
  have hdec : ∀ y, Fine y = ∑ k ∈ s, blockB h R f k y + (f y - smoothOp (a K₁) f y) := fun y => by
    rw [hs_def, sum_blockB_Ico f hK y]; simp only [hFine, ha_def]; ring
  have h2 := setAverage_rpow_sum_add_le hQ1 x hR s (fun k => blockB h R f k)
    (fun k _ => (blockB_mem hR hf k).1.continuous) w hw (fun y => f y - smoothOp (a K₁) f y)
    hδ0 hδ
  have e2 : (⨍ y in ball x R, |Fine y| ^ (2 * Q)) =
      ⨍ y in ball x R, |∑ k ∈ s, blockB h R f k y + (f y - smoothOp (a K₁) f y)| ^ (2 * Q) := by
    congr 1; funext y; rw [hdec y]
  -- one block
  have hblock : ∀ k ∈ s, (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹ ≤
      2 * A * Q * Real.exp (-(2 * ((k : ℝ) * h))) ^ Q⁻¹ * blockGamma M N h R x F k := by
    intro k _
    have hb := blockB_sq_le M hhN hR hf hF hFf k
    have hτ1 : Real.exp (-(2 * ((k : ℝ) * h))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
    have := setAverage_rpow_le_of_sharp_of_le hA hGN hM hQ1 (blockB_mem hR hf k) x hR le_rfl
      (Real.exp_pos _).le hτ1 (by have := blockBeta_nonneg M N R x F k; positivity) hb
    rw [one_mul, integral_norm_fderiv_blockB_sq hh0 hR hf hF hFf k] at this
    exact this
  -- weights
  have hW : ∑ k ∈ s, w k + 1 ≤ (1 - Real.exp (-(c_h / 4)))⁻¹ + 1 := by
    have := sum_weight_le hQ1 hc0 hc s; linarith
  have hW0 : 0 ≤ ∑ k ∈ s, w k + 1 := by
    have := Finset.sum_nonneg fun k hk => (hw k hk).le; linarith
  have hsum : ∑ k ∈ s, w k ^ (Q⁻¹ - 2) * (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹ ≤
      2 * A * Q * ∑ k ∈ s, Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hγ := blockGamma_nonneg M N h R x F k
    have hwk := weight_mul_le hQ1 hc0.le hc k
    calc w k ^ (Q⁻¹ - 2) * (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹
        ≤ w k ^ (Q⁻¹ - 2) * (2 * A * Q * Real.exp (-(2 * ((k : ℝ) * h))) ^ Q⁻¹ *
            blockGamma M N h R x F k) :=
          mul_le_mul_of_nonneg_left (hblock k hk) (Real.rpow_nonneg (hw k hk).le _)
      _ = 2 * A * Q * ((w k ^ (Q⁻¹ - 2) * Real.exp (-(2 * ((k : ℝ) * h))) ^ Q⁻¹) *
            blockGamma M N h R x F k) := by ring
      _ ≤ 2 * A * Q * (Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k) := by
          gcongr
  have hS0 : 0 ≤ ∑ k ∈ s, Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (blockGamma_nonneg _ _ _ _ _ _ _)
  have hav0 : ∀ k ∈ s, 0 ≤ w k ^ (Q⁻¹ - 2) * (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹ :=
    fun k hk => mul_nonneg (Real.rpow_nonneg (hw k hk).le _)
      (Real.rpow_nonneg (average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) _)
  have hT0 : 0 ≤ ∑ k ∈ s, w k ^ (Q⁻¹ - 2) * (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹ +
      δ ^ 2 := add_nonneg (Finset.sum_nonneg hav0) (sq_nonneg _)
  calc g * ∫ y, (f y - smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y) ^ 2 * ρ y
      = g * ∫ y, Fine y ^ 2 * ρ y := rfl
    _ ≤ g * (4 * C₁ * (⨍ y in ball x R, |Fine y| ^ (2 * Q)) ^ Q⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hg.le
    _ ≤ g * (4 * C₁ * ((∑ k ∈ s, w k + 1) ^ 2 * (∑ k ∈ s, w k ^ (Q⁻¹ - 2) *
          (⨍ y in ball x R, |blockB h R f k y| ^ (2 * Q)) ^ Q⁻¹ + δ ^ 2))) := by
        rw [e2]; gcongr
    _ ≤ g * (4 * C₁ * (((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (2 * A * Q *
          ∑ k ∈ s, Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k + δ ^ 2))) := by
        gcongr
    _ = 4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (2 * A * (g * Q) *
          ∑ k ∈ s, Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k + g * δ ^ 2) := by
        ring
    _ ≤ 4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (4 * A *
          ∑ k ∈ s, Real.exp (-((k : ℝ) * c_h / 2)) * blockGamma M N h R x F k + δ ^ 2) := by
        rw [hgQ]
        have hgδ : g * δ ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hg1
        have h2A : 2 * A * (1 + g) ≤ 4 * A := by nlinarith
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h2A hS0) hgδ)
          (by positivity)

/-! ### The near part -/

/-- **Near part at one site.** -/
theorem site_near_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {g C₂ ν : ℝ}
    {N : ℕ} {h : ℝ} (hhN : h = N * Real.log 2) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {R : ℝ} (hR : 0 < R) {x : Plane} {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {ρ : Plane → ℝ} (hs : support ρ ⊆ ball x R) (hC₂ν : 0 ≤ C₂ * ν)
    (hneut : ∀ u ∈ testFunctions, g * coreVar ρ u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2)
    (K₀ : ℕ) :
    g * coreVar ρ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) ≤
      C₂ * ν * (K₀ * ∑ k ∈ Finset.range K₀, blockGamma M N h R x F k) := by
  have hh0 : 0 ≤ h := by
    rw [hhN]; exact mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsc : ∀ t : ℝ, 0 ≤ t → 0 < R * Real.exp (-(t * h)) := fun t _ => by positivity
  have hscR : ∀ t : ℝ, 0 ≤ t → R * Real.exp (-(t * h)) ≤ R := fun t ht =>
    mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (by nlinarith))
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg K₀
  have ha0 := hsc K₀ hK0
  have haR := hscR K₀ hK0
  have hTm : (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) ∈
      testFunctions := smoothOp_sub_mem ha0 hR hf
  have hu : (fun y => localCut x R 1 y * (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
      smoothOp R f y)) ∈ testFunctions :=
    ⟨(contDiff_localCut x R 1).mul hTm.1, hTm.2.mul_left⟩
  have hcv : coreVar ρ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) =
      coreVar ρ (fun y => localCut x R 1 y * (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
        smoothOp R f y)) := coreVar_congr hs fun y hy => by
    have : ‖y - x‖ ≤ 1 * R := by rw [mem_ball, dist_eq_norm] at hy; linarith
    simp only [localCut_eq_one hR zero_le_one this, one_mul]
  have h1 := hneut _ hu
  have h2 := integral_norm_fderiv_localCut_mul_sq_le hM hTm x hR le_rfl
  set U := ball x ((1 + 1 / 2) * R) with hU
  -- the gradient of the near part
  have hDc : ∀ b, ∀ k : ℕ, Continuous fun y =>
      smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y := fun b k =>
    (smoothOp_sub_mem (hsc _ (by positivity)) (hsc _ (Nat.cast_nonneg k)) (hF b)).1.continuous
  have hpt : ∀ y ∈ U, ‖fderiv ℝ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
      smoothOp R f y) y‖ ^ 2 ≤ K₀ * ∑ k ∈ Finset.range K₀, ∑ b,
        (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
          smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2 := by
    intro y hy
    rw [norm_sq_eq_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [fderiv_smoothOp_sub_apply ha0 hR haR le_rfl hf hFf hy b,
      ← sum_smoothOp_sub_range (F b) K₀ y]
    calc (∑ k ∈ Finset.range K₀, (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
          smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y)) ^ 2
        ≤ (Finset.range K₀).card * ∑ k ∈ Finset.range K₀,
            (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
              smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = K₀ * ∑ k ∈ Finset.range K₀,
            (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
              smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2 := by
          rw [Finset.card_range]
  have hintD : ∀ k ∈ Finset.range K₀, ∀ b ∈ (Finset.univ : Finset (Fin 2)), IntegrableOn
      (fun y => (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2) U := fun k _ b _ =>
    integrableOn_ball_of_continuous ((hDc b k).pow 2) _ _
  have hintD' : ∀ k ∈ Finset.range K₀, IntegrableOn (fun y => ∑ b,
      (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2) U := fun k hk =>
    integrable_finsetSum _ (hintD k hk)
  have hgrad : ∫ y in U, ‖fderiv ℝ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
      smoothOp R f y) y‖ ^ 2 ≤ K₀ * ∑ k ∈ Finset.range K₀, blockE h R x F k := by
    have hc : Continuous fun y => ‖fderiv ℝ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
        smoothOp R f y) y‖ ^ 2 := (hTm.1.continuous_fderiv (by simp)).norm.pow 2
    calc _ ≤ ∫ y in U, K₀ * ∑ k ∈ Finset.range K₀, ∑ b,
          (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
            smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2 :=
          setIntegral_mono_on (integrableOn_ball_of_continuous hc _ _)
            ((integrable_finsetSum _ hintD').const_mul _) measurableSet_ball hpt
      _ = K₀ * ∑ k ∈ Finset.range K₀, blockE h R x F k := by
          rw [integral_const_mul, integral_finsetSum _ hintD']
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [integral_finsetSum _ (hintD k hk), blockE]
  -- the size of the near part
  have hBc : ∀ k : ℕ, Continuous fun y => blockB h R f k y ^ 2 := fun k =>
    (blockB_mem hR hf k).1.continuous.pow 2
  have hval : (R ^ 2)⁻¹ * ∫ y in U, (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
      smoothOp R f y) ^ 2 ≤ K₀ * ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k := by
    have hpt2 : ∀ y ∈ U, (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) ^ 2 ≤
        K₀ * ∑ k ∈ Finset.range K₀, blockB h R f k y ^ 2 := fun y _ => by
      rw [← sum_smoothOp_sub_range f K₀ y]
      calc (∑ k ∈ Finset.range K₀, (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) f y -
            smoothOp (R * Real.exp (-((k : ℝ) * h))) f y)) ^ 2
          ≤ (Finset.range K₀).card * ∑ k ∈ Finset.range K₀,
              (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) f y -
                smoothOp (R * Real.exp (-((k : ℝ) * h))) f y) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = K₀ * ∑ k ∈ Finset.range K₀, blockB h R f k y ^ 2 := by
            rw [Finset.card_range]; rfl
    have hintB : ∀ k ∈ Finset.range K₀, IntegrableOn (fun y => blockB h R f k y ^ 2) U :=
      fun k _ => integrableOn_ball_of_continuous (hBc k) _ _
    have hcT : Continuous fun y => (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
        smoothOp R f y) ^ 2 := hTm.1.continuous.pow 2
    have hI : ∫ y in U, (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) ^ 2 ≤
        K₀ * ∑ k ∈ Finset.range K₀, ∫ y in U, blockB h R f k y ^ 2 := by
      calc _ ≤ ∫ y in U, K₀ * ∑ k ∈ Finset.range K₀, blockB h R f k y ^ 2 :=
            setIntegral_mono_on (integrableOn_ball_of_continuous hcT _ _)
              ((integrable_finsetSum _ hintB).const_mul _) measurableSet_ball hpt2
        _ = _ := by rw [integral_const_mul, integral_finsetSum _ hintB]
    calc (R ^ 2)⁻¹ * ∫ y in U, (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
          smoothOp R f y) ^ 2
        ≤ (R ^ 2)⁻¹ * (K₀ * ∑ k ∈ Finset.range K₀, ∫ y in U, blockB h R f k y ^ 2) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = K₀ * ∑ k ∈ Finset.range K₀, (R ^ 2)⁻¹ * ∫ y in U, blockB h R f k y ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ K₀ * ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hK0
          refine (blockB_sq_le M hhN hR hf hF hFf k).trans ?_
          have hτ1 : Real.exp (-(2 * ((k : ℝ) * h))) ≤ 1 :=
            Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
          have := blockBeta_nonneg M N R x F k
          nlinarith
  have hγ : ∑ k ∈ Finset.range K₀, blockGamma M N h R x F k =
      (1 + 72 * M ^ 2) * ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k +
        2 * ∑ k ∈ Finset.range K₀, blockE h R x F k := by
    simp only [blockGamma, Finset.sum_add_distrib, Finset.mul_sum]
  have hβ0 : 0 ≤ ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k :=
    Finset.sum_nonneg fun k _ => by have := blockBeta_nonneg M N R x F k; positivity
  have he0 : 0 ≤ ∑ k ∈ Finset.range K₀, blockE h R x F k :=
    Finset.sum_nonneg fun k _ => blockE_nonneg h R x F k
  rw [hcv]
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hC₂ν)
  rw [hγ]
  have hM2 : 0 ≤ 72 * M ^ 2 := by positivity
  calc 2 * (∫ y in U, ‖fderiv ℝ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y -
        smoothOp R f y) y‖ ^ 2) + 72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in U,
        (smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) ^ 2)
      ≤ 2 * (K₀ * ∑ k ∈ Finset.range K₀, blockE h R x F k) +
          72 * M ^ 2 * (K₀ * ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k) := by
        gcongr
    _ ≤ K₀ * ((1 + 72 * M ^ 2) * ∑ k ∈ Finset.range K₀, 2 * blockBeta M N R x F k +
          2 * ∑ k ∈ Finset.range K₀, blockE h R x F k) := by
        nlinarith [mul_nonneg hK0 hβ0]

/-! ### The coarse part and the splitting -/

theorem continuous_affineApprox (R : ℝ) (x : Plane) (f : Plane → ℝ) :
    Continuous (affineApprox R x f) :=
  continuous_const.add ((fderiv ℝ (smoothOp R f) x).continuous.comp
    (continuous_id.sub continuous_const))

/-- **Coarse part at one site**: Taylor's formula on the core `B(x, ε₀R)`. -/
theorem site_coarse_le {f : Plane → ℝ} (hf : f ∈ testFunctions) {R ε₀ : ℝ} (hR : 0 < R)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hs : support ρ ⊆ ball x (ε₀ * R)) :
    ∫ y, (smoothOp R f y - affineApprox R x f y) ^ 2 * ρ y ≤
      ε₀ ^ 4 * bumpMass⁻¹ * smoothZ 1 R x F := by
  have hc : Continuous fun y => smoothOp R f y - affineApprox R x f y :=
    (smoothOp_mem hR hf).1.continuous.sub (continuous_affineApprox R x f)
  exact integral_sq_mul_le_of_le hc hρ0 hρ1 hs fun y hy =>
    sq_smoothOp_sub_affineApprox_le_of_mem hf hR hε₀ hε₀1 hF hFf hy

/-- `Var_ρ(r f) ≤ 3 (∫ fine² ρ + Var_ρ(near) + ∫ coarse² ρ)`. -/
theorem coreVar_affineRem_le {f : Plane → ℝ} (hf : f ∈ testFunctions) {R : ℝ} (hR : 0 < R)
    {x : Plane} {r : ℝ} {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    (hs : support ρ ⊆ ball x r) {a : ℝ} (ha : 0 < a) :
    coreVar ρ (affineRem R x f) ≤ 3 * ((∫ y, (f y - smoothOp a f y) ^ 2 * ρ y) +
      coreVar ρ (fun y => smoothOp a f y - smoothOp R f y) +
      ∫ y, (smoothOp R f y - affineApprox R x f y) ^ 2 * ρ y) := by
  have e : affineRem R x f = fun y => (f y - smoothOp a f y) + (smoothOp a f y - smoothOp R f y) +
      (smoothOp R f y - affineApprox R x f y) := by
    funext y; simp only [affineRem]; ring
  have hc1 : Continuous fun y => f y - smoothOp a f y :=
    hf.1.continuous.sub (smoothOp_mem ha hf).1.continuous
  have hc2 : Continuous fun y => smoothOp a f y - smoothOp R f y :=
    (smoothOp_mem ha hf).1.continuous.sub (smoothOp_mem hR hf).1.continuous
  have hc3 : Continuous fun y => smoothOp R f y - affineApprox R x f y :=
    (smoothOp_mem hR hf).1.continuous.sub (continuous_affineApprox R x f)
  rw [e]
  refine (coreVar_add3_le hc1 hc2 hc3 hρ0 hρ1 hs).trans ?_
  gcongr
  · exact coreVar_le_integral _ _
  · exact coreVar_le_integral _ _

end LTSmallExp.Comparison.AffineApprox
