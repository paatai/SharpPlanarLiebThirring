import LTSmallExp.Comparison.Fields.Affine.A2Site

/-!
# (A2): assembly

At each site, `g Var_ρ(r f) ≤ 3 (g ∫ fine² ρ + g Var_ρ(near) + g ∫ coarse² ρ)` (`site_total_le`).
Summing over the sites with the block estimates `Σ_j γ_k(j) ≤ Γ ‖∇f‖²_{L²(Ω)}` gives
`g Σ_j Var_{ρ_j}(r_j f) ≤ (K_F λ^{K₀} + 3 C₂ ν K₀² Γ + 3 ε₀⁴ C_S) ‖∇f‖²_{L²(Ω)} + O(δ²)`,
`λ = e^{-c_h/2}`. Choose `K₀` (from `ε`), then `ν₀` (from `K₀`) and `ε₀`; finally `δ → 0`
by uniform continuity of `f`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace LTSmallExp.Comparison.AffineApprox

/-- The bound at one site, before summation. -/
theorem site_total_le {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    {c_h : ℝ} (hc0 : 0 < c_h) {N : ℕ} {h : ℝ} (hhN : h = N * Real.log 2) (hch : c_h / g ≤ h)
    {C₁ C₂ ν : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ν : 0 ≤ C₂ * ν) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {R : ℝ} (hR : 0 < R) {x : Plane} {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hs : support ρ ⊆ ball x (ε₀ * R))
    (hρp : eLpNorm ρ (ENNReal.ofReal (LTFixedRank.Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / LTFixedRank.Exps.Q g)))
    (hneut : ∀ u ∈ testFunctions, g * coreVar ρ u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2)
    {K₀ K₁ : ℕ} (hK : K₀ ≤ K₁) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ y ∈ ball x R, |f y - smoothOp (R * Real.exp (-((K₁ : ℝ) * h))) f y| ≤ δ) :
    g * coreVar ρ (affineRem R x f) ≤
      3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 *
          (4 * A * ∑ k ∈ Finset.Ico K₀ K₁, Real.exp (-((k : ℝ) * c_h / 2)) *
            blockGamma M N h R x F k + δ ^ 2) +
        C₂ * ν * (K₀ * ∑ k ∈ Finset.range K₀, blockGamma M N h R x F k) +
        ε₀ ^ 4 * bumpMass⁻¹ * smoothZ 1 R x F) := by
  have hs' : support ρ ⊆ ball x R := hs.trans (ball_subset_ball (by nlinarith))
  have hh0 : 0 ≤ h := by
    rw [hhN]; exact mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  have ha : 0 < R * Real.exp (-((K₀ : ℝ) * h)) := by positivity
  have hv := coreVar_affineRem_le hf hR hρ0 hρ1 hs' ha
  have h1 := site_fine_le hA hGN hM hg hg1 hc0 hhN hch hf hR hF hFf hρ0 hs' hC₁ hρp hK hδ0 hδ
  have h2 := site_near_le hM hhN hf hR hF hFf hs' hC₂ν hneut K₀
  have h3 := site_coarse_le hf hR hε₀ hε₀1 hF hFf hρ0 hρ1 hs
  have h30 : 0 ≤ ∫ y, (smoothOp R f y - affineApprox R x f y) ^ 2 * ρ y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hρ0 y)
  have h3' : g * ∫ y, (smoothOp R f y - affineApprox R x f y) ^ 2 * ρ y ≤
      ε₀ ^ 4 * bumpMass⁻¹ * smoothZ 1 R x F := (mul_le_of_le_one_left h30 hg1).trans h3
  calc g * coreVar ρ (affineRem R x f)
      ≤ g * (3 * ((∫ y, (f y - smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y) ^ 2 * ρ y) +
          coreVar ρ (fun y => smoothOp (R * Real.exp (-((K₀ : ℝ) * h))) f y - smoothOp R f y) +
          ∫ y, (smoothOp R f y - affineApprox R x f y) ^ 2 * ρ y)) :=
        mul_le_mul_of_nonneg_left hv hg.le
    _ ≤ _ := by linarith

theorem sum_Ico_exp_le {c : ℝ} (hc : 0 < c) (K₀ K₁ : ℕ) :
    ∑ k ∈ Finset.Ico K₀ K₁, Real.exp (-((k : ℝ) * c / 2)) ≤
      Real.exp (-(c / 2)) ^ K₀ * (1 - Real.exp (-(c / 2)))⁻¹ := by
  set r := Real.exp (-(c / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ k : ℕ, Real.exp (-((k : ℝ) * c / 2)) = r ^ k := fun k => by
    rw [hr, ← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
    (summable_geometric_of_lt_one hr0 hr1)

theorem sum_four_terms {ι : Type*} [Fintype ι] (S T Z : ι → ℝ) (a b c d : ℝ) :
    ∑ j, (a * S j + b + c * T j + d * Z j) =
      a * ∑ j, S j + Fintype.card ι * b + c * ∑ j, T j + d * ∑ j, Z j := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

theorem exists_pos_mul_sq_le {K : ℝ} (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ K * δ ^ 2 ≤ η := by
  have hK1 : 0 < K + 1 := by linarith
  have hd0 : 0 < min 1 (η / (K + 1)) := lt_min one_pos (div_pos hη hK1)
  have hd1 : min 1 (η / (K + 1)) ≤ 1 := min_le_left _ _
  have hd2 : min 1 (η / (K + 1)) ≤ η / (K + 1) := min_le_right _ _
  have hsq : min 1 (η / (K + 1)) ^ 2 ≤ η / (K + 1) := by nlinarith
  refine ⟨min 1 (η / (K + 1)), hd0, ?_⟩
  calc K * min 1 (η / (K + 1)) ^ 2 ≤ (K + 1) * (η / (K + 1)) :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) hK1.le
    _ = η := by field_simp

/-- Fine scales: `|f - φ_{R_j e^{-K h}} * f| ≤ δ` everywhere, for `K` large. -/
theorem exists_trunc_level {f : Plane → ℝ} (hf : f ∈ testFunctions) {ι : Type*} [Fintype ι]
    (R : ι → ℝ) (hR : ∀ j, 0 < R j) {N : ℕ} (hN : 1 ≤ N) (K₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kt : ℕ, K₀ ≤ Kt ∧ ∀ j y,
      |f y - smoothOp (R j * Real.exp (-((Kt : ℝ) * ((N : ℝ) * Real.log 2)))) f y| ≤ δ := by
  have huc := hf.2.uniformContinuous_of_continuous hf.1.continuous
  obtain ⟨εu, hεu, hεf⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ j, R j) / (16 * εu)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨max K₀ n, le_max_left _ _, fun j y => ?_⟩
  have hRj : R j ≤ ∑ j, R j := Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ j)
  have hRj0 := hR j
  have hexp : Real.exp (-(((max K₀ n : ℕ) : ℝ) * ((N : ℝ) * Real.log 2))) ≤
      ((2 : ℝ) ^ n)⁻¹ := by
    have e : Real.exp (-(((max K₀ n : ℕ) : ℝ) * ((N : ℝ) * Real.log 2))) =
        ((2 : ℝ) ^ (max K₀ n * N))⁻¹ := by
      rw [← exp_neg_nat_mul_log_two]; congr 2; push_cast; ring
    rw [e]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
    calc n ≤ max K₀ n := le_max_right _ _
      _ ≤ max K₀ n * N := Nat.le_mul_of_pos_right _ (by omega)
  refine abs_sub_smoothOp_le hf (by positivity) hδ.le (fun y y' hyy' => ?_) y
  have hyy : dist y y' < εu := by
    refine hyy'.trans_le ?_
    rw [div_lt_iff₀ (by positivity)] at hn
    have h2n : 0 < (2 : ℝ) ^ n := by positivity
    have h1 : R j * Real.exp (-(((max K₀ n : ℕ) : ℝ) * ((N : ℝ) * Real.log 2))) ≤
        R j * ((2 : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_left hexp hRj0.le
    have h2 : R j * ((2 : ℝ) ^ n)⁻¹ ≤ 16 * εu := by
      rw [mul_inv_le_iff₀ h2n]; nlinarith
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rw [← Real.dist_eq]
  exact (hεf hyy).le

/-- The square-function bounds used in (A2): `Σ_j γ_k(j) ≤ Γ Σ_b ‖F_b‖₂²` uniformly in `k`,
and `Σ_j Z_j ≤ C_S Σ_b ‖F_b‖₂²` for the smooth part. -/
theorem A2_square_bounds (M : ℝ) : ∃ Γ Cs : ℝ, 0 ≤ Γ ∧ 0 ≤ Cs ∧ ∀ (N : ℕ) (h : ℝ),
    Real.log 2 ≤ h → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated h x m → ∀ F : Fin 2 → Plane → ℝ, (∀ b, F b ∈ testFunctions) →
    (∀ k, ∑ j, blockGamma M N h (groupRad h (m j)) (x j) F k ≤ Γ * ∑ b, ∫ y, F b y ^ 2) ∧
    ∑ j, smoothZ 1 (groupRad h (m j)) (x j) F ≤ Cs * ∑ b, ∫ y, F b y ^ 2 := by
  choose Cθ hCθ0 hCθ using fun a => squareBound_of_mean_zero (theta_mem a) (integral_theta a)
  obtain ⟨CΔ, hCΔ0, hCΔ⟩ := squareBound_of_mean_zero bumpDiff_mem integral_bumpDiff
  choose Cd hCd0 hCd using fun a => squareBound_of_mean_zero (dbump_mem a) (integral_dbump a)
  obtain ⟨CB, hCB0, hCB⟩ := block_square_le
  have hCθ' : 0 ≤ ∑ a, Cθ a := Finset.sum_nonneg fun a _ => hCθ0 a
  have hCd' : 0 ≤ ∑ a, Cd a := Finset.sum_nonneg fun a _ => hCd0 a
  refine ⟨(1 + 72 * M ^ 2) * (2 * (2 * ((1 + 3 / 2) ^ 2 *
      (8 * (1 + 72 * M ^ 2) * (∑ a, Cθ a) + 8 * CΔ)))) + 2 * ((1 + 1 / 2 + 1) ^ 2 * CB),
    (1 + 2) ^ 2 * (2 * ∑ a, Cd a), by positivity, by positivity, ?_⟩
  intro N h hh ι _ x m hsep F hF
  have hF0 : 0 ≤ ∑ b, ∫ y, F b y ^ 2 :=
    Finset.sum_nonneg fun b _ => integral_nonneg fun y => sq_nonneg _
  have hθ : ∀ a, SquareBound h (∑ a, Cθ a) (theta a) := fun a =>
    (hCθ a h hh).mono (Finset.single_le_sum (fun a _ => hCθ0 a) (Finset.mem_univ a))
  have hd : ∀ a, SquareBound h (∑ a, Cd a) (dbump a) := fun a =>
    (hCd a h hh).mono (Finset.single_le_sum (fun a _ => hCd0 a) (Finset.mem_univ a))
  refine ⟨fun k => ?_, sum_smoothZ_le le_rfl x m hsep hF hd⟩
  have e1 := sum_blockBeta_le (N := N) M x m hsep hF hCθ' hCΔ0 hθ (hCΔ h hh) k
  have e2 := sum_blockE_le x m hsep hF (fun c hc S G hG => hCB c hc h hh S G hG) k
  have es : ∑ j, blockGamma M N h (groupRad h (m j)) (x j) F k =
      (1 + 72 * M ^ 2) * (2 * ∑ j, blockBeta M N (groupRad h (m j)) (x j) F k) +
        2 * ∑ j, blockE h (groupRad h (m j)) (x j) F k := by
    simp only [blockGamma, Finset.sum_add_distrib, Finset.mul_sum]
  rw [es]
  calc _ ≤ (1 + 72 * M ^ 2) * (2 * (2 * ((1 + 3 / 2) ^ 2 *
        (8 * (1 + 72 * M ^ 2) * (∑ a, Cθ a) + 8 * CΔ) * ∑ b, ∫ y, F b y ^ 2))) +
        2 * ((1 + 1 / 2 + 1) ^ 2 * (CB * ∑ b, ∫ y, F b y ^ 2)) := by gcongr
    _ = _ := by ring

/-- The choice of `K₀`, `ν₀` and `ε₀` in (A2). -/
theorem A2_choose_constants {A Γ Cs c_h C₁ C₂ ε : ℝ} (hA : 0 < A) (hΓ0 : 0 ≤ Γ)
    (hCs0 : 0 ≤ Cs) (hc : 0 < c_h) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∃ ν₀ ε₀ : ℝ, 0 < ν₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      48 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * A *
        (Real.exp (-(c_h / 2)) ^ K₀ * (1 - Real.exp (-(c_h / 2)))⁻¹ * Γ) ≤ ε / 3 ∧
      (∀ ν : ℝ, 0 ≤ ν → ν ≤ ν₀ → 3 * C₂ * ν * ((K₀ : ℝ) ^ 2 * Γ) ≤ ε / 3) ∧
      3 * ε₀ ^ 4 * bumpMass⁻¹ * Cs ≤ ε / 3 := by
  have hlam0 : 0 < Real.exp (-(c_h / 2)) := Real.exp_pos _
  have hlam1 : Real.exp (-(c_h / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  generalize Real.exp (-(c_h / 2)) = lam at hlam0 hlam1 ⊢
  generalize (1 - Real.exp (-(c_h / 4)))⁻¹ + 1 = W₀
  have hbM := bumpMass_pos
  have hKF0 : 0 ≤ 48 * C₁ * W₀ ^ 2 * A * ((1 - lam)⁻¹ * Γ) := by
    have : 0 ≤ (1 - lam)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ,
      48 * C₁ * W₀ ^ 2 * A * ((1 - lam)⁻¹ * Γ) * lam ^ K₀ ≤ ε / 3 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (div_pos (by positivity : 0 < ε / 3)
        (by positivity : 0 < 48 * C₁ * W₀ ^ 2 * A * ((1 - lam)⁻¹ * Γ) + 1)) hlam1
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [pow_pos hlam0 n]
  have hX : 0 ≤ 3 * bumpMass⁻¹ * Cs := by positivity
  have hK : (0 : ℝ) ≤ (K₀ : ℝ) ^ 2 * Γ := by positivity
  refine ⟨K₀, ε / (9 * C₂ * ((K₀ : ℝ) ^ 2 * Γ + 1)), min (1 / 2) (ε / (3 * (3 * bumpMass⁻¹ * Cs) + 1)),
    by positivity, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num),
    ?_, ?_, ?_⟩
  · calc _ = 48 * C₁ * W₀ ^ 2 * A * ((1 - lam)⁻¹ * Γ) * lam ^ K₀ := by ring
      _ ≤ ε / 3 := hK₀
  · intro ν hν0 hνν₀
    have e : 3 * C₂ * (ε / (9 * C₂ * ((K₀ : ℝ) ^ 2 * Γ + 1))) * ((K₀ : ℝ) ^ 2 * Γ) =
        ε / 3 * (((K₀ : ℝ) ^ 2 * Γ) / ((K₀ : ℝ) ^ 2 * Γ + 1)) := by
      field_simp; ring
    have h1 : ((K₀ : ℝ) ^ 2 * Γ) / ((K₀ : ℝ) ^ 2 * Γ + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    calc 3 * C₂ * ν * ((K₀ : ℝ) ^ 2 * Γ)
        ≤ 3 * C₂ * (ε / (9 * C₂ * ((K₀ : ℝ) ^ 2 * Γ + 1))) * ((K₀ : ℝ) ^ 2 * Γ) := by gcongr
      _ = _ := e
      _ ≤ ε / 3 * 1 := by gcongr
      _ = ε / 3 := mul_one _
  · set ε₀ := min (1 / 2) (ε / (3 * (3 * bumpMass⁻¹ * Cs) + 1)) with hε₀
    have hε₀0 : 0 ≤ ε₀ := (lt_min (by norm_num) (by positivity)).le
    have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have h4 : ε₀ ^ 4 ≤ ε₀ := pow_le_of_le_one hε₀0 hε₀1 (by norm_num)
    have h5 : ε₀ ≤ ε / (3 * (3 * bumpMass⁻¹ * Cs) + 1) := min_le_right _ _
    have h6 : 3 * bumpMass⁻¹ * Cs * (ε / (3 * (3 * bumpMass⁻¹ * Cs) + 1)) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 3 * ε₀ ^ 4 * bumpMass⁻¹ * Cs = 3 * bumpMass⁻¹ * Cs * ε₀ ^ 4 := by ring
      _ ≤ 3 * bumpMass⁻¹ * Cs * ε₀ := mul_le_mul_of_nonneg_left h4 hX
      _ ≤ 3 * bumpMass⁻¹ * Cs * (ε / (3 * (3 * bumpMass⁻¹ * Cs) + 1)) :=
          mul_le_mul_of_nonneg_left h5 hX
      _ ≤ ε / 3 := h6

/-- Summation of the site bounds. -/
theorem sum_sites_A2_le {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    {c_h : ℝ} (hc0 : 0 < c_h) {N : ℕ} {h : ℝ} (hhN : h = N * Real.log 2) (hch : c_h / g ≤ h)
    {C₁ C₂ ν : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ν : 0 ≤ C₂ * ν) {ι : Type*} [Fintype ι]
    (x : ι → Plane) (m : ι → ℤ) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ j b, ∀ y ∈ closedBall (x j) ((1 + 3 / 4) * groupRad h (m j)),
      F b y = fderiv ℝ f y (ev b))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (ρ : ι → Plane → ℝ) (hρ0 : ∀ j y, 0 ≤ ρ j y)
    (hρ1 : ∀ j, ∫ y, ρ j y = 1)
    (hρs : ∀ j, support (ρ j) ⊆ ball (x j) (ε₀ * groupRad h (m j)))
    (hρp : ∀ j, eLpNorm (ρ j) (ENNReal.ofReal (LTFixedRank.Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad h (m j) ^ (-2 / LTFixedRank.Exps.Q g)))
    (hneut : ∀ j, ∀ u ∈ testFunctions, g * coreVar (ρ j) u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2)
    {Γ Cs D : ℝ} (hΓ0 : 0 ≤ Γ) (hD0 : 0 ≤ D)
    (hγ : ∀ k, ∑ j, blockGamma M N h (groupRad h (m j)) (x j) F k ≤ Γ * D)
    (hS : ∑ j, smoothZ 1 (groupRad h (m j)) (x j) F ≤ Cs * D)
    {K₀ Kt : ℕ} (hKt : K₀ ≤ Kt) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j, ∀ y ∈ ball (x j) (groupRad h (m j)),
      |f y - smoothOp (groupRad h (m j) * Real.exp (-((Kt : ℝ) * h))) f y| ≤ δ) :
    g * ∑ j, coreVar (ρ j) (affineRem (groupRad h (m j)) (x j) f) ≤
      48 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * A *
          (Real.exp (-(c_h / 2)) ^ K₀ * (1 - Real.exp (-(c_h / 2)))⁻¹ * Γ) * D +
        3 * C₂ * ν * ((K₀ : ℝ) ^ 2 * Γ) * D + 3 * ε₀ ^ 4 * bumpMass⁻¹ * Cs * D +
        12 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * Fintype.card ι * δ ^ 2 := by
  have hsj := fun j => site_total_le hA hGN hM hg hg1 hc0 hhN hch hC₁ hC₂ν hf
    (groupRad_pos h (m j)) hF (hFf j) hε₀ hε₀1 (hρ0 j) (hρ1 j) (hρs j) (hρp j) (hneut j)
    hKt hδ0 (hδ j)
  have hSsum : ∑ j, ∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2)) *
      blockGamma M N h (groupRad h (m j)) (x j) F k ≤
      Real.exp (-(c_h / 2)) ^ K₀ * (1 - Real.exp (-(c_h / 2)))⁻¹ * (Γ * D) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2)) * (Γ * D) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hγ k) (Real.exp_pos _).le
      _ = (∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2))) * (Γ * D) := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_Ico_exp_le hc0 K₀ Kt) (mul_nonneg hΓ0 hD0)
  have hTsum : ∑ j, ∑ k ∈ Finset.range K₀, blockGamma M N h (groupRad h (m j)) (x j) F k ≤
      K₀ * (Γ * D) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ k ∈ Finset.range K₀, Γ * D := Finset.sum_le_sum fun k _ => hγ k
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbM := bumpMass_pos
  have q1 := mul_le_mul_of_nonneg_left hSsum
    (by positivity : (0 : ℝ) ≤ 3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (4 * A)))
  have q2 := mul_le_mul_of_nonneg_left hTsum
    (by positivity : (0 : ℝ) ≤ 3 * (C₂ * ν * K₀))
  have q3 := mul_le_mul_of_nonneg_left hS
    (by positivity : (0 : ℝ) ≤ 3 * (ε₀ ^ 4 * bumpMass⁻¹))
  rw [Finset.mul_sum]
  calc ∑ j, g * coreVar (ρ j) (affineRem (groupRad h (m j)) (x j) f)
      ≤ ∑ j, 3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 *
          (4 * A * ∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2)) *
            blockGamma M N h (groupRad h (m j)) (x j) F k + δ ^ 2) +
          C₂ * ν * (K₀ * ∑ k ∈ Finset.range K₀, blockGamma M N h (groupRad h (m j)) (x j) F k) +
          ε₀ ^ 4 * bumpMass⁻¹ * smoothZ 1 (groupRad h (m j)) (x j) F) :=
        Finset.sum_le_sum fun j _ => hsj j
    _ = ∑ j, (3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (4 * A)) *
          (∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2)) *
            blockGamma M N h (groupRad h (m j)) (x j) F k) +
          3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2) * δ ^ 2 +
          3 * (C₂ * ν * K₀) *
            (∑ k ∈ Finset.range K₀, blockGamma M N h (groupRad h (m j)) (x j) F k) +
          3 * (ε₀ ^ 4 * bumpMass⁻¹) * smoothZ 1 (groupRad h (m j)) (x j) F) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = 3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * (4 * A)) *
          (∑ j, ∑ k ∈ Finset.Ico K₀ Kt, Real.exp (-((k : ℝ) * c_h / 2)) *
            blockGamma M N h (groupRad h (m j)) (x j) F k) +
          Fintype.card ι * (3 * (4 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2) * δ ^ 2) +
          3 * (C₂ * ν * K₀) * (∑ j, ∑ k ∈ Finset.range K₀,
            blockGamma M N h (groupRad h (m j)) (x j) F k) +
          3 * (ε₀ ^ 4 * bumpMass⁻¹) * ∑ j, smoothZ 1 (groupRad h (m j)) (x j) F :=
        sum_four_terms _ _ _ _ _ _ _
    _ ≤ _ := by linarith only [q1, q2, q3]

/-- **(A2) from the sharp Gagliardo–Nirenberg inequality** (paper lines 1285–1287, 1312–1321). -/
theorem affine_A2_of_sharp (hsharp : ∃ A : ℝ, 0 < A ∧ SharpGN A) :
    ∀ c_h : ℝ, 0 < c_h → ∀ C₁ : ℝ, 0 < C₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∀ ε : ℝ, 0 < ε → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ N : ℕ, 1 ≤ N → c_h / g ≤ N * Real.log 2 →
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ ν₀ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated (N * Real.log 2) x m → ∀ ρ : ι → Plane → ℝ,
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j, support (ρ j) ⊆ ball (x j) (ε₀ * groupRad (N * Real.log 2) (m j))) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (LTFixedRank.Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad (N * Real.log 2) (m j) ^ (-2 / LTFixedRank.Exps.Q g))) →
    (∀ j, ∀ u ∈ testFunctions, g * coreVar (ρ j) u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2) →
    ∀ f ∈ testFunctions,
    g * ∑ j, coreVar (ρ j) (affineRem (groupRad (N * Real.log 2) (m j)) (x j) f)
      ≤ ε * ∫ y in siteRegion (N * Real.log 2) 1 x m, ‖fderiv ℝ f y‖ ^ 2 := by
  obtain ⟨A, hA, hGN⟩ := hsharp
  obtain ⟨M, _, hM⟩ := exists_deriv_smoothTransition_le
  obtain ⟨Γ, Cs, hΓ0, hCs0, hbd⟩ := A2_square_bounds M
  intro c_h hc C₁ hC₁ C₂ hC₂ ε hε
  obtain ⟨K₀, ν₀, ε₀, hν₀0, hε₀0, hε₀1, hp1, hp2, hp3⟩ :=
    A2_choose_constants hA hΓ0 hCs0 hc hC₁ hC₂ hε
  refine ⟨ν₀, hν₀0, ε₀, hε₀0, ?_⟩
  intro g hg hg1 N hN hch ν hν0 hνν₀ ι _ x m hsep ρ _ hρ0 hρ1 hρs hρp hneut f hf
  have hh : Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
    le_mul_of_one_le_left (Real.log_nonneg one_le_two) (by exact_mod_cast hN)
  obtain ⟨χ, hχ, hχ0, hχ1, hχΩ, hχB⟩ :=
    exists_region_cutoff ((N : ℝ) * Real.log 2) 1 zero_le_one x m
  have hF : ∀ b, cutGrad χ f b ∈ testFunctions := cutGrad_mem hχ hf
  have hFf : ∀ j b, ∀ y ∈ closedBall (x j) ((1 + 3 / 4) * groupRad ((N : ℝ) * Real.log 2) (m j)),
      cutGrad χ f b y = fderiv ℝ f y (ev b) := by
    intro j b y hy
    simp only [cutGrad, hχB j y hy, one_mul]
  have hΩ : MeasurableSet (siteRegion ((N : ℝ) * Real.log 2) 1 x m) :=
    (isOpen_iUnion fun j => isOpen_ball).measurableSet
  have hD0 : 0 ≤ ∫ y in siteRegion ((N : ℝ) * Real.log 2) 1 x m, ‖fderiv ℝ f y‖ ^ 2 :=
    setIntegral_nonneg hΩ fun y _ => sq_nonneg _
  have hDF := sum_integral_sq_cutGrad_le hΩ hχ hχ0 hχ1 hχΩ hf
  obtain ⟨hγ, hS⟩ := hbd N _ hh x m hsep (cutGrad χ f) hF
  generalize ∫ y in siteRegion ((N : ℝ) * Real.log 2) 1 x m, ‖fderiv ℝ f y‖ ^ 2 = D
    at hD0 hDF ⊢
  have hγ' := fun k => (hγ k).trans (mul_le_mul_of_nonneg_left hDF hΓ0)
  have hS' := hS.trans (mul_le_mul_of_nonneg_left hDF hCs0)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ0, hδη⟩ := exists_pos_mul_sq_le
    (K := 12 * C₁ * ((1 - Real.exp (-(c_h / 4)))⁻¹ + 1) ^ 2 * Fintype.card ι)
    (by positivity) hη
  obtain ⟨Kt, hKt, hδ⟩ := exists_trunc_level hf (fun j => groupRad ((N : ℝ) * Real.log 2) (m j))
    (fun j => groupRad_pos _ _) hN K₀ hδ0
  have hmain := sum_sites_A2_le (N := N) (h := (N : ℝ) * Real.log 2) hA hGN hM hg hg1 hc rfl
    hch hC₁.le (mul_nonneg hC₂.le hν0) x m hf hF hFf hε₀0 hε₀1 ρ hρ0 hρ1 hρs hρp hneut hΓ0
    hD0 hγ' hS' hKt hδ0.le (fun j y _ => hδ j y)
  have q1 := mul_le_mul_of_nonneg_right hp1 hD0
  have q2 := mul_le_mul_of_nonneg_right (hp2 ν hν0 hνν₀) hD0
  have q3 := mul_le_mul_of_nonneg_right hp3 hD0
  linarith only [hmain, q1, q2, q3, hδη]

end LTSmallExp.Comparison.AffineApprox
