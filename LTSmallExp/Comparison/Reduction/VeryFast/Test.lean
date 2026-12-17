import LTSmallExp.Comparison.Reduction.VeryFast.Sum
import LTSmallExp.Comparison.Reduction.VeryFast.Sites
import LTSmallExp.Comparison.Reduction.VeryFast.Asymp

/-!
# Very fast sites: the bound for test functions (paper, Section 9, lines 1508–1529)

For a family `S` of sites with positive poles, a test function `φ`, `u = G_k s_R` and
`w = φ + u`,
`Σ_{j∈S} ∫ D_j w² ≤ e^{-cJ/2} (∫_{Ω_S} |∇φ|² + Σ_{j∈S} (A_j w)²)
  + C γ^{-C} δ^{1/p} Σ_j F_j + C_very Σ_{j∈S} (K/L_j)² m'_j [u]_j²`,
with `Ω_S = ⋃_{j∈S} B(x_j, 30K/p_j)` (`test_bound`). The disks are `B_j = B(x_j, R_j)` with the
dyadic radii of `Sites.lean`, `L = 8K`; `sum_bound` gives the estimate with the oscillation
bounds of `osc_site` on `LB_j ⊂ B(x_j, L_j/(4t_j))`, and the constants are absorbed as in
`Asymp.lean`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q r)
open LTFixedRank (L1 testFunctions)
open AffineApprox

/-- Functions between `0` and `V` are in every `L^q`. -/
theorem memLp_of_le_V {ι : Type*} {cfg : Config ι} {g : ℝ} (hb : cfg.Basic g) {F : Plane → ℝ}
    (hFm : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (hFV : ∀ y, F y ≤ cfg.V y) (q : ℝ≥0∞) :
    MemLp F q volume := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  obtain ⟨ρ, hρ⟩ := hb.V_compact.isBounded.subset_closedBall (0 : Plane)
  refine memLp_of_bound_of_vanish hFm (B := B) (x := 0) (s := ρ) (fun y => ?_) (fun y hy => ?_) q
  · rw [abs_of_nonneg (hF0 y)]; exact (hFV y).trans (hB ⟨y, rfl⟩)
  · refine hρ (subset_tsupport _ ?_)
    have h := lt_of_le_of_ne (hF0 y) (Ne.symm hy)
    exact (h.trans_le (hFV y)).ne'

theorem C_le_V {ι : Type*} (cfg : Config ι) (g : ℝ) (hV : ∀ y, 0 ≤ cfg.V y) (j : ι) (y : Plane) :
    cfg.C g j y ≤ cfg.V y :=
  (Set.indicator_le_self' (fun y _ => cfg.W_nonneg g y) y).trans (cfg.W_le_V g hV y)

/-- **(very)** for test functions, for any family `S` of sites with positive poles. -/
theorem test_bound (hosc : OscStatement) : ∃ Cv : ℝ, 0 < Cv ∧ ∃ C : ℝ, 0 < C ∧
    ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ S : Finset ι, (∀ j ∈ S, 0 < cfg.pl g j) → ∀ k : ℝ, 0 < k →
      ∀ f : Plane → ℝ, MemLp f 2 → ∀ φ ∈ testFunctions,
        ∑ j ∈ S, ∫ y, cfg.D g j y * (φ y + cfg.resField g k f y) ^ 2 ≤
          Real.exp (-(c / 2 * Scales.J g)) *
              ((∫ y in ⋃ j ∈ S, ball (cfg.x j) (30 * Scales.K g / cfg.pl g j),
                  ‖fderiv ℝ φ y‖ ^ 2) +
                ∑ j ∈ S, (∫ y, (φ y + cfg.resField g k f y) * dens (cfg.C g j) y) ^ 2) +
            C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * ∑ j, cfg.resWeight g f j +
            Cv * ∑ j ∈ S,
              (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j (cfg.resField g k f) := by
  obtain ⟨Co, hCo, Cf, hCf, cL₀, hcL₀, hsite⟩ := osc_site hosc
  obtain ⟨C₁, hC₁, C₃, hC₃, hsum⟩ := sum_bound
  obtain ⟨M, hM, hcore⟩ := coreBounds_of_template
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  refine ⟨Real.pi * (320 + 81920 * C₃) * Cf ^ 2, by positivity, Co + 1, by linarith, ?_⟩
  intro c β ν c₀ hc hβ hν hν2 hc₀
  set A₁ : ℝ := 16 * (5 + 1280 * C₃) with hA₁
  set A₂ : ℝ := 5 * (4000 * M + 1000) * C₁ * 8 ^ C₁ + 20480 * C₃ * (1 + M) with hA₂
  set A₄ : ℝ := 160 * (320 + 81920 * C₃) * Cf ^ 2 * (1 + 1 / cL₀) * Real.exp c₀ with hA₄
  set N : ℝ := 4 + 2 * C₁ + C₃ with hN
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₄0 : 0 ≤ A₄ := by positivity
  have hcLq : 0 < cL ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hcL _
  have ev8 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 8 * Scales.K g < c * Scales.J g := by
    filter_upwards [eventually_four_K_add_two_le (half_pos hc)] with g hg
    linarith
  filter_upwards [hsite c β ν c₀ hc hc₀, hcore β ν hβ hν hν2,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num),
    Scales.tendsto_K.eventually_ge_atTop 4,
    Selection.Extract.eventually_exp_neg_J_le (c := c) (C := 1 / 10) (N := 0) hc (by norm_num),
    Selection.Extract.eventually_exp_neg_J_le (c := c) (C := cL) (N := 0) hc hcL,
    Selection.Extract.eventually_exp_neg_J_le (c := c / 2) (C := 1 / 2) (N := 0) (half_pos hc)
      (by norm_num),
    ev8, eventually_master (c := c) (A := A₁ + A₂ + A₄) (N := N) hc (by positivity) hcLq]
    with g hsite_g hcore_g hgI hK4 hE10 hEcL he2 hKJ hmaster
  obtain ⟨hg0, hg3⟩ := hgI
  rw [Real.rpow_zero, mul_one] at hE10 hEcL he2
  intro ι _ cfg hb hh S hS k hk f hf φ hφ
  have hg1 : g ≤ 1 := by linarith
  have hK1 : 1 ≤ Scales.K g := by linarith
  have hK0 : 0 < Scales.K g := by linarith
  have hKg : Scales.K g ≤ g⁻¹ := K_le_inv hg0 hg1
  have hp := LTFixedRank.Exps.p_pos hg0
  have hQ0 : 0 ≤ 1 / Q g := (one_div_pos.2 (LTFixedRank.Exps.Q_pos hg0)).le
  set K := Scales.K g with hKdef
  set E := Real.exp (-(c * Scales.J g)) with hEdef
  set e2 := Real.exp (-(c / 2 * Scales.J g)) with he2def
  set e4 := Real.exp (-(c / 4 * Scales.J g)) with he4def
  set X := (E / cL) ^ ((3 : ℝ) / 4) with hXdef
  have hX : X = e2 * e4 / cL ^ ((3 : ℝ) / 4) := exp_div_rpow_eq hcL
  have hE0 : 0 < E := Real.exp_pos _
  have hX0 : 0 ≤ X := Real.rpow_nonneg (div_nonneg hE0.le hcL.le) _
  have he20 : 0 ≤ e2 := (Real.exp_pos _).le
  have he40 : 0 ≤ e4 := (Real.exp_pos _).le
  have hL₁ : cL ≤ L1 g := (le_div_self hcL.le hg0 hg1).trans (hL1 g hg0 hg1)
  set μ := 16 * K ^ 2 * X with hμ
  set μ₂ := 1000 * K ^ 2 * X with hμ₂
  set ν₂ := 250 * M * K ^ 2 with hν₂
  set L := 8 * K with hL
  set Ξ := oscConst g c₀ cL₀ with hΞ
  have hμ0 : 0 ≤ μ := by positivity
  have hΞ0 : 0 ≤ Ξ := by rw [hΞ, oscConst]; positivity
  /- The smallness conditions. -/
  have hgN : g ^ (-N) = g⁻¹ ^ 4 * g ^ (-C₁) * g ^ (-C₁) * g ^ (-C₃) := rpow_neg_N_eq hg0
  have hgN4 : g⁻¹ ^ 4 ≤ g ^ (-N) := by
    rw [hgN]
    have h1 := one_le_rpow_neg hg0 hg1 hC₁.le
    have h3 := one_le_rpow_neg hg0 hg1 hC₃.le
    have h4 : 0 ≤ g⁻¹ ^ 4 := by positivity
    calc g⁻¹ ^ 4 = g⁻¹ ^ 4 * 1 * 1 * 1 := by ring
      _ ≤ g⁻¹ ^ 4 * g ^ (-C₁) * g ^ (-C₁) * g ^ (-C₃) := by gcongr
  have hAsum : ∀ Ai : ℝ, Ai ≤ A₁ + A₂ + A₄ → ∀ P : ℝ, P ≤ Ai * g ^ (-N) → X * P ≤ e2 :=
    fun Ai hAi P hP => le_of_master hX hcLq he20 he40
      (hP.trans (mul_le_mul_of_nonneg_right hAi (Real.rpow_nonneg hg0.le _))) hmaster
  have hS1 : μ * (5 + 20 * L ^ 2 * C₃) ≤ e2 := by
    have e : μ * (5 + 20 * L ^ 2 * C₃) = X * (16 * K ^ 2 * (5 + 1280 * K ^ 2 * C₃)) := by
      rw [hμ, hL]; ring
    rw [e]
    exact hAsum A₁ (by linarith) _ ((loss₁_le hK1 hKg hC₃.le).trans
      (mul_le_mul_of_nonneg_left hgN4 hA₁0))
  have hS2 : 5 * (μ * ν₂ + μ₂) * C₁ * g ^ (-C₁) * L ^ C₁ +
      20 * L ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * μ ≤ e2 := by
    have e : 5 * (μ * ν₂ + μ₂) * C₁ * g ^ (-C₁) * L ^ C₁ +
        20 * L ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * μ =
        X * (5 * (16 * K ^ 2 * (250 * M * K ^ 2) + 1000 * K ^ 2) * C₁ * g ^ (-C₁) * (8 * K) ^ C₁ +
          20 * (8 * K) ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * (16 * K ^ 2)) := by
      rw [hμ, hν₂, hμ₂, hL]; ring
    rw [e]
    refine hAsum A₂ (by linarith) _ ?_
    rw [hgN]
    exact loss₂_le hg0 hg1 hK1 hKg hM.le hC₁.le hC₃.le
  have hS3 : μ * (10 + 2560 * K ^ 2 * C₃) ≤ 1 := by
    have e : μ * (10 + 2560 * K ^ 2 * C₃) = 2 * (μ * (5 + 20 * L ^ 2 * C₃)) := by
      rw [hL]; ring
    rw [e]; linarith
  have hS4 : μ * (320 + 81920 * C₃) * Cf ^ 2 * Ξ ≤ 1 := by
    have e : μ * (320 + 81920 * C₃) * Cf ^ 2 * Ξ =
        X * (16 * K ^ 2 * (320 + 81920 * C₃) * Cf ^ 2 *
          (2 * (1 + Real.pi * Scales.T₀ g ^ 2) * (1 + 1 / cL₀) * Real.exp (c₀ * K * g))) := by
      rw [hμ, hΞ, oscConst]; ring
    rw [e]
    have := hAsum A₄ (by linarith) _ ((loss₄_le hg0 hg1 hK0.le hKg (Scales.T₀_pos hg0).le
      (T₀_le_inv hg0 hg1) hc₀.le hcL₀ hC₃.le).trans (mul_le_mul_of_nonneg_left hgN4 hA₄0))
    linarith
  /- The configuration. -/
  have ht := hb.t_pos
  obtain ⟨B, hB⟩ := hb.V_bdd
  have hVB : ∀ y, cfg.V y ≤ B := fun y => hB ⟨y, rfl⟩
  have hV0 := hb.V_nonneg
  set u := cfg.resField g k f with hudef
  have hu : Continuous u := continuous_srcPot hk one_lt_two
    (by rw [ENNReal.ofReal_ofNat]; exact cfg.memLp_resSrc hb hf)
  have hpole : ∀ j ∈ S, cfg.t j / 2 ≤ cfg.pl g j ∧ cfg.pl g j ≤ 2 * cfg.t j := fun j hj =>
    half_le_and_le_two_mul (hS j hj) (ht j)
      ((hh.pole_close j).trans (hE10.trans log_two_gt_tenth.le))
  have hCB : ∀ j ∈ S, CoreBounds g M (cfg.pl g j) (cfg.x j) (cfg.C g j) := fun j hj =>
    hcore_g _ _ _ _ (ht j) (cfg.measurable_C g hb j) (cfg.C_nonneg g j) (hh.template j) (hS j hj)
      ((hh.pole_close j).trans hE10)
  set R : ι → ℝ := fun j => groupRad (Real.log 2) (groupIdx (cfg.pl g j)) with hRdef
  have hR0 : ∀ j, 0 < R j := fun j => groupRad_pos _ _
  have hRpl : ∀ j ∈ S, R j < 1 / cfg.pl g j := fun j hj => groupRad_groupIdx_lt (hS j hj)
  have hRt : ∀ j ∈ S, R j < 2 / cfg.t j := fun j hj => (hRpl j hj).trans_le (by
    rw [div_le_div_iff₀ (hS j hj) (ht j)]; linarith [(hpole j hj).1])
  have hRt' : ∀ j ∈ S, 1 / (4 * cfg.t j) ≤ R j := fun j hj => le_trans (by
    rw [div_le_div_iff₀ (by linarith [ht j]) (by linarith [hS j hj])]
    linarith [(hpole j hj).2]) (half_inv_le_groupRad_groupIdx (hS j hj))
  have hap4 : ∀ j, 2 * K / cfg.t j ≤ cfg.aper j / cfg.t j / 4 := fun j => by
    rw [show cfg.aper j / cfg.t j / 4 = cfg.aper j / 4 / cfg.t j by ring]
    exact div_le_div_of_nonneg_right (by linarith [hKJ.trans_le (hh.aper_ge j)]) (ht j).le
  have hKap : ∀ j, (K / cfg.aper j) ^ 2 ≤ 1 := fun j => by
    have h8 := hKJ.trans_le (hh.aper_ge j)
    have : K / cfg.aper j ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    exact pow_le_one₀ (div_nonneg hK0.le (by linarith)) this
  /- Oscillation constants. -/
  have hΛex := fun j => hsite_g ι cfg hb hh j k hk f hf
  choose Λ hΛ0 hΛ2 hΛosc using hΛex
  have hF0 : ∀ j, 0 ≤ cfg.resWeight g f j := fun j =>
    integral_nonneg fun y => mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  set Ej : ι → ℝ := fun j =>
    Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j with hEjdef
  have hEj0 : ∀ j, 0 ≤ Ej j := fun j => mul_nonneg (mul_nonneg (mul_nonneg hCo.le
    (Real.rpow_nonneg hg0.le _)) (Real.rpow_nonneg (Real.exp_pos _).le _)) (hF0 j)
  set O : S → ℝ := fun j => √(Ej j) + Λ j * (4 * K / cfg.t j) with hOdef
  set dd : S → ℝ := fun j => √(Ej j) + Λ j * (4 / cfg.t j) with hdddef
  /- The hypotheses of `sum_bound`. -/
  have hsep : GroupSeparated (Real.log 2) (fun j : S => cfg.x j)
      (fun j : S => groupIdx (cfg.pl g j)) :=
    groupSeparated_of_sep (fun j : S => cfg.x j) (fun j : S => cfg.t j) (fun j : S => cfg.pl g j)
      hK4 (fun j => ht j) (fun j => hS j j.2) (fun j => (hpole j j.2).1)
      (fun i j hij h => hh.sep_center i j (fun e => hij (Subtype.ext e)) h)
  have hDsupp : ∀ (j : S) y, cfg.D g j y ≠ 0 → y ∈ ball (cfg.x j) (L * R j) := fun j y hy => by
    have h1 := hh.inner_support j y hy
    have h2 : 2 * K / cfg.t j ≤ L * R j := by
      calc 2 * K / cfg.t j = 8 * K * (1 / (4 * cfg.t j)) := by field_simp; ring
        _ ≤ 8 * K * R j := mul_le_mul_of_nonneg_left (hRt' j j.2) (by positivity)
    exact mem_ball.2 (h1.trans_le h2)
  have hDmem : ∀ j q, MemLp (cfg.D g j) q volume := fun j q =>
    memLp_of_le_V hb (cfg.measurable_D g hb j) (cfg.D_nonneg g j) (cfg.D_le_V g hV0 j) q
  have hDi : ∀ j, Integrable (cfg.D g j) := fun j => memLp_one_iff_integrable.1 (hDmem j 1)
  have hρsupp : ∀ (j : S) y, dens (cfg.C g j) y ≠ 0 → y ∈ ball (cfg.x j) (R j) := fun j y hy => by
    have h1 := coreDens_ne_zero (hCB j j.2) hy
    have hpl := hS j j.2
    have h2 : 1 / (100 * cfg.pl g j) < R j := lt_of_lt_of_le
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
      (half_inv_le_groupRad_groupIdx hpl)
    exact mem_ball.2 (h1.trans_lt h2)
  have hρp : ∀ j : S, MemLp (dens (cfg.C g j)) (ENNReal.ofReal (p g)) volume := fun j =>
    memLp_coreDens (hCB j j.2) (fun y => (C_le_V cfg g hV0 j y).trans (hVB y)) _
  have hρI : ∀ j : S, (∫ y, dens (cfg.C g j) y ^ p g) ^ (1 / p g) ≤
      M * cfg.pl g j ^ (2 / Q g) := fun j => integral_rpow_coreDens_le hg0 hM.le (hCB j j.2)
  have hρnorm : ∀ j : S, eLpNorm (dens (cfg.C g j)) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal (M * R j ^ (-2 / Q g)) := fun j => by
    rw [(hρp j).eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Real.norm_of_nonneg (coreDens_nonneg (hCB j j.2) _)]
    rw [← one_div]
    refine (hρI j).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    have hpl := hS j j.2
    have hRinv : cfg.pl g j ≤ (R j)⁻¹ := by
      have := hRpl j j.2
      rw [lt_div_iff₀ hpl] at this
      rw [le_inv_comm₀ hpl (hR0 j)]
      rw [inv_eq_one_div, le_div_iff₀ hpl]
      linarith
    rw [neg_div, Real.rpow_neg (hR0 j).le, ← Real.inv_rpow (hR0 j).le]
    exact Real.rpow_le_rpow hpl.le hRinv (div_nonneg zero_le_two (LTFixedRank.Exps.Q_pos hg0).le)
  have hmass : ∀ j : S, ∫ y, cfg.D g j y ≤ μ := fun j => by
    have h1 := integral_le_rpow_mul_volume hg0
      (measure_ball_lt_top (x := cfg.x j) (r := 2 * K / cfg.t j)).ne (cfg.D_nonneg g j)
      (fun y hy => mem_ball.2 (hh.inner_support j y hy)) (hDmem j _)
    have h2 := rpow_integral_mul_volume_le hg0 hg1 hE0.le (ht j) (by positivity : (0 : ℝ) ≤ 2 * K)
      (cfg.D_nonneg g j) (hh.inner_price j) (cfg.x j)
    have h3 := mass_factor_le hg0 hg3 hE0 hcL hL₁ hEcL
      (by positivity : (0 : ℝ) ≤ Real.pi * (2 * K) ^ 2)
    have h4 : 1 + Real.pi * (2 * K) ^ 2 ≤ 16 * K ^ 2 := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      have hpi : Real.pi * K ^ 2 ≤ 315 / 100 * K ^ 2 :=
        mul_le_mul_of_nonneg_right (by have := Real.pi_lt_d2; norm_num at this ⊢; linarith)
          (sq_nonneg K)
      have e : Real.pi * (2 * K) ^ 2 = 4 * (Real.pi * K ^ 2) := by ring
      rw [e]; linarith
    calc ∫ y, cfg.D g j y ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ X * (16 * K ^ 2) := mul_le_mul_of_nonneg_left h4 hX0
      _ = μ := by rw [hμ]; ring
  have hmassD : ∀ j : S, (∫ y, cfg.D g j y ^ p g) ^ (1 / p g) *
      (volume (ball (cfg.x j) (L * R j))).toReal ^ (1 / Q g) ≤ μ₂ := fun j => by
    have hvol : (volume (ball (cfg.x j) (L * R j))).toReal ≤
        (volume (ball (cfg.x j) (16 * K / cfg.t j))).toReal := by
      have hLR0 : 0 ≤ L * R j := by have := hR0 j; positivity
      rw [volume_ball_toReal _ hLR0, volume_ball_toReal _ (by have := ht j; positivity)]
      have : L * R j ≤ 16 * K / cfg.t j := by
        calc L * R j ≤ 8 * K * (2 / cfg.t j) :=
              mul_le_mul_of_nonneg_left (hRt j j.2).le (by positivity)
          _ = 16 * K / cfg.t j := by ring
      gcongr
    have h2 := rpow_integral_mul_volume_le hg0 hg1 hE0.le (ht j)
      (by positivity : (0 : ℝ) ≤ 16 * K) (cfg.D_nonneg g j) (hh.inner_price j) (cfg.x j)
    have h3 := mass_factor_le hg0 hg3 hE0 hcL hL₁ hEcL
      (by positivity : (0 : ℝ) ≤ Real.pi * (16 * K) ^ 2)
    have h4 : 1 + Real.pi * (16 * K) ^ 2 ≤ 1000 * K ^ 2 := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      have hpi : Real.pi * K ^ 2 ≤ 315 / 100 * K ^ 2 :=
        mul_le_mul_of_nonneg_right (by have := Real.pi_lt_d2; norm_num at this ⊢; linarith)
          (sq_nonneg K)
      have e : Real.pi * (16 * K) ^ 2 = 256 * (Real.pi * K ^ 2) := by ring
      rw [e]; linarith
    have hI0 : 0 ≤ (∫ y, cfg.D g j y ^ p g) ^ (1 / p g) :=
      Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (cfg.D_nonneg g j y) _) _
    calc _ ≤ (∫ y, cfg.D g j y ^ p g) ^ (1 / p g) *
          (volume (ball (cfg.x j) (16 * K / cfg.t j))).toReal ^ (1 / Q g) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol hQ0) hI0
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ X * (1000 * K ^ 2) := mul_le_mul_of_nonneg_left h4 hX0
      _ = μ₂ := by rw [hμ₂]; ring
  have hmassρ : ∀ j : S, (∫ y, cfg.D g j y) * (∫ y, dens (cfg.C g j) y ^ p g) ^ (1 / p g) *
      (volume (ball (cfg.x j) (L * R j))).toReal ^ (1 / Q g) ≤ μ * ν₂ := fun j => by
    have h1 := core_norm_mul_volume_le hg0 hM.le (hS j j.2) (hR0 j) (hRpl j j.2).le hK1 (hρI j)
      (cfg.x j)
    have hI0 : 0 ≤ (∫ y, dens (cfg.C g j) y ^ p g) ^ (1 / p g) :=
      Real.rpow_nonneg (integral_nonneg fun y =>
        Real.rpow_nonneg (coreDens_nonneg (hCB j j.2) y) _) _
    rw [mul_assoc]
    exact mul_le_mul (hmass j) h1 (mul_nonneg hI0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hμ0
  have hball : ∀ (j : ι) y, dist y (cfg.x j) < 2 * K / cfg.t j →
      y ∈ ball (cfg.x j) (cfg.aper j / cfg.t j / 4) := fun j y hy =>
    mem_ball.2 (hy.trans_le (hap4 j))
  have hRK : ∀ j ∈ S, R j ≤ 2 * K / cfg.t j := fun j hj =>
    (hRt j hj).le.trans (div_le_div_of_nonneg_right (by linarith) (ht j).le)
  have hO : ∀ (j : S) y, cfg.D g j y ≠ 0 → ∀ z ∈ ball (cfg.x j) (R j), |u y - u z| ≤ O j :=
    fun j y hy z hz => by
    have hy' := hh.inner_support j y hy
    have hz' : dist z (cfg.x j) < 2 * K / cfg.t j := (mem_ball.1 hz).trans_le (hRK j j.2)
    have hosc := hΛosc j y (hball j y hy') z (hball j z hz')
    have hd : dist y z ≤ 4 * K / cfg.t j := by
      calc dist y z ≤ dist y (cfg.x j) + dist z (cfg.x j) := dist_triangle_right _ _ _
        _ ≤ 2 * K / cfg.t j + 2 * K / cfg.t j := add_le_add hy'.le hz'.le
        _ = 4 * K / cfg.t j := by ring
    calc |u y - u z| ≤ _ := hosc
      _ ≤ √(Ej j) + Λ j * (4 * K / cfg.t j) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd (hΛ0 j))
  have hdd : ∀ j : S, ∀ y ∈ ball (cfg.x j) (R j), ∀ y' ∈ ball (cfg.x j) (R j),
      |u y - u y'| ≤ dd j := fun j y hy y' hy' => by
    have h1 : dist y (cfg.x j) < 2 * K / cfg.t j := (mem_ball.1 hy).trans_le (hRK j j.2)
    have h2 : dist y' (cfg.x j) < 2 * K / cfg.t j := (mem_ball.1 hy').trans_le (hRK j j.2)
    have hosc := hΛosc j y (hball j y h1) y' (hball j y' h2)
    have hd : dist y y' ≤ 4 / cfg.t j := by
      calc dist y y' ≤ dist y (cfg.x j) + dist y' (cfg.x j) := dist_triangle_right _ _ _
        _ ≤ R j + R j := add_le_add (mem_ball.1 hy).le (mem_ball.1 hy').le
        _ ≤ 2 / cfg.t j + 2 / cfg.t j := add_le_add (hRt j j.2).le (hRt j j.2).le
        _ = 4 / cfg.t j := by ring
    calc |u y - u y'| ≤ _ := hosc
      _ ≤ √(Ej j) + Λ j * (4 / cfg.t j) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd (hΛ0 j))
  /- `sum_bound`. -/
  have key := hsum g hg0 hg1 L (by linarith) M μ μ₂ ν₂ hM.le hμ0 (by positivity) (by positivity)
    (fun j : S => cfg.x j) (fun j : S => groupIdx (cfg.pl g j)) hsep
    (fun j : S => cfg.D g j) (fun j : S => dens (cfg.C g j)) O dd u hu
    (fun j y => cfg.D_nonneg g j y) hDsupp (fun j => hDmem j _) (fun j => hDi j)
    (fun j => measurable_coreDens (hCB j j.2)) (fun j => coreDens_nonneg (hCB j j.2))
    (fun j => integral_coreDens (hCB j j.2)) hρsupp hρp hρnorm hmass hmassρ hmassD hO hdd φ hφ
  /- The three terms. -/
  set Am : ι → ℝ := fun j => (∫ y, (φ y + u y) * dens (cfg.C g j) y) ^ 2 with hAmdef
  have hT1 : (5 + 20 * L ^ 2 * C₃) *
      ∑ j : S, (∫ y, cfg.D g j y) * (∫ y, (φ y + u y) * dens (cfg.C g j) y) ^ 2 ≤
      e2 * ∑ j ∈ S, Am j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (5 + 20 * L ^ 2 * C₃) * (∫ y, cfg.D g j y) ≤ e2 := by
      calc (5 + 20 * L ^ 2 * C₃) * (∫ y, cfg.D g j y) ≤ (5 + 20 * L ^ 2 * C₃) * μ :=
            mul_le_mul_of_nonneg_left (hmass j) (by positivity)
        _ = μ * (5 + 20 * L ^ 2 * C₃) := mul_comm _ _
        _ ≤ e2 := hS1
    calc (5 + 20 * L ^ 2 * C₃) * ((∫ y, cfg.D g j y) * Am j)
        = (5 + 20 * L ^ 2 * C₃) * (∫ y, cfg.D g j y) * Am j := by ring
      _ ≤ e2 * Am j := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hT2 : ∑ j : S, (∫ y, cfg.D g j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2) ≤
      (Co + 1) * g ^ (-(Co + 1)) * Scales.δ c₀ g ^ (1 / p g) * ∑ j, cfg.resWeight g f j +
        Real.pi * (320 + 81920 * C₃) * Cf ^ 2 * ∑ j ∈ S,
          (K / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u := by
    have hδ0 : 0 ≤ Scales.δ c₀ g ^ (1 / p g) := by unfold Scales.δ; positivity
    have hcoef : Co * g ^ (-Co) + 1 ≤ (Co + 1) * g ^ (-(Co + 1)) := by
      have h1 := rpow_neg_le_rpow_neg hg0 hg1 (show Co ≤ Co + 1 by linarith)
      have h2 := one_le_rpow_neg hg0 hg1 (show (0 : ℝ) ≤ Co + 1 by linarith)
      have h3 : Co * g ^ (-Co) ≤ Co * g ^ (-(Co + 1)) := mul_le_mul_of_nonneg_left h1 hCo.le
      have e : (Co + 1) * g ^ (-(Co + 1)) = Co * g ^ (-(Co + 1)) + g ^ (-(Co + 1)) := by ring
      rw [e]; linarith
    have hsite_j : ∀ j : S, (∫ y, cfg.D g j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2) ≤
        (Co + 1) * g ^ (-(Co + 1)) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j +
          Real.pi * (320 + 81920 * C₃) * Cf ^ 2 *
            ((K / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u) := fun j => by
      have hm0 : 0 ≤ ∫ y, cfg.D g j y := integral_nonneg (cfg.D_nonneg g j)
      have hap0 : 0 < cfg.aper j := by linarith [hKJ.trans_le (hh.aper_ge j)]
      have hm1 : (∫ y, cfg.D g j y) * (10 + 2560 * K ^ 2 * C₃) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hmass j) (by positivity)).trans hS3
      have h := site_osc_arith (Am := cfg.apMeanSq j u)
        (H := Ξ * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) hm0 (hEj0 j) (ht j) hap0
        hC₃.le (hΛ2 j) hm1
      have hH : (∫ y, cfg.D g j y) * (320 + 81920 * C₃) * Cf ^ 2 * (K / cfg.aper j) ^ 2 *
          (Ξ * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) ≤
          Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j := by
        have hb1 : (∫ y, cfg.D g j y) * (320 + 81920 * C₃) * Cf ^ 2 * Ξ ≤ 1 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hmass j) (by positivity)) (sq_nonneg _)) hΞ0).trans hS4
        have hpos : 0 ≤ Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j := mul_nonneg hδ0 (hF0 j)
        have hq : 0 ≤ (∫ y, cfg.D g j y) * (320 + 81920 * C₃) * Cf ^ 2 * Ξ := by positivity
        calc (∫ y, cfg.D g j y) * (320 + 81920 * C₃) * Cf ^ 2 * (K / cfg.aper j) ^ 2 *
            (Ξ * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j)
            = ((∫ y, cfg.D g j y) * (320 + 81920 * C₃) * Cf ^ 2 * Ξ) * (K / cfg.aper j) ^ 2 *
              (Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by ring
          _ ≤ 1 * 1 * (Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by
            gcongr
            exact hKap j
          _ = Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j := by ring
      have hE : Ej j + Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j ≤
          (Co + 1) * g ^ (-(Co + 1)) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j := by
        have e : Ej j + Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j =
            (Co * g ^ (-Co) + 1) * (Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by
          rw [hEjdef]; ring
        rw [e]
        calc (Co * g ^ (-Co) + 1) * (Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j)
            ≤ (Co + 1) * g ^ (-(Co + 1)) * (Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ0 (hF0 j))
          _ = _ := by ring
      have hmp : cfg.mp g j = ∫ y, cfg.D g j y := rfl
      rw [hmp]
      calc (∫ y, cfg.D g j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2) ≤ _ := h
        _ ≤ _ := by linarith
    calc ∑ j : S, (∫ y, cfg.D g j y) * (5 * O j ^ 2 + 20 * L ^ 2 * C₃ * dd j ^ 2)
        ≤ ∑ j : S, ((Co + 1) * g ^ (-(Co + 1)) * Scales.δ c₀ g ^ (1 / p g) *
            cfg.resWeight g f j + Real.pi * (320 + 81920 * C₃) * Cf ^ 2 *
              ((K / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u)) :=
          Finset.sum_le_sum fun j _ => hsite_j j
      _ = (Co + 1) * g ^ (-(Co + 1)) * Scales.δ c₀ g ^ (1 / p g) *
            ∑ j ∈ S, cfg.resWeight g f j + Real.pi * (320 + 81920 * C₃) * Cf ^ 2 *
              ∑ j ∈ S, (K / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u := by
          rw [Finset.sum_coe_sort S (fun j => (Co + 1) * g ^ (-(Co + 1)) *
            Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j + Real.pi * (320 + 81920 * C₃) *
              Cf ^ 2 * ((K / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u)),
            Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hF0 i)
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hg0.le _)) hδ0)) (le_refl _)
  have hT3 : (5 * (μ * ν₂ + μ₂) * C₁ * g ^ (-C₁) * L ^ C₁ +
      20 * L ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * μ) *
      (∫ y in siteRegion (Real.log 2) L (fun j : S => cfg.x j)
        (fun j : S => groupIdx (cfg.pl g j)), ‖fderiv ℝ φ y‖ ^ 2) ≤
      e2 * ∫ y in ⋃ j ∈ S, ball (cfg.x j) (30 * K / cfg.pl g j), ‖fderiv ℝ φ y‖ ^ 2 := by
    have hsub : siteRegion (Real.log 2) L (fun j : S => cfg.x j)
        (fun j : S => groupIdx (cfg.pl g j)) ⊆
        ⋃ j ∈ S, ball (cfg.x j) (30 * K / cfg.pl g j) := by
      intro y hy
      simp only [siteRegion, mem_iUnion] at hy ⊢
      obtain ⟨j, hj⟩ := hy
      refine ⟨j, j.2, ?_⟩
      have hpl := hS j j.2
      have h1 : (L + 1) * R j ≤ 30 * K / cfg.pl g j := by
        calc (L + 1) * R j ≤ (L + 1) * (1 / cfg.pl g j) :=
              mul_le_mul_of_nonneg_left (hRpl j j.2).le (by positivity)
          _ ≤ 30 * K * (1 / cfg.pl g j) :=
              mul_le_mul_of_nonneg_right (by rw [hL]; linarith) (by positivity)
          _ = 30 * K / cfg.pl g j := by ring
      exact ball_subset_ball h1 hj
    have hint := (LTFixedRank.integrable_norm_fderiv_sq_of_mem hφ).integrableOn
      (s := ⋃ j ∈ S, ball (cfg.x j) (30 * K / cfg.pl g j))
    have hI0 : 0 ≤ ∫ y in siteRegion (Real.log 2) L (fun j : S => cfg.x j)
        (fun j : S => groupIdx (cfg.pl g j)), ‖fderiv ℝ φ y‖ ^ 2 :=
      integral_nonneg fun y => sq_nonneg _
    calc _ ≤ e2 * ∫ y in siteRegion (Real.log 2) L (fun j : S => cfg.x j)
          (fun j : S => groupIdx (cfg.pl g j)), ‖fderiv ℝ φ y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hS2 hI0
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hint
          (Eventually.of_forall fun y => sq_nonneg _) hsub.eventuallySubset) he20
  /- Assembly. -/
  have hLHS : ∑ j ∈ S, ∫ y, cfg.D g j y * (φ y + u y) ^ 2 =
      ∑ j : S, ∫ y, cfg.D g j y * (φ y + u y) ^ 2 :=
    (Finset.sum_coe_sort S (fun j => ∫ y, cfg.D g j y * (φ y + u y) ^ 2)).symm
  rw [hLHS]
  refine key.trans ?_
  linarith [hT1, hT2, hT3]

end LTSmallExp.Comparison.VeryFast
