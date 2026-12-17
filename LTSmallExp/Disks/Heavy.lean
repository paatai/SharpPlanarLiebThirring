import LTSmallExp.Disks.Avg
import LTSmallExp.Disks.Euler
import LTSmallExp.Disks.HeavyTools

/-!
# Heavy microscopic disks (paper, lines 399–405, 437–443)

Let `d₀(x) ≤ e^{120T}/2` and `Z(x) ≥ e^{-2/g}`, so that `F(x) ≥ c/g` by (el) (almost every such
`x`). Maximizing `F(y) e^{-|y - x|/g}` gives `|y - x| ≤ C g` and `F ≤ e^g F(y)` on `B(y, g²)`;
the disk Green inequality at radius `g²` and (avg) give `G₁ X(y) ≥ 1 - o(1)` for
`X = Z 1_{B(y,g²)}`.
The centered Green inequality at `x` has mean `O(α/g)` and contribution beyond `d/8` at most
`C b F_*`, `d = e^{-b/g}`; for small `b`, Hölder gives price `≥ c` on `B(x, d/8)`.
Plan: `docs/blueprint/disks.md`, Sections 4.4–4.5.

In detail, with `F = (Σ_j f_j²)^{1/2} ≤ F_* ≤ C/g` and `α = 1/log(1/g)`:

* `g F(x)² ≥ p λ₋ L₁ Z(x)^g ≥ c²/g` with `c² = c_L e^{-2}/2` (`λ₋ ≥ 1/2`, `L₁ ≥ c_L/g`);
* a maximizer `y` of `F(y) e^{-|y - x|/g}` has `c/g ≤ F(x) ≤ (C/g) e^{-|y - x|/g}`, hence
  `|y - x| ≤ (C/c) g`, and `F(y) ≥ F(x) ≥ c/g ≥ (c/C) F_*`;
* `exists_heavy_disk`: at `y`, `log(g²/t) ≤ K₀(t) = 2π G₁(t)` for `t < g² ≤ e^{-1}` gives
  `F(y) ≤ 4 ⨍_{B(y,2g²)} F + e^g F(y) G₁X(y)`, and (avg) bounds the mean by
  `4 C_avg α F_* ≤ 4 C_avg α (C/c) F(y)`;
* `le_integral_freeKernel_core`: at `x`, `log(2g²/t) ≤ K₀(t)` for `t < d/8` and
  `log(2g²/t) ≤ b/g` for `t ≥ d/8`; with `∫_{B(x,1)} Z ≤ C_u g` and (avg),
  `(c/C) F_* ≤ F(x) ≤ F_* (C_avg α + G₁(Z 1_{B(x,d/8)})(x) + C_u b/(2π))`, so
  `G₁(Z 1_{B(x,d/8)})(x) ≥ c/(2C)` for `C_avg α ≤ c/(4C)` and `b ≤ 2π c/(4 C C_u)`;
* Hölder, `G₁X(x) ≤ ‖G₁‖_Q ‖X‖_p` with `‖G₁‖_Q ≤ C/g` and `L₁ ≥ c_L/g`
  (`price_ge_of_le_integral_freeKernel`), turns this into `𝒫(Z 1_{B(x,d/8)}) ≥ c₁`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel)

/-- **The microscopic disk** (paper, lines 399–403): let `g² ≤ e^{-1}`. If a continuous
`0 ≤ F ≤ C/g` satisfies the disk Green inequality, `F(x) ≥ c/g`, and the means of `F` over the
disks of radius `2g²` centered within `(C/c) g` of `x` are at most `A` with `4A ≤ t c/g`, `t ≥ 0`,
`t + g ≤ δ ≤ 1`, then some `y` with `|x - y| ≤ (C/c) g` has `G₁(Z 1_{B(y,g²)})(y) ≥ 1 - δ`. -/
theorem exists_heavy_disk {g C c A t δ : ℝ} (hg : 0 < g) (hg2 : g ^ 2 ≤ Real.exp (-1))
    (hc : 0 < c) {Z : Plane → ℝ} (hZ : IsPot g Z) {F : Plane → ℝ} (hFc : Continuous F)
    (hF0 : ∀ z, 0 ≤ F z) (hFC : ∀ z, F z ≤ C / g)
    (hgreen : ∀ y r, 0 < r → F y ≤ (⨍ z in ball y r, F z) +
      (2 * Real.pi)⁻¹ * ∫ z in ball y r, Real.log (r / dist y z) * (Z z * F z))
    {x : Plane} (hFx : c / g ≤ F x)
    (hmean : ∀ y, dist x y ≤ C / c * g → ⨍ z in ball y (2 * g ^ 2), F z ≤ A)
    (hA : 4 * A ≤ t * (c / g)) (ht : 0 ≤ t) (htg : t + g ≤ δ) (hδ : δ ≤ 1) :
    ∃ y, dist x y ≤ C / c * g ∧ 1 - δ ≤ ∫ z, freeKernel 1 (y - z) * core Z y (g ^ 2) z := by
  obtain ⟨y, hxy, hFy, hloc⟩ := exists_near_max hFc hF0 hc hg hFC hFx
  have hFy0 : 0 < F y := lt_of_lt_of_le (by positivity) hFy
  have hr : (0 : ℝ) < g ^ 2 := by positivity
  have hq : (1 : ℝ) < 1 + g := by linarith
  have hm : ⨍ z in ball y (g ^ 2), F z ≤ 4 * A :=
    (setAverage_ball_le_four_mul hFc hF0 y hr).trans
      (mul_le_mul_of_nonneg_left (hmean y hxy) (by norm_num))
  have hl := setIntegral_log_mul_le (β := 0) (K := Real.exp g * F y) hq hr hg2 hr le_rfl
    (by rw [div_self hr.ne', Real.log_one]) (by positivity) hZ.measurable hZ.nonneg hZ.memLp
    hF0 y hloc
  rw [mul_zero, zero_mul, add_zero] at hl
  have h4A : 4 * A ≤ t * F y := hA.trans (mul_le_mul_of_nonneg_left hFy ht)
  have hstep : F y ≤ t * F y +
      Real.exp g * F y * ∫ z, freeKernel 1 (y - z) * core Z y (g ^ 2) z := by
    have := hgreen y (g ^ 2) hr
    linarith
  exact ⟨y, hxy, one_sub_le_of_le_mul_add hFy0 ht hg.le hstep htg hδ⟩

/-- **The price on the core disk** (paper, lines 437–443): let `0 < g ≤ 1/4`. If
`0 ≤ F ≤ F_* ≤ C/g` satisfies the Green inequality at `x` with radius `2g²`, `F(x) ≥ c/g`, the
mean of `F` over `B(x, 2g²)` is at most `t F_*` with `t ≤ c/(4C)`, `∫_{B(x,1)} Z ≤ C_u g` and
`C_u b/(2π) ≤ c/(4C)`, then `G₁(Z 1_{B(x,d/8)})(x) ≥ c/(2C)`, `d = e^{-b/g}`. -/
theorem le_integral_freeKernel_core {g b C c Cu t Fs : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) {Z : Plane → ℝ} (hZ : IsPot g Z) {F : Plane → ℝ}
    (hF0 : ∀ z, 0 ≤ F z) (hFs : ∀ z, F z ≤ Fs) (hFsC : Fs ≤ C / g) {x : Plane}
    (hgreen : F x ≤ (⨍ z in ball x (2 * g ^ 2), F z) +
      (2 * Real.pi)⁻¹ * ∫ z in ball x (2 * g ^ 2), Real.log (2 * g ^ 2 / dist x z) * (Z z * F z))
    (hFx : c / g ≤ F x) (hmean : ⨍ z in ball x (2 * g ^ 2), F z ≤ t * Fs)
    (ht : t ≤ c / (4 * C)) (hZ1 : ∫ z in ball x 1, Z z ≤ Cu * g)
    (hbCu : (2 * Real.pi)⁻¹ * Cu * b ≤ c / (4 * C)) :
    c / (2 * C) ≤ ∫ z, freeKernel 1 (x - z) * core Z x (coreRad b g / 8) z := by
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = coreRad b g / 8 := ⟨_, rfl⟩
  rw [← hρ_def]
  have hρ : 0 < ρ := by rw [hρ_def]; exact div_pos (coreRad_pos b g) (by norm_num)
  have hr : (0 : ℝ) < 2 * g ^ 2 := by positivity
  have hgg : g ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hg.le hg4 2
    have e : ((1 : ℝ) / 4) ^ 2 = 1 / 16 := by norm_num
    linarith
  have hre : 2 * g ^ 2 ≤ Real.exp (-1) := by linarith [quarter_le_exp_neg_one]
  have hβ : Real.log (2 * g ^ 2 / ρ) ≤ b / g := by
    rw [Real.log_le_iff_le_exp (div_pos hr hρ), div_le_iff₀ hρ, hρ_def, coreRad]
    have e : Real.exp (b / g) * (Real.exp (-b / g) / 8) = 1 / 8 := by
      rw [mul_div_assoc', ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    rw [e]
    linarith
  have hFx0 : 0 < F x := lt_of_lt_of_le (by positivity) hFx
  have hFs0 : 0 < Fs := lt_of_lt_of_le hFx0 (hFs x)
  have hq : (1 : ℝ) < 1 + g := by linarith
  have hl := setIntegral_log_mul_le (β := b / g) (K := Fs) hq hr hre hρ (by positivity) hβ
    hFs0.le hZ.measurable hZ.nonneg hZ.memLp hF0 x (fun z _ => hFs z)
  have hZ2 : ∫ z in ball x (2 * g ^ 2), Z z ≤ Cu * g := by
    refine (setIntegral_mono_set (integrableOn_ball_of_memLp hq.le hZ.memLp x 1)
      (Eventually.of_forall fun z => hZ.nonneg z) (Eventually.of_forall fun z hz => ?_)).trans hZ1
    exact ball_subset_ball (by linarith) hz
  have hE : (2 * Real.pi)⁻¹ * (b / g) * ∫ z in ball x (2 * g ^ 2), Z z ≤ c / (4 * C) := by
    have e : (2 * Real.pi)⁻¹ * (b / g) * (Cu * g) = (2 * Real.pi)⁻¹ * Cu * b := by field_simp
    calc (2 * Real.pi)⁻¹ * (b / g) * ∫ z in ball x (2 * g ^ 2), Z z
        ≤ (2 * Real.pi)⁻¹ * (b / g) * (Cu * g) := mul_le_mul_of_nonneg_left hZ2 (by positivity)
      _ = (2 * Real.pi)⁻¹ * Cu * b := e
      _ ≤ c / (4 * C) := hbCu
  have hFxs : c / C * Fs ≤ F x :=
    calc c / C * Fs ≤ c / C * (C / g) := mul_le_mul_of_nonneg_left hFsC (by positivity)
      _ = c / g := by field_simp
      _ ≤ F x := hFx
  have h := sub_sub_le_of_le_mul_add hFs0 hFxs hgreen hmean hl
  have e : c / C = c / (4 * C) + c / (4 * C) + c / (2 * C) := by field_simp; ring
  linarith

/-- **Heavy microscopic disks** (paper, lines 399–405, 437–443): near almost every point with
`Z ≥ e^{-2/g}` and `d₀ ≤ e^{120T}/2` there is a disk of radius `g²` whose Green potential at the
center is `≥ 1 - δ`, and the point carries price `≥ c₁` on its disk of radius `d/8`. -/
theorem heavy : ∃ C₀ b₀ c₁ : ℝ, 0 < C₀ ∧ 0 < b₀ ∧ 0 < c₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
          ∀ᵐ x, Real.exp (-2 / g) ≤ Z x →
            infDist x (wellSet g Z) ≤ Real.exp (120 * Scales.T g) / 2 →
              (∃ y, dist x y ≤ C₀ * g ∧
                1 - δ ≤ ∫ z, freeKernel 1 (y - z) * core Z y (g ^ 2) z) ∧
              c₁ ≤ price g (core Z x (coreRad b g / 8)) := by
  obtain ⟨C, hC, hel⟩ := el
  obtain ⟨Ca, hCa, havg⟩ := avg C hC
  obtain ⟨Cu, hCu, hunit⟩ := unit_disk
  obtain ⟨cL, hcL, hL⟩ := LTFixedRank.L1_lower
  obtain ⟨cP, hcP, hprice⟩ := price_ge_of_le_integral_freeKernel
  obtain ⟨c, hc_def⟩ : ∃ c, c = √(cL * Real.exp (-2) / 2) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  obtain ⟨a, ha_def⟩ : ∃ a, a = min (c / (2 * C)) 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := by rw [ha_def]; exact min_le_right _ _
  have hac : a ≤ c / (2 * C) := by rw [ha_def]; exact min_le_left _ _
  refine ⟨C / c, 2 * Real.pi * c / (4 * C * Cu), cP * a ^ 2, by positivity, by positivity,
    by positivity, fun δ hδ b hb hbb => ?_⟩
  obtain ⟨δ', hδ'_def⟩ : ∃ δ', δ' = min δ 1 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ'_def]; exact lt_min hδ one_pos
  have hδ'δ : δ' ≤ δ := by rw [hδ'_def]; exact min_le_left _ _
  have hδ'1 : δ' ≤ 1 := by rw [hδ'_def]; exact min_le_right _ _
  obtain ⟨K, hK_def⟩ : ∃ K, K = 4 * Ca * (C / c) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hK_def]; positivity
  obtain ⟨g₀, hg₀_def⟩ : ∃ g₀ : ℝ, g₀ = min (1 / 4) (min (c / (2 * C)) (δ' / 2)) := ⟨_, rfl⟩
  have hg₀ : 0 < g₀ := by
    rw [hg₀_def]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (c / (4 * C * Ca)) (δ' / (2 * K)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by positivity)
  have hbCu : (2 * Real.pi)⁻¹ * Cu * b ≤ c / (4 * C) :=
    calc (2 * Real.pi)⁻¹ * Cu * b ≤ (2 * Real.pi)⁻¹ * Cu * (2 * Real.pi * c / (4 * C * Cu)) := by
          gcongr
      _ = c / (4 * C) := by field_simp
  filter_upwards [hel, havg, Ioo_mem_nhdsGT hg₀, (tendsto_order.1 tendsto_alpha).2 η hη]
    with g hgel hgavg hg hgα n Cs lam ε Z hZ hε
  obtain ⟨hg0, hgg₀⟩ := hg
  have hg14 : g ≤ 1 / 4 := hgg₀.le.trans (by rw [hg₀_def]; exact min_le_left _ _)
  have hgC : g ≤ c / (2 * C) :=
    hgg₀.le.trans (by rw [hg₀_def]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hgδ : g ≤ δ' / 2 :=
    hgg₀.le.trans (by rw [hg₀_def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hg1 : g ≤ 1 := by linarith
  have hα0 : 0 ≤ alpha g := alpha_nonneg hg0 hg1
  have hαc : alpha g ≤ c / (4 * C * Ca) := hgα.le.trans (by rw [hη_def]; exact min_le_left _ _)
  have hαδ : alpha g ≤ δ' / (2 * K) := hgα.le.trans (by rw [hη_def]; exact min_le_right _ _)
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hq : (1 : ℝ) < 1 + g := by linarith
  have hg10 : g ^ 10 ≤ 1 / 8 :=
    calc g ^ 10 ≤ (1 / 4) ^ 10 := pow_le_pow_left₀ hg0.le hg14 10
      _ ≤ 1 / 8 := by norm_num
  have hε8 : ε ≤ 1 / 8 := hε.trans hg10
  have hlam : 1 / 2 ≤ lam - ε := by linarith [hZ.one_sub_le]
  obtain ⟨-, hunitZ⟩ := hunit hg0 hg1 hZ hε8
  have hg2e : g ^ 2 ≤ Real.exp (-1) := by
    have h := pow_le_pow_left₀ hg0.le hg14 2
    have e : ((1 : ℝ) / 4) ^ 2 = 1 / 16 := by norm_num
    linarith [quarter_le_exp_neg_one]
  obtain ⟨m, k, f, hk, hfc, hfeq, hfle, hflow, hfup⟩ := hgel n Cs lam ε Z hZ hε
  have hfields : ElFields g lam ε C Z m k f :=
    ⟨fun j => (hk j).1, fun j => (hk j).2, hfc, hfeq, hfle, hflow, hfup⟩
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]; exact (continuous_finsetSum _ fun j _ => (hfc j).pow 2).sqrt
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hCg : 0 < C / g := by positivity
  have hFC : ∀ y, F y ≤ C / g := fun y => by
    rw [hF]
    calc √(∑ j, f j y ^ 2) ≤ √((C / g) ^ 2) := Real.sqrt_le_sqrt (hfle y)
      _ = C / g := Real.sqrt_sq hCg.le
  have hfb : ∀ j, ∃ M, ∀ y, |f j y| ≤ M := fun j => ⟨C / g, fun y =>
    abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg (f i y))
      (Finset.mem_univ j)).trans (hfle y)) hCg.le⟩
  have hbdd : BddAbove (Set.range F) := ⟨C / g, by rintro _ ⟨y, rfl⟩; exact hFC y⟩
  obtain ⟨Fs, hFs_def⟩ : ∃ Fs, Fs = ⨆ y, F y := ⟨_, rfl⟩
  have hFs : ∀ y, F y ≤ Fs := fun y => hFs_def ▸ le_ciSup hbdd y
  have hFsC : Fs ≤ C / g := hFs_def ▸ ciSup_le hFC
  have hgreen : ∀ y r, 0 < r → F y ≤ (⨍ z in ball y r, F z) +
      (2 * Real.pi)⁻¹ * ∫ z in ball y r, Real.log (r / dist y z) * (Z z * F z) := by
    intro y r hr
    simpa only [hF] using sqrt_sum_sq_le_average_add (fun j => (hk j).1) hq hZp.measurable
      hZp.nonneg hZp.memLp hfc hfb hfeq y hr
  have hmean : ∀ y, infDist y (wellSet g Z) ≤ Real.exp (120 * Scales.T g) →
      ⨍ z in ball y (2 * g ^ 2), F z ≤ Ca * alpha g * Fs := by
    intro y hy
    rw [hFs_def]
    simpa only [hF] using hgavg n Cs lam ε Z hZ hε m k f hfields y hy
  have hexp1 : 1 ≤ Real.exp (120 * Scales.T g) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg hg0.le _))
  have hCcg : C / c * g ≤ 1 / 2 :=
    calc C / c * g ≤ C / c * (c / (2 * C)) := mul_le_mul_of_nonneg_left hgC (by positivity)
      _ = 1 / 2 := by field_simp
  have hKα : K * alpha g ≤ δ' / 2 :=
    calc K * alpha g ≤ K * (δ' / (2 * K)) := mul_le_mul_of_nonneg_left hαδ hK.le
      _ = δ' / 2 := by field_simp
  have hCaα : Ca * alpha g ≤ c / (4 * C) :=
    calc Ca * alpha g ≤ Ca * (c / (4 * C * Ca)) := mul_le_mul_of_nonneg_left hαc hCa.le
      _ = c / (4 * C) := by field_simp
  have hA : 4 * (Ca * alpha g * Fs) ≤ K * alpha g * (c / g) := by
    have h1 : Ca * alpha g * Fs ≤ Ca * alpha g * (C / g) :=
      mul_le_mul_of_nonneg_left hFsC (by positivity)
    have e : K * alpha g * (c / g) = 4 * (Ca * alpha g * (C / g)) := by
      rw [hK_def]; field_simp
    linarith
  filter_upwards [hflow] with x hx hZx hdist
  have hFx : c / g ≤ F x := by
    rw [hF, hc_def]
    exact div_le_sqrt_of_le_mul hg0 hcL hlam (hL g hg0 hg1) hZx hx
  have hmean' : ∀ y, dist x y ≤ C / c * g →
      ⨍ z in ball y (2 * g ^ 2), F z ≤ Ca * alpha g * Fs := by
    intro y hy
    refine hmean y ?_
    have := infDist_le_infDist_add_dist (s := wellSet g Z) (x := y) (y := x)
    rw [dist_comm] at hy
    linarith
  obtain ⟨y, hxy, hy⟩ := exists_heavy_disk hg0 hg2e hc hZp hFc hF0 hFC hgreen hFx hmean' hA
    (by positivity) (by linarith : K * alpha g + g ≤ δ') hδ'1
  refine ⟨⟨y, hxy, by linarith⟩, ?_⟩
  have hcore := le_integral_freeKernel_core hg0 hg14 hb hc hC hZp hF0 hFs hFsC
    (hgreen x (2 * g ^ 2) (by positivity)) hFx (hmean x (hdist.trans (by linarith))) hCaα
    (hunitZ x) hbCu
  exact hprice hg0 hg1 (isPot_core hZp x _) x ha0 ha1 (hac.trans hcore)

end LTSmallExp.Disks
