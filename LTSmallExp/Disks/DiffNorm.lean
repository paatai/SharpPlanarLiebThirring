import LTSmallExp.Disks.Empty
import LTSmallExp.Disks.DiffNormKernel

/-!
# The diffuse norm (paper, lines 449–453)

Let `R ≤ Z` with `R ≤ e^{-2/g}` almost everywhere within `e^{100T}` of `K`, and
`k = e^{-30T}`. Every disk of radius `1/k` has `R`-mass at most `α^{-10} g`, by (empty) or by the
pointwise bound; every disk of radius `g⁴` has `‖B_{R 1_{B(y,g⁴)}}(1)‖ ≤ 1 - α` (for centers off
`K` by monotonicity, on `K` by the pointwise bound). Averaging over these disks at momentum one,
with the nonnegative remainder kernel `G_k - G₁ w` handled by Schur's test (covering by disks of
radius `1/k` and exponential decay, `O(α^{-10} g (1 + L + T)) = o(α)`), gives
`‖B_R(k)‖ ≤ 1 - α/2 ≤ 1 - √g`.

* `norm_bsMul_indicator_le_one_sub_alpha`: `‖B_{R 1_{B(y,g⁴)}}(1)‖ ≤ 1 - α` for every `y`; on `K`
  by (BS), since `L₁ ∫_{B(y,g⁴)} R^p ≤ L₁ π g⁸ ≤ 1/4`.
* `integral_ball_le_of_diffuse`: `∫_{B(x,t)} R ≤ M` whenever `5t ≤ e^{100T}`,
  `π t² e^{-2/g} ≤ M` and every disk `B(x,t)` with `B(x,4t) ∩ K = ∅` has `Z`-mass at most `M`.
* `diffNorm_numeric`: with `v = g^{-1/100}` (so `g = v^{-100}`, `T = v⁸`, `√g = v^{-50}`) and
  `L ≤ 100 v`, `1 - 1/L + C L¹⁰ v^{-100} (1 + 30 v⁸ + 4L) ≤ 1 - v^{-50}` for `v` large.

Plan: `docs/blueprint/disks.md`, Section 4.6.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul)

/-- `‖B_{R 1_{B(y,g⁴)}}(1)‖ ≤ 1 - α` for every `y`, when `R ≤ Z`, `R ≤ e^{-2/g}` almost everywhere
within `e^{100T}` of `K`, and `L₁ π g⁸ ≤ 1/4`. -/
theorem norm_bsMul_indicator_le_one_sub_alpha {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hα : alpha g ≤ 1 / 2) (hP : LTFixedRank.L1 g * (Real.pi * g ^ 8) ≤ 1 / 4)
    {Z R : Plane → ℝ} (hZ : IsPot g Z) (hR : IsPot g R) (hRZ : ∀ z, R z ≤ Z z)
    (hsmall : ∀ᵐ z, infDist z (wellSet g Z) ≤ Real.exp (100 * Scales.T g) →
      R z ≤ Real.exp (-2 / g)) (y : Plane) :
    ‖bsMul ((ball y (g ^ 4)).indicator R) 1‖ ≤ 1 - alpha g := by
  have hp : 0 < LTFixedRank.Exps.p g := LTFixedRank.Exps.p_pos hg
  have hRi : IsPot g ((ball y (g ^ 4)).indicator R) := hR.indicator measurableSet_ball
  by_cases hy : y ∈ wellSet g Z
  · have hae : ∀ᵐ z, z ∈ ball y (g ^ 4) → R z ≤ Real.exp (-2 / g) := by
      filter_upwards [hsmall] with z hz hzb
      refine hz ((infDist_le_dist_of_mem hy).trans ?_)
      calc dist z y ≤ g ^ 4 := (mem_ball.1 hzb).le
        _ ≤ 1 := pow_le_one₀ hg.le hg1
        _ ≤ Real.exp (100 * Scales.T g) :=
            Real.one_le_exp (mul_nonneg (by norm_num) (Scales.T_pos hg).le)
    have he1 : Real.exp (-2 / g) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hg.le)
    have hint : ∫ z, (ball y (g ^ 4)).indicator R z ^ LTFixedRank.Exps.p g ≤
        Real.pi * g ^ 8 := by
      have hpt : ∀ᵐ z, (ball y (g ^ 4)).indicator R z ^ LTFixedRank.Exps.p g ≤
          (ball y (g ^ 4)).indicator (fun _ => (1 : ℝ)) z := by
        filter_upwards [hae] with z hz
        by_cases hzb : z ∈ ball y (g ^ 4)
        · rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzb]
          exact Real.rpow_le_one (hR.nonneg z) ((hz hzb).trans he1) hp.le
        · rw [Set.indicator_of_notMem hzb, Set.indicator_of_notMem hzb, Real.zero_rpow hp.ne']
      refine (integral_mono_ae (integrable_rpow_p hg hRi.nonneg hRi.memLp)
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
        hpt).trans (le_of_eq ?_)
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, measureReal_def,
        toReal_volume_ball y (by positivity)]
      ring
    have hpr0 : 0 ≤ price g ((ball y (g ^ 4)).indicator R) := price_nonneg hRi.nonneg
    have hpr : price g ((ball y (g ^ 4)).indicator R) ≤ 1 / 4 := by
      rw [price_eq]
      exact (mul_le_mul_of_nonneg_left hint (L1_nonneg g)).trans hP
    have hB := norm_bsMul_le_price hg hRi.measurable hRi.nonneg hRi.memLp one_pos
    rw [Real.one_rpow, div_one] at hB
    have hp2 : 1 / 2 ≤ 1 / LTFixedRank.Exps.p g :=
      one_div_le_one_div_of_le hp (show 1 + g ≤ 2 by linarith)
    calc ‖bsMul ((ball y (g ^ 4)).indicator R) 1‖
        ≤ price g ((ball y (g ^ 4)).indicator R) ^ (1 / LTFixedRank.Exps.p g) := hB
      _ ≤ (1 / 4) ^ (1 / LTFixedRank.Exps.p g) := Real.rpow_le_rpow hpr0 hpr (by positivity)
      _ ≤ (1 / 4) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp2
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ 1 - alpha g := by linarith
  · have hlt : ‖bsMul (core Z y (g ^ 4)) 1‖ < 1 - alpha g := by
      simpa only [wellSet, Set.mem_ofPred_eq, not_le] using hy
    exact (norm_bsMul_mono hg hRi (isPot_core hZ y _)
      (fun z => Set.indicator_le_indicator (hRZ z)) one_pos).trans hlt.le

/-- Masses on disks of radius `t` with `5t ≤ e^{100T}`: a disk `B(x,t)` with `B(x,4t) ∩ K = ∅` is
bounded through `R ≤ Z`; otherwise `B(x,t)` lies within `5t` of `K`, where `R ≤ e^{-2/g}`. -/
theorem integral_ball_le_of_diffuse {g : ℝ} (hg : 0 < g) {Z R : Plane → ℝ} (hZ : IsPot g Z)
    (hR : IsPot g R) (hRZ : ∀ z, R z ≤ Z z)
    (hsmall : ∀ᵐ z, infDist z (wellSet g Z) ≤ Real.exp (100 * Scales.T g) →
      R z ≤ Real.exp (-2 / g))
    {t M : ℝ} (ht : 0 < t) (ht5 : 5 * t ≤ Real.exp (100 * Scales.T g))
    (htM : Real.pi * t ^ 2 * Real.exp (-2 / g) ≤ M)
    (hempty : ∀ x, Disjoint (ball x (4 * t)) (wellSet g Z) → ∫ z in ball x t, Z z ≤ M)
    (x : Plane) : ∫ z in ball x t, R z ≤ M := by
  have hintR : IntegrableOn R (ball x t) :=
    integrableOn_ball_of_memLp (by linarith) hR.memLp x t
  rcases le_or_gt (4 * t) (infDist x (wellSet g Z)) with h | h
  · have hdisj : Disjoint (ball x (4 * t)) (wellSet g Z) := by
      refine Set.disjoint_left.2 fun z hz hzK => ?_
      have h1 := infDist_le_dist_of_mem (x := x) hzK
      rw [mem_ball, dist_comm] at hz
      linarith
    exact (setIntegral_mono_on hintR (integrableOn_ball_of_memLp (by linarith) hZ.memLp x t)
      measurableSet_ball fun z _ => hRZ z).trans (hempty x hdisj)
  · have hae : ∀ᵐ z ∂(volume.restrict (ball x t)), R z ≤ Real.exp (-2 / g) := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [hsmall] with z hz hzb
      refine hz ?_
      have h1 := infDist_le_infDist_add_dist (x := z) (y := x) (s := wellSet g Z)
      rw [mem_ball] at hzb
      linarith
    calc ∫ z in ball x t, R z ≤ ∫ z in ball x t, Real.exp (-2 / g) :=
          setIntegral_mono_ae_restrict hintR (integrableOn_const measure_ball_lt_top.ne) hae
      _ = Real.pi * t ^ 2 * Real.exp (-2 / g) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, toReal_volume_ball x ht.le]
          ring
      _ ≤ M := htM

/-- The final numerical inequality in terms of `v = g^{-1/100}`: for `0 < L ≤ 100 v`, `C ≥ 0` and
`v ≥ 431 · 100¹¹ C + 100`,

    1 - 1/L + C L¹⁰ v^{-100} (1 + 30 v⁸ + 4L) ≤ 1 - v^{-50}. -/
theorem diffNorm_numeric {C L v : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hLv : L ≤ 100 * v)
    (hvC : 431 * 100 ^ 11 * C + 100 ≤ v) :
    1 - 1 / L + C * (L ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * L) ≤ 1 - 1 / v ^ 50 := by
  have hv1 : 1 ≤ v := by nlinarith
  have hv0 : 0 < v := by linarith
  have key : L * (C * (L ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * L) + 1 / v ^ 50) ≤ 1 := by
    calc L * (C * (L ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * L) + 1 / v ^ 50)
        ≤ (100 * v) * (C * ((100 * v) ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * (100 * v)) +
            1 / v ^ 50) := by gcongr
      _ = 100 ^ 11 * C * (1 / v ^ 89 + 30 / v ^ 81 + 400 / v ^ 88) + 100 / v ^ 49 := by
          field_simp
          ring
      _ ≤ 100 ^ 11 * C * (1 / v + 30 / v + 400 / v) + 100 / v := by
          gcongr <;> exact le_self_pow₀ hv1 (by norm_num)
      _ = (431 * 100 ^ 11 * C + 100) / v := by ring
      _ ≤ 1 := by rw [div_le_one hv0]; exact hvC
  have h2 : C * (L ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * L) + 1 / v ^ 50 ≤ 1 / L := by
    rw [le_div_iff₀ hL]; linarith
  linarith

/-- **The diffuse norm** (paper, lines 449–453). -/
theorem diffuse_norm_le : ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ R : Plane → ℝ, IsPot g R → (∀ z, R z ≤ Z z) →
          (∀ᵐ z, infDist z (wellSet g Z) ≤ Real.exp (100 * Scales.T g) →
            R z ≤ Real.exp (-2 / g)) →
            ‖bsMul R (Real.exp (-30 * Scales.T g))‖ ≤ 1 - Real.sqrt g := by
  obtain ⟨C, hC, hrem⟩ := integral_freeKernel_sub_overlap_le
  obtain ⟨CL, hCL, hL1⟩ := LTFixedRank.L1_upper_proof
  have hv : ∀ᶠ g : ℝ in 𝓝[>] 0,
      4 * Real.pi * CL + 431 * 100 ^ 11 * C + 100 ≤ g ^ (-(1 / 100 : ℝ)) :=
    (Scales.tendsto_rpow_neg_atTop (by norm_num)).eventually_ge_atTop _
  filter_upwards [empty, hv, self_mem_nhdsWithin] with g hempty hvg (hg : 0 < g)
  intro n Cs lam ε Z hZ hε R hR hRZ hsmall
  -- the scale `v = g^{-1/100}`
  set v : ℝ := g ^ (-(1 / 100 : ℝ)) with hvdef
  have hpow : ∀ m : ℕ, v ^ m = g ^ (-(1 / 100 : ℝ) * m) := fun m => by
    rw [hvdef, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
  have hv100 : v ^ 100 = 1 / g := by
    rw [hpow, show -(1 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hT : Scales.T g = v ^ 8 := by
    rw [hpow, Scales.T]
    norm_num
  have hRs : Rstar g = Real.exp (v ^ 22) := by
    rw [Rstar, hpow]
    norm_num
  have hv50 : v ^ 50 = (Real.sqrt g)⁻¹ := by
    rw [hpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hg.le]
    norm_num
  have hsq : Real.sqrt g = 1 / v ^ 50 := by rw [hv50, one_div, inv_inv]
  have hpi0 : 0 ≤ 4 * Real.pi * CL := by positivity
  have hC0 : 0 ≤ 431 * 100 ^ 11 * C := by positivity
  have hv1 : 100 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hvle : ∀ m : ℕ, m ≠ 0 → v ≤ v ^ m := fun m hm => le_self_pow₀ (by linarith) hm
  have hgv : g = 1 / v ^ 100 := by rw [hv100, one_div_one_div]
  have hg2 : g ≤ 1 / 2 := by
    rw [hgv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hvle 100 (by norm_num)]
  have hg1 : g ≤ 1 := by linarith
  -- `L = log(1/g) = 100 log v`
  set L : ℝ := Real.log (1 / g) with hLdef
  have hL : L = 100 * Real.log v := by
    rw [hLdef, ← hv100, Real.log_pow]
    norm_num
  have hlogv : 1 / 2 ≤ Real.log v := by
    have h1 := Real.one_sub_inv_le_log_of_pos hv0
    have h2 : v⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hv0 (by norm_num)]
      linarith
    linarith
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLv : L ≤ 100 * v := by
    rw [hL]
    linarith [Real.log_le_sub_one_of_pos hv0]
  have hα : alpha g = 1 / L := rfl
  have hα2 : alpha g ≤ 1 / 2 := by
    rw [hα, div_le_div_iff₀ hL0 (by norm_num)]
    linarith
  -- the momentum `k = e^{-30T}`, the radius `1/k = e^{30T}` and the radius `ρ = g⁴`
  have hT0 : 0 < Scales.T g := Scales.T_pos hg
  set k : ℝ := Real.exp (-30 * Scales.T g) with hkdef
  have hk0 : 0 < k := Real.exp_pos _
  have hk1 : k ≤ 1 := by
    rw [hkdef, Real.exp_le_one_iff]
    linarith
  have hkinv : 1 / k = Real.exp (30 * Scales.T g) := by
    rw [hkdef, one_div, ← Real.exp_neg, neg_mul, neg_neg]
  have hlogk : Real.log (1 / k) = 30 * v ^ 8 := by rw [hkinv, Real.log_exp, hT]
  have hρ0 : 0 < g ^ 4 := by positivity
  have hρ2 : g ^ 4 ≤ 1 / 2 := (pow_le_of_le_one hg.le hg1 (by norm_num)).trans hg2
  have hlogρ : Real.log (1 / g ^ 4) = 4 * L := by
    rw [hLdef, ← one_div_pow, Real.log_pow]
    norm_num
  -- restricted norms at momentum one
  have hP : LTFixedRank.L1 g * (Real.pi * g ^ 8) ≤ 1 / 4 := by
    have hgCL : CL * Real.pi * g ≤ 1 / 4 := by
      rw [hgv, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hvle 100 (by norm_num)]
    calc LTFixedRank.L1 g * (Real.pi * g ^ 8) ≤ CL / g * (Real.pi * g ^ 8) :=
          mul_le_mul_of_nonneg_right (hL1 g hg hg1) (by positivity)
      _ = CL * Real.pi * g ^ 7 := by
          rw [div_mul_eq_mul_div, div_eq_iff hg.ne']
          ring
      _ ≤ CL * Real.pi * g := by
          gcongr
          exact pow_le_of_le_one hg.le hg1 (by norm_num)
      _ ≤ 1 / 4 := hgCL
  have hS := norm_bsMul_indicator_le_one_sub_alpha hg hg1 hα2 hP hZ.admissible.isPot hR hRZ hsmall
  -- masses on disks of radius `1/k`
  have hT1 : 1 ≤ Scales.T g := by rw [hT]; exact one_le_pow₀ (by linarith)
  have htR : Real.exp (30 * Scales.T g) ≤ Rstar g := by
    rw [hRs, hT, Real.exp_le_exp]
    have h14 : 30 ≤ v ^ 14 := by linarith [hvle 14 (by norm_num)]
    calc 30 * v ^ 8 ≤ v ^ 14 * v ^ 8 := mul_le_mul_of_nonneg_right h14 (by positivity)
      _ = v ^ 22 := by ring
  have ht5 : 5 * Real.exp (30 * Scales.T g) ≤ Real.exp (100 * Scales.T g) := by
    have h5 : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
    calc 5 * Real.exp (30 * Scales.T g) = Real.exp (Real.log 5 + 30 * Scales.T g) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (100 * Scales.T g) := Real.exp_le_exp.2 (by linarith)
  have htM : Real.pi * Real.exp (30 * Scales.T g) ^ 2 * Real.exp (-2 / g) ≤ L ^ 10 * g := by
    have hV : v ≤ v ^ 100 := hvle 100 (by norm_num)
    have h60 : 60 * v ^ 8 ≤ v ^ 100 := by
      have h92 : 60 ≤ v ^ 92 := by linarith [hvle 92 (by norm_num)]
      calc 60 * v ^ 8 ≤ v ^ 92 * v ^ 8 := mul_le_mul_of_nonneg_right h92 (by positivity)
        _ = v ^ 100 := by ring
    have he : Real.exp (30 * Scales.T g) ^ 2 * Real.exp (-2 / g) ≤ Real.exp (-(v ^ 100)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hT,
        show -2 / g = -2 * (1 / g) by ring, ← hv100]
      linarith
    have he2 : Real.exp (-(v ^ 100)) ≤ 2 / (v ^ 100) ^ 2 := by
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ v ^ 100 by positivity)
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith
    have h2pi : 2 * Real.pi ≤ v ^ 100 := by linarith [Real.pi_le_four]
    calc Real.pi * Real.exp (30 * Scales.T g) ^ 2 * Real.exp (-2 / g)
        = Real.pi * (Real.exp (30 * Scales.T g) ^ 2 * Real.exp (-2 / g)) := by ring
      _ ≤ Real.pi * (2 / (v ^ 100) ^ 2) := by
          gcongr
          exact he.trans he2
      _ ≤ 1 / v ^ 100 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h2pi (show (0 : ℝ) ≤ v ^ 100 by positivity)]
      _ ≤ L ^ 10 * (1 / v ^ 100) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
      _ = L ^ 10 * g := by rw [hgv]
  have hM : ∀ y, ∫ z in ball y (1 / k), R z ≤ L ^ 10 * g := by
    rw [hkinv]
    exact integral_ball_le_of_diffuse hg hZ.admissible.isPot hR hRZ hsmall (Real.exp_pos _) ht5
      htM fun x hdisj => hempty n Cs lam ε Z hZ hε x _ (Real.exp_pos _) htR hdisj
  -- averaging at momentum `k`
  have hB := norm_bsMul_le_sup_one_add hg hR hk0 hk1 hρ0 hS (hrem hg hR hk0 hk1 hρ0 hρ2 hM)
  rw [hlogk, hlogρ] at hB
  calc ‖bsMul R k‖ ≤ 1 - alpha g + C * (L ^ 10 * g) * (1 + 30 * v ^ 8 + 4 * L) := hB
    _ = 1 - 1 / L + C * (L ^ 10 * (1 / v ^ 100)) * (1 + 30 * v ^ 8 + 4 * L) := by
        rw [hα, ← hgv]
    _ ≤ 1 - 1 / v ^ 50 := diffNorm_numeric hC.le hL0 hLv (by linarith)
    _ = 1 - Real.sqrt g := by rw [hsq]

end LTSmallExp.Disks
