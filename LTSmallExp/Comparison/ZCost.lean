import LTSmallExp.Comparison.Exterior

/-!
# The spectral comparison: the cost of the exterior density (paper, Section 7)

Proof of (zcost), `𝒫(4Z) ≤ C(K/J)^{2p} P_in + εγ^m 𝔅` for every `m`, every `ε > 0` and small
`γ` (line 1162; proof at lines 1166–1169), as `zcost_explicit`.

The density splits as `Z = Z' + Z''` (`Z_eq_add`) into the averaged inner masses
`Z' = Σ_j C_Z (K/L_j)² m'_j 1_{V_j}/|V_j|` (`Zfirst`) and the boundary layers
`Z'' = Σ_j 1_{L_j<T} t_j² e^{-2(1+d/4)L_j} 1_{V_j}` (`Zsecond`), and
`(4(a + b))^p ≤ 32(a^p + b^p)`.

* First density (`first_density`, lines 1166–1167): pairing `Z'` with `φ = Z'^γ ∈ L^Q`,
  `Q = p/γ ≥ 2`, the dual maximal inequality `finite_maximal_dual` for `ψ_j = C_Z(K/L_j)² D_j`
  (supported in `2U_j ⊂ V_j` once `2K ≤ cJ`) gives `∫Z'^p ≤ C_M ‖Σψ_j‖_p ‖Z'‖_p^γ`, hence
  `∫Z'^p ≤ (C_M C_Z K²/(cJ)²)^p Σ_j ∫D_j^p` since the `D_j` have disjoint supports.
* Second density (`Zsecond_rpow_le`, `second_density`, lines 1167–1169): at a point the
  positive values `z_j` are grouped dyadically below their maximum `z_*`; by the separation of
  the centers each group spans `N + 1 = O(1 + T)` momentum classes with `O(T²)` terms each
  (`sum_le_of_sep_levels`), so `Z'' ≤ 250T³ z_*` and `Z''^p ≤ (250T³)^p Σ_j z_j^p 1_{V_j}`.
  Integrating, `|V_j| z_j^p ≤ πT² e^{-cdJ/2} t_j^r e^{-2L_j}`, and `T⁸e^{-cdJ/2}/γ = o(γ^m)`
  since `dJ = γ^{-0.02} ≫ log(1/γ)`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-! ### Elementary inequalities -/

/-- `(4(a + b))^p ≤ 32(a^p + b^p)` for `0 < γ ≤ 1`. -/
theorem four_add_rpow_le {g a b : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (4 * (a + b)) ^ p g ≤ 32 * (a ^ p g + b ^ p g) := by
  have hp1 : 1 ≤ p g := by show 1 ≤ 1 + g; linarith
  have h4 : (4 : ℝ) ^ p g ≤ 16 := by
    calc (4 : ℝ) ^ p g ≤ 4 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by show 1 + g ≤ 2; linarith)
      _ = 16 := by rw [Real.rpow_two]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (1 - p g) ≤ 2 := by
    have e : (1 / 2 : ℝ) ^ (1 - p g) = 2 ^ g := by
      rw [show 1 - p g = -g by simp [LTFixedRank.Exps.p], Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    rw [e]
    calc (2 : ℝ) ^ g ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hg1
      _ = 2 := Real.rpow_one 2
  have hab := add_rpow_le_weighted ha hb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hp1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hab
  have hap := Real.rpow_nonneg ha (p g)
  have hbp := Real.rpow_nonneg hb (p g)
  have hAB : (a + b) ^ p g ≤ 2 * (a ^ p g + b ^ p g) :=
    calc (a + b) ^ p g ≤ (1 / 2 : ℝ) ^ (1 - p g) * a ^ p g + (1 / 2 : ℝ) ^ (1 - p g) * b ^ p g := hab
      _ ≤ 2 * a ^ p g + 2 * b ^ p g :=
          add_le_add (mul_le_mul_of_nonneg_right h2 hap) (mul_le_mul_of_nonneg_right h2 hbp)
      _ = 2 * (a ^ p g + b ^ p g) := by ring
  rw [Real.mul_rpow (by norm_num) (add_nonneg ha hb)]
  calc (4 : ℝ) ^ p g * (a + b) ^ p g ≤ 16 * (2 * (a ^ p g + b ^ p g)) :=
        mul_le_mul h4 hAB (Real.rpow_nonneg (add_nonneg ha hb) _) (by norm_num)
    _ = 32 * (a ^ p g + b ^ p g) := by ring

/-- If `I ≤ C A^{1/p} I^{γ/p}` with `I, A, C ≥ 0`, then `I ≤ C^p A`. -/
theorem le_of_le_mul_rpow {g I A C : ℝ} (hg : 0 < g) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : I ≤ C * A ^ (1 / p g) * I ^ (g / p g)) : I ≤ C ^ p g * A := by
  have hp : 0 < p g := by show 0 < 1 + g; linarith
  rcases hI.eq_or_lt with hI0 | hIpos
  · rw [← hI0]; exact mul_nonneg (Real.rpow_nonneg hC _) hA
  have hIg : 0 < I ^ (g / p g) := Real.rpow_pos_of_pos hIpos _
  have hsplit : I ^ (1 / p g) * I ^ (g / p g) = I := by
    rw [← Real.rpow_add hIpos, ← add_div, show (1 + g) = p g from rfl, div_self hp.ne',
      Real.rpow_one]
  have h1 : I ^ (1 / p g) ≤ C * A ^ (1 / p g) :=
    le_of_mul_le_mul_right (by rw [hsplit]; exact h) hIg
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hI _) h1 hp.le
  rwa [← Real.rpow_mul hI, Real.mul_rpow hC (Real.rpow_nonneg hA _), ← Real.rpow_mul hA,
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h2

/-- `u^p ≤ 1 + u²` for `u ≥ 0` and `0 ≤ γ ≤ 1`. -/
theorem rpow_le_one_add_sq {u g : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    u ^ p g ≤ 1 + u ^ 2 := by
  rcases le_total u 1 with h1 | h1
  · have : u ^ p g ≤ 1 := Real.rpow_le_one hu h1 (by show 0 ≤ 1 + g; linarith)
    linarith [sq_nonneg u]
  · calc u ^ p g ≤ u ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by show 1 + g ≤ 2; linarith)
      _ = u ^ 2 := Real.rpow_two u
      _ ≤ 1 + u ^ 2 := by linarith

/-- The conjugate exponents of `Q = (1 + γ)/γ`: `Q/(Q-1) = p`, `(Q-1)/Q = 1/p`, `1/Q = γ/p`. -/
theorem conj_exps {g : ℝ} (hg : 0 < g) :
    (1 + g) / g / ((1 + g) / g - 1) = 1 + g ∧ ((1 + g) / g - 1) / ((1 + g) / g) = 1 / (1 + g) ∧
      1 / ((1 + g) / g) = g / (1 + g) := by
  have h0 : g ≠ 0 := hg.ne'
  have h1 : 1 + g ≠ 0 := by linarith
  have e : (1 + g) / g - 1 = 1 / g := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; field_simp
  · rw [e]; field_simp
  · field_simp

theorem volume_real_ball (x : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball x ρ) = Real.pi * ρ ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- `2E ≤ 4^N` for `E = e^{2(1+d/4)T}`, `N = ⌈2T⌉₊ + 1`, `d ≤ 1` and `T ≥ 0`. -/
theorem two_exp_le_four_pow {d T : ℝ} (hd1 : d ≤ 1) (hT : 0 ≤ T) :
    2 * Real.exp (2 * (1 + d / 4) * T) ≤ 4 ^ (⌈2 * T⌉₊ + 1) := by
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hc : 2 * T ≤ (⌈2 * T⌉₊ : ℝ) := Nat.le_ceil _
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have e4 : (4 : ℝ) ^ (⌈2 * T⌉₊ + 1) =
      Real.exp (((⌈2 * T⌉₊ + 1 : ℕ) : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e2 : 2 * Real.exp (2 * (1 + d / 4) * T) = Real.exp (Real.log 2 + 2 * (1 + d / 4) * T) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [e4, e2, Real.exp_le_exp, hlog4]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ Real.log 2),
    mul_nonneg hT (sub_nonneg.2 hd1)]

/-- The dual maximal inequality of `finite_maximal_dual`, with constant `C`. -/
def MaxDual (C : ℝ) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (ρ : ι → ℝ) (ψ : ι → Plane → ℝ)
    (φ : Plane → ℝ), (∀ j, 0 < ρ j) → (∀ j, Integrable (ψ j)) → (∀ j y, 0 ≤ ψ j y) →
    (∀ j y, ψ j y ≠ 0 → y ∈ ball (x j) (ρ j)) →
    Integrable (fun y => (∑ j, ψ j y) ^ (q / (q - 1))) →
    Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => φ y ^ q) →
    ∑ j, (∫ y, ψ j y) * (⨍ y in ball (x j) (ρ j), φ y) ≤
      C * (∫ y, (∑ j, ψ j y) ^ (q / (q - 1))) ^ ((q - 1) / q) * (∫ y, φ y ^ q) ^ (1 / q)

/-! ### The two densities -/

namespace Config

variable {ι : Type*} (cfg : Config ι)

/-- The weight `C_Z (K/L_j)² m'_j/|V_j|` of `1_{V_j}` in the first density. -/
def cfirst (g CZ : ℝ) (j : ι) : ℝ :=
  CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j / (Real.pi * (cfg.aper j / cfg.t j) ^ 2)

/-- The weight `1_{L_j<T} t_j² e^{-2(1+d/4)L_j}` of `1_{V_j}` in the second density. -/
def csecond (g : ℝ) (j : ι) : ℝ :=
  if cfg.aper j < Scales.T₀ g then
    cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) else 0

theorem cfirst_nonneg {g CZ : ℝ} (hCZ : 0 ≤ CZ) (j : ι) : 0 ≤ cfg.cfirst g CZ j := by
  have := cfg.mp_nonneg (g := g) j
  unfold cfirst
  positivity

theorem csecond_nonneg (g : ℝ) (j : ι) : 0 ≤ cfg.csecond g j := by
  unfold csecond
  split_ifs
  · positivity
  · exact le_rfl

theorem volume_real_Vd (j : ι) (hρ : 0 ≤ cfg.aper j / cfg.t j) :
    volume.real (cfg.Vd j) = Real.pi * (cfg.aper j / cfg.t j) ^ 2 :=
  volume_real_ball _ hρ

variable [Fintype ι]

/-- The first density `Z' = Σ_j C_Z (K/L_j)² m'_j 1_{V_j}/|V_j|`. -/
def Zfirst (g CZ : ℝ) (y : Plane) : ℝ := ∑ j, (cfg.Vd j).indicator (fun _ => cfg.cfirst g CZ j) y

/-- The second density `Z'' = Σ_j 1_{L_j<T} t_j² e^{-2(1+d/4)L_j} 1_{V_j}`. -/
def Zsecond (g : ℝ) (y : Plane) : ℝ := ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j) y

theorem Z_eq_add (g CZ : ℝ) (y : Plane) :
    cfg.Z g CZ y = cfg.Zfirst g CZ y + cfg.Zsecond g y := by
  unfold Z Zj Zfirst Zsecond cfirst csecond
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hy : y ∈ cfg.Vd j
  · simp only [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem hy, add_zero]

/-- A sum `Σ_j a_j 1_{V_j}` of nonnegative constants is measurable, nonnegative, bounded by
`Σ_j a_j` and compactly supported. -/
theorem sum_indicator_props (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) :
    Measurable (fun y => ∑ j, (cfg.Vd j).indicator (fun _ => a j) y) ∧
      (∀ y, 0 ≤ ∑ j, (cfg.Vd j).indicator (fun _ => a j) y) ∧
      (∀ y, ∑ j, (cfg.Vd j).indicator (fun _ => a j) y ≤ ∑ j, a j) ∧
      HasCompactSupport (fun y => ∑ j, (cfg.Vd j).indicator (fun _ => a j) y) := by
  refine ⟨Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_ball,
    fun y => Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => ha j) y,
    fun y => Finset.sum_le_sum fun j _ => ?_, ?_⟩
  · exact (indicator_const_le_abs _ _ _).trans (abs_of_nonneg (ha j)).le
  · refine HasCompactSupport.intro
      (isCompact_iUnion fun j => isCompact_closedBall (cfg.x j) (cfg.aper j / cfg.t j)) ?_
    intro y hy
    simp only [Set.mem_iUnion, not_exists] at hy
    exact Finset.sum_eq_zero fun j _ =>
      Set.indicator_of_notMem (fun hj => hy j (ball_subset_closedBall hj)) _

theorem integral_sum_indicator (a : ι → ℝ) (hρ : ∀ j, 0 ≤ cfg.aper j / cfg.t j) :
    ∫ y, ∑ j, (cfg.Vd j).indicator (fun _ => a j) y =
      ∑ j, Real.pi * (cfg.aper j / cfg.t j) ^ 2 * a j := by
  rw [integral_finsetSum _ fun j _ => (integrable_indicator_iff (s := cfg.Vd j)
    measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const (s := cfg.Vd j) _ measurableSet_ball, cfg.volume_real_Vd j (hρ j),
    smul_eq_mul]

theorem isPot_Zfirst {g CZ : ℝ} (hCZ : 0 ≤ CZ) : IsPot g (cfg.Zfirst g CZ) := by
  obtain ⟨hm, h0, hle, hcs⟩ :=
    cfg.sum_indicator_props (fun j => cfg.cfirst g CZ j) (fun j => cfg.cfirst_nonneg hCZ j)
  exact isPot_of_bdd hm h0 ⟨_, by rintro _ ⟨y, rfl⟩; exact hle y⟩ hcs

theorem isPot_Zsecond (g : ℝ) : IsPot g (cfg.Zsecond g) := by
  obtain ⟨hm, h0, hle, hcs⟩ :=
    cfg.sum_indicator_props (fun j => cfg.csecond g j) (fun j => cfg.csecond_nonneg g j)
  exact isPot_of_bdd hm h0 ⟨_, by rintro _ ⟨y, rfl⟩; exact hle y⟩ hcs

end Config

/-! ### The first density -/

/-- **First density** (lines 1166–1167): for `2K ≤ cJ`,
`L₁ ∫Z'^p ≤ (C_M C_Z K²/(cJ)²)^p P_in`. -/
theorem first_density {CM : ℝ} (hCM : 0 < CM) (hmax : MaxDual CM) {ι : Type} [Fintype ι]
    (cfg : Config ι) {g c β ν c₀ CZ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c)
    (hCZ : 0 ≤ CZ) (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀)
    (hKJ : 2 * Scales.K g ≤ c * Scales.J g) :
    L1 g * ∫ y, cfg.Zfirst g CZ y ^ p g ≤
      (CM * (CZ * Scales.K g ^ 2 / (c * Scales.J g) ^ 2)) ^ p g * cfg.Pin g := by
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hJ := Scales.J_pos hg
  have hK := Scales.K_pos hg
  have hL : ∀ j, 0 < cfg.aper j := fun j => (mul_pos hc hJ).trans_le (h.aper_ge j)
  have ht := hb.t_pos
  obtain ⟨he1, he2, he3⟩ := conj_exps hg
  set q : ℝ := (1 + g) / g with hq
  have hq2 : 2 ≤ q := by rw [hq, le_div_iff₀ hg]; linarith
  have hqq : q / (q - 1) = p g := he1
  have hq3 : (q - 1) / q = 1 / p g := he2
  have hq4 : 1 / q = g / p g := he3
  -- `Z'` and `Φ = Z'^γ`
  have hZpot := cfg.isPot_Zfirst (g := g) hCZ
  obtain ⟨-, -, hZle, hZcs⟩ :=
    cfg.sum_indicator_props (fun j => cfg.cfirst g CZ j) (fun j => cfg.cfirst_nonneg hCZ j)
  set Φ : Plane → ℝ := fun y => cfg.Zfirst g CZ y ^ g with hΦ
  have hΦm : Measurable Φ := hZpot.measurable.pow_const g
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => Real.rpow_nonneg (hZpot.nonneg y) g
  have hΦq : ∀ y, Φ y ^ q = cfg.Zfirst g CZ y ^ p g := fun y => by
    simp only [hΦ]
    rw [← Real.rpow_mul (hZpot.nonneg y)]
    congr 1
    rw [hq]
    show g * ((1 + g) / g) = 1 + g
    field_simp
  have hΦi : Integrable Φ := by
    refine memLp_one_iff_integrable.1 (HasCompactSupport.memLp_of_bound ?_
      hΦm.aestronglyMeasurable ((∑ j, cfg.cfirst g CZ j) ^ g) (Eventually.of_forall fun y => ?_))
    · exact hZcs.comp_left (g := fun x : ℝ => x ^ g) (Real.zero_rpow hg.ne')
    · rw [Real.norm_of_nonneg (hΦ0 y)]
      exact Real.rpow_le_rpow (hZpot.nonneg y) (hZle y) hg.le
  have hΦqi : Integrable fun y => Φ y ^ q :=
    (integrable_rpow_p hg hZpot.nonneg hZpot.memLp).congr
      (Eventually.of_forall fun y => (hΦq y).symm)
  -- `ψ_j = C_Z (K/L_j)² D_j`
  set A : ℝ := CZ * Scales.K g ^ 2 / (c * Scales.J g) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set a : ι → ℝ := fun j => CZ * (Scales.K g / cfg.aper j) ^ 2 with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha]; positivity
  have haA : ∀ j, a j ≤ A := fun j => by
    simp only [ha, hA, div_pow]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (h.aper_ge j) 2)) hCZ
  set ψ : ι → Plane → ℝ := fun j y => a j * cfg.D g j y with hψ
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have hVi : Integrable cfg.V := memLp_one_iff_integrable.1
    (hb.V_compact.memLp_of_bound hb.V_meas.aestronglyMeasurable MV
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hb.V_nonneg y)]; exact hMV ⟨y, rfl⟩))
  have hDi : ∀ j, Integrable (cfg.D g j) := fun j =>
    hVi.mono' (cfg.measurable_D g hb j).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.D_nonneg g j y)]; exact cfg.D_le_V g hb.V_nonneg j y)
  have hψi : ∀ j, Integrable (ψ j) := fun j => (hDi j).const_mul (a j)
  have hψ0 : ∀ j y, 0 ≤ ψ j y := fun j y => mul_nonneg (ha0 j) (cfg.D_nonneg g j y)
  have hψs : ∀ j y, ψ j y ≠ 0 → y ∈ ball (cfg.x j) (cfg.aper j / cfg.t j) := fun j y hy => by
    have hD : cfg.D g j y ≠ 0 := fun h0 => hy (by simp only [hψ, h0, mul_zero])
    rw [mem_ball]
    exact (h.inner_support j y hD).trans_le
      (div_le_div_of_nonneg_right (hKJ.trans (h.aper_ge j)) (ht j).le)
  have hS0 : ∀ y, 0 ≤ ∑ j, ψ j y := fun y => Finset.sum_nonneg fun j _ => hψ0 j y
  have hSmem : MemLp (fun y => ∑ j, ψ j y) (ENNReal.ofReal (1 + g)) := by
    refine ((cfg.isPot_V g hb).memLp.const_mul (∑ j, a j)).of_le
      (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (cfg.measurable_D g hb j)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hS0 y), Real.norm_of_nonneg
      (mul_nonneg (Finset.sum_nonneg fun j _ => ha0 j) (hb.V_nonneg y)), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (cfg.D_le_V g hb.V_nonneg j y) (ha0 j)
  have hSi : Integrable fun y => (∑ j, ψ j y) ^ (q / (q - 1)) := by
    rw [hqq]; exact integrable_rpow_p hg hS0 hSmem
  -- the dual maximal inequality
  have hmx := hmax q hq2 ι cfg.x (fun j => cfg.aper j / cfg.t j) ψ Φ
    (fun j => div_pos (hL j) (ht j)) hψi hψ0 hψs hSi hΦm hΦ0 hΦqi
  rw [hqq, hq3, hq4, integral_congr_ae (Eventually.of_forall hΦq)] at hmx
  -- its left side is `∫ Z'^p`
  have hlhs : ∑ j, (∫ y, ψ j y) * (⨍ y in ball (cfg.x j) (cfg.aper j / cfg.t j), Φ y) =
      ∫ y, cfg.Zfirst g CZ y ^ p g := by
    have e1 : ∀ y, cfg.Zfirst g CZ y ^ p g =
        ∑ j, (cfg.Vd j).indicator (fun y => cfg.cfirst g CZ j * Φ y) y := fun y => by
      have e : cfg.Zfirst g CZ y ^ p g = cfg.Zfirst g CZ y * Φ y :=
        Real.rpow_one_add' (hZpot.nonneg y) (by linarith)
      rw [e, Config.Zfirst, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (Set.indicator_mul_left _ _ _).symm
    rw [integral_congr_ae (Eventually.of_forall e1), integral_finsetSum _ fun j _ =>
      (hΦi.const_mul _).indicator (s := cfg.Vd j) measurableSet_ball]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (s := cfg.Vd j) measurableSet_ball, integral_const_mul, setAverage_eq,
      smul_eq_mul, volume_real_ball _ (div_pos (hL j) (ht j)).le]
    simp only [integral_const_mul, Config.Vd, Config.cfirst, ha]
    rw [show ∫ y, cfg.D g j y = cfg.mp g j from rfl]
    have : Real.pi * (cfg.aper j / cfg.t j) ^ 2 ≠ 0 := by
      have := div_pos (hL j) (ht j); positivity
    field_simp
  rw [hlhs] at hmx
  have hI0 : 0 ≤ ∫ y, cfg.Zfirst g CZ y ^ p g :=
    integral_nonneg fun y => Real.rpow_nonneg (hZpot.nonneg y) _
  have hI := le_of_le_mul_rpow hg hI0 (integral_nonneg fun y => Real.rpow_nonneg (hS0 y) _)
    hCM.le hmx
  -- disjoint supports of the `D_j`
  have hdisj : ∀ y, (∑ j, ψ j y) ^ p g ≤ A ^ p g * ∑ j, cfg.D g j y ^ p g := fun y => by
    by_cases hex : ∃ i, y ∈ cfg.inner i
    · obtain ⟨i, hi⟩ := hex
      have hz : ∀ j, j ≠ i → cfg.D g j y = 0 := fun j hj =>
        Set.indicator_of_notMem (fun hy => Set.disjoint_left.1 (hb.inner_disj hj) hy hi) _
      rw [Finset.sum_eq_single i (fun j _ hj => by simp only [hψ, hz j hj, mul_zero])
          (by simp), Finset.sum_eq_single i
          (fun j _ hj => by rw [hz j hj, Real.zero_rpow hp0.ne']) (by simp)]
      simp only [hψ]
      rw [Real.mul_rpow (ha0 i) (cfg.D_nonneg g i y)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha0 i) (haA i) hp0.le)
        (Real.rpow_nonneg (cfg.D_nonneg g i y) _)
    · push Not at hex
      have hz : ∀ j, cfg.D g j y = 0 := fun j => Set.indicator_of_notMem (hex j) _
      simp [hψ, hz, Real.zero_rpow hp0.ne']
  have hDp : ∀ j, Integrable fun y => cfg.D g j y ^ p g := fun j =>
    integrable_rpow_p hg (cfg.D_nonneg g j) (cfg.isPot_D g hb j).memLp
  have hA' : ∫ y, (∑ j, ψ j y) ^ p g ≤ A ^ p g * ∑ j, ∫ y, cfg.D g j y ^ p g := by
    rw [← integral_finsetSum _ fun j _ => hDp j, ← integral_const_mul]
    exact integral_mono (integrable_rpow_p hg hS0 hSmem)
      ((integrable_finsetSum _ fun j _ => hDp j).const_mul _) hdisj
  calc L1 g * ∫ y, cfg.Zfirst g CZ y ^ p g
      ≤ L1 g * (CM ^ p g * (A ^ p g * ∑ j, ∫ y, cfg.D g j y ^ p g)) :=
        mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hA'
          (Real.rpow_nonneg hCM.le _))) (L1_nonneg g)
    _ = (CM * A) ^ p g * cfg.Pin g := by
        rw [Real.mul_rpow hCM.le hA0, Config.Pin]
        simp only [price_eq]
        rw [← Finset.mul_sum]
        ring

/-! ### The second density -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι)

/-- **Dyadic grouping** (lines 1167–1168): `Z''^p ≤ (250T³)^p Σ_j z_j^p 1_{V_j}`. -/
theorem Zsecond_rpow_le {g c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (y : Plane) :
    cfg.Zsecond g y ^ p g ≤
      (250 * Scales.T₀ g ^ 3) ^ p g * ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y := by
  classical
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hK1 : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hT1 : 1 ≤ Scales.T₀ g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.le (by norm_num)
  have hT0 : 0 < Scales.T₀ g := by linarith
  have hd0 : 0 ≤ Scales.d₀' g := (Scales.d₀'_pos hg).le
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1.le (by norm_num)
  have ht := hb.t_pos
  have hL : ∀ j, 0 < cfg.aper j := fun j => (mul_pos hc (Scales.J_pos hg)).trans_le (h.aper_ge j)
  have hz0 := cfg.csecond_nonneg g
  set S := Finset.univ.filter fun j => y ∈ cfg.Vd j ∧ 0 < cfg.csecond g j with hS
  have hZS : cfg.Zsecond g y = ∑ j ∈ S, cfg.csecond g j := by
    rw [hS, Finset.sum_filter, Zsecond]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hy : y ∈ cfg.Vd j
    · rw [Set.indicator_of_mem hy]
      by_cases hz : 0 < cfg.csecond g j
      · rw [ite_eq_left ⟨hy, hz⟩]
      · rw [ite_eq_right fun h' => hz h'.2]
        exact le_antisymm (not_lt.1 hz) (hz0 j)
    · rw [Set.indicator_of_notMem hy, ite_eq_right fun h' => hy h'.1]
  have hRHS0 : 0 ≤ ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (hz0 j) _) y
  have hC0 : 0 ≤ (250 * Scales.T₀ g ^ 3) ^ p g := Real.rpow_nonneg (by positivity) _
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hZS, hSe, Finset.sum_empty, Real.zero_rpow hp0.ne']
    exact mul_nonneg hC0 hRHS0
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S (cfg.csecond g) hSne
  have hmemS : ∀ j ∈ S, y ∈ cfg.Vd j ∧ 0 < cfg.csecond g j := fun j hj =>
    (Finset.mem_filter.1 hj).2
  have hLT : ∀ j ∈ S, cfg.aper j < Scales.T₀ g := fun j hj => by
    by_contra hcon
    have := (hmemS j hj).2
    rw [csecond, ite_eq_right hcon] at this
    exact lt_irrefl _ this
  have hval : ∀ j ∈ S, cfg.csecond g j =
      cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) := fun j hj => by
    rw [csecond, ite_eq_left (hLT j hj)]
  have hta : ∀ j ∈ S, cfg.csecond g j ≤ cfg.t j ^ 2 ∧
      cfg.t j ^ 2 ≤ Real.exp (2 * (1 + Scales.d₀' g / 4) * Scales.T₀ g) * cfg.csecond g j :=
    fun j hj => by
    rw [hval j hj]
    have ht2 : 0 < cfg.t j ^ 2 := pow_pos (ht j) 2
    have hpos : (0 : ℝ) ≤ 1 + Scales.d₀' g / 4 := by positivity
    constructor
    · calc cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))
          ≤ cfg.t j ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith [hL j])) ht2.le
        _ = cfg.t j ^ 2 := mul_one _
    · rw [mul_left_comm, ← Real.exp_add]
      calc cfg.t j ^ 2 = cfg.t j ^ 2 * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by
            nlinarith [mul_nonneg (sub_nonneg.2 (hLT j hj).le) hpos])) ht2.le
  have hy : ∀ j ∈ S, dist y (cfg.x j) ≤ Scales.T₀ g / cfg.t j := fun j hj =>
    (mem_ball.1 (hmemS j hj).1).le.trans (div_le_div_of_nonneg_right (h.aper_le j) (ht j).le)
  have hsum := sum_le_of_sep_levels S cfg.x cfg.t (cfg.csecond g) y (ρ := Scales.T₀ g)
    (K := Scales.K g) (N := ⌈2 * Scales.T₀ g⌉₊ + 1) hT0.le (by linarith) (hmemS j₀ hj₀).2
    (two_exp_le_four_pow hd1 hT0.le) (fun j _ => ht j) (fun j hj => (hmemS j hj).2) hmax hta
    hy (fun i _ j _ hij htij => h.sep_center i j hij htij)
  have hN : (((⌈2 * Scales.T₀ g⌉₊ + 1 : ℕ) : ℝ) + 1) ≤ 5 * Scales.T₀ g := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Scales.T₀ g)
    push_cast
    linarith
  have hP := packing_const_le hg hg1
  have hconst : 2 * ((((⌈2 * Scales.T₀ g⌉₊ + 1 : ℕ) : ℝ) + 1) *
      (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2) ≤ 250 * Scales.T₀ g ^ 3 := by
    calc _ ≤ 2 * ((5 * Scales.T₀ g) * (25 * Scales.T₀ g ^ 2)) := by gcongr
      _ = 250 * Scales.T₀ g ^ 3 := by ring
  have hzj₀ := (hmemS j₀ hj₀).2
  rw [hZS]
  calc (∑ j ∈ S, cfg.csecond g j) ^ p g ≤ (250 * Scales.T₀ g ^ 3 * cfg.csecond g j₀) ^ p g :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hz0 j)
          (hsum.trans (mul_le_mul_of_nonneg_right hconst hzj₀.le)) hp0.le
    _ = (250 * Scales.T₀ g ^ 3) ^ p g * cfg.csecond g j₀ ^ p g :=
        Real.mul_rpow (by positivity) hzj₀.le
    _ ≤ (250 * Scales.T₀ g ^ 3) ^ p g *
          ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        calc cfg.csecond g j₀ ^ p g =
              (cfg.Vd j₀).indicator (fun _ => cfg.csecond g j₀ ^ p g) y :=
              (Set.indicator_of_mem (hmemS j₀ hj₀).1 (fun _ => cfg.csecond g j₀ ^ p g)).symm
          _ ≤ ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y :=
              Finset.single_le_sum (f := fun j => (cfg.Vd j).indicator
                (fun _ => cfg.csecond g j ^ p g) y)
                (fun j _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (hz0 j) _) y)
                (Finset.mem_univ j₀)

omit [Fintype ι] in
/-- `|V_j| z_j^p ≤ πT² e^{-cdJ/2} 1_{L_j<T} t_j^r e^{-2L_j}` (line 1169). -/
theorem site_le {g c β ν c₀ : ℝ} (hg : 0 < g) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (j : ι) :
    Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j ^ p g ≤
      Real.pi * Scales.T₀ g ^ 2 * Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
        (if cfg.aper j < Scales.T₀ g then cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j)) else 0) := by
  have hL := (mul_pos hc (Scales.J_pos hg)).trans_le (h.aper_ge j)
  have ht := hb.t_pos j
  have hd := Scales.d₀'_pos hg
  unfold csecond
  split_ifs with hlt
  · set a := 2 * (1 + Scales.d₀' g / 4) with ha
    have hz : (cfg.t j ^ 2 * Real.exp (-(a * cfg.aper j))) ^ p g =
        cfg.t j ^ 2 * cfg.t j ^ r g * Real.exp (-(a * cfg.aper j) * p g) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 1
      rw [show p g = 1 + g from rfl, Real.rpow_one_add' (by positivity) (by linarith)]
      congr 1
      rw [show r g = 2 * g from rfl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    rw [hz]
    have e1 : (cfg.aper j / cfg.t j) ^ 2 *
        (cfg.t j ^ 2 * cfg.t j ^ r g * Real.exp (-(a * cfg.aper j) * p g)) =
        cfg.aper j ^ 2 * cfg.t j ^ r g * Real.exp (-(a * cfg.aper j) * p g) := by
      field_simp
    have hexp : Real.exp (-(a * cfg.aper j) * p g) ≤
        Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) * Real.exp (-(2 * cfg.aper j)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ha, show p g = 1 + g from rfl]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + Scales.d₀' g / 4) hL.le)
        hg.le, mul_nonneg hd.le (sub_nonneg.2 (h.aper_ge j))]
    have hL2 : cfg.aper j ^ 2 ≤ Scales.T₀ g ^ 2 := pow_le_pow_left₀ hL.le (h.aper_le j) 2
    calc Real.pi * (cfg.aper j / cfg.t j) ^ 2 *
          (cfg.t j ^ 2 * cfg.t j ^ r g * Real.exp (-(a * cfg.aper j) * p g))
        = Real.pi * (cfg.aper j ^ 2 * cfg.t j ^ r g * Real.exp (-(a * cfg.aper j) * p g)) := by
          rw [mul_assoc, e1]
      _ ≤ Real.pi * (Scales.T₀ g ^ 2 * cfg.t j ^ r g *
          (Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) * Real.exp (-(2 * cfg.aper j)))) := by
          gcongr
      _ = _ := by ring
  · rw [Real.zero_rpow (by show (1 + g) ≠ 0; linarith)]
    simp

/-- **Second density** (lines 1167–1169):
`∫Z''^p ≤ (250T³)^p πT² e^{-cdJ/2} e^{20} 𝔅`. -/
theorem second_density {g c β ν c₀ B : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hB : cfg.BoundaryBound g B) :
    ∫ y, cfg.Zsecond g y ^ p g ≤ (250 * Scales.T₀ g ^ 3) ^ p g *
      (Real.pi * Scales.T₀ g ^ 2 * Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
        (Real.exp 20 * B)) := by
  have hρ : ∀ j, 0 ≤ cfg.aper j / cfg.t j := fun j =>
    div_nonneg ((mul_pos hc (Scales.J_pos hg)).trans_le (h.aper_ge j)).le (hb.t_pos j).le
  have hint : Integrable fun y => ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y :=
    integrable_finsetSum _ fun j _ => (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  have hZpot := cfg.isPot_Zsecond g
  have hB' : Real.exp (-20) * ∑ i, (if cfg.aper i < Scales.T₀ g then
      cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ B := hB
  have hsum : ∑ i, (if cfg.aper i < Scales.T₀ g then
      cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ Real.exp 20 * B := by
    have := mul_le_mul_of_nonneg_left hB' (Real.exp_pos 20).le
    rwa [← mul_assoc, ← Real.exp_add, show (20 : ℝ) + -20 = 0 by norm_num, Real.exp_zero,
      one_mul] at this
  have hT0 := Scales.T₀_pos hg
  calc ∫ y, cfg.Zsecond g y ^ p g
      ≤ ∫ y, (250 * Scales.T₀ g ^ 3) ^ p g *
          ∑ j, (cfg.Vd j).indicator (fun _ => cfg.csecond g j ^ p g) y :=
        integral_mono (integrable_rpow_p hg hZpot.nonneg hZpot.memLp) (hint.const_mul _)
          fun y => cfg.Zsecond_rpow_le hg hg1 hc hb h y
    _ = (250 * Scales.T₀ g ^ 3) ^ p g *
          ∑ j, Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j ^ p g := by
        rw [integral_const_mul, cfg.integral_sum_indicator _ hρ]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        calc ∑ j, Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j ^ p g
            ≤ ∑ j, Real.pi * Scales.T₀ g ^ 2 *
                Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
                (if cfg.aper j < Scales.T₀ g then
                  cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j)) else 0) :=
              Finset.sum_le_sum fun j _ => cfg.site_le hg hc hb h j
          _ = Real.pi * Scales.T₀ g ^ 2 * Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
                ∑ j, (if cfg.aper j < Scales.T₀ g then
                  cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j)) else 0) := by
              rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end Config

/-! ### (zcost) -/

/-- **(zcost)** (paper, line 1162; proof at lines 1166–1169) with `C = 32(1 + (C_M C_Z/c²)²)`,
`C_M` the constant of `finite_maximal_dual`. -/
theorem zcost_explicit : ZCostStatement := by
  intro c hc CZ hCZ
  obtain ⟨CM, hCM, hmax⟩ := finite_maximal_dual
  obtain ⟨CL, hCL, hL1⟩ := LTFixedRank.L1_upper
  set u : ℝ := CM * (CZ / c ^ 2) with hu
  have hu0 : 0 ≤ u := by positivity
  refine ⟨32 * (1 + u ^ 2), by positivity, ?_⟩
  intro β ν c₀ hc₀ m ε hε
  set K₀ : ℝ := 32 * CL * 62500 * Real.pi * Real.exp 20 with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  have hKJ : ∀ᶠ g in 𝓝[>] 0, 2 * Scales.K g ≤ c * Scales.J g := by
    filter_upwards [eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero
      (by norm_num : (0 : ℝ) < 11 / 1000)) (by positivity : 0 < c / 2),
      eventually_mem_nhdsWithin] with g hg (hg0 : 0 < g)
    have e : Scales.K g = g ^ (11 / 1000 : ℝ) * Scales.J g := by
      rw [Scales.K, Scales.J, ← Real.rpow_add hg0]; norm_num
    rw [e]
    have := Scales.J_pos hg0
    nlinarith
  filter_upwards [hKJ, eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow
      (-(1464 / 1000) - m) (a := 20 / 1000) (b := c / 2) (by norm_num) (by positivity))
      (div_pos hε hK₀), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hKJg hsm hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg B hb h hB
  have hT1 : 1 ≤ Scales.T₀ g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1.le (by norm_num)
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => by
    have := hb.t_pos i
    split_ifs
    · positivity
    · exact le_rfl)) hB
  have hZ1pot := cfg.isPot_Zfirst (g := g) hCZ
  have hZ2pot := cfg.isPot_Zsecond g
  have hZ4pot := cfg.isPot_four_Z (g := g) hCZ
  have hI1 := integrable_rpow_p hg0 hZ1pot.nonneg hZ1pot.memLp
  have hI2 := integrable_rpow_p hg0 hZ2pot.nonneg hZ2pot.memLp
  have hI4 := integrable_rpow_p hg0 hZ4pot.nonneg hZ4pot.memLp
  have hI12 : Integrable fun y => cfg.Zfirst g CZ y ^ p g + cfg.Zsecond g y ^ p g := hI1.add hI2
  -- `𝒫(4Z) ≤ 32 L₁ ∫Z'^p + 32 L₁ ∫Z''^p`
  have hprice : price g (fun y => 4 * cfg.Z g CZ y) ≤
      32 * (L1 g * ∫ y, cfg.Zfirst g CZ y ^ p g) + 32 * (L1 g * ∫ y, cfg.Zsecond g y ^ p g) := by
    rw [price_eq]
    calc L1 g * ∫ y, (4 * cfg.Z g CZ y) ^ p g
        ≤ L1 g * ∫ y, 32 * (cfg.Zfirst g CZ y ^ p g + cfg.Zsecond g y ^ p g) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hI4 (hI12.const_mul 32) fun y => ?_)
            (L1_nonneg g)
          rw [cfg.Z_eq_add g CZ y]
          exact four_add_rpow_le hg0 hg1.le (hZ1pot.nonneg y) (hZ2pot.nonneg y)
      _ = 32 * (L1 g * ∫ y, cfg.Zfirst g CZ y ^ p g) +
            32 * (L1 g * ∫ y, cfg.Zsecond g y ^ p g) := by
          rw [integral_const_mul, integral_add hI1 hI2]; ring
  -- the first density
  have h1 := first_density hCM hmax cfg hg0 hg1.le hc hCZ hb h hKJg
  have hfirst : (CM * (CZ * Scales.K g ^ 2 / (c * Scales.J g) ^ 2)) ^ p g ≤
      (1 + u ^ 2) * (Scales.K g / Scales.J g) ^ (2 * p g) := by
    have hJ := Scales.J_pos hg0
    have hK := Scales.K_pos hg0
    have e : CM * (CZ * Scales.K g ^ 2 / (c * Scales.J g) ^ 2) =
        u * (Scales.K g / Scales.J g) ^ 2 := by
      rw [hu]; field_simp
    rw [e, Real.mul_rpow hu0 (pow_nonneg (div_pos hK hJ).le 2),
      Real.rpow_mul (div_pos hK hJ).le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (rpow_le_one_add_sq hu0 hg0.le hg1.le)
      (Real.rpow_nonneg (pow_nonneg (div_pos hK hJ).le 2) _)
  -- the second density
  have h2 := cfg.second_density hg0 hg1 hc hb h hB
  have hL1g : L1 g ≤ CL / g := hL1 g hg0 hg1.le
  have hbase : (250 * Scales.T₀ g ^ 3) ^ p g ≤ 62500 * Scales.T₀ g ^ 6 := by
    have h250 : 1 ≤ 250 * Scales.T₀ g ^ 3 := by nlinarith [one_le_pow₀ hT1 (n := 3)]
    calc (250 * Scales.T₀ g ^ 3) ^ p g ≤ (250 * Scales.T₀ g ^ 3) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h250 (by show 1 + g ≤ 2; linarith)
      _ = 62500 * Scales.T₀ g ^ 6 := by rw [Real.rpow_two]; ring
  set E₀ := Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) with hE₀
  have hE₀pos : 0 < E₀ := Real.exp_pos _
  have hX0 : 0 ≤ Real.pi * Scales.T₀ g ^ 2 * E₀ * (Real.exp 20 * B) := by positivity
  have hI2' : ∫ y, cfg.Zsecond g y ^ p g ≤
      62500 * Scales.T₀ g ^ 6 * (Real.pi * Scales.T₀ g ^ 2 * E₀ * (Real.exp 20 * B)) :=
    h2.trans (mul_le_mul_of_nonneg_right hbase hX0)
  have hI2nn : 0 ≤ ∫ y, cfg.Zsecond g y ^ p g :=
    integral_nonneg fun y => Real.rpow_nonneg (hZ2pot.nonneg y) _
  have hkey : 32 * (CL / g) * (62500 * Scales.T₀ g ^ 6 *
      (Real.pi * Scales.T₀ g ^ 2 * E₀ * Real.exp 20)) ≤ ε * g ^ m := by
    have eT : Scales.T₀ g ^ 8 / g = g ^ (m : ℝ) * g ^ (-(1464 / 1000 : ℝ) - m) := by
      rw [← Real.rpow_add hg0, Scales.T₀, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hg0]
      congr 1
      push_cast
      ring
    have eE : E₀ = Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ)))) := by
      rw [hE₀, Scales.d₀', Scales.J, ← Real.rpow_add hg0]; norm_num
    have e1 : 32 * (CL / g) * (62500 * Scales.T₀ g ^ 6 *
        (Real.pi * Scales.T₀ g ^ 2 * E₀ * Real.exp 20)) = K₀ * (Scales.T₀ g ^ 8 / g) * E₀ := by
      rw [hK₀def]; field_simp
    rw [e1, eT, eE]
    calc K₀ * (g ^ (m : ℝ) * g ^ (-(1464 / 1000 : ℝ) - m)) *
          Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ))))
        = K₀ * g ^ (m : ℝ) * (g ^ (-(1464 / 1000 : ℝ) - m) *
            Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ))))) := by ring
      _ ≤ K₀ * g ^ (m : ℝ) * (ε / K₀) :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ε * g ^ m := by rw [Real.rpow_natCast]; field_simp
  have h2' : 32 * (L1 g * ∫ y, cfg.Zsecond g y ^ p g) ≤ ε * g ^ m * B := by
    calc 32 * (L1 g * ∫ y, cfg.Zsecond g y ^ p g)
        ≤ 32 * (CL / g * (62500 * Scales.T₀ g ^ 6 *
            (Real.pi * Scales.T₀ g ^ 2 * E₀ * (Real.exp 20 * B)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hL1g hI2' hI2nn (by positivity)) (by norm_num)
      _ = 32 * (CL / g) * (62500 * Scales.T₀ g ^ 6 *
            (Real.pi * Scales.T₀ g ^ 2 * E₀ * Real.exp 20)) * B := by ring
      _ ≤ ε * g ^ m * B := mul_le_mul_of_nonneg_right hkey hB0
  calc price g (fun y => 4 * cfg.Z g CZ y)
      ≤ 32 * (L1 g * ∫ y, cfg.Zfirst g CZ y ^ p g) +
          32 * (L1 g * ∫ y, cfg.Zsecond g y ^ p g) := hprice
    _ ≤ 32 * ((1 + u ^ 2) * (Scales.K g / Scales.J g) ^ (2 * p g) * cfg.Pin g) +
          ε * g ^ m * B :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hfirst
          (cfg.Pin_nonneg g))) (by norm_num)) h2'
    _ = 32 * (1 + u ^ 2) * (Scales.K g / Scales.J g) ^ (2 * p g) * cfg.Pin g +
          ε * g ^ m * B := by ring

end LTSmallExp.Comparison
