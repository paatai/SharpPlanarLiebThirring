import LTSmallExp.Comparison.Reduction.Residual.Packing
import LTSmallExp.Comparison.Reduction.Residual.Hom

/-!
# The field of the residual: the smallness conditions of (res)

`ResSmall` collects the numerical inequalities between the scales
`K = γ^{-0.039}`, `J = γ^{-0.05}`, `T = γ^{-0.058}`, `H₀ = γ^{-0.054}`, `d = γ^{0.03}`,
`δ = e^{-c₀K}`, `τ = e^{-H₀}` used in the proof of (res) (paper, lines 1491–1506), for given
constants `c, β, c₀, C_Z` (of the configuration), `C_o, C_h, C_a` (of (osc), (hom) and the active
sites) and `c_L` (the lower bound `L₁(γ) ≥ c_L/γ`). Each holds for all small `γ`
(`resSmall_eventually`): the left sides are powers of `γ` times `e^{-c γ^{-a}}`, `a > 0`, or tend to
`0` with `γ`, while the right sides are powers of `γ` times `τ = e^{-γ^{-0.054}}`, and
`H₀ ≤ T/4`, `H₀ ≤ min(β, 1/4)/γ` for small `γ`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p)

/-- The numerical conditions on `γ` used in the proof of (res). -/
structure ResSmall (c β c₀ CZ Co Ch Ca cL : ℝ) (m : ℕ) (g : ℝ) : Prop where
  pos : 0 < g
  le_one : g ≤ 1
  one_le_K : 1 ≤ Scales.K g
  KJ : 4 * Scales.K g + 2 ≤ c * Scales.J g
  εd : Real.exp (-(c * Scales.J g)) ≤ Scales.d₀' g / 2
  d_le : Scales.d₀' g ≤ 1 / 4
  exp2 : Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) ≤ 2
  Kg : 200 * Scales.K g * g ≤ 1
  gL : g ≤ cL
  mp : (4 * Real.pi * Scales.K g ^ 2) ^ g * Real.exp (-(c * Scales.J g)) ≤ 1
  Φ1 : 2 * Ch * Scales.T₀ g * Real.exp (-(1 * (c * Scales.J g) / 2)) ≤ 1
  Φ2 : 2 * Ch * Scales.T₀ g * Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤ 1
  Zs : 128 * Ch * Real.exp 8 * Real.exp (-(Scales.d₀' g * (c * Scales.J g) / 2)) ≤
    Real.pi * g ^ m
  ZD : 64 * Ch * Scales.T₀ g ^ 3 *
    Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤ g ^ m * CZ
  g3 : 2 * g ^ 3 * Scales.T₀ g ≤ c * Scales.J g
  F : 12 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) * Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) ≤
    g ^ m
  bad : 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
      (4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
        (1 / (Real.pi * (c * Scales.J g) ^ 2))) *
      (1 + (200 * Scales.K g) ^ 2) ≤ g ^ m * Scales.τ g / 8
  tail : Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC (Scales.K g) (10 ^ 5) ≤
    g ^ m * Scales.τ g / 8
  act : Ca * (Real.exp (-(2 * β / g)) + Real.exp (-(1 / (2 * g)))) ≤ g ^ m * Scales.τ g / 8

/-! ### Asymptotics of the scales -/

theorem eventually_rpow_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, g ^ a ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using this.tendsto
  exact eventually_le_of_tendsto h hε

/-- `C γ^s e^{-bγ^{-a}} ≤ ε` for small `γ` (`a, b, ε > 0`). -/
theorem eventually_mul_rpow_exp_le (C s : ℝ) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, C * (g ^ s * Real.exp (-(b * g ^ (-a)))) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_rpow s ha hb).const_mul C
  rw [mul_zero] at h
  exact eventually_le_of_tendsto h hε

theorem eventually_pos_le_one : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ g ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with g hg using ⟨hg.1, hg.2.le⟩

theorem one_le_K {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.K g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem one_le_T₀ {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.T₀ g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem K_le_T₀ {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.K g ≤ Scales.T₀ g :=
  Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem eventually_εd {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c * Scales.J g)) ≤ Scales.d₀' g / 2 := by
  filter_upwards [eventually_mul_rpow_exp_le 1 (-(30 / 1000)) (a := 50 / 1000) (b := c)
    (by norm_num) hc (by norm_num : (0 : ℝ) < 1 / 2), self_mem_nhdsWithin] with g h (hg : 0 < g)
  rw [one_mul] at h
  unfold Scales.J Scales.d₀'
  have e : g ^ (30 / 1000 : ℝ) * g ^ (-(30 / 1000) : ℝ) = 1 := by
    rw [← Real.rpow_add hg]; norm_num
  calc Real.exp (-(c * g ^ (-(50 / 1000 : ℝ))))
      = g ^ (30 / 1000 : ℝ) * (g ^ (-(30 / 1000) : ℝ) *
          Real.exp (-(c * g ^ (-(50 / 1000 : ℝ))))) := by rw [← mul_assoc, e, one_mul]
    _ ≤ g ^ (30 / 1000 : ℝ) * (1 / 2) := by gcongr
    _ = g ^ (30 / 1000 : ℝ) / 2 := by ring

theorem eventually_Kg : ∀ᶠ g in 𝓝[>] 0, 200 * Scales.K g * g ≤ 1 := by
  filter_upwards [eventually_rpow_le (a := 961 / 1000) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 200), self_mem_nhdsWithin] with g h (hg : 0 < g)
  have e : Scales.K g * g = g ^ (961 / 1000 : ℝ) := by
    unfold Scales.K
    rw [← Real.rpow_add_one hg.ne']
    norm_num
  linarith

theorem eventually_mp {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0,
      (4 * Real.pi * Scales.K g ^ 2) ^ g * Real.exp (-(c * Scales.J g)) ≤ 1 := by
  filter_upwards [eventually_mul_rpow_exp_le (4 * Real.pi) (-(78 / 1000)) (a := 50 / 1000)
    (b := c) (by norm_num) hc one_pos, eventually_pos_le_one] with g h ⟨hg, hg1⟩
  have hK1 := one_le_K hg hg1
  have hK2 : Scales.K g ^ 2 = g ^ (-(78 / 1000) : ℝ) := by
    unfold Scales.K
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  have h1 : 1 ≤ 4 * Real.pi * Scales.K g ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : (4 * Real.pi * Scales.K g ^ 2) ^ g ≤ 4 * Real.pi * Scales.K g ^ 2 := by
    calc (4 * Real.pi * Scales.K g ^ 2) ^ g ≤ (4 * Real.pi * Scales.K g ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hg1
      _ = 4 * Real.pi * Scales.K g ^ 2 := Real.rpow_one _
  calc (4 * Real.pi * Scales.K g ^ 2) ^ g * Real.exp (-(c * Scales.J g))
      ≤ 4 * Real.pi * Scales.K g ^ 2 * Real.exp (-(c * Scales.J g)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 4 * Real.pi * (g ^ (-(78 / 1000) : ℝ) * Real.exp (-(c * g ^ (-(50 / 1000 : ℝ))))) := by
        rw [hK2]; unfold Scales.J; ring
    _ ≤ 1 := h

theorem eventually_Φ1 {c : ℝ} (Ch : ℝ) (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0,
      2 * Ch * Scales.T₀ g * Real.exp (-(1 * (c * Scales.J g) / 2)) ≤ 1 := by
  filter_upwards [eventually_mul_rpow_exp_le (2 * Ch) (-(58 / 1000)) (a := 50 / 1000)
    (b := c / 2) (by norm_num) (by positivity) one_pos] with g h
  unfold Scales.T₀ Scales.J
  have e : -(1 * (c * g ^ (-(50 / 1000 : ℝ))) / 2) = -(c / 2 * g ^ (-(50 / 1000 : ℝ))) := by
    ring
  rw [e]
  linarith

theorem J_div_K {g : ℝ} (hg : 0 < g) : Scales.J g / Scales.K g = g ^ (-(11 / 1000) : ℝ) := by
  unfold Scales.J Scales.K
  rw [← Real.rpow_sub hg]
  norm_num

theorem exp_inner_eq {c g : ℝ} (hg : 0 < g) :
    -(1 / (200 * Scales.K g) * (c * Scales.J g) / 2) = -(c / 400 * g ^ (-(11 / 1000) : ℝ)) := by
  rw [← J_div_K hg]
  ring

theorem eventually_Φ2 {c : ℝ} (Ch : ℝ) (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, 2 * Ch * Scales.T₀ g *
      Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤ 1 := by
  filter_upwards [eventually_mul_rpow_exp_le (2 * Ch) (-(58 / 1000)) (a := 11 / 1000)
    (b := c / 400) (by norm_num) (by positivity) one_pos, self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  rw [exp_inner_eq hg]
  unfold Scales.T₀
  linarith

theorem rpow_neg_natCast {g : ℝ} (hg : 0 < g) (m : ℕ) : g ^ (-(m : ℝ)) = (g ^ m)⁻¹ := by
  rw [Real.rpow_neg hg.le, Real.rpow_natCast]

theorem eventually_Zs {c Ch : ℝ} (m : ℕ) (hc : 0 < c) (hCh : 0 < Ch) :
    ∀ᶠ g in 𝓝[>] 0, 128 * Ch * Real.exp 8 *
      Real.exp (-(Scales.d₀' g * (c * Scales.J g) / 2)) ≤ Real.pi * g ^ m := by
  filter_upwards [eventually_mul_rpow_exp_le (128 * Ch * Real.exp 8 / Real.pi) (-(m : ℝ))
    (a := 20 / 1000) (b := c / 2) (by norm_num) (by positivity) one_pos, self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  have hdJ : Scales.d₀' g * Scales.J g = g ^ (-(20 / 1000) : ℝ) := by
    unfold Scales.d₀' Scales.J
    rw [← Real.rpow_add hg]
    norm_num
  have e : -(Scales.d₀' g * (c * Scales.J g) / 2) = -(c / 2 * g ^ (-(20 / 1000) : ℝ)) := by
    rw [← hdJ]; ring
  rw [rpow_neg_natCast hg] at h
  rw [e]
  have hgm : 0 < g ^ m := pow_pos hg m
  have hπ := Real.pi_pos
  have key : 128 * Ch * Real.exp 8 * Real.exp (-(c / 2 * g ^ (-(20 / 1000) : ℝ))) =
      Real.pi * g ^ m * (128 * Ch * Real.exp 8 / Real.pi *
        ((g ^ m)⁻¹ * Real.exp (-(c / 2 * g ^ (-(20 / 1000) : ℝ))))) := by
    field_simp
  rw [key]
  calc Real.pi * g ^ m * (128 * Ch * Real.exp 8 / Real.pi *
        ((g ^ m)⁻¹ * Real.exp (-(c / 2 * g ^ (-(20 / 1000) : ℝ)))))
      ≤ Real.pi * g ^ m * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.pi * g ^ m := mul_one _

theorem eventually_ZD {c Ch CZ : ℝ} (m : ℕ) (hc : 0 < c) (hCh : 0 < Ch) (hCZ : 0 < CZ) :
    ∀ᶠ g in 𝓝[>] 0, 64 * Ch * Scales.T₀ g ^ 3 *
      Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤ g ^ m * CZ := by
  filter_upwards [eventually_mul_rpow_exp_le (64 * Ch / CZ) (-(m : ℝ) + -(174 / 1000))
    (a := 11 / 1000) (b := c / 400) (by norm_num) (by positivity) one_pos, self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  have hT3 : Scales.T₀ g ^ 3 = g ^ (-(174 / 1000) : ℝ) := by
    unfold Scales.T₀
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  rw [Real.rpow_add hg, rpow_neg_natCast hg, ← hT3] at h
  rw [exp_inner_eq hg]
  have hgm : 0 < g ^ m := pow_pos hg m
  have key : 64 * Ch * Scales.T₀ g ^ 3 * Real.exp (-(c / 400 * g ^ (-(11 / 1000) : ℝ))) =
      g ^ m * CZ * (64 * Ch / CZ * ((g ^ m)⁻¹ * Scales.T₀ g ^ 3 *
        Real.exp (-(c / 400 * g ^ (-(11 / 1000) : ℝ))))) := by
    field_simp
  rw [key]
  calc g ^ m * CZ * (64 * Ch / CZ * ((g ^ m)⁻¹ * Scales.T₀ g ^ 3 *
        Real.exp (-(c / 400 * g ^ (-(11 / 1000) : ℝ)))))
      ≤ g ^ m * CZ * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = g ^ m * CZ := mul_one _

theorem eventually_g3 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, 2 * g ^ 3 * Scales.T₀ g ≤ c * Scales.J g := by
  filter_upwards [eventually_four_K_add_two_le hc, eventually_pos_le_one] with g hKJ ⟨hg, hg1⟩
  have hK : 0 ≤ Scales.K g := by unfold Scales.K; positivity
  have hT : Scales.T₀ g ≤ g⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have h1 : g ^ 3 * Scales.T₀ g ≤ 1 := by
    calc g ^ 3 * Scales.T₀ g ≤ g ^ 3 * g⁻¹ := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = g ^ 2 := by field_simp
      _ ≤ 1 := pow_le_one₀ hg.le hg1
  linarith

theorem eventually_F {c₀ Co : ℝ} (m : ℕ) (hc₀ : 0 < c₀) (hCo : 0 < Co) :
    ∀ᶠ g in 𝓝[>] 0, 12 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
      Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) ≤ g ^ m := by
  filter_upwards [eventually_mul_rpow_exp_le (12 * Co) (-Co + -(m : ℝ)) (a := 39 / 1000)
    (b := 3 * c₀ / 8) (by norm_num) (by positivity) one_pos, eventually_pos_le_one]
    with g h ⟨hg, hg1⟩
  have hδ0 : 0 < Scales.δ c₀ g := Real.exp_pos _
  have hK0 : 0 < Scales.K g := by unfold Scales.K; positivity
  have hδ1 : Scales.δ c₀ g ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp : 3 / 8 ≤ 1 / p g + -(1 / 8 : ℝ) := by
    have : 1 / 2 ≤ 1 / (1 + g) := one_div_le_one_div_of_le (by linarith) (by linarith)
    simp only [LTFixedRank.Exps.p]
    linarith
  have h1 : Scales.δ c₀ g ^ (1 / p g) * Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) ≤
      Real.exp (-(3 * c₀ / 8 * Scales.K g)) := by
    rw [← Real.rpow_add hδ0]
    calc Scales.δ c₀ g ^ (1 / p g + -(1 / 8 : ℝ)) ≤ Scales.δ c₀ g ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp
      _ = Real.exp (-(3 * c₀ / 8 * Scales.K g)) := by
          unfold Scales.δ
          rw [← Real.exp_mul]
          congr 1
          ring
  rw [Real.rpow_add hg, rpow_neg_natCast hg] at h
  have hgm : 0 < g ^ m := pow_pos hg m
  have hg0 : g ≠ 0 := hg.ne'
  calc 12 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) * Scales.δ c₀ g ^ (-(1 / 8 : ℝ))
      = 12 * Co * g ^ (-Co) * (Scales.δ c₀ g ^ (1 / p g) * Scales.δ c₀ g ^ (-(1 / 8 : ℝ))) := by
        ring
    _ ≤ 12 * Co * g ^ (-Co) * Real.exp (-(3 * c₀ / 8 * Scales.K g)) := by gcongr
    _ = 12 * Co * (g ^ (-Co) * (g ^ m)⁻¹ *
          Real.exp (-(3 * c₀ / 8 * g ^ (-(39 / 1000 : ℝ))))) * g ^ m := by
        unfold Scales.K
        field_simp
    _ ≤ 1 * g ^ m := by gcongr
    _ = g ^ m := one_mul _

/-- `H₀ ≤ T/4` for small `γ`. -/
theorem eventually_H₀_le_T₀ : ∀ᶠ g in 𝓝[>] 0, Scales.H₀ g ≤ Scales.T₀ g / 4 := by
  filter_upwards [eventually_rpow_le (a := 4 / 1000) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4), self_mem_nhdsWithin] with g h (hg : 0 < g)
  have e : Scales.T₀ g = Scales.H₀ g * g ^ (-(4 / 1000) : ℝ) := by
    unfold Scales.T₀ Scales.H₀
    rw [← Real.rpow_add hg]
    norm_num
  have hpos : 0 < g ^ (4 / 1000 : ℝ) := Real.rpow_pos_of_pos hg _
  have h4 : 4 ≤ g ^ (-(4 / 1000) : ℝ) := by
    rw [Real.rpow_neg hg.le, ← one_div, le_div_iff₀ hpos]
    linarith
  have hH : 0 ≤ Scales.H₀ g := by unfold Scales.H₀; positivity
  rw [e]
  nlinarith

/-- `H₀ ≤ ε/γ` for small `γ` (`ε > 0`). -/
theorem eventually_H₀_le_div {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, Scales.H₀ g ≤ ε / g := by
  filter_upwards [eventually_rpow_le (a := 946 / 1000) (by norm_num) hε, self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  have e : Scales.H₀ g * g = g ^ (946 / 1000 : ℝ) := by
    unfold Scales.H₀
    rw [← Real.rpow_add_one hg.ne']
    norm_num
  rw [le_div_iff₀ hg]
  linarith

theorem eventually_bad {c Ch : ℝ} (m : ℕ) (hc : 0 < c) (hCh : 0 < Ch) :
    ∀ᶠ g in 𝓝[>] 0, 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
      (4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
        (1 / (Real.pi * (c * Scales.J g) ^ 2))) *
      (1 + (200 * Scales.K g) ^ 2) ≤ g ^ m * Scales.τ g / 8 := by
  filter_upwards [eventually_mul_rpow_exp_le (8 * (8 * Ch * (4 / 3) * 25 * 40001))
    (-(m : ℝ) + -(290 / 1000)) (a := 58 / 1000) (b := 1 / 4) (by norm_num) (by norm_num)
    one_pos, eventually_H₀_le_T₀, eventually_four_K_add_two_le hc, eventually_pos_le_one]
    with g h hHT hKJ ⟨hg, hg1⟩
  have hK1 := one_le_K hg hg1
  have hT1 := one_le_T₀ hg hg1
  have hKT := K_le_T₀ hg hg1
  have hK0 : 0 < Scales.K g := by linarith
  have hcJ : 1 ≤ c * Scales.J g := by linarith
  have hT5 : Scales.T₀ g ^ 5 = g ^ (-(290 / 1000) : ℝ) := by
    unfold Scales.T₀
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  have hTexp : -(1 / 4 * g ^ (-(58 / 1000 : ℝ))) = -(Scales.T₀ g / 4) := by
    unfold Scales.T₀; ring
  rw [Real.rpow_add hg, rpow_neg_natCast hg, ← hT5, hTexp] at h
  have hP1 : (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 ≤ 25 * Scales.T₀ g ^ 2 := by
    have h1 : 4 * Scales.T₀ g / Scales.K g ≤ 4 * Scales.T₀ g :=
      div_le_self (by positivity) hK1
    have h0 : 0 ≤ 1 + 4 * Scales.T₀ g / Scales.K g := by positivity
    nlinarith
  have hP2 : 1 / (Real.pi * (c * Scales.J g) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hP3 : 1 + (200 * Scales.K g) ^ 2 ≤ 40001 * Scales.T₀ g ^ 2 := by nlinarith
  have hgm : 0 < g ^ m := pow_pos hg m
  have hE2 : Real.exp (-(Scales.T₀ g / 2)) =
      Real.exp (-(Scales.T₀ g / 4)) * Real.exp (-(Scales.T₀ g / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have hτ : Real.exp (-(Scales.T₀ g / 4)) ≤ Scales.τ g := by
    unfold Scales.τ
    exact Real.exp_le_exp.2 (by linarith)
  calc 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
        (4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
          (1 / (Real.pi * (c * Scales.J g) ^ 2))) * (1 + (200 * Scales.K g) ^ 2)
      ≤ 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
        (4 / 3 * (25 * Scales.T₀ g ^ 2) * 1) * (40001 * Scales.T₀ g ^ 2) := by gcongr
    _ = 8 * (8 * Ch * (4 / 3) * 25 * 40001) * ((g ^ m)⁻¹ * Scales.T₀ g ^ 5 *
          Real.exp (-(Scales.T₀ g / 4))) * (g ^ m / 8 * Real.exp (-(Scales.T₀ g / 4))) := by
        rw [hE2]
        field_simp
    _ ≤ 1 * (g ^ m / 8 * Scales.τ g) := by gcongr
    _ = g ^ m * Scales.τ g / 8 := by ring

theorem eventually_tail (m : ℕ) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC (Scales.K g) (10 ^ 5) ≤
      g ^ m * Scales.τ g / 8 := by
  have hP0 : 0 < packExpC 1 (10 ^ 5) := packExpC_pos one_pos (by norm_num)
  filter_upwards [eventually_mul_rpow_exp_le (4 * packExpC 1 (10 ^ 5) / Real.pi)
    (-(m : ℝ) + -1) (a := 1) (b := 1 / 2) one_pos (by norm_num) one_pos,
    eventually_H₀_le_div (ε := 1 / 2) (by norm_num), eventually_pos_le_one]
    with g h hH ⟨hg, hg1⟩
  have hK1 := one_le_K hg hg1
  have hpk : packExpC (Scales.K g) (10 ^ 5) ≤ packExpC 1 (10 ^ 5) :=
    packExpC_le one_pos hK1 (by norm_num)
  rw [Real.rpow_add hg, rpow_neg_natCast hg, Real.rpow_neg_one] at h
  have hgm : 0 < g ^ m := pow_pos hg m
  have hπ := Real.pi_pos
  have hE2 : Real.exp (-(1 / g)) =
      Real.exp (-(1 / 2 * g⁻¹)) * Real.exp (-(1 / 2 * g⁻¹)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hτ : Real.exp (-(1 / 2 * g⁻¹)) ≤ Scales.τ g := by
    unfold Scales.τ
    refine Real.exp_le_exp.2 ?_
    have : Scales.H₀ g ≤ 1 / 2 * g⁻¹ := by rw [← div_eq_mul_inv]; exact hH
    linarith
  calc Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC (Scales.K g) (10 ^ 5)
      ≤ Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC 1 (10 ^ 5) := by gcongr
    _ = 4 * packExpC 1 (10 ^ 5) / Real.pi * ((g ^ m)⁻¹ * g⁻¹ * Real.exp (-(1 / 2 * g⁻¹))) *
          (g ^ m / 8 * Real.exp (-(1 / 2 * g⁻¹))) := by
        rw [hE2]
        field_simp
        ring
    _ ≤ 1 * (g ^ m / 8 * Scales.τ g) := by gcongr
    _ = g ^ m * Scales.τ g / 8 := by ring

theorem eventually_act {β Ca : ℝ} (m : ℕ) (hβ : 0 < β) (hCa : 0 < Ca) :
    ∀ᶠ g in 𝓝[>] 0, Ca * (Real.exp (-(2 * β / g)) + Real.exp (-(1 / (2 * g)))) ≤
      g ^ m * Scales.τ g / 8 := by
  filter_upwards [eventually_mul_rpow_exp_le (16 * Ca) (-(m : ℝ)) (a := 1) (b := β) one_pos hβ
    one_pos, eventually_mul_rpow_exp_le (16 * Ca) (-(m : ℝ)) (a := 1) (b := 1 / 4) one_pos
    (by norm_num) one_pos, eventually_H₀_le_div hβ, eventually_H₀_le_div (ε := 1 / 4)
    (by norm_num), eventually_pos_le_one] with g h1 h2 hH1 hH2 ⟨hg, hg1⟩
  rw [rpow_neg_natCast hg, Real.rpow_neg_one] at h1 h2
  have hgm : 0 < g ^ m := pow_pos hg m
  have e1 : Real.exp (-(2 * β / g)) = Real.exp (-(β * g⁻¹)) * Real.exp (-(β * g⁻¹)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (-(1 / (2 * g))) =
      Real.exp (-(1 / 4 * g⁻¹)) * Real.exp (-(1 / 4 * g⁻¹)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hτ1 : Real.exp (-(β * g⁻¹)) ≤ Scales.τ g := by
    unfold Scales.τ
    refine Real.exp_le_exp.2 ?_
    have : Scales.H₀ g ≤ β * g⁻¹ := by rw [← div_eq_mul_inv]; exact hH1
    linarith
  have hτ2 : Real.exp (-(1 / 4 * g⁻¹)) ≤ Scales.τ g := by
    unfold Scales.τ
    refine Real.exp_le_exp.2 ?_
    have : Scales.H₀ g ≤ 1 / 4 * g⁻¹ := by rw [← div_eq_mul_inv]; exact hH2
    linarith
  have k1 : Ca * Real.exp (-(2 * β / g)) ≤ g ^ m / 16 * Scales.τ g := by
    calc Ca * Real.exp (-(2 * β / g))
        = 16 * Ca * ((g ^ m)⁻¹ * Real.exp (-(β * g⁻¹))) *
            (g ^ m / 16 * Real.exp (-(β * g⁻¹))) := by
          rw [e1]; field_simp
      _ ≤ 1 * (g ^ m / 16 * Scales.τ g) := by gcongr
      _ = g ^ m / 16 * Scales.τ g := one_mul _
  have k2 : Ca * Real.exp (-(1 / (2 * g))) ≤ g ^ m / 16 * Scales.τ g := by
    calc Ca * Real.exp (-(1 / (2 * g)))
        = 16 * Ca * ((g ^ m)⁻¹ * Real.exp (-(1 / 4 * g⁻¹))) *
            (g ^ m / 16 * Real.exp (-(1 / 4 * g⁻¹))) := by
          rw [e2]; field_simp
      _ ≤ 1 * (g ^ m / 16 * Scales.τ g) := by gcongr
      _ = g ^ m / 16 * Scales.τ g := one_mul _
  have : g ^ m * Scales.τ g / 8 = g ^ m / 16 * Scales.τ g + g ^ m / 16 * Scales.τ g := by ring
  rw [mul_add, this]
  exact add_le_add k1 k2

/-- The conditions `ResSmall` hold for all small `γ`. -/
theorem resSmall_eventually {c β c₀ CZ Co Ch Ca cL : ℝ} (m : ℕ) (hc : 0 < c) (hβ : 0 < β)
    (hc₀ : 0 < c₀) (hCZ : 0 < CZ) (hCo : 0 < Co) (hCh : 0 < Ch) (hCa : 0 < Ca) (hcL : 0 < cL) :
    ∀ᶠ g in 𝓝[>] 0, ResSmall c β c₀ CZ Co Ch Ca cL m g := by
  filter_upwards [eventually_pos_le_one, eventually_four_K_add_two_le hc, eventually_εd hc,
    eventually_rpow_le (a := 30 / 1000) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_Kg, Ioo_mem_nhdsGT hcL, eventually_mp hc, eventually_Φ1 Ch hc,
    eventually_Φ2 Ch hc, eventually_Zs m hc hCh, eventually_ZD m hc hCh hCZ, eventually_g3 hc,
    eventually_F m hc₀ hCo, eventually_bad m hc hCh, eventually_tail m, eventually_act m hβ hCa]
    with g ⟨hg, hg1⟩ hKJ hεd hd hKg hgL hmp hΦ1 hΦ2 hZs hZD hg3 hF hbad htail hact
  have hd' : Scales.d₀' g ≤ 1 / 4 := hd
  refine ⟨hg, hg1, one_le_K hg hg1, hKJ, hεd, hd', ?_, hKg, hgL.2.le, hmp, hΦ1, hΦ2, hZs, hZD,
    hg3, hF, hbad, htail, hact⟩
  calc Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
    _ = 2 := Real.exp_log two_pos

end LTSmallExp.Comparison
