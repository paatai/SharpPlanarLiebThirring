import LTSmallExp.Selection.Defs
import LTSmallExp.Selection.Asymp

/-!
# Scale facts for the master inequality

As `g → 0⁺`: `(K/J)^{2p} ≤ g^{0.022}`, `(T/J)² T/J² = g^{0.026}`, `g T/J² = g^{1.042}`,
`δ^{1/8} → 0`, `δ^{1/8} = o(η)`, `τ → 0`, and `√τ = e^{-H₀/2}` is small compared with
`εa = e^{-(F₀ + J)}`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

theorem tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ => g ^ a) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- A quantity tending to zero is eventually at most any positive constant. -/
theorem eventually_le_of_tendsto_zero {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, f g ≤ ε :=
  hf.eventually (ge_mem_nhds hε)

theorem KJ_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    (Scales.K g / Scales.J g) ^ (2 * p g) ≤ g ^ (22 / 1000 : ℝ) := by
  have hKJ : Scales.K g / Scales.J g = g ^ (11 / 1000 : ℝ) := by
    rw [Scales.K, Scales.J, ← Real.rpow_sub hg]; norm_num
  have hp : p g = 1 + g := rfl
  rw [hKJ, ← Real.rpow_mul hg.le]
  apply Real.rpow_le_rpow_of_exponent_ge hg hg1.le
  rw [hp]; nlinarith

theorem tendsto_KJ : Tendsto (fun g => (Scales.K g / Scales.J g) ^ (2 * p g)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_nhdsGT_zero (a := 22 / 1000) (by norm_num)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    exact Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hg.le _) (Real.rpow_nonneg hg.le _)) _
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with g (hg : 0 < g) hg1
    exact KJ_le hg hg1.2

theorem TJ_mul_A_eq {g : ℝ} (hg : 0 < g) :
    (Scales.T₀ g / Scales.J g) ^ 2 * (Scales.T₀ g / Scales.J g ^ 2) = g ^ (26 / 1000 : ℝ) := by
  rw [Scales.T₀, Scales.J, ← Real.rpow_sub hg, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le, ← Real.rpow_sub hg, ← Real.rpow_add hg]
  norm_num

theorem g_mul_A_eq {g : ℝ} (hg : 0 < g) :
    g * (Scales.T₀ g / Scales.J g ^ 2) = g ^ (1042 / 1000 : ℝ) := by
  rw [Scales.T₀, Scales.J, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_sub hg]
  rw [show ∀ x : ℝ, g * g ^ x = g ^ (1 + x) from fun x => by rw [Real.rpow_add hg, Real.rpow_one]]
  norm_num

theorem tendsto_TJ_mul_A :
    Tendsto (fun g => (Scales.T₀ g / Scales.J g) ^ 2 * (Scales.T₀ g / Scales.J g ^ 2))
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_nhdsGT_zero (a := 26 / 1000) (by norm_num)).congr'
    (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => (TJ_mul_A_eq hg).symm)

theorem tendsto_g_mul_A :
    Tendsto (fun g => g * (Scales.T₀ g / Scales.J g ^ 2)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_nhdsGT_zero (a := 1042 / 1000) (by norm_num)).congr'
    (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => (g_mul_A_eq hg).symm)

theorem δ_rpow_eq (c₀ g a : ℝ) : Scales.δ c₀ g ^ a = Real.exp (-(c₀ * Scales.K g) * a) := by
  rw [Scales.δ, ← Real.exp_mul]

theorem tendsto_exp_neg_K {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g => Real.exp (-(c * Scales.K g))) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Scales.tendsto_K.const_mul_atTop hc)

theorem tendsto_δ8 {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun g => Scales.δ c₀ g ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_exp_neg_K (c := c₀ / 8) (by positivity)).congr fun g => ?_
  rw [δ_rpow_eq]; ring_nf

/-- `δ^{1/8} ≤ ε η` for small `g`: `δ^{1/8}/η = δ^{3/40}`. -/
theorem eventually_δ8_le_mul_η {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Scales.δ c₀ g ^ (1 / 8 : ℝ) ≤ ε * Scales.η c₀ g := by
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_exp_neg_K (c := 3 * c₀ / 40)
    (by positivity)) hε] with g hg
  rw [δ_rpow_eq, Scales.η, δ_rpow_eq]
  calc Real.exp (-(c₀ * Scales.K g) * (1 / 8))
      = Real.exp (-(3 * c₀ / 40 * Scales.K g)) * Real.exp (-(c₀ * Scales.K g) * (1 / 20)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ ε * Real.exp (-(c₀ * Scales.K g) * (1 / 20)) :=
        mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le

theorem tendsto_sqrt_τ : Tendsto (fun g => Real.sqrt (Scales.τ g)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto Scales.τ (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp Scales.tendsto_H₀
  simpa using h.sqrt

theorem sqrt_τ_eq (g : ℝ) : Real.sqrt (Scales.τ g) = Real.exp (-(Scales.H₀ g / 2)) := by
  rw [Scales.τ, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
    ← Real.exp_add]
  ring_nf

/-- `(1 + C) √τ ≤ εa` for small `g`: `H₀/2 ≥ 4F₀ ≥ F₀ + J + log(1 + C)`. -/
theorem eventually_sqrt_τ_le_εa {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ g in 𝓝[>] 0, (1 + C) * Real.sqrt (Scales.τ g) ≤ εa g := by
  have h8 := eventually_mul_rpow_neg_le (a := 53 / 1000) (a' := 54 / 1000) (C := 8)
    (by norm_num)
  have hF := Scales.tendsto_F₀.eventually_ge_atTop (Real.log (1 + C))
  filter_upwards [h8, hF, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g h8 hF (hg : 0 < g) hg1
  have hJF : Scales.J g ≤ Scales.F₀ g :=
    ((Scales.J_lt_A hg hg1.2).trans (Scales.A_lt_F₀ hg hg1.2)).le
  have hH : 8 * Scales.F₀ g ≤ Scales.H₀ g := h8
  have hF0 : 0 < Scales.F₀ g := Real.rpow_pos_of_pos hg _
  rw [sqrt_τ_eq, εa, ← Real.exp_log (by positivity : (0 : ℝ) < 1 + C), ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith
