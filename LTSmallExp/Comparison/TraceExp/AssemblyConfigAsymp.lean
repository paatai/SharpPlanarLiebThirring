import LTSmallExp.Selection.Asymp

/-!
# Section 10: the scales in the summation over the bands

(paper, lines 1864–1885.) The comparisons of the scales `K = g^{−.039}`, `J = g^{−.050}`,
`H₀ = g^{−.054}`, `T = T₀ = g^{−.058}`, `d = d₀' = g^{.030}` and `r = 2g` that absorb the right
sides of (inner), (exc), (oneside), its full version and (offsum) in the summation over the bands
of a configuration: `g log²(1/g) → 0`; `e^{−cK}`, `e^{−cT}` and `e^{−cdK}` (`dK = g^{−.009}`)
are smaller than every power of `g`; `η = δ^{1/20} = e^{−c₀K/20}` and `τ = e^{−H₀}` with
`H₀ ≪ T`; `dT = g^{−.028} ≪ K`; `1 ≤ J ≤ T` for `g ≤ 1`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace AssemblyConfig

/-- `C e^{−cf} → 0` along `f → ∞`. -/
private theorem eventually_mul_exp_neg_le {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) atTop)
    {C c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] 0, C * Real.exp (-(c * f g)) ≤ a := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hf.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds ha)

private theorem one_le_J {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.J g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

private theorem J_le_T₀ {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.J g ≤ Scales.T₀ g :=
  Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

/-- `g(1 + T) = g + g^{.942} ≤ 2` for `0 < g ≤ 1`. -/
private theorem mul_one_add_T₀_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    g * (1 + Scales.T₀ g) ≤ 2 := by
  have e : g * Scales.T₀ g = g ^ (942 / 1000 : ℝ) := by
    have h : g ^ (942 / 1000 : ℝ) = g ^ (1 : ℝ) * g ^ (-(58 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hg]; norm_num
    rw [Scales.T₀, h, Real.rpow_one]
  have h1 : g ^ (942 / 1000 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  rw [mul_add, mul_one, e]
  linarith

/-- `g log²(1/g) → 0` as `g → 0⁺`. -/
theorem eventually_mul_log_sq_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] 0, g * Real.log (1 / g) ^ 2 ≤ a := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num)).pow 2
  rw [zero_pow two_ne_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds ha), self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have hs : (g ^ (1 / 2 : ℝ)) ^ 2 = g := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hg0.le]
  have e : g * Real.log (1 / g) ^ 2 = (Real.log g * g ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hs, one_div, Real.log_inv, neg_sq, mul_comm]
  rw [e]
  exact hg

/-- `C e^{−cK} → 0`. -/
theorem eventually_exp_K_le {C c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] 0, C * Real.exp (-(c * Scales.K g)) ≤ a := by
  exact eventually_mul_exp_neg_le Scales.tendsto_K hc ha

/-- `rC(1 + T)e^{−cK} → 0`. -/
theorem eventually_rT_exp_K_le {C c a : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] 0, r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.K g)) ≤ a := by
  filter_upwards [eventually_exp_K_le (C := 4 * C) hc ha,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hK hg
  obtain ⟨hg0, hg1⟩ := hg
  have h2 := mul_one_add_T₀_le hg0 hg1
  have he := (Real.exp_pos (-(c * Scales.K g))).le
  calc r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.K g))
      = 2 * C * (g * (1 + Scales.T₀ g)) * Real.exp (-(c * Scales.K g)) := by
        rw [LTFixedRank.Exps.r]; ring
    _ ≤ 2 * C * 2 * Real.exp (-(c * Scales.K g)) := by gcongr
    _ = 4 * C * Real.exp (-(c * Scales.K g)) := by ring
    _ ≤ a := hK

/-- `rC(1 + T)e^{−cK} ≤ (ε/2)η` for `c₀ ≤ 10c`, since `η = e^{−c₀K/20} ≥ e^{−cK/2}`. -/
theorem eventually_rT_exp_K_le_eta {C c c₀ ε : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hc₀c : c₀ ≤ 10 * c) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.K g)) ≤
      ε / 2 * Scales.η c₀ g := by
  filter_upwards [eventually_rT_exp_K_le hC (half_pos hc) (half_pos hε), self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  have hK := Scales.K_pos hg
  have e : Real.exp (-(c * Scales.K g)) =
      Real.exp (-(c / 2 * Scales.K g)) * Real.exp (-(c / 2 * Scales.K g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hη : Real.exp (-(c / 2 * Scales.K g)) ≤ Scales.η c₀ g := by
    rw [Scales.η_eq]
    have := mul_le_mul_of_nonneg_right hc₀c hK.le
    exact Real.exp_le_exp.2 (by linarith)
  calc r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.K g))
      = r g * C * (1 + Scales.T₀ g) * Real.exp (-(c / 2 * Scales.K g)) *
          Real.exp (-(c / 2 * Scales.K g)) := by rw [e]; ring
    _ ≤ ε / 2 * Scales.η c₀ g := mul_le_mul h hη (Real.exp_pos _).le (by positivity)

/-- `rC(1 + T)e^{−cT} ≤ (ε/2)τ`, since `τ = e^{−H₀}` and `H₀ ≪ T`. -/
theorem eventually_rT_exp_T_le_tau {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.T₀ g)) ≤
      ε / 2 * Scales.τ g := by
  have hc' := hc.ne'
  filter_upwards [eventually_mul_exp_neg_le (C := 4 * C) Scales.tendsto_T₀ (half_pos hc)
      (half_pos hε),
    Selection.eventually_mul_rpow_neg_le (C := 2 / c)
      (show (54 / 1000 : ℝ) < 58 / 1000 by norm_num),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hT hH hg
  obtain ⟨hg0, hg1⟩ := hg
  have h2 := mul_one_add_T₀_le hg0 hg1
  have hHT : Scales.H₀ g ≤ c / 2 * Scales.T₀ g := by
    have e : Scales.H₀ g = c / 2 * (2 / c * g ^ (-(54 / 1000 : ℝ))) := by
      rw [Scales.H₀]; field_simp
    rw [e, Scales.T₀]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hτ : Real.exp (-(c * Scales.T₀ g)) ≤
      Real.exp (-(c / 2 * Scales.T₀ g)) * Scales.τ g := by
    rw [Scales.τ, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc r g * C * (1 + Scales.T₀ g) * Real.exp (-(c * Scales.T₀ g))
      = 2 * C * (g * (1 + Scales.T₀ g)) * Real.exp (-(c * Scales.T₀ g)) := by
        rw [LTFixedRank.Exps.r]; ring
    _ ≤ 2 * C * 2 * (Real.exp (-(c / 2 * Scales.T₀ g)) * Scales.τ g) := by gcongr
    _ = 4 * C * Real.exp (-(c / 2 * Scales.T₀ g)) * Scales.τ g := by ring
    _ ≤ ε / 2 * Scales.τ g := mul_le_mul_of_nonneg_right hT (Scales.τ_pos g).le

/-- `rC e^{−cdK} → 0`, since `dK = g^{−.009}`. -/
theorem eventually_r_exp_dK_le {C c a : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] 0, r g * C * Real.exp (-(c * Scales.d₀' g * Scales.K g)) ≤ a := by
  filter_upwards [eventually_mul_exp_neg_le (C := 2 * C)
      (Scales.tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 1000 by norm_num)) hc ha,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g h hg
  obtain ⟨hg0, hg1⟩ := hg
  have e : c * Scales.d₀' g * Scales.K g = c * g ^ (-(9 / 1000 : ℝ)) := by
    rw [mul_assoc, Scales.d₀', Scales.K, ← Real.rpow_add hg0]; norm_num
  have he := (Real.exp_pos (-(c * g ^ (-(9 / 1000 : ℝ))))).le
  rw [e]
  calc r g * C * Real.exp (-(c * g ^ (-(9 / 1000 : ℝ))))
      = 2 * g * C * Real.exp (-(c * g ^ (-(9 / 1000 : ℝ)))) := by rw [LTFixedRank.Exps.r]
    _ ≤ 2 * 1 * C * Real.exp (-(c * g ^ (-(9 / 1000 : ℝ)))) := by gcongr
    _ = 2 * C * Real.exp (-(c * g ^ (-(9 / 1000 : ℝ)))) := by ring
    _ ≤ a := h

/-- `e^{−cK} e^{C dT} (1 + T/J)/J ≤ (T/J)²`, since `dT = g^{−.028} ≪ K`. -/
theorem eventually_exp_dT_le {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c * Scales.K g)) * Real.exp (C * Scales.d₀' g * Scales.T₀ g) *
        (1 + Scales.T₀ g / Scales.J g) / Scales.J g ≤ (Scales.T₀ g / Scales.J g) ^ 2 := by
  have hc' := hc.ne'
  filter_upwards [Selection.eventually_mul_rpow_neg_le (C := 2 * C / c)
      (show (28 / 1000 : ℝ) < 39 / 1000 by norm_num),
    eventually_mul_exp_neg_le (C := 2) Scales.tendsto_K (half_pos hc) one_pos,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g h1 h2 hg
  obtain ⟨hg0, hg1⟩ := hg
  have hJ := Scales.J_pos hg0
  have hJ1 := one_le_J hg0 hg1
  have hJT := J_le_T₀ hg0 hg1
  have hdT : C * Scales.d₀' g * Scales.T₀ g ≤ c / 2 * Scales.K g := by
    have e : C * Scales.d₀' g * Scales.T₀ g = c / 2 * (2 * C / c * g ^ (-(28 / 1000 : ℝ))) := by
      have h : Scales.d₀' g * Scales.T₀ g = g ^ (-(28 / 1000 : ℝ)) := by
        rw [Scales.d₀', Scales.T₀, ← Real.rpow_add hg0]; norm_num
      rw [mul_assoc, h]; field_simp
    rw [e, Scales.K]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hexp : Real.exp (-(c * Scales.K g)) * Real.exp (C * Scales.d₀' g * Scales.T₀ g) ≤
      1 / 2 := by
    rw [← Real.exp_add]
    have h3 : Real.exp (-(c * Scales.K g) + C * Scales.d₀' g * Scales.T₀ g) ≤
        Real.exp (-(c / 2 * Scales.K g)) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hu : 1 ≤ Scales.T₀ g / Scales.J g := (one_le_div hJ).2 hJT
  have hfrac : (1 + Scales.T₀ g / Scales.J g) / Scales.J g ≤
      2 * (Scales.T₀ g / Scales.J g) ^ 2 := by
    have h4 : (1 + Scales.T₀ g / Scales.J g) / Scales.J g ≤ 1 + Scales.T₀ g / Scales.J g :=
      div_le_self (by linarith) hJ1
    have h5 := mul_le_mul hu hu zero_le_one (by linarith)
    rw [one_mul] at h5
    nlinarith
  calc Real.exp (-(c * Scales.K g)) * Real.exp (C * Scales.d₀' g * Scales.T₀ g) *
        (1 + Scales.T₀ g / Scales.J g) / Scales.J g
      = Real.exp (-(c * Scales.K g)) * Real.exp (C * Scales.d₀' g * Scales.T₀ g) *
          ((1 + Scales.T₀ g / Scales.J g) / Scales.J g) := by ring
    _ ≤ 1 / 2 * (2 * (Scales.T₀ g / Scales.J g) ^ 2) :=
        mul_le_mul hexp hfrac (by positivity) (by norm_num)
    _ = (Scales.T₀ g / Scales.J g) ^ 2 := by ring

/-- `g² ≤ r(T/J)²` for `0 < g ≤ 1`. -/
theorem sq_le_r_mul {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    g ^ 2 ≤ r g * (Scales.T₀ g / Scales.J g) ^ 2 := by
  have hJ := Scales.J_pos hg
  have hu : 1 ≤ Scales.T₀ g / Scales.J g := (one_le_div hJ).2 (J_le_T₀ hg hg1)
  have hu2 : 1 ≤ (Scales.T₀ g / Scales.J g) ^ 2 := one_le_pow₀ hu
  rw [LTFixedRank.Exps.r]
  calc g ^ 2 = g * g := sq g
    _ ≤ g * 1 := mul_le_mul_of_nonneg_left hg1 hg.le
    _ ≤ 2 * g * 1 := by linarith
    _ ≤ 2 * g * (Scales.T₀ g / Scales.J g) ^ 2 := mul_le_mul_of_nonneg_left hu2 (by positivity)

/-- `(1 + T)(1 + T/J)/J ≤ 4(T/J)²` for `0 < g ≤ 1`, since `1 ≤ J ≤ T`. -/
theorem one_add_T_mul_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    (1 + Scales.T₀ g) * (1 + Scales.T₀ g / Scales.J g) / Scales.J g ≤
      4 * (Scales.T₀ g / Scales.J g) ^ 2 := by
  have hJ := Scales.J_pos hg
  have hJ1 := one_le_J hg hg1
  have hJT := J_le_T₀ hg hg1
  have hT1 : 1 ≤ Scales.T₀ g := hJ1.trans hJT
  have hu : 1 ≤ Scales.T₀ g / Scales.J g := (one_le_div hJ).2 hJT
  have h1 : 1 + Scales.T₀ g ≤ 2 * Scales.T₀ g := by linarith
  have h2 : 1 + Scales.T₀ g / Scales.J g ≤ 2 * (Scales.T₀ g / Scales.J g) := by linarith
  calc (1 + Scales.T₀ g) * (1 + Scales.T₀ g / Scales.J g) / Scales.J g
      ≤ 2 * Scales.T₀ g * (2 * (Scales.T₀ g / Scales.J g)) / Scales.J g :=
        div_le_div_of_nonneg_right (mul_le_mul h1 h2 (by linarith) (by linarith)) hJ.le
    _ = 4 * (Scales.T₀ g / Scales.J g) ^ 2 := by ring

end AssemblyConfig

end LTSmallExp.Comparison
