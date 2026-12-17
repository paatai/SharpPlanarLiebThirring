import LTSmallExp.Comparison.Reduction.Residual.OscBounds
import LTSmallExp.Comparison.Reduction.Residual.Hom
import LTFixedRank.Scalar.RankOne

/-!
# The field of the residual: (osc) (paper, lines 1476–1487)

For `y, y' ∈ V_j`, `u_j(y) - u_j(y') = ∫_{V_j} (G_k(y - w) - G_k(y' - w)) s_R(w) dw`, and
`u_j(y) = ∫_{V_j} G_k(y - w) s_R(w) dw`. With `a = 1 + γ/4`, `s = 2a/(a-1)`:

* `sq_setIntegral_Vd_le`: the weighted Cauchy–Schwarz and Hölder inequalities with the two
  factors of `OscBounds.lean`, for any `h` with the logarithmic majorant on `V_j`.
* `osc_phi_factor_le`, `osc_kernel_factor_le`, `osc_t_cancel`: the `L^a` factor is
  `≤ 6 δ^{1/p}` (as `δ^{-γ/(2p)} ≤ 2`, and `(πL_j²)^{1-e} ≤ 2` by `L_j ≤ T`), the `Lˢ` factor is
  `≤ 4 M² γ^{-2}`, and the powers of `t_j` cancel.
* `Config.osc_explicit`: (osc) with `C = max(24 M², 2)`, `M = max(4, 10 C₀)`.

The price of `R` on `V_j ⊂ V_j⁺` is `≤ δ t_j^r` by (iii), so `∫_{V_j} (R/t_j²)^p ≤ (δ/L₁)/t_j²`
with `δ/L₁ ≤ δ` as `L₁ ≥ c/γ ≥ 1`. The differences need no condition on `k`; the sup bound uses
`k ≥ γ t_j`.
-/

open MeasureTheory Metric Real Filter Topology
open LTFixedRank.Exps (p)

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (freeKernel)

/-! ### Smallness of `γ` -/

/-- The conditions on `γ` used in (osc). -/
theorem osc_eventually (c₀ : ℝ) {cL : ℝ} (hcL : 0 < cL) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ g ≤ 1 / 100 ∧ g ≤ cL ∧
      (π * Scales.T₀ g ^ 2) ^ (2 * g) ≤ 2 ∧ c₀ * Scales.K g * g ≤ Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < min (1 / 100) cL :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by norm_num) hcL))
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), (π * Scales.T₀ g ^ 2) ^ (2 * g) ≤ 2 := by
    have hlim : Tendsto (fun g : ℝ => 2 * g * Real.log π -
        232 / 1000 * (Real.log g * g ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hA := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
      have hB : Tendsto (fun g : ℝ => 2 * g * Real.log π) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun g : ℝ => 2 * g * Real.log π) (𝓝 0) (𝓝 (2 * 0 * Real.log π)) :=
          ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      simpa using hB.sub (hA.const_mul (232 / 1000))
    filter_upwards [hlim.eventually (gt_mem_nhds hl2), self_mem_nhdsWithin] with g hg
      (hg0 : 0 < g)
    have hT : π * Scales.T₀ g ^ 2 = π * g ^ (-(116 / 1000 : ℝ)) := by
      unfold Scales.T₀
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
      norm_num
    rw [hT, Real.rpow_def_of_pos (by positivity), Real.log_mul pi_ne_zero (by positivity),
      Real.log_rpow hg0]
    calc exp ((Real.log π + -(116 / 1000) * Real.log g) * (2 * g))
        = exp (2 * g * Real.log π - 232 / 1000 * (Real.log g * g ^ (1 : ℝ))) := by
          rw [Real.rpow_one]; ring_nf
      _ ≤ exp (Real.log 2) := exp_le_exp.2 hg.le
      _ = 2 := exp_log two_pos
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), c₀ * Scales.K g * g ≤ Real.log 2 := by
    have hlim : Tendsto (fun g : ℝ => c₀ * g ^ (961 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun g : ℝ => c₀ * g ^ (961 / 1000 : ℝ)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
      have h := hc.tendsto
      simp only [Real.zero_rpow (show (961 / 1000 : ℝ) ≠ 0 by norm_num), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hl2), self_mem_nhdsWithin] with g hg
      (hg0 : 0 < g)
    have : Scales.K g * g = g ^ (961 / 1000 : ℝ) := by
      unfold Scales.K
      rw [← Real.rpow_add_one hg0.ne']
      norm_num
    rw [mul_assoc, this]
    exact hg.le
  filter_upwards [h1, h2, h3, h4] with g hg0 hg2 hg3 hg4
  exact ⟨hg0, (hg2.trans_le (min_le_left _ _)).le, (hg2.trans_le (min_le_right _ _)).le, hg3,
    hg4⟩

/-! ### The numerical factors -/

/-- The `L^a` factor: `(x + x^e V^{1-e})^{1/a} ≤ 6 δ^{1/p}` for `0 ≤ x ≤ δ ≤ 1`,
`δ^{-γ/(2p)} ≤ 2`, `V ≤ W`, `1 ≤ W`, `W^{2γ} ≤ 2`. -/
theorem osc_phi_factor_le {g δ x V W : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδg : δ ^ (-(g / (2 * (1 + g)))) ≤ 2) (hx0 : 0 ≤ x) (hxδ : x ≤ δ)
    (hV0 : 0 ≤ V) (hV : V ≤ W) (hW1 : 1 ≤ W) (hW : W ^ (2 * g) ≤ 2) :
    (x + x ^ ((1 + g / 4) * (1 - g / 2) / (1 + g)) *
      V ^ (1 - (1 + g / 4) * (1 - g / 2) / (1 + g))) ^ (1 / (1 + g / 4)) ≤
        6 * δ ^ (1 / (1 + g)) := by
  have ha1 : 0 < (1 + g / 4) * (1 - g / 2) := by nlinarith
  have ha2 : (1 + g / 4) * (1 - g / 2) < 1 + g := by nlinarith
  set e := (1 + g / 4) * (1 - g / 2) / (1 + g) with he_def
  have hp0 : 0 < 1 + g := by linarith
  have he0 : 0 < e := div_pos ha1 hp0
  have he1 : e < 1 := by rw [he_def, div_lt_one hp0]; exact ha2
  have h1e : 1 - e ≤ 2 * g := by
    rw [he_def, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp0]
    nlinarith
  have hxe : x ≤ x ^ e := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow he0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge h (hxδ.trans hδ1) he1.le
  have hxe' : x ^ e ≤ δ ^ e := Real.rpow_le_rpow hx0 hxδ he0.le
  have hVe : V ^ (1 - e) ≤ 2 :=
    (Real.rpow_le_rpow hV0 hV (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 h1e).trans hW)
  have hδe : 0 ≤ δ ^ e := by positivity
  have hE : x + x ^ e * V ^ (1 - e) ≤ 3 * δ ^ e := by
    have := mul_le_mul hxe' hVe (by positivity) hδe
    linarith
  have ha0 : 0 < 1 + g / 4 := by linarith
  have h3 : (3 : ℝ) ^ (1 / (1 + g / 4)) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show 1 / (1 + g / 4) ≤ 1 by rw [div_le_one ha0]; linarith)
  have hea : e * (1 / (1 + g / 4)) = 1 / (1 + g) + -(g / (2 * (1 + g))) := by
    rw [he_def]; field_simp; ring
  calc (x + x ^ e * V ^ (1 - e)) ^ (1 / (1 + g / 4))
      ≤ (3 * δ ^ e) ^ (1 / (1 + g / 4)) :=
        Real.rpow_le_rpow (by positivity) hE (by positivity)
    _ = 3 ^ (1 / (1 + g / 4)) * (δ ^ (1 / (1 + g)) * δ ^ (-(g / (2 * (1 + g))))) := by
        rw [Real.mul_rpow (by norm_num) hδe, ← Real.rpow_mul hδ0.le, hea,
          Real.rpow_add hδ0]
    _ ≤ 3 * (δ ^ (1 / (1 + g)) * 2) := by
        gcongr
    _ = 6 * δ ^ (1 / (1 + g)) := by ring

/-- The `Lˢ` factor: `((2π)^{-s} 3ˢ (Λˢ V + 2 (C₀ s)ˢ))^{2/s} ≤ 4 M² γ^{-2}` for `Λ ≤ 2/γ`,
`V ≤ 2^{8/γ}`, `M = max(4, 10 C₀)`, `s = 2a/(a-1)`, `a = 1 + γ/4`. -/
theorem osc_kernel_factor_le {g Λ V C₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 2 / g) (hV0 : 0 ≤ V) (hV : V ≤ 2 ^ (8 / g)) (hC₀ : 0 < C₀) :
    (((2 * π)⁻¹) ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) *
      3 ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) *
      (Λ ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) * V +
        2 * (C₀ * (2 * ((1 + g / 4) / (1 + g / 4 - 1)))) ^
          (2 * ((1 + g / 4) / (1 + g / 4 - 1))))) ^
        (2 / (2 * ((1 + g / 4) / (1 + g / 4 - 1)))) ≤
      4 * max 4 (10 * C₀) ^ 2 / g ^ 2 := by
  set s := 2 * ((1 + g / 4) / (1 + g / 4 - 1)) with hs_def
  have hg0 : g ≠ 0 := hg.ne'
  have hs : s = 8 / g + 2 := by
    rw [hs_def, show 1 + g / 4 - 1 = g / 4 by ring]; field_simp; ring
  have hs8 : 8 / g ≤ s := by rw [hs]; linarith
  have hs10 : s ≤ 10 / g := by
    rw [hs, show 10 / g = 8 / g + 2 / g by ring]
    have : 2 ≤ 2 / g := by rw [le_div_iff₀ hg]; linarith
    linarith
  have hs1 : 1 ≤ s := by
    rw [hs]; have : 0 ≤ 8 / g := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  set M := max 4 (10 * C₀) with hM
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMC : 10 * C₀ ≤ M := le_max_right _ _
  have hMg : 0 < M / g := by positivity
  have hV2 : V ≤ 2 ^ s := hV.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs8)
  have hΛV : Λ ^ s * V ≤ (M / g) ^ s := by
    calc Λ ^ s * V ≤ (2 / g) ^ s * 2 ^ s :=
          mul_le_mul (Real.rpow_le_rpow hΛ0 hΛ hs0.le) hV2 hV0 (by positivity)
      _ = (4 / g) ^ s := by
          rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
      _ ≤ (M / g) ^ s := by gcongr
  have hCs : (C₀ * s) ^ s ≤ (M / g) ^ s := by
    refine Real.rpow_le_rpow (by positivity) ?_ hs0.le
    calc C₀ * s ≤ C₀ * (10 / g) := by gcongr
      _ = 10 * C₀ / g := by ring
      _ ≤ M / g := by gcongr
  have h3s : (3 : ℝ) ≤ 3 ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs1
  have hsum : Λ ^ s * V + 2 * (C₀ * s) ^ s ≤ 3 ^ s * (M / g) ^ s := by
    have : 0 ≤ (M / g) ^ s := by positivity
    nlinarith
  have hbase : ((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * V + 2 * (C₀ * s) ^ s) ≤
      ((2 * π)⁻¹ * 3 * 3 * (M / g)) ^ s := by
    have hR : ((2 * π)⁻¹ * 3 * 3 * (M / g)) ^ s =
        ((2 * π)⁻¹) ^ s * 3 ^ s * (3 ^ s * (M / g) ^ s) := by
      rw [Real.mul_rpow (x := (2 * π)⁻¹ * 3 * 3) (by positivity) hMg.le,
        Real.mul_rpow (x := (2 * π)⁻¹ * 3) (by positivity) (by norm_num),
        Real.mul_rpow (x := (2 * π)⁻¹) (by positivity) (by norm_num)]
      ring
    rw [hR]
    gcongr
  have hpi : (2 * π)⁻¹ * 3 * 3 ≤ 2 := by
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  calc (((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * V + 2 * (C₀ * s) ^ s)) ^ (2 / s)
      ≤ (((2 * π)⁻¹ * 3 * 3 * (M / g)) ^ s) ^ (2 / s) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = ((2 * π)⁻¹ * 3 * 3 * (M / g)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
    _ ≤ (2 * (M / g)) ^ (2 : ℝ) := by gcongr
    _ = 4 * M ^ 2 / g ^ 2 := by rw [Real.rpow_two]; ring

/-- The powers of `t` cancel: `((t²)^{γ/4} E_φ)^{1/a} ((t²)⁻¹ E_h)^{2/s} = E_φ^{1/a} E_h^{2/s}`. -/
theorem osc_t_cancel {g t EΦ EH : ℝ} (hg : 0 < g) (ht : 0 < t) (hEΦ : 0 ≤ EΦ) (hEH : 0 ≤ EH) :
    ((t ^ 2) ^ (g / 4) * EΦ) ^ (1 / (1 + g / 4)) *
      ((t ^ 2)⁻¹ * EH) ^ (2 / (2 * ((1 + g / 4) / (1 + g / 4 - 1)))) =
    EΦ ^ (1 / (1 + g / 4)) * EH ^ (2 / (2 * ((1 + g / 4) / (1 + g / 4 - 1)))) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hex : 2 / (2 * ((1 + g / 4) / (1 + g / 4 - 1))) = g / 4 * (1 / (1 + g / 4)) := by
    field_simp; ring
  rw [Real.mul_rpow (by positivity) hEΦ, Real.mul_rpow (by positivity) hEH, ← Real.rpow_mul ht2.le,
    Real.inv_rpow ht2.le, hex]
  have : (t ^ 2) ^ (g / 4 * (1 / (1 + g / 4))) ≠ 0 := by positivity
  field_simp

/-- The numerical conclusion of (osc): if `I ≤ F_j B_φ^{1/a} B_h^{2/s}`, then
`I ≤ C γ^{-C} δ^{1/p} F_j` with `C = max(24 M², 2)`, `M = max(4, 10 C₀)`. -/
theorem osc_final_le {g δ x V W C₀ Λ F t I : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδg : δ ^ (-(g / (2 * (1 + g)))) ≤ 2) (hx0 : 0 ≤ x) (hxδ : x ≤ δ)
    (hV0 : 0 ≤ V) (hVW : V ≤ W) (hW1 : 1 ≤ W) (hW : W ^ (2 * g) ≤ 2) (hV8 : V ≤ 2 ^ (8 / g))
    (hC₀ : 0 < C₀) (hΛ0 : 0 ≤ Λ) (hΛ2 : Λ ≤ 2 / g) (hF : 0 ≤ F) (ht : 0 < t)
    (hI : I ≤ F * (((t ^ 2) ^ (g / 4) * (x + x ^ ((1 + g / 4) * (1 - g / 2) / (1 + g)) *
          V ^ (1 - (1 + g / 4) * (1 - g / 2) / (1 + g)))) ^ (1 / (1 + g / 4)) *
        ((t ^ 2)⁻¹ * (((2 * π)⁻¹) ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) *
          3 ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) *
          (Λ ^ (2 * ((1 + g / 4) / (1 + g / 4 - 1))) * V +
            2 * (C₀ * (2 * ((1 + g / 4) / (1 + g / 4 - 1)))) ^
              (2 * ((1 + g / 4) / (1 + g / 4 - 1)))))) ^
          (2 / (2 * ((1 + g / 4) / (1 + g / 4 - 1)))))) :
    I ≤ max (24 * max 4 (10 * C₀) ^ 2) 2 * g ^ (-max (24 * max 4 (10 * C₀) ^ 2) 2) *
      δ ^ (1 / (1 + g)) * F := by
  set s := 2 * ((1 + g / 4) / (1 + g / 4 - 1)) with hs_def
  set e := (1 + g / 4) * (1 - g / 2) / (1 + g) with he_def
  set M := max 4 (10 * C₀) with hM
  set C := max (24 * M ^ 2) 2 with hC
  have hs0 : 0 < s := by
    rw [hs_def, show 1 + g / 4 - 1 = g / 4 by ring]; positivity
  have hEΦ : 0 ≤ x + x ^ e * V ^ (1 - e) := by positivity
  have hEH : 0 ≤ ((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * V + 2 * (C₀ * s) ^ s) := by positivity
  rw [osc_t_cancel hg ht hEΦ hEH] at hI
  have hphi := osc_phi_factor_le hg hg1 hδ0 hδ1 hδg hx0 hxδ hV0 hVW hW1 hW
  have hkern := osc_kernel_factor_le hg hg1 hΛ0 hΛ2 hV0 hV8 hC₀
  have hA0 : 0 ≤ (x + x ^ e * V ^ (1 - e)) ^ (1 / (1 + g / 4)) := by positivity
  have hB0 : 0 ≤ (((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * V + 2 * (C₀ * s) ^ s)) ^ (2 / s) := by
    positivity
  have hδp : 0 ≤ δ ^ (1 / (1 + g)) := by positivity
  have hC2 : 2 ≤ C := le_max_right _ _
  have hgC : (g ^ 2)⁻¹ ≤ g ^ (-C) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hg.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
  refine hI.trans ?_
  calc F * ((x + x ^ e * V ^ (1 - e)) ^ (1 / (1 + g / 4)) *
        (((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * V + 2 * (C₀ * s) ^ s)) ^ (2 / s))
      ≤ F * (6 * δ ^ (1 / (1 + g)) * (4 * M ^ 2 / g ^ 2)) := by
        gcongr
    _ = 24 * M ^ 2 * (g ^ 2)⁻¹ * δ ^ (1 / (1 + g)) * F := by ring
    _ ≤ C * g ^ (-C) * δ ^ (1 / (1 + g)) * F := by
        gcongr
        exact le_max_left _ _

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

omit [Fintype ι] in
/-- `u_j(y) = ∫_{V_j} G_k(y - w) s_R(w) dw`. -/
theorem resFieldIn_eq_setIntegral {k : ℝ} (f : Plane → ℝ) (j : ι) (y : Plane) :
    cfg.resFieldIn g k f j y = ∫ w in cfg.Vd j, freeKernel k (y - w) * (√(cfg.R g w) * f w) := by
  unfold resFieldIn srcPot
  rw [← integral_indicator (cfg.measurableSet_Vd j)]
  congr 1
  funext w
  by_cases hw : w ∈ cfg.Vd j
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]; rfl
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]

theorem integrable_freeKernel_mul_resSrc (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : MemLp f 2) (y : Plane) :
    Integrable fun w => freeKernel k (y - w) * (√(cfg.R g w) * f w) := by
  have hs : MemLp (cfg.resSrc g f) (ENNReal.ofReal 2) := by simpa using cfg.memLp_resSrc hb hf
  exact integrable_freeKernel_mul_of_abs_le hk one_lt_two hs hs.aestronglyMeasurable
    (fun _ => le_rfl) y

/-- `u_j(y) - u_j(y') = ∫_{V_j} (G_k(y - w) - G_k(y' - w)) s_R(w) dw`. -/
theorem resFieldIn_sub_eq_setIntegral (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : MemLp f 2) (j : ι) (y y' : Plane) :
    cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j y' =
      ∫ w in cfg.Vd j, (freeKernel k (y - w) - freeKernel k (y' - w)) * (√(cfg.R g w) * f w) := by
  rw [cfg.resFieldIn_eq_setIntegral f j y, cfg.resFieldIn_eq_setIntegral f j y',
    ← integral_sub (cfg.integrable_freeKernel_mul_resSrc hb hk hf y).integrableOn
      (cfg.integrable_freeKernel_mul_resSrc hb hk hf y').integrableOn]
  congr 1
  funext w
  ring

theorem measurable_freeKernel_sub (k : ℝ) (y : Plane) :
    Measurable fun w : Plane => freeKernel k (y - w) := by
  unfold freeKernel
  exact measurable_const.mul (LTFixedRank.measurable_besselK0.comp
    (measurable_const.mul (measurable_const.sub measurable_id).norm))

/-- `∫_{V_j} (R/t_j²)^p ≤ (δ/L₁)/t_j²`, from the price of `R` on `V_j⁺` (iii). -/
theorem lintegral_R_rpow_Vd_le (hb : cfg.Basic g) (hg : 0 < g) {c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) (j : ι) (hL1 : 0 < LTFixedRank.L1 g) :
    ∫⁻ y in cfg.Vd j, ENNReal.ofReal ((cfg.R g y / cfg.t j ^ 2) ^ (1 + g)) ≤
      ENNReal.ofReal (Scales.δ c₀ g / LTFixedRank.L1 g / cfg.t j ^ 2) := by
  have ht := hb.t_pos j
  have ht2 : 0 < cfg.t j ^ 2 := by positivity
  set t := cfg.t j
  obtain ⟨B, hB⟩ := hb.V_bdd
  have hR0 := cfg.R_nonneg g
  have hRB : ∀ y, cfg.R g y ≤ B := fun y =>
    (cfg.R_le_V g hb.V_nonneg y).trans (hB ⟨y, rfl⟩)
  have hRm := cfg.measurable_R g hb
  have hsub : cfg.Vd j ⊆ cfg.Vp j :=
    ball_subset_ball (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hint : IntegrableOn (fun y => cfg.R g y ^ (1 + g)) (cfg.Vp j) := by
    refine Measure.integrableOn_of_bounded (M := B ^ (1 + g)) measure_ball_lt_top.ne
      (hRm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hR0 y) _)]
    exact Real.rpow_le_rpow (hR0 y) (hRB y) (by linarith)
  have hprice := hh.R_aperture j
  rw [priceOn_eq] at hprice
  have hI : ∫ y in cfg.Vp j, cfg.R g y ^ (1 + g) ≤
      Scales.δ c₀ g * t ^ (2 * g) / LTFixedRank.L1 g := by
    rw [le_div_iff₀ hL1, mul_comm]
    exact hprice
  have hpow : (t ^ 2) ^ (1 + g) = t ^ 2 * t ^ (2 * g) := by
    rw [Real.rpow_add ht2, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hpt : ∀ y, ENNReal.ofReal ((cfg.R g y / t ^ 2) ^ (1 + g)) =
      ENNReal.ofReal (((t ^ 2) ^ (1 + g))⁻¹) * ENNReal.ofReal (cfg.R g y ^ (1 + g)) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow (hR0 y) ht2.le]
    ring_nf
  calc ∫⁻ y in cfg.Vd j, ENNReal.ofReal ((cfg.R g y / t ^ 2) ^ (1 + g))
      = ENNReal.ofReal (((t ^ 2) ^ (1 + g))⁻¹) *
          ∫⁻ y in cfg.Vd j, ENNReal.ofReal (cfg.R g y ^ (1 + g)) := by
        rw [← lintegral_const_mul (f := fun y => ENNReal.ofReal (cfg.R g y ^ (1 + g))) _
          (hRm.pow_const _).ennreal_ofReal]
        exact lintegral_congr fun y => hpt y
    _ ≤ ENNReal.ofReal (((t ^ 2) ^ (1 + g))⁻¹) *
          ∫⁻ y in cfg.Vp j, ENNReal.ofReal (cfg.R g y ^ (1 + g)) := by
        gcongr
    _ = ENNReal.ofReal (((t ^ 2) ^ (1 + g))⁻¹ * ∫ y in cfg.Vp j, cfg.R g y ^ (1 + g)) := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y => Real.rpow_nonneg (hR0 y) _)]
    _ ≤ ENNReal.ofReal (((t ^ 2) ^ (1 + g))⁻¹ *
          (Scales.δ c₀ g * t ^ (2 * g) / LTFixedRank.L1 g)) := by
        gcongr
    _ = ENNReal.ofReal (Scales.δ c₀ g / LTFixedRank.L1 g / t ^ 2) := by
        congr 1
        rw [hpow]
        have : t ^ (2 * g) ≠ 0 := by positivity
        field_simp

/-- The weighted Hölder inequality on `V_j` for a kernel `h` with the logarithmic majorant
(constant `Λ`): `(∫_{V_j} h s_R)² ≤ F_j B_φ^{1/a} B_h^{2/s}`, `a = 1 + γ/4`, `s = 2a/(a-1)`,
where `∫_{V_j} (R/t_j²)^p ≤ x/t_j²`. -/
theorem sq_setIntegral_Vd_le (hb : cfg.Basic g) (hg : 0 < g) (hg1 : g ≤ 1) {C₀ : ℝ}
    (hC₀0 : 0 < C₀)
    (hC₀ : ∀ s : ℝ, 1 ≤ s → Integrable (fun x : Plane => (max 0 (Real.log ‖x‖⁻¹)) ^ s) ∧
      ∫ x : Plane, (max 0 (Real.log ‖x‖⁻¹)) ^ s ≤ (C₀ * s) ^ s)
    {f : Plane → ℝ} (hf : MemLp f 2) (j : ι) (hL : 0 < cfg.aper j) {x : ℝ} (hx : 0 ≤ x)
    (hP : ∫⁻ y in cfg.Vd j, ENNReal.ofReal ((cfg.R g y / cfg.t j ^ 2) ^ (1 + g)) ≤
      ENNReal.ofReal (x / cfg.t j ^ 2))
    {h : Plane → ℝ} (hhm : Measurable h) {y y' : Plane} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hh : ∀ w ∈ cfg.Vd j, w ≠ y → w ≠ y' → |h w| ≤ (2 * π)⁻¹ * (Λ +
      max 0 (Real.log (cfg.t j * ‖y - w‖)⁻¹) + max 0 (Real.log (cfg.t j * ‖y' - w‖)⁻¹)))
    {s : ℝ} (hs : s = 2 * ((1 + g / 4) / (1 + g / 4 - 1))) :
    (∫ w in cfg.Vd j, h w * (√(cfg.R g w) * f w)) ^ 2 ≤
      cfg.resWeight g f j *
        (((cfg.t j ^ 2) ^ (g / 4) * (x + x ^ ((1 + g / 4) * (1 - g / 2) / (1 + g)) *
          (π * cfg.aper j ^ 2) ^ (1 - (1 + g / 4) * (1 - g / 2) / (1 + g)))) ^
            (1 / (1 + g / 4)) *
        ((cfg.t j ^ 2)⁻¹ * (((2 * π)⁻¹) ^ s * 3 ^ s *
          (Λ ^ s * (π * cfg.aper j ^ 2) + 2 * (C₀ * s) ^ s))) ^ (2 / s)) := by
  have ht := hb.t_pos j
  have ht2 : 0 < cfg.t j ^ 2 := by positivity
  have ha : 1 < 1 + g / 4 := by linarith
  have hs1 : 1 ≤ s := by
    rw [hs, show 1 + g / 4 - 1 = g / 4 by ring]
    have : 1 ≤ (1 + g / 4) / (g / 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hR0 := cfg.R_nonneg g
  have hRm := cfg.measurable_R g hb
  have hrad : 0 < cfg.aper j / cfg.t j := div_pos hL ht
  have hvolR : volume.real (cfg.Vd j) = (cfg.t j ^ 2)⁻¹ * (π * cfg.aper j ^ 2) := by
    rw [Vd, LTFixedRank.volume_real_ball_plane' _ hrad]
    field_simp
  have hfin : volume (cfg.Vd j) ≠ ⊤ := measure_ball_lt_top.ne
  have hvol : volume (cfg.Vd j) ≤ ENNReal.ofReal (π * cfg.aper j ^ 2 / cfg.t j ^ 2) := by
    rw [← ofReal_measureReal hfin, hvolR, div_eq_inv_mul]
  have hBΦ := lintegral_wgtRatio_rpow_le hg hg1 ht hRm hR0 hx (by positivity) hP hvol
  have hBH := lintegral_rpow_abs_le_of_logPlus hC₀0 hC₀ ht hΛ hs1 (cfg.measurableSet_Vd j)
    hfin hh
  rw [hvolR, show ((2 * π)⁻¹) ^ s * 3 ^ s * (Λ ^ s * ((cfg.t j ^ 2)⁻¹ * (π * cfg.aper j ^ 2)) +
      2 * ((cfg.t j ^ 2)⁻¹ * (C₀ * s) ^ s)) = (cfg.t j ^ 2)⁻¹ * (((2 * π)⁻¹) ^ s * 3 ^ s *
        (Λ ^ s * (π * cfg.aper j ^ 2) + 2 * (C₀ * s) ^ s)) by ring] at hBH
  exact sq_setIntegral_le_holder ha (by rw [hs]) hf hhm.aestronglyMeasurable
    ((measurable_wgt g (cfg.t j)).comp hRm) (fun w => wgt_nonneg _ _ _)
    (fun w => wgt_le_one hg.le _ _) ((measurable_wgtRatio g (cfg.t j)).comp hRm)
    (fun w => wgtRatio_nonneg _ _ _) (fun w => sqrt_eq_sqrt_wgt_mul (hR0 w))
    (by positivity) (by positivity) hBΦ hBH

/-- (osc) with the explicit constant `C = max(24 M², 2)`, `M = max(4, 10 C₀)`. -/
theorem osc_explicit : ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (k : ℝ), 0 < k → ∀ f : Plane → ℝ, MemLp f 2 →
        (∀ y ∈ cfg.Vd j, ∀ y' ∈ cfg.Vd j,
          (cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j y') ^ 2 ≤
            C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) ∧
        (g * cfg.t j ≤ k → ∀ y ∈ cfg.Vd j,
          cfg.resFieldIn g k f j y ^ 2 ≤
            C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := LTFixedRank.integral_logPlus_rpow_le
  obtain ⟨cL, CL, hcL, -, hL1⟩ := LTFixedRank.L1_bounds
  refine ⟨max (24 * max 4 (10 * C₀) ^ 2) 2, by positivity, fun c β ν c₀ hc₀ => ?_⟩
  filter_upwards [osc_eventually c₀ hcL] with g ⟨hg, hg100, hgcL, hW, hKg⟩
  intro ι _ cfg hb hh j k hk f hf
  have hg1 : g ≤ 1 := by linarith
  have hp : p g = 1 + g := rfl
  rw [hp]
  have ht := hb.t_pos j
  rcases le_or_gt (cfg.aper j) 0 with hL0 | hL
  · have hempty : cfg.Vd j = ∅ := by
      rw [Vd]; exact ball_eq_empty.2 (div_nonpos_of_nonpos_of_nonneg hL0 ht.le)
    simp [hempty]
  have hLT : cfg.aper j ≤ Scales.T₀ g := hh.aper_le j
  have hδ0 : 0 < Scales.δ c₀ g := Scales.δ_pos c₀ g
  have hK0 : 0 < Scales.K g := Scales.K_pos hg
  have hδ1 : Scales.δ c₀ g ≤ 1 := by
    rw [Scales.δ]
    calc exp (-(c₀ * Scales.K g)) ≤ exp 0 := exp_le_exp.2 (by nlinarith)
      _ = 1 := exp_zero
  have hδg : Scales.δ c₀ g ^ (-(g / (2 * (1 + g)))) ≤ 2 := by
    calc Scales.δ c₀ g ^ (-(g / (2 * (1 + g))))
        = exp (c₀ * Scales.K g * g / (2 * (1 + g))) := by
          rw [Real.rpow_def_of_pos hδ0, Scales.δ, Real.log_exp]; congr 1; ring
      _ ≤ exp (Real.log 2) :=
          exp_le_exp.2 ((div_le_self (by positivity) (by linarith)).trans hKg)
      _ = 2 := exp_log two_pos
  obtain ⟨hL1lo, -⟩ := hL1 g hg hg1
  have hL1pos : 0 < LTFixedRank.L1 g := lt_of_lt_of_le (div_pos hcL hg) hL1lo
  have hL1ge : 1 ≤ LTFixedRank.L1 g := le_trans ((one_le_div hg).2 hgcL) hL1lo
  have hx0 : 0 ≤ Scales.δ c₀ g / LTFixedRank.L1 g := by positivity
  have hxδ : Scales.δ c₀ g / LTFixedRank.L1 g ≤ Scales.δ c₀ g := div_le_self hδ0.le hL1ge
  have hP := cfg.lintegral_R_rpow_Vd_le hb hg hh j hL1pos
  have hT1 : 1 ≤ Scales.T₀ g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hTg : Scales.T₀ g ≤ g⁻¹ := by
    rw [Scales.T₀, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hW1 : 1 ≤ π * Scales.T₀ g ^ 2 := by nlinarith [Real.pi_gt_three]
  have hVW : π * cfg.aper j ^ 2 ≤ π * Scales.T₀ g ^ 2 := by
    gcongr
  have hV8 : π * cfg.aper j ^ 2 ≤ 2 ^ (8 / g) := by
    have hT2 : Scales.T₀ g ^ 2 ≤ g⁻¹ := by
      have : Scales.T₀ g ^ 2 = g ^ (-(116 / 1000 : ℝ)) := by
        unfold Scales.T₀
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
        norm_num
      rw [this, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    have hl : (4 : ℝ) < Real.log 2 * 8 := by linarith [Real.log_two_gt_d9]
    calc π * cfg.aper j ^ 2 ≤ π * g⁻¹ := hVW.trans (by gcongr)
      _ ≤ 4 * g⁻¹ := by gcongr; linarith [Real.pi_lt_d2]
      _ ≤ Real.log 2 * (8 / g) + 1 := by
          rw [div_eq_mul_inv]
          nlinarith [mul_pos (sub_pos.2 hl) (inv_pos.2 hg)]
      _ ≤ exp (Real.log 2 * (8 / g)) := Real.add_one_le_exp _
      _ = 2 ^ (8 / g) := (Real.rpow_def_of_pos two_pos _).symm
  have hF : 0 ≤ cfg.resWeight g f j :=
    setIntegral_nonneg (cfg.measurableSet_Vd j) fun w _ =>
      mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  have hdist : ∀ y ∈ cfg.Vd j, ∀ w ∈ cfg.Vd j, cfg.t j * ‖y - w‖ ≤ 2 * cfg.aper j := by
    intro y hy w hw
    rw [Vd, mem_ball] at hy hw
    rw [← dist_eq_norm]
    have h1 := dist_triangle_right y w (cfg.x j)
    calc cfg.t j * dist y w ≤ cfg.t j * (2 * (cfg.aper j / cfg.t j)) := by
          gcongr; linarith
      _ = 2 * cfg.aper j := by field_simp
  refine ⟨fun y hy y' hy' => ?_, fun hgk y hy => ?_⟩
  · have hΛ0 : 0 ≤ max 0 (Real.log (2 * cfg.aper j)) := le_max_left _ _
    have hΛ2 : max 0 (Real.log (2 * cfg.aper j)) ≤ 2 / g := by
      refine max_le (by positivity) ?_
      calc Real.log (2 * cfg.aper j) ≤ 2 * cfg.aper j - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 2 / g := by rw [div_eq_mul_inv]; linarith
    rw [cfg.resFieldIn_sub_eq_setIntegral hb hk hf j y y']
    exact osc_final_le hg hg1 hδ0 hδ1 hδg hx0 hxδ (by positivity) hVW hW1 hW hV8 hC₀0 hΛ0 hΛ2
      hF ht (cfg.sq_setIntegral_Vd_le hb hg hg1 hC₀0 hC₀ hf j hL hx0 hP
        ((measurable_freeKernel_sub k y).sub (measurable_freeKernel_sub k y')) hΛ0
        (fun w hw hwy hwy' => abs_freeKernel_sub_le hk ht hwy hwy' (hdist y hy w hw)
          (hdist y' hy' w hw)) rfl)
  · have hΛ0 : 0 ≤ Real.log (3 / g) :=
      Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)
    have hΛ2 : Real.log (3 / g) ≤ 2 / g := by
      have h3 : 3 / g ≤ (1 / g) ^ 2 := by
        rw [div_pow, one_pow, div_le_div_iff₀ hg (by positivity)]
        nlinarith
      calc Real.log (3 / g) ≤ Real.log ((1 / g) ^ 2) := Real.log_le_log (by positivity) h3
        _ = 2 * Real.log (1 / g) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (1 / g - 1) := by
            gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 2 / g := by rw [mul_sub, mul_one_div]; linarith
    rw [cfg.resFieldIn_eq_setIntegral f j y]
    refine osc_final_le hg hg1 hδ0 hδ1 hδg hx0 hxδ (by positivity) hVW hW1 hW hV8 hC₀0 hΛ0 hΛ2
      hF ht (cfg.sq_setIntegral_Vd_le hb hg hg1 hC₀0 hC₀ hf j hL hx0 hP
        (measurable_freeKernel_sub k y) (y := y) (y' := y) hΛ0 (fun w hw hwy _ => ?_) rfl)
    have h1 := freeKernel_le_logPlus hg hg1 ht hgk (sub_ne_zero.2 (Ne.symm hwy))
    rw [abs_of_nonneg (LTFixedRank.freeKernel_nonneg _ _)]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [le_max_left 0 (Real.log (cfg.t j * ‖y - w‖)⁻¹)]

end Config

end LTSmallExp.Comparison
