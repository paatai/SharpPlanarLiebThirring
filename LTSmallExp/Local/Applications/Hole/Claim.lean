import LTSmallExp.Local.Applications.Hole.Classes
import LTSmallExp.Local.Applications.Hole.Dichotomy
import LTSmallExp.Local.Matrix.Drop

/-!
# (hole): deleting local cores decreases `Π` by little (paper, lines 1083–1108)

Let `Z` solve a local problem with error `ε ≤ g^{10}` and let `C_i = Z 1_{B(x_i, e^{-b/g})}` be
local cores of `Z` (Lemma `loc`) with tolerance `ν ≤ 1/4`. Deleting any set `J` of cores decreases
`Π` by at most `|J| e^{-c/g}` (lines 1083–1085):
`Π(Z) - Π(Z - Σ_{i ∈ J} C_i) ≤ |J| e^{-c_d/g}` for every valid list, with `C₂` large and then
`C₁` larger (line 1076).

Proof (`docs/blueprint/local-applications.md` §4.4). Let `d = e^{-b/g}`, `ρ = min(c_sep/4, 1)`,
`τ = e^{b/(2g)}`, `E = ⋃_J B(x_j, ρ)` and `Z' = Z - Σ_J C_j = Z 1_{A^c}` (`A` the union of the core
disks of `J`). A competitor `Y ≤ Z` of `Π(Z)` gives the competitor `Y 1_{E^c} ≤ Z'` of `Π(Z')`,
and `𝒟(Z, Y) - 𝒟(Z', Y 1_{E^c}) = D_E - L₁ ∫_E Z'^p` with `D_E = L₁ ∫_E (Z^p - Y^p)`
(`priceDist_sub_indicator_eq`). The scores are compared label by label (`Classes.lean`):
* labels with `V_i` at distance `≥ d` from the deleted centres: `Y ≤ Z' ≤ e^{-2/g}` on `V_i ∩ E`,
  loss `≤ L₁ N e^{-2p/g} |E|`;
* low labels `t_i ≤ τ` meeting a deleted core: charged to its missing price `≥ 1/2`;
* high labels with `𝒫(Z 1_{V_i^+}) > 4 √δ t_i^r`: charged to greedily retained disjoint balls;
* the remaining labels: by the dichotomy (`hole_dichotomy`, from (el)) the bracket of `Z`
  vanishes or `Z ≤ e^{-1/g}` on `V_i`, and replacing `Y` by `Z` costs `2N g^{-C₂} D_E`.
The credit `g^{-C₁} D_E` pays for the three charged parts once `C₁ = C₂ + 3`
(`claim_coef_le`), and the errors are `≤ |J| e^{-1/(2g)}` (`claim_error_le`); `c_d = 1/2`.
-/

open MeasureTheory Metric Filter Topology
open scoped Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1)
open LTFixedRank.Exps (p r p_pos)

variable {g : ℝ}

/-! ### The distance after deleting on `E` -/

/-- If `Z' = Z` off `E` and `Y ≤ Z`, then
`𝒟(Z, Y) - 𝒟(Z', Y 1_{E^c}) = L₁ ∫_E (Z^p - Y^p) - L₁ ∫_E Z'^p`. -/
theorem priceDist_sub_indicator_eq (hg : 0 < g) {Z Z' Y : Plane → ℝ} (hZ : IsPot g Z)
    (hZ' : IsPot g Z') (hY : IsPot g Y) (hYZ : ∀ y, Y y ≤ Z y) {E : Set Plane}
    (hE : MeasurableSet E) (hoff : ∀ y, y ∉ E → Z' y = Z y) :
    priceDist g Z Y - priceDist g Z' (Eᶜ.indicator Y) =
      (L1 g * ∫ y in E, (Z y ^ p g - Y y ^ p g)) - L1 g * ∫ y in E, Z' y ^ p g := by
  have hp := p_pos hg
  have iY := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZ := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have iZ' := integrable_rpow_p hg hZ'.nonneg hZ'.memLp
  have hY' : IsPot g (Eᶜ.indicator Y) := hY.indicator hE.compl
  have iY' := integrable_rpow_p hg hY'.nonneg hY'.memLp
  have i1 : Integrable fun y => |Z y ^ p g - Y y ^ p g| := (iZ.sub iY).abs
  have i2 : Integrable fun y => |Z' y ^ p g - Eᶜ.indicator Y y ^ p g| := (iZ'.sub iY').abs
  unfold priceDist
  rw [← integral_add_compl hE i1, ← integral_add_compl hE i2]
  have e1 : ∫ y in Eᶜ, |Z' y ^ p g - Eᶜ.indicator Y y ^ p g| =
      ∫ y in Eᶜ, |Z y ^ p g - Y y ^ p g| :=
    setIntegral_congr_fun hE.compl fun y hy => by rw [hoff y hy, Set.indicator_of_mem hy]
  have e2 : ∫ y in E, |Z' y ^ p g - Eᶜ.indicator Y y ^ p g| = ∫ y in E, Z' y ^ p g :=
    setIntegral_congr_fun hE fun y hy => by
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), Real.zero_rpow hp.ne', sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (hZ'.nonneg y) _)]
  have e3 : ∫ y in E, |Z y ^ p g - Y y ^ p g| = ∫ y in E, (Z y ^ p g - Y y ^ p g) :=
    setIntegral_congr_fun hE fun y _ =>
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) hp.le))
  rw [e1, e2, e3]
  ring

/-! ### The scales -/

theorem claim_scales {b csep c c₀ CL C₁ : ℝ} (hb : 0 < b) (hcsep : 0 < csep) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hCL : 0 < CL) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ g ≤ 1 / 48 ∧
      Disks.coreRad b g ≤ min (csep / 4) 1 / 6 ∧
      2 * Disks.coreRad b g * Real.exp (b / (2 * g)) ≤ 1 ∧
      (2 * Scales.T₀ g + 1) / Real.exp (b / (2 * g)) + Disks.coreRad b g ≤ min (csep / 4) 1 ∧
      g ^ (-(4 : ℝ)) ≤ Real.exp (b / (2 * g)) ∧
      Scales.K g ≤ c * Scales.J g ∧
      2 * (Real.sqrt (Scales.δ c₀ g) * Real.exp (b / (2 * g)) ^ r g) ≤ 1 / 4 ∧
      2 * π * CL * g ^ (-(C₁ + 1)) * Real.exp (-(1 / 2) / g) ≤ 1 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (csep / 4) 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by positivity) one_pos
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_right _ _
  rw [← hρ]
  have hA := Selection.eventually_exp_neg_le (a := 1) (c := b / 2) (C := ρ / 6)
    (N := 58 / 1000) one_pos (by positivity) (div_pos hρ0 (by norm_num))
  have hB := Selection.eventually_exp_neg_le (a := 1) (c := b / 2) (C := 1) (N := 4) one_pos
    (by positivity) one_pos
  have hK := Selection.eventually_mul_rpow_neg_le (a := 39 / 1000) (a' := 50 / 1000)
    (C := 1 / c) (by norm_num)
  have hδ := Selection.eventually_exp_neg_le (a := 39 / 1000) (c := c₀)
    (C := (1 / (8 * Real.exp b)) ^ 2) (N := 0) (by norm_num) hc₀ (by positivity)
  have hE := Selection.eventually_exp_neg_le (a := 1) (c := 1 / 2) (C := 1 / (2 * π * CL))
    (N := C₁ + 1) one_pos (by norm_num) (one_div_pos.2 (by have := Real.pi_pos; positivity))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 48), hA, hB, hK, hδ, hE] with
    g hg01 hA hB hK hδ hE
  obtain ⟨hg, hg48⟩ := hg01
  have hg1 : g ≤ 1 := by linarith
  have hgi : g ^ (-(1 : ℝ)) = g⁻¹ := Real.rpow_neg_one g
  have eu : Real.exp (-(b / 2 * g ^ (-(1 : ℝ)))) = Real.exp (-(b / (2 * g))) := by
    rw [hgi]; congr 1; field_simp
  rw [eu] at hA hB
  have hu0 : 0 < Real.exp (-(b / (2 * g))) := Real.exp_pos _
  have hg058 : g ^ (58 / 1000 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have hu6 : Real.exp (-(b / (2 * g))) ≤ ρ / 6 :=
    hA.trans (mul_le_of_le_one_right (by positivity) hg058)
  have hd : Disks.coreRad b g = Real.exp (-(b / (2 * g))) * Real.exp (-(b / (2 * g))) := by
    rw [Disks.coreRad, ← Real.exp_add]; congr 1; field_simp; ring
  have hu1 : Real.exp (-(b / (2 * g))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 < b / (2 * g) := by positivity
                              linarith)
  have hdu : Disks.coreRad b g ≤ Real.exp (-(b / (2 * g))) := by
    rw [hd]; exact mul_le_of_le_one_left hu0.le hu1
  have hτ : Real.exp (b / (2 * g)) = (Real.exp (-(b / (2 * g))))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have hT₀ : 1 ≤ Scales.T₀ g := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hT₀g : Scales.T₀ g * g ^ (58 / 1000 : ℝ) = 1 := by
    rw [Scales.T₀, ← Real.rpow_add hg]; norm_num
  refine ⟨hg, hg48.le, hdu.trans hu6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, hτ]
    calc 2 * (Real.exp (-(b / (2 * g))) * Real.exp (-(b / (2 * g)))) *
          (Real.exp (-(b / (2 * g))))⁻¹ = 2 * Real.exp (-(b / (2 * g))) := by field_simp
      _ ≤ 1 := by linarith
  · rw [hτ, div_inv_eq_mul]
    have h1 : (2 * Scales.T₀ g + 1) * Real.exp (-(b / (2 * g))) ≤
        3 * Scales.T₀ g * (ρ / 6 * g ^ (58 / 1000 : ℝ)) :=
      calc (2 * Scales.T₀ g + 1) * Real.exp (-(b / (2 * g))) ≤
            3 * Scales.T₀ g * Real.exp (-(b / (2 * g))) :=
            mul_le_mul_of_nonneg_right (by linarith) hu0.le
        _ ≤ 3 * Scales.T₀ g * (ρ / 6 * g ^ (58 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
    have h2 : 3 * Scales.T₀ g * (ρ / 6 * g ^ (58 / 1000 : ℝ)) = ρ / 2 := by
      calc _ = ρ / 2 * (Scales.T₀ g * g ^ (58 / 1000 : ℝ)) := by ring
        _ = ρ / 2 := by rw [hT₀g, mul_one]
    linarith [hdu, hu6]
  · rw [hτ, Real.rpow_neg hg.le]
    exact inv_anti₀ hu0 (by linarith [hB])
  · rw [Scales.K, Scales.J]
    calc g ^ (-(39 / 1000 : ℝ)) = c * (1 / c * g ^ (-(39 / 1000 : ℝ))) := by field_simp
      _ ≤ c * g ^ (-(50 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left hK hc.le
  · have hσ : Real.sqrt (Scales.δ c₀ g) ≤ 1 / (8 * Real.exp b) := by
      have h1 : Scales.δ c₀ g ≤ (1 / (8 * Real.exp b)) ^ 2 := by
        rw [Scales.δ, Scales.K]; rw [Real.rpow_zero, mul_one] at hδ; exact hδ
      calc Real.sqrt (Scales.δ c₀ g) ≤ Real.sqrt ((1 / (8 * Real.exp b)) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = 1 / (8 * Real.exp b) := Real.sqrt_sq (by positivity)
    have hτr : Real.exp (b / (2 * g)) ^ r g = Real.exp b := by
      rw [← Real.exp_mul]; congr 1; simp only [LTFixedRank.Exps.r]; field_simp
    rw [hτr]
    calc 2 * (Real.sqrt (Scales.δ c₀ g) * Real.exp b) ≤
          2 * (1 / (8 * Real.exp b) * Real.exp b) := by gcongr
      _ = 1 / 4 := by field_simp; ring
  · have e : Real.exp (-(1 / 2) / g) = Real.exp (-(1 / 2 * g ^ (-(1 : ℝ)))) := by
      rw [hgi]; congr 1; field_simp
    rw [e]
    have hgC : g ^ (-(C₁ + 1)) * g ^ (C₁ + 1) = 1 := by
      rw [← Real.rpow_add hg]; simp
    have hπ := Real.pi_pos
    calc 2 * π * CL * g ^ (-(C₁ + 1)) * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))
        ≤ 2 * π * CL * g ^ (-(C₁ + 1)) * (1 / (2 * π * CL) * g ^ (C₁ + 1)) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg (by positivity) (Real.rpow_nonneg hg.le _))
      _ = (2 * π * CL * (1 / (2 * π * CL))) * (g ^ (-(C₁ + 1)) * g ^ (C₁ + 1)) := by ring
      _ = 1 := by rw [hgC]; field_simp

/-- The coefficient of the credit: `4στ^r N(T + 1) + N(2T + 2) + 2N(T) g^{-C} ≤ g^{-(C+3)}`
for `2στ^r ≤ 1/4`, `2N(T) ≤ g^{-2}` and `g ≤ 1/48`. -/
theorem claim_coef_le {T s C : ℝ} (hg : 0 < g) (hg48 : g ≤ 1 / 48) (hT : 0 ≤ T) (hs0 : 0 ≤ s)
    (hs : 2 * s ≤ 1 / 4) (hC : 0 ≤ C)
    (hcount : 2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) ≤ g ^ (-2 : ℝ)) :
    4 * s * (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) +
        2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g)) +
        2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) * g ^ (-C) ≤ g ^ (-(C + 3)) := by
  have hq1 : (2 : ℝ) ^ (-g) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
  have hq : 0 < 1 - (2 : ℝ) ^ (-g) := by linarith
  have hN0 : 0 ≤ 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := count_nonneg hg T
  have hN1 : 2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g)) ≤
      25 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hq.le
  have hN2 : 2 * (4 * (2 * T + 2) + 1) ^ 2 / (1 - 2 ^ (-g)) ≤
      81 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hq.le
  have hG1 : 1 ≤ g ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg (by linarith) (by linarith)
  have hg1 : 48 ≤ g ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, le_inv_comm₀ (by norm_num) hg]; linarith
  have e : g ^ (-(C + 3)) = g ^ (-C) * g ^ (-2 : ℝ) * g ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hg, ← Real.rpow_add hg]; congr 1; ring
  rw [e]
  set N := 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) with hN
  have h1 : 4 * s * (2 * (4 * (T + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) ≤ 25 / 2 * N := by
    have := mul_le_mul_of_nonneg_left hN1 (by positivity : (0 : ℝ) ≤ 4 * s)
    nlinarith
  have hG2 : 0 ≤ g ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hg _).le
  calc _ ≤ 25 / 2 * N + 81 * N + 2 * N * g ^ (-C) := by linarith
    _ ≤ 48 * (2 * N) * g ^ (-C) := by nlinarith
    _ ≤ 48 * g ^ (-2 : ℝ) * g ^ (-C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) (by linarith)
    _ ≤ g ^ (-(1 : ℝ)) * g ^ (-2 : ℝ) * g ^ (-C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg1 hG2) (by linarith)
    _ = g ^ (-C) * g ^ (-2 : ℝ) * g ^ (-(1 : ℝ)) := by ring

/-- The errors: the labels missing the deleted cores, the labels with `Z ≤ e^{-1/g}`, and the
remainder `g^{-C₁} L₁ ∫_E Z'^p` are at most `|J| e^{-1/(2g)}`. -/
theorem claim_error_le {L₁ CL N C₁ vE Jc θ₀ θ₁ IZ : ℝ} (hg : 0 < g) (hL0 : 0 ≤ L₁)
    (hL : L₁ ≤ CL / g) (hN0 : 0 ≤ N) (hN : 2 * N ≤ g ^ (-2 : ℝ))
    (h2C : g ^ (-2 : ℝ) ≤ g ^ (-C₁)) (hvE0 : 0 ≤ vE) (hJc : 0 ≤ Jc) (hvE : vE ≤ Jc * π)
    (hθ₀ : θ₀ ≤ Real.exp (-1 / g)) (hθ₁ : θ₁ ≤ Real.exp (-1 / g))
    (hIZ : IZ ≤ Real.exp (-1 / g) * vE)
    (herr : 2 * π * CL * g ^ (-(C₁ + 1)) * Real.exp (-(1 / 2) / g) ≤ 1) :
    L₁ * (N * θ₀ * vE) + L₁ * (N * θ₁ * vE) + g ^ (-C₁) * (L₁ * IZ) ≤
      Jc * Real.exp (-(1 / 2) / g) := by
  have he : Real.exp (-1 / g) = Real.exp (-(1 / 2) / g) * Real.exp (-(1 / 2) / g) := by
    rw [← Real.exp_add]; congr 1; ring
  have hG : 0 < g ^ (-C₁) := Real.rpow_pos_of_pos hg _
  have hgC : g ^ (-C₁) / g = g ^ (-(C₁ + 1)) := by
    rw [Real.rpow_neg hg.le, Real.rpow_neg hg.le, Real.rpow_add hg, Real.rpow_one]
    field_simp
  have he0 : 0 ≤ Real.exp (-1 / g) := (Real.exp_pos _).le
  have he20 : 0 ≤ Real.exp (-(1 / 2) / g) := (Real.exp_pos _).le
  have hCLg : 0 ≤ CL / g := hL0.trans hL
  have a1 : L₁ * (N * θ₀ * vE) ≤ L₁ * (N * Real.exp (-1 / g) * vE) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ₀ hN0)
      hvE0) hL0
  have a2 : L₁ * (N * θ₁ * vE) ≤ L₁ * (N * Real.exp (-1 / g) * vE) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ₁ hN0)
      hvE0) hL0
  have a3 : g ^ (-C₁) * (L₁ * IZ) ≤ g ^ (-C₁) * (L₁ * (Real.exp (-1 / g) * vE)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIZ hL0) hG.le
  have h3 : 2 * N + g ^ (-C₁) ≤ 2 * g ^ (-C₁) := by linarith
  have h4 : L₁ * vE ≤ CL / g * (Jc * π) := mul_le_mul hL hvE hvE0 hCLg
  calc L₁ * (N * θ₀ * vE) + L₁ * (N * θ₁ * vE) + g ^ (-C₁) * (L₁ * IZ)
      ≤ L₁ * vE * Real.exp (-1 / g) * (2 * N + g ^ (-C₁)) := by nlinarith
    _ ≤ L₁ * vE * Real.exp (-1 / g) * (2 * g ^ (-C₁)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ CL / g * (Jc * π) * Real.exp (-1 / g) * (2 * g ^ (-C₁)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 he0) (by positivity)
    _ = Jc * (2 * π * CL * (g ^ (-C₁) / g) * Real.exp (-(1 / 2) / g)) *
          Real.exp (-(1 / 2) / g) := by rw [he]; ring
    _ = Jc * (2 * π * CL * g ^ (-(C₁ + 1)) * Real.exp (-(1 / 2) / g)) *
          Real.exp (-(1 / 2) / g) := by rw [hgC]
    _ ≤ Jc * 1 * Real.exp (-(1 / 2) / g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr hJc) he20
    _ = Jc * Real.exp (-(1 / 2) / g) := by ring

/-! ### The losses of the scores -/

/-- The losses of the scores when a competitor `Y ≤ Z` is removed on `E ⊇ ⋃_J B(x_j, ρ)`, by the
four classes of labels: with `N(T) = 2(4T + 1)²/(1 - 2^{-g})` and the credit coefficient
`4στ^r N(T₀ + 1) + N(2T₀ + 2) + 2N(T₀) g^{-C₂} ≤ G`,
`Σ π_i(Y) - Σ π_i(Y 1_{E^c}) ≤ G D_E + L₁ N(T₀) (e^{-2p/g} + e^{-p/g}) |E|`. -/
theorem claim_losses (hg : 0 < g) {c : ℝ} {L : HoleList} (hL : L.Valid g c)
    (ha0 : ∀ i, 0 < L.a i) (hKa : ∀ i, Scales.K g ≤ L.a i) {Y Z : Plane → ℝ} (hY : IsPot g Y)
    (hZ : IsPot g Z) (hYZ : ∀ y, Y y ≤ Z y) (c₀ C₂ : ℝ) {m : ℕ} (x : Fin m → Plane)
    (J : Finset (Fin m)) {d ρ τ : ℝ} (hd0 : 0 ≤ d) (hdρ : d ≤ ρ) (hτ : 0 < τ)
    (hdτ : 2 * d * τ ≤ 1) (hρbig : (2 * Scales.T₀ g + 1) / τ + d ≤ ρ)
    (hστ : 2 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) ≤ 1 / 4)
    (hcore : ∀ j ∈ J, 3 / 4 ≤ priceOn g Z (ball (x j) d)) {E : Set Plane}
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (hballE : ∀ j ∈ J, ball (x j) ρ ⊆ E)
    (hdisj : (J : Set (Fin m)).PairwiseDisjoint fun j => ball (x j) ρ)
    (hsmall : ∀ᵐ y, y ∈ E → (∀ j ∈ J, y ∉ ball (x j) d) → Z y ≤ Real.exp (-2 / g))
    (hdich : ∀ i, τ < L.t i → priceOn g Z (ball (L.x i) ((L.a i + 1) / L.t i)) ≤
        4 * (Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g) →
      (∫ y in ball (L.x i) (L.a i / L.t i), Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) ≤
          g ^ (-C₂) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g ∨
        ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ Real.exp (-1 / g))
    {G : ℝ} (hcoef : 4 * (Real.sqrt (Scales.δ c₀ g) * τ ^ r g) *
          (2 * (4 * (Scales.T₀ g + 1) + 1) ^ 2 / (1 - 2 ^ (-g))) +
        2 * (4 * (2 * Scales.T₀ g + 2) + 1) ^ 2 / (1 - 2 ^ (-g)) +
        2 * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g))) * g ^ (-C₂) ≤ G) :
    holeScoreSum g c₀ C₂ L Y - holeScoreSum g c₀ C₂ L (Eᶜ.indicator Y) ≤
      G * (L1 g * ∫ y in E, (Z y ^ p g - Y y ^ p g)) +
      (L1 g * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g)) * Real.exp (-2 / g) ^ p g *
          volume.real E) +
        L1 g * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g)) * Real.exp (-1 / g) ^ p g *
          volume.real E)) := by
  classical
  have hL0 : 0 ≤ L1 g := L1_nonneg g
  have iYp := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hpow : ∀ y, 0 ≤ Z y ^ p g - Y y ^ p g := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) (p_pos hg).le)
  obtain ⟨IE, hIE⟩ : ∃ IE : ℝ, IE = ∫ y in E, (Z y ^ p g - Y y ^ p g) := ⟨_, rfl⟩
  rw [← hIE]
  have hIE0 : 0 ≤ IE := by rw [hIE]; exact setIntegral_nonneg hE fun y _ => hpow y
  have hcoefDE := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hL0 hIE0)
  -- the partition of the labels
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin L.m), M = Finset.univ.filter (fun i : Fin L.m =>
      ∃ j ∈ J, dist (L.x i) (x j) < L.a i / L.t i + d) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin L.m), F = Finset.univ.filter (fun i : Fin L.m =>
      ¬ ∃ j ∈ J, dist (L.x i) (x j) < L.a i / L.t i + d) := ⟨_, rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ Lo : Finset (Fin L.m), Lo = M.filter (fun i => L.t i ≤ τ) := ⟨_, rfl⟩
  obtain ⟨Hi, hHi⟩ : ∃ Hi : Finset (Fin L.m), Hi = M.filter (fun i => ¬ L.t i ≤ τ) := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : Finset (Fin L.m), H1 = Hi.filter (fun i =>
      4 * (Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g) <
        priceOn g Z (ball (L.x i) ((L.a i + 1) / L.t i))) := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : Finset (Fin L.m), H2 = Hi.filter (fun i =>
      ¬ 4 * (Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g) <
        priceOn g Z (ball (L.x i) ((L.a i + 1) / L.t i))) := ⟨_, rfl⟩
  have hsplit1 : holeScoreSum g c₀ C₂ L Y - holeScoreSum g c₀ C₂ L (Eᶜ.indicator Y) =
      ∑ i ∈ M, (Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y -
        Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) (Eᶜ.indicator Y)) +
      ∑ i ∈ F, (Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y -
        Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) (Eᶜ.indicator Y)) := by
    unfold holeScoreSum
    rw [← Finset.sum_sub_distrib, hM, hF, Finset.sum_filter_add_sum_filter_not]
  have hsplit2 : ∑ i ∈ M, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y =
      ∑ i ∈ Lo, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y +
      ∑ i ∈ Hi, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y := by
    rw [hLo, hHi, Finset.sum_filter_add_sum_filter_not]
  have hsplit3 : ∑ i ∈ Hi, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y =
      ∑ i ∈ H1, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y +
      ∑ i ∈ H2, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y := by
    rw [hH1, hH2, Finset.sum_filter_add_sum_filter_not]
  have hmeet : ∑ i ∈ M,
      (Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y -
        Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) (Eᶜ.indicator Y)) ≤
      ∑ i ∈ M, Comparison.holeScore holeCutoff g c₀ C₂ (L.t i) (L.a i) (L.x i) Y :=
    Finset.sum_le_sum fun i _ => sub_le_self _ (holeScore_nonneg _ _ _ _ _ _ _)
  -- high labels: `V_i^+ ⊆ E`
  have hHiE : ∀ i ∈ Hi, ball (L.x i) ((L.a i + 1) / L.t i) ⊆ E := fun i hi y hy => by
    rw [hHi] at hi
    obtain ⟨hiM, hit⟩ := Finset.mem_filter.1 hi
    rw [hM] at hiM
    obtain ⟨-, j, hj, hij⟩ := Finset.mem_filter.1 hiM
    push Not at hit
    refine hballE j hj ?_
    rw [mem_ball] at hy ⊢
    have h1 := dist_triangle y (L.x i) (x j)
    have ht := hL.t_pos i
    have h2 : (2 * L.a i + 1) / L.t i ≤ (2 * Scales.T₀ g + 1) / τ :=
      calc (2 * L.a i + 1) / L.t i ≤ (2 * Scales.T₀ g + 1) / L.t i :=
            div_le_div_of_nonneg_right (by linarith [hL.aper_le i]) ht.le
        _ ≤ (2 * Scales.T₀ g + 1) / τ :=
            div_le_div_of_nonneg_left (by linarith [hL.aper_le i, ha0 i]) hτ hit.le
    have e : (L.a i + 1) / L.t i + L.a i / L.t i = (2 * L.a i + 1) / L.t i := by
      field_simp; ring
    linarith
  -- labels missing the deleted cores
  have hfar := sum_far_le hg hL.t_pos hL.sep hL.aper_le hY hE hEf c₀ C₂
    (Real.exp_pos (-2 / g)).le F (fun i hi => by
      rw [hF] at hi
      have hnm := (Finset.mem_filter.1 hi).2
      filter_upwards [hsmall] with y hy hyV hyE
      refine (hYZ y).trans (hy hyE fun j hj hyj => hnm ⟨j, hj, ?_⟩)
      rw [mem_ball] at hyV hyj
      have := dist_triangle (L.x i) y (x j)
      rw [dist_comm (L.x i) y] at this
      linarith)
  -- low labels
  have hlow := sum_low_le hg hL.t_pos hL.sep hL.aper_le hY hZ hYZ c₀ C₂ x J hd0 hdρ hτ hdτ hστ
    hcore Lo (fun i hi => by
      rw [hLo] at hi
      obtain ⟨hiM, hit⟩ := Finset.mem_filter.1 hi
      rw [hM] at hiM
      exact ⟨hit, (Finset.mem_filter.1 hiM).2⟩)
  have hballs : ∑ j ∈ J, L1 g * ∫ y in ball (x j) ρ, (Z y ^ p g - Y y ^ p g) ≤ L1 g * IE := by
    rw [← Finset.mul_sum, hIE]
    exact mul_le_mul_of_nonneg_left (sum_setIntegral_le_of_disjoint J
      (fun j => ball (x j) ρ) (f := fun y => Z y ^ p g - Y y ^ p g)
      (iZp.sub iYp) hpow (fun j _ => measurableSet_ball) hdisj hballE) hL0
  have hlow' := hlow.trans (mul_le_mul_of_nonneg_left hballs
    (by have := count_nonneg hg (Scales.T₀ g + 1); positivity))
  -- high labels with a large price
  have hhigh := sum_high_le hg hL.t_pos hL.sep (fun i => (ha0 i).le) hL.aper_le hY hZ hYZ c₀ C₂
    H1 (fun i hi => by
      rw [hH1] at hi
      obtain ⟨hiHi, hip⟩ := Finset.mem_filter.1 hi
      exact ⟨hHiE i hiHi, hip⟩)
  rw [← hIE] at hhigh
  -- the remaining labels
  have hbr := sum_bracket_le hg hL.t_pos hL.sep hL.aper_le hY hZ hYZ c₀ C₂ hE hEf
    (Real.exp_pos (-1 / g)).le H2 (fun i hi => by
      rw [hH2] at hi
      obtain ⟨hiHi, hip⟩ := Finset.mem_filter.1 hi
      have hiHi' := hiHi
      rw [hHi] at hiHi'
      obtain ⟨-, hit⟩ := Finset.mem_filter.1 hiHi'
      push Not at hit hip
      have ht := hL.t_pos i
      exact ⟨fun y hy => hHiE i hiHi (ball_subset_ball
        (div_le_div_of_nonneg_right (by linarith) ht.le) hy),
        div_le_div_of_nonneg_right (hKa i) ht.le, hdich i hit hip⟩)
  rw [← hIE] at hbr
  have e1 : L1 g * (g ^ (-C₂) * (2 * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g))) * IE)) =
      2 * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g))) * g ^ (-C₂) * (L1 g * IE) := by ring
  rw [e1] at hbr
  linarith

/-! ### The claim -/

/-- Deleting `|J|` local cores decreases `Π` by at most `|J| e^{-c_d/g}` (paper, lines
1083–1108). -/
theorem holePi_sub_delete_le {b csep ν : ℝ} (hb : 0 < b) (hcsep : 0 < csep) (hν : 0 < ν)
    (hν4 : ν ≤ 1 / 4) : ∃ C₁ C₂ : ℝ, ∀ c c₀ : ℝ, 0 < c → 0 < c₀ → ∃ cd > 0,
      ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν b csep Z m x →
        ∀ L : HoleList, L.Valid g c → ∀ J : Finset (Fin m),
          holePi g c₀ C₁ C₂ L Z - holePi g c₀ C₁ C₂ L (Z - ∑ i ∈ J, coreAt g b Z x i) ≤
            J.card * Real.exp (-cd / g) := by
  obtain ⟨C₂₀, hdich⟩ := hole_dichotomy
  obtain ⟨cL, CL, hcL, hCL, hL1⟩ := LTFixedRank.L1_bounds
  refine ⟨max C₂₀ 2 + 3, max C₂₀ 2, fun c c₀ hc hc₀ => ⟨1 / 2, by norm_num, ?_⟩⟩
  filter_upwards [hdich c₀ hc₀, claim_scales (C₁ := max C₂₀ 2 + 3) hb hcsep hc hc₀ hCL,
    eventually_count_le] with g hdich hsc hcount
  obtain ⟨hg, hg48, hdρ6, hdτ, hρbig, hτ4, hKJ, hστ, herr⟩ := hsc
  intro n Cs lam ε Z hZ hε m x H L hL J
  have hg1 : g ≤ 1 := by linarith
  have hZp : IsPot g Z := hZ.admissible.isPot
  obtain ⟨-, hLup⟩ := hL1 g hg hg1
  -- the scales
  have hd0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  have hρ0 : 0 < min (csep / 4) 1 := lt_min (by positivity) one_pos
  have hρ1 : min (csep / 4) 1 ≤ 1 := min_le_right _ _
  have hρc : min (csep / 4) 1 ≤ csep / 4 := min_le_left _ _
  have hdρ : Disks.coreRad b g ≤ min (csep / 4) 1 := by linarith
  have h4d : 4 * Disks.coreRad b g ≤ csep := by linarith
  have hdρc : Disks.coreRad b g + min (csep / 4) 1 ≤ csep := by linarith
  have h2ρ : 2 * min (csep / 4) 1 ≤ csep := by linarith
  have hρT : min (csep / 4) 1 < Real.exp (100 * Scales.T g) :=
    hρ1.trans_lt (Real.one_lt_exp_iff.2 (by have := Scales.T_pos hg; positivity))
  have ha0 : ∀ i, 0 < L.a i := fun i => (mul_pos hc (Scales.J_pos hg)).trans_le (hL.aper_ge i)
  have hKa : ∀ i, Scales.K g ≤ L.a i := fun i => hKJ.trans (hL.aper_ge i)
  -- `Z' = Z 1_{A^c}`, `A` the union of the core disks of `J`, and `E = ⋃_J B(x_j, ρ)`
  rw [Drop.sub_sum_coreAt H h4d J, sub_le_iff_le_add']
  obtain ⟨E, hEdef⟩ : ∃ E : Set Plane, E = Drop.bigSet x J (min (csep / 4) 1) := ⟨_, rfl⟩
  have hE : MeasurableSet E := hEdef ▸ Drop.measurableSet_bigSet x J _
  have hEf : volume E ≠ ⊤ := hEdef ▸ Drop.volume_bigSet_ne_top x J _
  have hballE : ∀ j ∈ J, ball (x j) (min (csep / 4) 1) ⊆ E := fun j hj y hy => by
    rw [hEdef, Drop.bigSet, Set.mem_iUnion₂]
    exact ⟨j, hj, hy⟩
  have hcoreE : Point.coreSet g b x J ⊆ E := fun y hy => by
    rw [Point.coreSet, Set.mem_iUnion₂] at hy
    obtain ⟨j, hj, hyj⟩ := hy
    exact hballE j hj (ball_subset_ball hdρ hyj)
  have hZ'p : IsPot g ((Point.coreSet g b x J)ᶜ.indicator Z) :=
    hZp.indicator (Point.measurableSet_coreSet g b x J).compl
  have hoff : ∀ y, y ∉ E → (Point.coreSet g b x J)ᶜ.indicator Z y = Z y := fun y hy =>
    Set.indicator_of_mem (fun h => hy (hcoreE h)) Z
  have hsmall : ∀ᵐ y, y ∈ E → (Point.coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-2 / g) := by
    have h := (Finset.eventually_all J).2 fun j hj => Drop.indicator_compl_le H hdρc hρT hj
    filter_upwards [h] with y hy hyE
    rw [hEdef, Drop.bigSet, Set.mem_iUnion₂] at hyE
    obtain ⟨j, hj, hyj⟩ := hyE
    exact hy j hj hyj
  have hsmall' : ∀ᵐ y, y ∈ E → (∀ j ∈ J, y ∉ ball (x j) (Disks.coreRad b g)) →
      Z y ≤ Real.exp (-2 / g) := by
    filter_upwards [hsmall] with y hy hyE hyc
    have hyc' : y ∉ Point.coreSet g b x J := fun h => by
      rw [Point.coreSet, Set.mem_iUnion₂] at h
      obtain ⟨j, hj, hyj⟩ := h
      exact hyc j hj hyj
    calc Z y = (Point.coreSet g b x J)ᶜ.indicator Z y := (Set.indicator_of_mem hyc' Z).symm
      _ ≤ Real.exp (-2 / g) := hy hyE
  have hcore : ∀ j ∈ J, 3 / 4 ≤ priceOn g Z (ball (x j) (Disks.coreRad b g)) := fun j _ => by
    have h := H.price j
    rw [Disks.core, ← priceOn_eq_price_indicator hg measurableSet_ball] at h
    linarith [(abs_le.1 h).1]
  have hdich' : ∀ i, Real.exp (b / (2 * g)) < L.t i →
      priceOn g Z (ball (L.x i) ((L.a i + 1) / L.t i)) ≤
        4 * (Real.sqrt (Scales.δ c₀ g) * L.t i ^ r g) →
      (∫ y in ball (L.x i) (L.a i / L.t i), Comparison.wgt g (L.t i) (Z y) * Z y ^ p g) ≤
          g ^ (-max C₂₀ 2) * ∫ y in ball (L.x i) (Scales.K g / L.t i),
            Comparison.wgt g (L.t i) (Z y) * Z y ^ p g ∨
        ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → Z y ≤ Real.exp (-1 / g) := fun i hit hip => by
    rcases hdich n Cs lam ε Z hZ hε (L.x i) (L.t i) (L.a i) (hτ4.trans hit.le) (hKa i)
      (hL.aper_le i) hip with h | h
    · refine Or.inl (h.trans (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_ball
        fun y _ => mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hZp.nonneg y) _))))
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [le_max_left C₂₀ 2])
    · exact Or.inr h
  have hστ0 : 0 ≤ Real.sqrt (Scales.δ c₀ g) * Real.exp (b / (2 * g)) ^ r g :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hcoef := claim_coef_le (C := max C₂₀ 2) hg hg48 (Scales.T₀_pos hg).le hστ0 hστ
    (le_max_of_le_right (by norm_num)) hcount
  have hvE : volume.real E ≤ J.card * π := by
    have hU : Drop.unitArea = π := by
      have h := LTFixedRank.volume_real_ball_plane' (0 : Plane) one_pos
      rw [measureReal_def] at h
      rw [Drop.unitArea, h]; ring
    have h := Drop.volume_real_bigSet_le x J hρ0.le
    rw [hU, ← hEdef] at h
    have hρ2 : min (csep / 4) 1 ^ 2 ≤ 1 := by nlinarith
    calc volume.real E ≤ J.card * (min (csep / 4) 1 ^ 2 * π) := h
      _ ≤ J.card * (1 * π) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ2 Real.pi_pos.le)
            (Nat.cast_nonneg _)
      _ = J.card * π := by ring
  have hθ : ∀ s : ℝ, 1 ≤ s → Real.exp (-s / g) ^ p g ≤ Real.exp (-1 / g) := fun s hs => by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hg]
    simp only [LTFixedRank.Exps.p]
    nlinarith
  have hIZ : ∫ y in E, (Point.coreSet g b x J)ᶜ.indicator Z y ^ p g ≤
      Real.exp (-1 / g) * volume.real E := by
    have hint : IntegrableOn (fun _ : Plane => Real.exp (-1 / g)) E := integrableOn_const hEf
    calc ∫ y in E, (Point.coreSet g b x J)ᶜ.indicator Z y ^ p g
        ≤ ∫ y in E, Real.exp (-1 / g) := by
          refine setIntegral_mono_ae_restrict
            (integrable_rpow_p hg hZ'p.nonneg hZ'p.memLp).integrableOn hint ?_
          refine (ae_restrict_iff' hE).2 ?_
          filter_upwards [hsmall] with y hy hyE
          calc (Point.coreSet g b x J)ᶜ.indicator Z y ^ p g ≤ Real.exp (-2 / g) ^ p g :=
                Real.rpow_le_rpow (hZ'p.nonneg y) (hy hyE) (p_pos hg).le
            _ ≤ Real.exp (-1 / g) := hθ 2 (by norm_num)
      _ = Real.exp (-1 / g) * volume.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2C : g ^ (-2 : ℝ) ≤ g ^ (-(max C₂₀ 2 + 3)) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [le_max_right C₂₀ 2])
  have herr' := claim_error_le hg (L1_nonneg g) hLup (count_nonneg hg _) hcount h2C
    measureReal_nonneg (Nat.cast_nonneg _) hvE (hθ 2 (by norm_num)) (hθ 1 le_rfl) hIZ herr
  -- a competitor `Y ≤ Z` of `Π(Z)` and the competitor `Y 1_{E^c} ≤ Z'` of `Π(Z')`
  refine holePi_le_of_forall hZp.nonneg fun Y hY hYZ => ?_
  have hY' : IsPot g (Eᶜ.indicator Y) := hY.indicator hE.compl
  have hY'Z' : ∀ y, Eᶜ.indicator Y y ≤ (Point.coreSet g b x J)ᶜ.indicator Z y := fun y => by
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyE)]; exact hZ'p.nonneg y
    · rw [Set.indicator_of_mem hyE, hoff y hyE]; exact hYZ y
  have hpi := le_holePi (c₀ := c₀) (C₁ := max C₂₀ 2 + 3) (C₂ := max C₂₀ 2) (L := L) hg hZ'p hY'
    hY'Z'
  have hD := priceDist_sub_indicator_eq hg hZp hZ'p hY hYZ hE hoff
  have hloss := claim_losses hg hL ha0 hKa hY hZp hYZ c₀ (max C₂₀ 2) x J hd0.le hdρ
    (Real.exp_pos _) hdτ hρbig hστ hcore hE hEf hballE (Drop.pairwise_disjoint_ball H h2ρ J)
    hsmall' hdich' hcoef
  have hGD : g ^ (-(max C₂₀ 2 + 3)) * priceDist g Z Y =
      g ^ (-(max C₂₀ 2 + 3)) * priceDist g ((Point.coreSet g b x J)ᶜ.indicator Z)
        (Eᶜ.indicator Y) +
      g ^ (-(max C₂₀ 2 + 3)) * (L1 g * ∫ y in E, (Z y ^ p g - Y y ^ p g)) -
      g ^ (-(max C₂₀ 2 + 3)) *
        (L1 g * ∫ y in E, (Point.coreSet g b x J)ᶜ.indicator Z y ^ p g) := by
    rw [show priceDist g Z Y = priceDist g ((Point.coreSet g b x J)ᶜ.indicator Z)
        (Eᶜ.indicator Y) + (L1 g * ∫ y in E, (Z y ^ p g - Y y ^ p g)) -
        L1 g * ∫ y in E, (Point.coreSet g b x J)ᶜ.indicator Z y ^ p g by linarith]
    ring
  linarith

end LTSmallExp.Local
