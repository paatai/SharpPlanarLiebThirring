import LTSmallExp.Selection.Hyp.Price.Core

/-!
# Numerics for the price hypotheses

With `X = e^{-J/11}`, for all small `g`: `17 L₁ e^{-1/g} ≤ X/100` (as `L₁ ≤ C/g` and
`e^{-1/(2g)}` beats both `g` and `X`), `500 g^{-11} ε_J ≤ X/100` (as `ε_J = X e^{-J/110}`), and
`X ≤ δ = e^{-c₀K}` (as `K ≪ J`). Consequently, for a good state and small `g`:
`𝒫(|C_i - F_i|), 𝒫(|Y_i - F_i|) ≤ e^{-J/12} t_i^r`, `L₁ ∫ coreDom ≤ X t_i^r ≤ δ t_i^r` and
`𝒫(D_j) ≤ e^{-J/11} t_j^r`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection.HypEst

open LTFixedRank.Exps (p r)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ} {s : List Gen}

/-- The numeric facts for small `g`. -/
structure NumOK (g c₀ : ℝ) : Prop where
  core : 17 * LTFixedRank.L1 g * Real.exp (-(1 / g)) ≤ Real.exp (-(1 / 11 * Scales.J g)) / 100
  disc : 500 * g ^ (-11 : ℝ) * εJ g ≤ Real.exp (-(1 / 11 * Scales.J g)) / 100
  delta : Real.exp (-(1 / 11 * Scales.J g)) ≤ Scales.δ c₀ g
  rpow11 : 1 ≤ g ^ (-11 : ℝ)

theorem eventually_numOK (c₀ : ℝ) : ∀ᶠ g in 𝓝[>] 0, NumOK g c₀ := by
  obtain ⟨CL, hCL, hL⟩ := LTFixedRank.L1_upper
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    eventually_mul_rpow_neg_le (a := 50 / 1000) (a' := 1) (C := 2 / 11) (by norm_num),
    eventually_exp_neg_le (a := 1) (c := 1 / 2) (C := 1 / (1700 * CL)) (N := 1) one_pos
      (by norm_num) (by positivity),
    eventually_exp_neg_le (a := 50 / 1000) (c := 1 / 110) (C := 1 / 50000) (N := 11)
      (by norm_num) (by norm_num) (by norm_num),
    eventually_mul_rpow_neg_le (a := 39 / 1000) (a' := 50 / 1000) (C := 11 * c₀) (by norm_num)]
    with g (hg : 0 < g) hg1 h1 h2 h3 h4
  have hL1 : LTFixedRank.L1 g ≤ CL / g := hL g hg hg1.2.le
  have hL0 := L1_nonneg g
  have eJ : Scales.J g = g ^ (-(50 / 1000 : ℝ)) := rfl
  have eK : Scales.K g = g ^ (-(39 / 1000 : ℝ)) := rfl
  have hX0 : 0 < Real.exp (-(1 / 11 * Scales.J g)) := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg_one] at h1 h2
    rw [Real.rpow_one] at h2
    have e1 : Real.exp (-(1 / g)) = Real.exp (-(1 / 2 * g⁻¹)) * Real.exp (-(1 / 2 * g⁻¹)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hA : Real.exp (-(1 / 2 * g⁻¹)) ≤ Real.exp (-(1 / 11 * Scales.J g)) := by
      apply Real.exp_le_exp.2
      rw [eJ]
      linarith
    have hB : Real.exp (-(1 / 2 * g⁻¹)) ≤ g / (1700 * CL) := by
      calc Real.exp (-(1 / 2 * g⁻¹)) ≤ 1 / (1700 * CL) * g := h2
        _ = g / (1700 * CL) := by ring
    calc 17 * LTFixedRank.L1 g * Real.exp (-(1 / g)) ≤
          17 * (CL / g) * (Real.exp (-(1 / 11 * Scales.J g)) * (g / (1700 * CL))) := by
          rw [e1]
          gcongr
      _ = Real.exp (-(1 / 11 * Scales.J g)) / 100 := by
          field_simp
          ring
  · have e2 : εJ g = Real.exp (-(1 / 11 * Scales.J g)) *
        Real.exp (-(1 / 110 * g ^ (-(50 / 1000 : ℝ)))) := by
      unfold εJ
      rw [← Real.exp_add, eJ]
      congr 1
      ring
    have h11 : g ^ (-11 : ℝ) * g ^ (11 : ℝ) = 1 := by
      rw [← Real.rpow_add hg]; norm_num
    rw [e2]
    calc 500 * g ^ (-11 : ℝ) * (Real.exp (-(1 / 11 * Scales.J g)) *
          Real.exp (-(1 / 110 * g ^ (-(50 / 1000 : ℝ))))) ≤
          500 * g ^ (-11 : ℝ) * (Real.exp (-(1 / 11 * Scales.J g)) *
            (1 / 50000 * g ^ (11 : ℝ))) := by
          gcongr
      _ = Real.exp (-(1 / 11 * Scales.J g)) / 100 * (g ^ (-11 : ℝ) * g ^ (11 : ℝ)) := by ring
      _ = Real.exp (-(1 / 11 * Scales.J g)) / 100 := by rw [h11, mul_one]
  · unfold Scales.δ
    apply Real.exp_le_exp.2
    rw [eJ, eK]
    linarith
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.2.le (by norm_num)

namespace NumOK

variable (hn : NumOK g c₀)
include hn

theorem εJ_le : εJ g ≤ g ^ (-11 : ℝ) * εJ g :=
  le_mul_of_one_le_left (Real.exp_pos _).le hn.rpow11

/-- The coefficient of the bound on `𝒫(|C_i - E_i|)` is at most `e^{-J/11}/50`. -/
theorem coef_core :
    16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g + 144 * g ^ (-11 : ℝ) * εJ g ≤
      Real.exp (-(1 / 11 * Scales.J g)) / 50 := by
  have h0 : 0 ≤ LTFixedRank.L1 g * Real.exp (-(1 / g)) :=
    mul_nonneg (L1_nonneg g) (Real.exp_pos _).le
  have h1 := hn.core
  have h2 := hn.disc
  have h3 := hn.εJ_le
  have h4 : 0 ≤ εJ g := (Real.exp_pos _).le
  nlinarith

theorem coef_CF (hJ : 0 < Scales.J g) :
    4 * (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
      144 * g ^ (-11 : ℝ) * εJ g + εJ g) ≤ Real.exp (-(1 / 12 * Scales.J g)) := by
  have h1 := hn.coef_core
  have h2 := hn.disc
  have h3 := hn.εJ_le
  have h4 : 0 ≤ εJ g := (Real.exp_pos _).le
  have h5 : Real.exp (-(1 / 11 * Scales.J g)) ≤ Real.exp (-(1 / 12 * Scales.J g)) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 := Real.exp_pos (-(1 / 11 * Scales.J g))
  nlinarith

theorem coef_YF (hJ : 0 < Scales.J g) :
    16 * (16 * LTFixedRank.L1 g * Real.exp (-(1 / g)) + 8 * εJ g +
      144 * g ^ (-11 : ℝ) * εJ g + εJ g + LTFixedRank.L1 g * Real.exp (-(1 / g))) ≤
        Real.exp (-(1 / 12 * Scales.J g)) := by
  have h0 : 0 ≤ LTFixedRank.L1 g * Real.exp (-(1 / g)) :=
    mul_nonneg (L1_nonneg g) (Real.exp_pos _).le
  have h1 := hn.coef_core
  have h2 := hn.disc
  have h3 := hn.εJ_le
  have h4 : 0 ≤ εJ g := (Real.exp_pos _).le
  have h5 : Real.exp (-(1 / 11 * Scales.J g)) ≤ Real.exp (-(1 / 12 * Scales.J g)) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 := Real.exp_pos (-(1 / 11 * Scales.J g))
  have h7 := hn.core
  nlinarith

theorem coef_D : 324 * g ^ (-11 : ℝ) * εJ g ≤ Real.exp (-(1 / 11 * Scales.J g)) := by
  have h2 := hn.disc
  have h3 := hn.εJ_le
  have h4 : 0 ≤ εJ g := (Real.exp_pos _).le
  have h6 := Real.exp_pos (-(1 / 11 * Scales.J g))
  nlinarith

end NumOK

end LTSmallExp.Selection.HypEst
