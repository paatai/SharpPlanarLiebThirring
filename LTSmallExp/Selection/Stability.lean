import LTSmallExp.Basic.Defs
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Variation.Chord
import LTSmallExp.Selection.Asymp
import LTSmallExp.Selection.Stability.Bounds

/-!
# Stability of templates under small changes of price (paper, lines 2031–2036)

A well `Y` that differs from a translated dilated template `F` of pole `t` by
`𝒫(|Y - F|) ≤ ε t^r`, `ε = e^{-c₂J}`, keeps the pole up to a factor `e^{±e^{-c₂J/3}}`, and if
it is supported in `B(x, e^{-β/g}/t)` with `β < b` it keeps the template bounds with twice the
tolerance, price up to three and radius exponent `β`. The deterministic estimates are in
`LTSmallExp.Selection.Stability.Bounds`; here the asymptotic conditions on `g` are checked.

* Pole (`pole_stable`): by monotonicity and subadditivity of `‖B_·(k)‖` and (BS),
  `|‖B_Y(k)‖ - ‖B_F(k)‖| ≤ ‖B_{|Y-F|}(k)‖ ≤ (𝒫(|Y - F|)/k^r)^{1/p} ≤ 2√ε` for
  `k = t e^{±σ}`, `σ ≤ 1`. The chord bound gives margin `c g σ` at `k = t e^{±σ}`, so the
  pole moves by at most `σ = 4√ε/(c g) ≤ e^{-c₂J/3}` in logarithm.
* Mass: `∫|C - F| ≤ 4ρ²λ + λ^{-g} ∫|C - F|^p` on the disk `B(x, ρ)`, `ρ = e^{-β/g}/t`,
  which contains both supports; with `λ = g t²` this is `≤ 4g e^{-2β/g} + ε/c_L`.
* Price: `(F + |C - F|)^p ≤ 2^g (F^p + |C - F|^p)`.
* Neutral norms: for `f ⊥ √C` in `L²`, split `√C f = √F h + χ` with `h ⊥ √F` and `∫ χ = 0`;
  the energy form is a squared seminorm, the template part is controlled by the neutral norm
  of `F`, and for the mean-zero part `χ`, living in the disk, `G_k` may be replaced by
  `G_k - G_k(2ρ)`, which is at most `G_{1/(2ρ)}/P(1)` on the disk. This gives
  `‖Π_C B_C(k) Π_C‖ ≤ (√ν + √E)²` with `E` controlled by `‖B_{|C-F|}(1/(2ρ))‖` and
  `‖B_F(1/(2ρ))‖ ∫|C - F| / ∫F`, using `∫ F ≥ g` (from pole `t` and price `≤ 2t^r`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank (rescale besselP)
open LTFixedRank.Exps (p r)

private theorem tendsto_exp_neg_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ => Real.exp (-a / g)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g : ℝ => -a * g⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
  refine (Real.tendsto_exp_atBot.comp h).congr fun g => ?_
  simp only [Function.comp, div_eq_mul_inv]

private theorem eventually_two_rpow_le :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), (2 : ℝ) ^ g ≤ 6 / 5 := by
  have h : Tendsto (fun g : ℝ => (2 : ℝ) ^ g) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := 2) (b := 0) two_ne_zero).tendsto
    rw [Real.rpow_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h.eventually (ge_mem_nhds (by norm_num))

private theorem eventually_le_exp_neg_J {c₂ : ℝ} (hc₂ : 0 < c₂) {C : ℝ} (hC : 0 < C) (N : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c₂ * Scales.J g)) ≤ C * g ^ N :=
  eventually_exp_neg_le (a := 50 / 1000) (by norm_num) hc₂ hC

/-- **Pole stability** (paper, lines 2031–2033). -/
theorem pole_stable : ∀ c₂ : ℝ, 0 < c₂ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (ν b t : ℝ) (c : Plane) (F Y : Plane → ℝ), 0 < t → IsTemplateAt g ν b 2 t c F →
      IsPot g Y → price g (fun y => |Y y - F y|) ≤ Real.exp (-(c₂ * Scales.J g)) * t ^ r g →
      0 < pole Y ∧ |Real.log (pole Y / t)| ≤ Real.exp (-(c₂ * Scales.J g) / 3) := by
  intro c₂ hc₂
  obtain ⟨cc, hcc, hch⟩ := chord_bound (P := 2) (by norm_num)
  have hJ : ∀ᶠ g in 𝓝[>] (0 : ℝ), 1 ≤ c₂ * Scales.J g :=
    (Scales.tendsto_J.const_mul_atTop hc₂).eventually_ge_atTop 1
  have hE := eventually_le_exp_neg_J (c₂ := c₂ / 6) (by positivity) (C := cc / 4)
    (by positivity) 1
  filter_upwards [hJ, hE, self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with g hJg hEg (hg : 0 < g) hg1 ν b t c F Y ht hF hY hD
  set ε := Real.exp (-(c₂ * Scales.J g)) with hε_def
  have hε : 0 < ε := Real.exp_pos _
  have hεe : Real.exp 1 * ε ≤ 1 := by
    rw [hε_def, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hsε : Real.sqrt ε = Real.exp (-(c₂ * Scales.J g) / 3) *
      Real.exp (-(c₂ / 6 * Scales.J g)) := by
    rw [hε_def, Stability.sqrt_exp, ← Real.exp_add]
    congr 1
    ring
  rw [Real.rpow_one] at hEg
  have hσ : 4 * Real.sqrt ε / (cc * g) ≤ Real.exp (-(c₂ * Scales.J g) / 3) := by
    rw [div_le_iff₀ (by positivity), hsε]
    have h0 : 0 < Real.exp (-(c₂ * Scales.J g) / 3) := Real.exp_pos _
    calc 4 * (Real.exp (-(c₂ * Scales.J g) / 3) * Real.exp (-(c₂ / 6 * Scales.J g)))
        = Real.exp (-(c₂ * Scales.J g) / 3) * (4 * Real.exp (-(c₂ / 6 * Scales.J g))) := by ring
      _ ≤ Real.exp (-(c₂ * Scales.J g) / 3) * (4 * (cc / 4 * g)) :=
          mul_le_mul_of_nonneg_left (by linarith) h0.le
      _ = Real.exp (-(c₂ * Scales.J g) / 3) * (cc * g) := by ring
  have hσ1 : 4 * Real.sqrt ε / (cc * g) ≤ 1 :=
    hσ.trans (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨h1, h2⟩ := Stability.pole_core hcc hch hg hg1.2.le hε hεe hσ1 ht hF hY hD
  exact ⟨h1, h2.trans hσ⟩

/-- **Template stability** (paper, lines 2034–2036): a potential supported in
`B(x, e^{-β/g}/t)`, close in price to a template of pole `t` and radius exponent `b > β` centred
within `2e^{-b/g}/t` of `x`, has in units of `t` about `x` the template bounds with tolerance
`2ν`, price up to three and radius exponent `β`. -/
theorem templateBounds_stable : ∀ β b : ℝ, 0 < β → β < b → ∀ ν : ℝ, 0 < ν →
    ∀ c₂ : ℝ, 0 < c₂ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (t : ℝ) (c x : Plane) (F C : Plane → ℝ), 0 < t → IsTemplateAt g ν b 2 t c F →
      IsPot g C → dist x c ≤ 2 * Real.exp (-b / g) / t →
      (∀ y, C y ≠ 0 → dist y x < Real.exp (-β / g) / t) →
      price g (fun y => |C y - F y|) ≤ Real.exp (-(c₂ * Scales.J g)) * t ^ r g →
      TemplateBounds g (2 * ν) β 3 (rescale t x C) := by
  intro β b hβ hβb ν hν c₂ hc₂
  obtain ⟨cL, CL, hcL, -, hL⟩ := LTFixedRank.L1_bounds
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  set m := min ν (besselP 1 * ν / 1536) with hm_def
  have hm : 0 < m := lt_min hν (by positivity)
  have hεg := eventually_le_exp_neg_J hc₂ (C := min (cL * ν) (cL * (besselP 1 * ν) / 384))
    (lt_min (by positivity) (by positivity)) 1
  have hε4 := eventually_le_exp_neg_J hc₂ (C := 1 / 4) (by norm_num) 0
  have hεs := eventually_le_exp_neg_J (c₂ := c₂ / 2) (by positivity) (C := besselP 1 * ν / 96)
    (by positivity) 0
  have he : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-β / g) ≤ min 1 m :=
    (tendsto_exp_neg_div hβ).eventually (ge_mem_nhds (lt_min one_pos hm))
  have hb : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(b - β) / g) < 1 / 3 :=
    (tendsto_exp_neg_div (sub_pos.2 hβb)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hεg, hε4, hεs, he, hb, eventually_two_rpow_le, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with g hεg hε4 hεs he hb h2g (hg : 0 < g) hg4 t c x F C ht hF hC hxc hCs hD
  set ε := Real.exp (-(c₂ * Scales.J g)) with hε_def
  have hε : 0 < ε := Real.exp_pos _
  rw [Real.rpow_one] at hεg
  rw [Real.rpow_zero, mul_one] at hε4 hεs
  have hεν : ε ≤ cL * g * ν := by
    have := hεg.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg.le)
    linarith
  have hεP : 384 * ε ≤ cL * g * (besselP 1 * ν) := by
    have := hεg.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le)
    have e : cL * (besselP 1 * ν) / 384 * g = cL * g * (besselP 1 * ν) / 384 := by ring
    rw [e] at this
    linarith
  have hsε : Real.sqrt ε = Real.exp (-(c₂ / 2 * Scales.J g)) := by
    rw [hε_def, Stability.sqrt_exp]
    congr 1
    ring
  have hεs' : 96 * Real.sqrt ε ≤ besselP 1 * ν := by rw [hsε]; linarith
  have he0 : 0 ≤ Real.exp (-β / g) := (Real.exp_pos _).le
  have he1 : Real.exp (-β / g) ≤ 1 := he.trans (min_le_left _ _)
  have hem : Real.exp (-β / g) ^ 2 ≤ m := by
    calc Real.exp (-β / g) ^ 2 = Real.exp (-β / g) * Real.exp (-β / g) := sq _
      _ ≤ 1 * Real.exp (-β / g) := mul_le_mul_of_nonneg_right he1 he0
      _ = Real.exp (-β / g) := one_mul _
      _ ≤ m := he.trans (min_le_right _ _)
  have hexpν : Real.exp (-β / g) ^ 2 ≤ ν := hem.trans (min_le_left _ _)
  have hexpP : 1536 * Real.exp (-β / g) ^ 2 ≤ besselP 1 * ν := by
    have := hem.trans (min_le_right _ _)
    linarith
  have hbβ : 3 * Real.exp (-b / g) < Real.exp (-β / g) := by
    have e : Real.exp (-b / g) = Real.exp (-β / g) * Real.exp (-(b - β) / g) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e]
    have h0 : 0 < Real.exp (-β / g) := Real.exp_pos _
    nlinarith
  exact Stability.templateBounds_core hg hg4.2.le hν hβ hcL (hL g hg (by linarith [hg4.2])).1
    hε (by linarith) h2g hεν hεP hεs' hexpν hexpP hbβ ht hF hC hxc hCs hD

end LTSmallExp.Selection
