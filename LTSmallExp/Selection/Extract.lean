import LTSmallExp.Selection.Defs
import LTSmallExp.Local.Outputs
import LTSmallExp.Comparison.Main
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Variation.Chord
import LTSmallExp.Variation.MomentPrice
import LTSmallExp.Selection.Extract.Core

/-!
# Improving the separation: `(extract)` (paper, lines 1889–1916)

For a bounded compactly supported potential `X` with `M_∞(X) ≥ (1 - εa) 𝒫(X) > 0`, (first)
gives packed templates `Y_i` of poles `t_i` with `∑ Y_i ≤ X`, but neighbouring templates may be
at distance `A/max(t_i, t_j)` only. `(extract)` keeps a sublist whose template centres have slower
separation `3B₀ = 3J/10⁴`, still carrying `(1 - ε_J) 𝒫(X)`, each template being `ε_J`-close to `X`
near its centre.

## Proof (blueprint `docs/blueprint/selection.md`, §2)
With `W = ∑ Y_i` and `q = e^{-J/5}`: `𝒫(X - W) ≤ C e^{-J/2} 𝒫(X)`; min–max for
`X = W + (X - W)` and `M_∞ ≤ C 𝒫` give `M_∞(X) ≤ M_∞(W/(1-q)) + C q^{-p} e^{-J/2} 𝒫(X)`. The
poles `p'_i = k₁(Y_i/(1-q))` satisfy `1 ≤ p'_i/t_i ≤ e^{2q/(c g)}` by the chord bound. The
compact case of (target) for `W/(1-q)` (tolerance `2ν`, radius exponent `b/2`, (pack) with
`A/2, 2J/g`) gives `c r G'_* ≤ C q 𝒫(X)` (`Extract.gain_bound`). A candidate with a faster
neighbour within `5B₀ = J/2000` in slow units contributes a far term
`≥ g^{M+1} (g²/3) e^{-J/200} t_i^r` to `G'_*` (`Extract.far_term_ge`); these are discarded
(`Extract.bad_weight_le`). For the survivors the disks `B(c_i, B₀/(2t_i))` contain the support of
`Y_i`, miss all other supports and are pairwise disjoint, and
`∑ 𝒟(X 1_{B_i}, Y_i) ≤ 𝒫(X) - 𝒫(W)`; candidates with `𝒟(X 1_{B_i}, Y_i) > ε_J t_i^r` are
discarded (`Extract.extract_select`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

/-- **`(extract)`** (paper, lines 1889–1916), in template-centre form: for radius exponents `b`
below the `b₁` of (first) and small tolerances `ν`, uniformly in `X`, there is a finite list of
translated dilated templates `F_i` under `X` with disjoint supports, template centres `c_i` with
`min(t_i, t_j)|c_i - c_j| ≥ 3B₀`, `∑ t_i^r ≥ (1 - ε_J) 𝒫(X)`, `𝒫(F_i) ≤ (1 + ε_J) t_i^r` and
`𝒟(X 1_{B(c_i, B₀/(2t_i))}, F_i) ≤ ε_J t_i^r`. -/
theorem extract : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ νₑ : ℝ, 0 < νₑ ∧
    ∀ ν : ℝ, 0 < ν → ν < νₑ → ∀ᶠ g in 𝓝[>] 0,
      ∀ X : Plane → ℝ, IsPot g X → BddAbove (Set.range X) → HasCompactSupport X →
        0 < price g X → ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g X →
        ∃ (n : ℕ) (F : Fin n → Plane → ℝ) (c : Fin n → Plane) (t : Fin n → ℝ),
          (∀ i, 0 < t i) ∧
          (∀ i, IsTemplateAt g ν b 2 (t i) (c i) (F i)) ∧
          (∀ y, ∑ i, F i y ≤ X y) ∧
          (∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0) ∧
          (∀ i j, i ≠ j → 3 * B₀ g ≤ min (t i) (t j) * dist (c i) (c j)) ∧
          (1 - εJ g) * price g X ≤ ∑ i, t i ^ r g ∧
          (∀ i, price g (F i) ≤ (1 + εJ g) * t i ^ r g) ∧
          (∀ i, priceDist g ((ball (c i) (B₀ g / (2 * t i))).indicator X) (F i) ≤
            εJ g * t i ^ r g) := by
  obtain ⟨bF, hbF, hfirst⟩ := Local.first
  obtain ⟨β₀, hβ₀, hspec⟩ := Comparison.spectral_compact
  obtain ⟨cc, hcc, hch⟩ := chord_bound (P := 2) (by norm_num)
  obtain ⟨CM, hCM0, hCM⟩ := momentSum_top_le_price
  refine ⟨min bF (2 * β₀), lt_min hbF (by positivity), fun b hb hbb => ?_⟩
  have hbF' : b < bF := lt_of_lt_of_le hbb (min_le_left _ _)
  have hbβ : b / 2 ≤ β₀ := by
    have := lt_of_lt_of_le hbb (min_le_right bF (2 * β₀))
    linarith
  obtain ⟨ν₁, hν₁, hfirst'⟩ := hfirst b hb hbF'
  obtain ⟨ν₀, hν₀, hspec'⟩ := hspec (b / 2) (by positivity) hbβ
  refine ⟨min ν₁ (ν₀ / 2), lt_min hν₁ (by positivity), fun ν hν hνν => ?_⟩
  have hν1 : ν < ν₁ := lt_of_lt_of_le hνν (min_le_left _ _)
  have hν0 : 2 * ν ≤ ν₀ := by
    have := lt_of_lt_of_le hνν (min_le_right ν₁ (ν₀ / 2))
    linarith
  obtain ⟨Cf, hF⟩ := hfirst' ν hν hν1
  obtain ⟨M₀, hspec''⟩ := hspec' (2 * ν) (by positivity) hν0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ 0 := ⟨_, rfl⟩
  obtain ⟨c', hc', hS⟩ := hspec'' M (hM ▸ le_max_left _ _)
  obtain ⟨Cf', hCf'⟩ : ∃ C : ℝ, C = max Cf 0 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf' := hCf' ▸ le_max_right _ _
  have hCfC : Cf ≤ Cf' := hCf' ▸ le_max_left _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 / cc + 1 + CM * Cf' := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = min (1 / 6) (min (ν / (1 + 2 * ν)) (cc / 4)) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ev1 := Extract.eventually_exp_neg_J_le (c := 1 / 5) (C := ε₀) (N := 0) (by norm_num) hε₀0
  have ev2 := Extract.eventually_exp_neg_J_le (c := 1 / 5) (C := cc / 2) (N := 1) (by norm_num)
    (by positivity)
  have ev3 := Extract.eventually_exp_neg_J_le (c := 3 / 10) (C := 1 / (4 * Cf' + 1)) (N := 0)
    (by norm_num) (by positivity)
  have ev4 := Extract.eventually_exp_neg_J_le (c := 19 / 200) (C := c' / (3 * K)) (N := M + 4)
    (by norm_num) (by positivity)
  have ev5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 (min (1 / 4) (b / 20000)) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hF, hS, ev1, ev2, ev3, ev4, ev5] with g hFg hSg h1 h2 h3 h4 h5
  obtain ⟨hg, hgm⟩ := h5
  have hg4 : g ≤ 1 / 4 := hgm.le.trans (min_le_left _ _)
  have hgb : g ≤ b / 20000 := hgm.le.trans (min_le_right _ _)
  rw [Real.rpow_zero, mul_one] at h1 h3
  rw [Real.rpow_one] at h2
  intro X hX hXb hXc hP hMX
  obtain ⟨m, Y, c, t, hPL, hfP, hYp⟩ := hFg X hX hXb hXc hP hMX
  have hx' : ∀ i, ∃ y, Y i y ≠ 0 := by
    intro i
    by_contra h
    exact (admissible_of_isTemplateAt hg (hPL.t_pos i) (hPL.template i)).2.2.2
      (Eventually.of_forall fun y => by
        by_contra hy
        exact h ⟨y, hy⟩)
  choose x hx using hx'
  have hJ := Scales.J_pos hg
  have hJ1 := Extract.one_le_J hg (by linarith)
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = Real.exp (-(1 / 5 * Scales.J g)) := ⟨_, rfl⟩
  rw [← hq_def] at h1 h2
  have hq0 : 0 < q := hq_def ▸ Real.exp_pos _
  have hq6 : q ≤ 1 / 6 := h1.trans (hε₀ ▸ min_le_left _ _)
  have hqν : q * (1 + 2 * ν) ≤ ν := by
    have h6 := h1.trans (hε₀ ▸ (min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at h6
  have hq4 : 4 * q / cc ≤ 1 := by
    have h6 := h1.trans (hε₀ ▸ (min_le_right _ _).trans (min_le_right _ _))
    rw [div_le_one hcc]
    linarith
  have hs : 2 * q / (cc * g) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hεaq : εa g ≤ q := by
    rw [hq_def]
    unfold εa
    exact Real.exp_le_exp.2 (by have := Scales.F₀_pos hg; linarith)
  have hqJ : (q⁻¹) ^ p g * Real.exp (-(Scales.J g / 2)) ≤ q := by
    rw [hq_def, ← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hp : p g ≤ 3 / 2 := by show 1 + g ≤ 3 / 2; linarith
    have h6 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 1 / 5 * Scales.J g)
    linarith
  have hbg : 20000 ≤ b / g := by rw [le_div_iff₀ hg]; linarith
  have hrad : 2 * Real.exp 1 * Real.exp (-b / g) ≤ Real.exp (-(b / 2) / g) := by
    have h2e : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc 2 * Real.exp 1 * Real.exp (-b / g) ≤ Real.exp 1 * Real.exp 1 * Real.exp (-b / g) := by
          gcongr
      _ = Real.exp (1 + 1 + -b / g) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(b / 2) / g) := by
          apply Real.exp_le_exp.2
          have e1 : -b / g = -(b / g) := by ring
          have e2 : -(b / 2) / g = -(b / g) / 2 := by ring
          rw [e1, e2]
          linarith
  have he : Real.exp (-b / g) < B₀ g / 2 := by
    have h6 : 20000 < Real.exp (b / g) := by have := Real.add_one_le_exp (b / g); linarith
    have e1 : Real.exp (-b / g) = (Real.exp (b / g))⁻¹ := by rw [neg_div, Real.exp_neg]
    have e2 : B₀ g / 2 = Scales.J g / 20000 := by unfold B₀; ring
    rw [e1, e2]
    calc (Real.exp (b / g))⁻¹ < (20000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h6
      _ ≤ Scales.J g / 20000 := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right hJ1 (by norm_num)
  have hBA : B₀ g ≤ Scales.A g := by
    have := Scales.J_lt_A hg (by linarith)
    unfold B₀
    linarith
  have hfirst₁ : price g X - ∑ i, t i ^ r g ≤ Cf' * Real.exp (-(Scales.J g / 2)) * price g X := by
    have h6 : Cf * Real.exp (-(Scales.J g / 2)) * price g X ≤
        Cf' * Real.exp (-(Scales.J g / 2)) * price g X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfC (Real.exp_pos _).le) hP.le
    linarith
  have hYp' : ∀ i, price g (Y i) ≤ (1 + εJ g) * t i ^ r g := by
    intro i
    refine (hYp i).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hPL.t_pos i).le _))
    unfold εJ
    have h6 := Real.exp_le_exp.2 (show -(Scales.J g / 2) ≤ -(Scales.J g / 10) by linarith)
    linarith
  have hA := Extract.bad_weight_le (M := M) hg hg4 hν hcc hch (hCM g hg (by linarith)) hCM0.le
    hc'.le hSg hq0 hq6 hs hqν hq4 hεaq hqJ hrad hX hXb hMX hPL hx hCf0 hfirst₁
  rw [← hK] at hA
  have hκ0 : 0 < c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200))) := by
    have := LTFixedRank.Exps.r_pos hg
    positivity
  have hbad : ∑ i ∈ Extract.badSet g t x, t i ^ r g ≤
      K * q / (c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200)))) *
        price g X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
    linarith
  have hδ := Extract.weight_cond (M := M) hg hc' hK0 hCf0 h3 h4
  rw [← hq_def] at hδ
  exact Extract.extract_select hg hX hPL hx he hBA hfirst₁ hYp' hbad hδ

end LTSmallExp.Selection
