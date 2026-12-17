import LTSmallExp.Comparison.Basic
import LTSmallExp.Comparison.Maximal

/-!
# The spectral comparison: the exterior price (paper, Section 7, lines 1160–1176)

Proofs of two of the three exterior estimates for the potential `X = α²R/(1-θ) + 4Z`:

* `distX_explicit`: (distX) with `C = 20`,
  `𝒟(X, R) ≤ 20τ𝒫(R) + 2𝒫(4Z) + 20δ^{1/8}(S + ℋ)` (line 1163; proof at line 1171);
* `priceX_explicit`: (priceX) with `C = 24` from the interface (hole) (lines 1164, 1173–1176).

The third, (zcost) `𝒫(4Z) ≤ C(K/J)^{2p} P_in + εγ^m 𝔅` (lines 1162, 1166–1169), is
`zcost_explicit` in `LTSmallExp/Comparison/ZCost.lean`.

The elementary inequalities used are collected first: convexity of `s ↦ s^p` with unequal
weights, the pointwise bound behind (distX), the comparison of the final real bound with `[0, ∞]`
and the eventual smallness of the scales.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-! ### Elementary inequalities -/

/-- Convexity of `s ↦ s^q` (`q ≥ 1`) with weights `l, 1 - l`:
`(a + b)^q ≤ l^{1-q} a^q + (1-l)^{1-q} b^q`. -/
theorem add_rpow_le_weighted {a b l q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 < l)
    (hl1 : l < 1) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ l ^ (1 - q) * a ^ q + (1 - l) ^ (1 - q) * b ^ q := by
  have hm : 0 < 1 - l := sub_pos.2 hl1
  have hc := (convexOn_rpow hq).2 (Set.mem_Ici.2 (div_nonneg ha hl0.le))
    (Set.mem_Ici.2 (div_nonneg hb hm.le)) hl0.le hm.le (by ring)
  simp only [smul_eq_mul] at hc
  have e1 : l * (a / l) = a := by field_simp
  have e2 : (1 - l) * (b / (1 - l)) = b := by field_simp
  rw [e1, e2, Real.div_rpow ha hl0.le, Real.div_rpow hb hm.le] at hc
  calc (a + b) ^ q ≤ l * (a ^ q / l ^ q) + (1 - l) * (b ^ q / (1 - l) ^ q) := hc
    _ = l ^ (1 - q) * a ^ q + (1 - l) ^ (1 - q) * b ^ q := by
      rw [Real.rpow_sub hl0, Real.rpow_sub hm, Real.rpow_one, Real.rpow_one]; ring

/-- The pointwise inequality behind (distX) (line 1171): for `0 ≤ θ ≤ 1/2`, `0 < τ ≤ 1/3` and
`τ^{-γ} ≤ 2`, `(α²R/(1-θ) + B)^p ≤ (1 + 3τ)(1 + 6θ)R^p + 2B^p` with `α² = 1 + τ/10`. -/
theorem distX_pointwise {g τ θ R B : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 3) (hτg : τ ^ (-g) ≤ 2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hR : 0 ≤ R)
    (hB : 0 ≤ B) :
    ((1 + τ / 10) * R / (1 - θ) + B) ^ p g ≤
      (1 + 3 * τ) * (1 + 6 * θ) * R ^ p g + 2 * B ^ p g := by
  have hp : p g = 1 + g := rfl
  have hp1 : 1 ≤ p g := by rw [hp]; linarith
  have hp2 : p g ≤ 2 := by rw [hp]; linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hA : 0 ≤ (1 + τ / 10) * R / (1 - θ) := by positivity
  have hconv := add_rpow_le_weighted hA hB (l := 1 - τ) (by linarith) (by linarith) hp1
  rw [sub_sub_cancel, show 1 - p g = -g by rw [hp]; ring] at hconv
  have hτ' : (1 - τ) ^ (-g) ≤ 1 + 2 * τ := by
    calc (1 - τ) ^ (-g) ≤ (1 - τ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
      _ = 1 / (1 - τ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 + 2 * τ := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hAp : ((1 + τ / 10) * R / (1 - θ)) ^ p g ≤ (1 + τ / 4) * (1 + 6 * θ) * R ^ p g := by
    rw [Real.div_rpow (by positivity) h1θ.le, Real.mul_rpow (by positivity) hR]
    have hα : (1 + τ / 10) ^ p g ≤ 1 + τ / 4 := by
      calc (1 + τ / 10) ^ p g ≤ (1 + τ / 10) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
        _ = (1 + τ / 10) ^ 2 := Real.rpow_two _
        _ ≤ 1 + τ / 4 := by nlinarith
    have hθp : 1 / (1 - θ) ^ p g ≤ 1 + 6 * θ := by
      have h2 : (1 - θ) ^ (2 : ℝ) ≤ (1 - θ) ^ p g :=
        Real.rpow_le_rpow_of_exponent_ge h1θ (by linarith) hp2
      rw [Real.rpow_two] at h2
      rw [div_le_iff₀ (Real.rpow_pos_of_pos h1θ _)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 6 * θ) (sub_nonneg.2 h2),
        mul_nonneg hθ0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * θ)
          (by linarith : (0 : ℝ) ≤ 4 - 3 * θ))]
    calc (1 + τ / 10) ^ p g * R ^ p g / (1 - θ) ^ p g
        = (1 + τ / 10) ^ p g * (1 / (1 - θ) ^ p g) * R ^ p g := by ring
      _ ≤ (1 + τ / 4) * (1 + 6 * θ) * R ^ p g :=
        mul_le_mul_of_nonneg_right (mul_le_mul hα hθp (by positivity) (by linarith))
          (by positivity)
  calc _ ≤ (1 - τ) ^ (-g) * ((1 + τ / 10) * R / (1 - θ)) ^ p g + τ ^ (-g) * B ^ p g := hconv
    _ ≤ (1 + 2 * τ) * ((1 + τ / 4) * (1 + 6 * θ) * R ^ p g) + 2 * B ^ p g :=
        add_le_add (mul_le_mul hτ' hAp (Real.rpow_nonneg hA _) (by linarith))
          (mul_le_mul_of_nonneg_right hτg (by positivity))
    _ ≤ (1 + 3 * τ) * (1 + 6 * θ) * R ^ p g + 2 * B ^ p g := by
        have h1 : (1 + 2 * τ) * (1 + τ / 4) ≤ 1 + 3 * τ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1
          (by positivity : (0 : ℝ) ≤ (1 + 6 * θ) * R ^ p g)]

/-- Adding a nonnegative real to a bound in `[0, ∞]`: if `a + b ≤ c` and `b ≤ c` with `b ≥ 0`
then `a⁺ + b ≤ c`. -/
theorem ofReal_add_ofReal_le {a b c : ℝ} (hb : 0 ≤ b) (h1 : a + b ≤ c) (h2 : b ≤ c) :
    ENNReal.ofReal a + ENNReal.ofReal b ≤ ENNReal.ofReal c := by
  rcases le_total a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, zero_add]; exact ENNReal.ofReal_le_ofReal h2
  · rw [← ENNReal.ofReal_add ha hb]; exact ENNReal.ofReal_le_ofReal h1

/-! ### Smallness of the scales -/

theorem tendsto_tau : Tendsto Scales.τ (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp Scales.tendsto_H₀

theorem eventually_tau_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, Scales.τ g ≤ ε :=
  eventually_le_of_tendsto tendsto_tau hε

/-- `τ^{-γ} = e^{γH} = e^{γ^{0.946}} ≤ 2` for small `γ`. -/
theorem eventually_tau_rpow_neg_le_two : ∀ᶠ g in 𝓝[>] 0, Scales.τ g ^ (-g) ≤ 2 := by
  have hl := Real.log_two_gt_d9
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero
    (by norm_num : (0 : ℝ) < 946 / 1000)) (by norm_num : (0 : ℝ) < 69 / 100),
    eventually_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have e : g * Scales.H₀ g = g ^ (946 / 1000 : ℝ) := by
    rw [Scales.H₀, ← Real.rpow_one_add' hg0.le (by norm_num)]; norm_num
  rw [Scales.τ, ← Real.exp_mul, show -Scales.H₀ g * -g = g * Scales.H₀ g by ring, e]
  calc Real.exp (g ^ (946 / 1000 : ℝ)) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log two_pos

theorem delta_rpow_eq {c₀ g : ℝ} (s : ℝ) :
    Scales.δ c₀ g ^ s = Real.exp (-(c₀ * s * g ^ (-(39 / 1000 : ℝ)))) := by
  rw [Scales.δ, ← Real.exp_mul, Scales.K]
  congr 1
  ring

theorem T₀_sq_div {g : ℝ} (hg : 0 < g) : Scales.T₀ g ^ 2 / g = g ^ (-(1116 / 1000 : ℝ)) := by
  rw [Scales.T₀, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, div_eq_mul_inv,
    ← Real.rpow_neg_one, ← Real.rpow_add hg]
  norm_num

/-- `(1 + 4T/K)² ≤ 25T²` for `0 < γ < 1`. -/
theorem packing_const_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 ≤ 25 * Scales.T₀ g ^ 2 := by
  have hK1 : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hT1 : 1 ≤ Scales.T₀ g := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.le (by norm_num)
  have h4 : 4 * Scales.T₀ g / Scales.K g ≤ 4 * Scales.T₀ g := div_le_self (by linarith) hK1.le
  have h0 : 0 ≤ 4 * Scales.T₀ g / Scales.K g := div_nonneg (by linarith) (by linarith)
  nlinarith

/-- `ηγ^{-C₁} → 0`. -/
theorem eventually_eta_mul_rpow_le (C₁ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Scales.η c₀ g * g ^ (-C₁) ≤ ε := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-C₁)
    (a := 39 / 1000) (b := c₀ * (1 / 20)) (by norm_num) (by positivity)) hε] with g hg
  rw [Scales.η, delta_rpow_eq, mul_comm]
  exact hg

/-- `δ^{1/8} = η e^{-(3c₀/40)K} ≤ η/44` for small `γ`. -/
theorem eventually_delta_le_eta {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, 44 * Scales.δ c₀ g ^ (1 / 8 : ℝ) ≤ Scales.η c₀ g := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow 0
    (a := 39 / 1000) (b := c₀ * (3 / 40)) (by norm_num) (by positivity))
    (by norm_num : (0 : ℝ) < 1 / 44)] with g hg
  rw [Real.rpow_zero, one_mul] at hg
  rw [Scales.η, delta_rpow_eq, delta_rpow_eq]
  have e : Real.exp (-(c₀ * (1 / 8) * g ^ (-(39 / 1000 : ℝ)))) =
      Real.exp (-(c₀ * (3 / 40) * g ^ (-(39 / 1000 : ℝ)))) *
        Real.exp (-(c₀ * (1 / 20) * g ^ (-(39 / 1000 : ℝ)))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have := Real.exp_pos (-(c₀ * (1 / 20) * g ^ (-(39 / 1000 : ℝ))))
  nlinarith

/-- `η T²/γ → 0`. -/
theorem eventually_eta_mul_T_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, Scales.η c₀ g * (50 * (Scales.T₀ g ^ 2 / g)) ≤ 1 := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-(1116 / 1000))
    (a := 39 / 1000) (b := c₀ * (1 / 20)) (by norm_num) (by positivity))
    (by norm_num : (0 : ℝ) < 1 / 50), eventually_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  rw [Scales.η, delta_rpow_eq, T₀_sq_div hg0]
  nlinarith

/-! ### (distX) -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem measurableSet_gap (hb : cfg.Basic g) :
    MeasurableSet {y | 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g} := by
  have hR := cfg.measurable_R g hb
  rw [Set.ofPred_and]
  exact (measurableSet_lt measurable_const hR).inter
    (measurableSet_lt ((hR.pow_const g).const_mul 2) (hb.V_meas.pow_const g))

omit [Fintype ι] in
/-- On `{R > 0, V^γ > 2R^γ}`, `R^p = R R^γ < R(V^γ - R^γ)` (line 1171). -/
theorem gap_le (hg : 0 < g) (hb : cfg.Basic g) (y : Plane) :
    (if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then (1 : ℝ) else 0) *
        cfg.R g y ^ p g ≤ cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) := by
  have hR0 := cfg.R_nonneg g y
  split_ifs with hc
  · rw [one_mul, show p g = 1 + g from rfl, Real.rpow_add hc.1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hR0
  · rw [zero_mul]
    exact mul_nonneg hR0 (sub_nonneg.2 (Real.rpow_le_rpow hR0
      (cfg.R_le_V g hb.V_nonneg y) hg.le))

theorem hasCompactSupport_Z (CZ : ℝ) : HasCompactSupport (fun y => 4 * cfg.Z g CZ y) := by
  refine HasCompactSupport.intro
    (isCompact_iUnion fun j => isCompact_closedBall (cfg.x j) (cfg.aper j / cfg.t j)) ?_
  intro y hy
  simp only [Set.mem_iUnion, not_exists] at hy
  rw [cfg.Z_of_notMem fun j hj => hy j (ball_subset_closedBall hj), mul_zero]

theorem isPot_four_Z {CZ : ℝ} (hCZ : 0 ≤ CZ) : IsPot g (fun y => 4 * cfg.Z g CZ y) := by
  obtain ⟨M, hM⟩ := cfg.bddAbove_Z (g := g) CZ
  refine isPot_of_bdd (measurable_const.mul (cfg.measurable_Z CZ))
    (fun y => mul_nonneg (by norm_num) (cfg.Z_nonneg hCZ y)) ⟨4 * M, ?_⟩
    (cfg.hasCompactSupport_Z CZ)
  rintro _ ⟨y, rfl⟩
  have := hM ⟨y, rfl⟩
  simp only at this ⊢
  linarith

theorem integrable_WR_mul (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (h : cfg.Hyp g c β ν c₀) : Integrable fun y => cfg.WR g y * cfg.R g y ^ p g :=
  (integrable_rpow_p hg (cfg.R_nonneg g) (cfg.isPot_R g hb).memLp).bdd_mul
    (cfg.measurable_WR hb).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.WR_nonneg g y)]; exact cfg.WR_le hg hg1 hb h y)

end Config

/-- **(distX)** with `C = 20` (paper, line 1163; proof at line 1171). By convexity with weights
`1 - τ, τ`, `X^p ≤ (1 + 3τ)(1 + 6θ)R^p + 2(4Z)^p`; expanding `θ = τ + δ^{1/8}(W_R + 1_{gap})`
and integrating, `𝒫(X) ≤ (1 + 3τ)(1 + 6τ)𝒫(R) + 12δ^{1/8}(ℋ + S) + 2𝒫(4Z)`, where the gap
term is bounded by the surplus. The threshold depends only on `c₀` and `C_Z`. -/
theorem distX_explicit (c₀ CZ : ℝ) (hc₀ : 0 < c₀) (hCZ : 0 ≤ CZ) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (c β ν : ℝ),
      cfg.Basic g → cfg.Hyp g c β ν c₀ →
      priceDist g (cfg.X g c₀ CZ) (cfg.R g) ≤
        20 * Scales.τ g * price g (cfg.R g) + 2 * price g (fun y => 4 * cfg.Z g CZ y) +
          20 * Scales.δ c₀ g ^ (1 / 8 : ℝ) * (cfg.surplus g + cfg.HH g) := by
  filter_upwards [Config.eventually_X_aux c₀ CZ hc₀ hCZ, eventually_tau_le (by norm_num :
    (0 : ℝ) < 1 / 3), eventually_tau_rpow_neg_le_two, Ioo_mem_nhdsGT one_pos]
    with g hX hτ1 hτg hg
  intro ι _ cfg c β ν hb h
  obtain ⟨hg0, hg1⟩ := hg
  obtain ⟨hθ, hRX, hXpot, -, -⟩ := hX ι cfg c β ν hb h
  set τ := Scales.τ g with hτ_def
  set δ' := Scales.δ c₀ g ^ (1 / 8 : ℝ) with hδ'_def
  have hτ0 : 0 < τ := Scales.τ_pos g
  have hδ'0 : 0 ≤ δ' := (Real.rpow_pos_of_pos (Scales.δ_pos c₀ g) _).le
  have hRpot := cfg.isPot_R g hb
  have hR0 := cfg.R_nonneg g
  have h4Z := cfg.isPot_four_Z (g := g) hCZ
  set f : Plane → ℝ := fun y =>
    (if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then (1 : ℝ) else 0) *
      cfg.R g y ^ p g with hf_def
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (by split_ifs <;> norm_num) (Real.rpow_nonneg (hR0 y) _)
  have hpt : ∀ y, cfg.X g c₀ CZ y ^ p g ≤
      (1 + 3 * τ) * (1 + 6 * τ) * cfg.R g y ^ p g +
        12 * δ' * (cfg.WR g y * cfg.R g y ^ p g) + 12 * δ' * f y +
        2 * (4 * cfg.Z g CZ y) ^ p g := by
    intro y
    have hθ0 := cfg.θ_nonneg (g := g) c₀ y
    have h1 := distX_pointwise hg0 hg1.le hτ0 hτ1 hτg hθ0 (hθ y) (hR0 y)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (cfg.Z_nonneg (g := g) hCZ y))
    have hXy : cfg.X g c₀ CZ y =
        (1 + τ / 10) * cfg.R g y / (1 - cfg.θ g c₀ y) + 4 * cfg.Z g CZ y := rfl
    rw [hXy]
    refine h1.trans ?_
    have hθy : cfg.θ g c₀ y = τ + δ' * (cfg.WR g y +
        if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0) := rfl
    have hi : (0 : ℝ) ≤ if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0 := by
      split_ifs <;> norm_num
    have hw := cfg.WR_nonneg g y
    have hRp := Real.rpow_nonneg (hR0 y) (p g)
    simp only [hf_def]
    rw [hθy]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ'0 (add_nonneg hw hi)) hRp)
      (by linarith : (0 : ℝ) ≤ 1 - 3 * τ)]
  have iR := integrable_rpow_p hg0 hR0 hRpot.memLp
  have iX := integrable_rpow_p hg0 (fun y => (hR0 y).trans (hRX y)) hXpot.memLp
  have iZ := integrable_rpow_p hg0 h4Z.nonneg h4Z.memLp
  have iW := cfg.integrable_WR_mul hg0 hg1.le hb h
  have iF : Integrable f := iR.mono'
    ((Measurable.ite (cfg.measurableSet_gap hb) measurable_const measurable_const).mul
      ((cfg.measurable_R g hb).pow_const _)).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hf0 y)]
      simp only [hf_def]
      split_ifs <;> simp [Real.rpow_nonneg (hR0 y)])
  have i1 : Integrable fun y => (1 + 3 * τ) * (1 + 6 * τ) * cfg.R g y ^ p g +
      12 * δ' * (cfg.WR g y * cfg.R g y ^ p g) := (iR.const_mul _).add (iW.const_mul _)
  have i2 : Integrable fun y => (1 + 3 * τ) * (1 + 6 * τ) * cfg.R g y ^ p g +
      12 * δ' * (cfg.WR g y * cfg.R g y ^ p g) + 12 * δ' * f y := i1.add (iF.const_mul _)
  have i3 : Integrable fun y => (1 + 3 * τ) * (1 + 6 * τ) * cfg.R g y ^ p g +
      12 * δ' * (cfg.WR g y * cfg.R g y ^ p g) + 12 * δ' * f y +
        2 * (4 * cfg.Z g CZ y) ^ p g := i2.add (iZ.const_mul _)
  have hint := integral_mono iX i3 hpt
  rw [integral_add i2 (iZ.const_mul _), integral_add i1 (iF.const_mul _),
    integral_add (iR.const_mul _) (iW.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  have hfS : L1 g * ∫ y, f y ≤ cfg.surplus g := by
    have := integral_le_surplus_aux hg0 (cfg.isPot_V g hb) (cfg.measurable_Y g hb)
      (cfg.Y_nonneg g hb.V_nonneg) (cfg.measurable_D g hb) (cfg.D_nonneg g)
      (cfg.measurable_R g hb) (cfg.R_nonneg g) (cfg.decomp g hb) hf0 (cfg.gap_le hg0 hb)
    simpa [Config.surplus, Config.Pin] using this
  have hL := L1_nonneg g
  have hPX : price g (cfg.X g c₀ CZ) ≤ (1 + 3 * τ) * (1 + 6 * τ) * price g (cfg.R g) +
      12 * δ' * cfg.HH g + 12 * δ' * (L1 g * ∫ y, f y) +
      2 * price g (fun y => 4 * cfg.Z g CZ y) := by
    rw [price_eq, price_eq, price_eq, Config.HH]
    have := mul_le_mul_of_nonneg_left hint hL
    linarith
  rw [priceDist_eq_sub_of_le hg0 (fun y => (hR0 y).trans (hRX y)) hXpot.memLp hR0
    hRpot.memLp hRX]
  have hPR := price_nonneg (γ := g) hR0
  have hS := cfg.surplus_nonneg g hg0 hb
  have hH := cfg.HH_nonneg g
  have h1 : (1 + 3 * τ) * (1 + 6 * τ) * price g (cfg.R g) ≤
      (1 + 20 * τ) * price g (cfg.R g) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hPR
  have h2 : 12 * δ' * (L1 g * ∫ y, f y) ≤ 12 * δ' * cfg.surplus g :=
    mul_le_mul_of_nonneg_left hfS (by positivity)
  nlinarith [mul_nonneg hδ'0 (add_nonneg hS hH)]

/-- **(distX)** (paper, line 1163), with `C = 20`. -/
theorem distX_statement : DistXStatement :=
  ⟨20, by norm_num, fun _ _ _ c₀ CZ _ hc₀ hCZ =>
    (distX_explicit c₀ CZ hc₀ hCZ).mono fun _ hg ι _ cfg hb h => hg ι cfg _ _ _ hb h⟩

/-! ### (priceX) -/

theorem wgt_le_one {g : ℝ} (hg : 0 ≤ g) (t z : ℝ) : wgt g t z ≤ 1 := by
  unfold wgt
  split_ifs
  · exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.log (z / t ^ 2))])
  · exact zero_le_one

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- `ℋ ≤ 8(1 + 4T/K)²/γ · 𝒫(R)`, from the bound on `W_R`. -/
theorem HH_le (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (h : cfg.Hyp g c β ν c₀) :
    cfg.HH g ≤ 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g * price g (cfg.R g) := by
  have iR := integrable_rpow_p hg (cfg.R_nonneg g) (cfg.isPot_R g hb).memLp
  calc cfg.HH g = L1 g * ∫ y, cfg.WR g y * cfg.R g y ^ p g := rfl
    _ ≤ L1 g * ∫ y, 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g * cfg.R g y ^ p g :=
        mul_le_mul_of_nonneg_left (integral_mono (cfg.integrable_WR_mul hg hg1 hb h)
          (iR.const_mul _) fun y => mul_le_mul_of_nonneg_right (cfg.WR_le hg hg1 hb h y)
            (Real.rpow_nonneg (cfg.R_nonneg g y) _)) (L1_nonneg g)
    _ = _ := by rw [integral_const_mul, price_eq]; ring

omit [Fintype ι] in
/-- The sites are `1`-separated in the sense of (hole): `max(t_i, t_j)|x_i - x_j| ≥ K ≥ 1`. -/
theorem one_le_max_mul_dist (hg : 0 < g) (hg1 : g < 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (h : cfg.Hyp g c β ν c₀) (i j : ι) (hij : i ≠ j) :
    1 ≤ max (cfg.t i) (cfg.t j) * dist (cfg.x i) (cfg.x j) := by
  have hK1 := Scales.one_lt_K hg hg1
  rcases le_total (cfg.t i) (cfg.t j) with hle | hle
  · have h1 := h.sep_center i j hij hle
    rw [div_le_iff₀ (hb.t_pos j)] at h1
    rw [max_eq_right hle]
    nlinarith
  · have h1 := h.sep_center j i (Ne.symm hij) hle
    rw [div_le_iff₀ (hb.t_pos i)] at h1
    rw [max_eq_left hle, dist_comm]
    nlinarith

/-- **The hole scores of `R`** (lines 1174–1175). With `Y = R`, the cutoffs equal one since
`𝒫(R 1_{V_i⁺}) ≤ δ t_i^r ≤ √δ t_i^r`, the integrals over `U_i` vanish since `R = 0` there, and
`Σ_i L₁ ∫_{V_i} w_i(R) R^p = L₁ ∫ W_R R^p = ℋ`. -/
theorem sum_holeScore (hg : 0 < g) (hb : cfg.Basic g) {c β ν c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : cfg.Hyp g c β ν c₀) {χ : ℝ → ℝ} (hχ : ∀ s ∈ Set.Icc (0 : ℝ) 1, χ s = 1) (C₂ : ℝ) :
    ∑ i, holeScore χ g c₀ C₂ (cfg.t i) (cfg.aper i) (cfg.x i) (cfg.R g) = cfg.HH g := by
  have hR0 := cfg.R_nonneg g
  have hRm := cfg.measurable_R g hb
  have iR := integrable_rpow_p hg hR0 (cfg.isPot_R g hb).memLp
  have iw : ∀ i, Integrable fun y => wgt g (cfg.t i) (cfg.R g y) * cfg.R g y ^ p g := fun i =>
    iR.bdd_mul ((measurable_wgt g _).comp hRm).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (wgt_nonneg _ _ _)]; exact wgt_le_one hg.le _ _)
  have hδ1 : Scales.δ c₀ g ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Scales.K_pos hg])
  have hδs : Scales.δ c₀ g ≤ Real.sqrt (Scales.δ c₀ g) := by
    have h0 := (Scales.δ_pos c₀ g).le
    calc Scales.δ c₀ g = Real.sqrt (Scales.δ c₀ g) * Real.sqrt (Scales.δ c₀ g) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ 1 * Real.sqrt (Scales.δ c₀ g) := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_one.2 hδ1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Scales.δ c₀ g) := one_mul _
  have hterm : ∀ i, holeScore χ g c₀ C₂ (cfg.t i) (cfg.aper i) (cfg.x i) (cfg.R g) =
      L1 g * ∫ y, (cfg.Vd i).indicator
        (fun y => wgt g (cfg.t i) (cfg.R g y) * cfg.R g y ^ p g) y := by
    intro i
    have htr : 0 < cfg.t i ^ r g := Real.rpow_pos_of_pos (hb.t_pos i) _
    have hsδ : 0 < Real.sqrt (Scales.δ c₀ g) := Real.sqrt_pos.2 (Scales.δ_pos c₀ g)
    have hχ1 : χ (priceOn g (cfg.R g) (ball (cfg.x i) ((cfg.aper i + 1) / cfg.t i)) /
        (Real.sqrt (Scales.δ c₀ g) * cfg.t i ^ r g)) = 1 := by
      refine hχ _ ⟨div_nonneg (priceOn_nonneg hR0 _) (by positivity), ?_⟩
      rw [div_le_one (by positivity)]
      exact (h.R_aperture i).trans (mul_le_mul_of_nonneg_right hδs htr.le)
    have hU : ∫ y in ball (cfg.x i) (Scales.K g / cfg.t i),
        wgt g (cfg.t i) (cfg.R g y) * cfg.R g y ^ p g = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        rw [h.R_zero i y hy]; simp [wgt]
    have hV0 : 0 ≤ ∫ y in ball (cfg.x i) (cfg.aper i / cfg.t i),
        wgt g (cfg.t i) (cfg.R g y) * cfg.R g y ^ p g :=
      setIntegral_nonneg measurableSet_ball fun y _ =>
        mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hR0 y) _)
    unfold holeScore
    rw [hχ1, hU, mul_zero, sub_zero, max_eq_right hV0, one_mul,
      integral_indicator (s := cfg.Vd i) measurableSet_ball]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => (iw i).indicator (s := cfg.Vd i) measurableSet_ball]
  unfold HH
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [WR, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Set.indicator_mul_left _ _ _

end Config

/-- **(priceX)** with `C = 24` (paper, line 1164; proof at lines 1173–1176), from (hole).
Apply (hole) to `B = X`, `Y = R` and the sites `(x_i, t_i, L_i)`: `Σ π_i(R) = ℋ`, so
`M_∞(X) ≤ (1 + τ²)(𝒫(R) + (1 + ηγ^{-C₁})𝒟(X, R) - ηℋ)`; insert (distX) and use
`ηγ^{-C₁} ≤ 1/10`, `44δ^{1/8} ≤ η` and `τ ≤ 1/4`. Finally `ηℋ/4 ≤ 50ηT²/γ · 𝒫(R) ≤ 𝒫(R)`
covers the case where the real bound of (hole) is negative. -/
theorem priceX_explicit (hhole : HoleStatement) : PriceXStatement := by
  refine ⟨24, by norm_num, fun c hc => ?_⟩
  obtain ⟨χ, hχ, C₁, C₂, c₀s, hc₀s, hH⟩ := hhole c hc
  refine ⟨c₀s, hc₀s, fun β ν c₀ CZ hc₀ hc₀le hCZ => ?_⟩
  filter_upwards [hH c₀ hc₀ hc₀le, distX_explicit c₀ CZ hc₀ hCZ,
    Config.eventually_X_aux c₀ CZ hc₀ hCZ, eventually_tau_le (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_eta_mul_rpow_le C₁ hc₀ (by norm_num : (0 : ℝ) < 1 / 10),
    eventually_delta_le_eta hc₀, eventually_eta_mul_T_le hc₀, Ioo_mem_nhdsGT one_pos]
    with g hHg hD hX hτ1 hηC hδη hηT hg
  intro ι _ cfg hb h
  obtain ⟨hg0, hg1⟩ := hg
  obtain ⟨-, hRX, hXpot, hXbdd, hXcs⟩ := hX ι cfg c β ν hb h
  have hR0 := cfg.R_nonneg g
  have hRpot := cfg.isPot_R g hb
  have hM := hHg ι cfg.x cfg.t cfg.aper (cfg.X g c₀ CZ) (cfg.R g) hb.t_pos
    (cfg.one_le_max_mul_dist hg0 hg1 hb h) (fun i => ⟨h.aper_ge i, h.aper_le i⟩) hXpot hXbdd
    hXcs (cfg.measurable_R g hb) hR0 hRX
  rw [cfg.sum_holeScore hg0 hb hc₀ h hχ C₂] at hM
  have hDX := hD ι cfg c β ν hb h
  have hPX : price g (cfg.X g c₀ CZ) =
      price g (cfg.R g) + priceDist g (cfg.X g c₀ CZ) (cfg.R g) := by
    rw [priceDist_eq_sub_of_le hg0 (fun y => (hR0 y).trans (hRX y)) hXpot.memLp hR0
      hRpot.memLp hRX]
    ring
  rw [hPX] at hM
  have hHle := cfg.HH_le hg0 hg1.le hb h
  have hPc := packing_const_le hg0 hg1
  have hD0 := priceDist_nonneg g (cfg.X g c₀ CZ) (cfg.R g)
  have hPR0 := price_nonneg (γ := g) hR0
  have hPZ0 := price_nonneg (γ := g) (cfg.isPot_four_Z (g := g) hCZ).nonneg
  have hS0 := cfg.surplus_nonneg g hg0 hb
  have hH0 := cfg.HH_nonneg g
  have hτ0 := Scales.τ_pos g
  have hη0 := Scales.η_pos c₀ g
  have hδ'0 : 0 ≤ Scales.δ c₀ g ^ (1 / 8 : ℝ) := (Real.rpow_pos_of_pos (Scales.δ_pos c₀ g) _).le
  have hgC : 0 ≤ g ^ (-C₁) := (Real.rpow_pos_of_pos hg0 _).le
  set τ := Scales.τ g
  set η := Scales.η c₀ g
  set δ' := Scales.δ c₀ g ^ (1 / 8 : ℝ)
  set PR := price g (cfg.R g)
  set PZ := price g (fun y => 4 * cfg.Z g CZ y)
  set S := cfg.surplus g
  set H := cfg.HH g
  set D := priceDist g (cfg.X g c₀ CZ) (cfg.R g)
  have hηH : 0 ≤ η * H / 4 := by positivity
  refine (add_le_add hM le_rfl).trans (ofReal_add_ofReal_le hηH ?_ ?_)
  · have hDle : (1 + η * g ^ (-C₁)) * D ≤ 11 / 10 * (20 * τ * PR + 2 * PZ + 20 * δ' * (S + H)) :=
      calc (1 + η * g ^ (-C₁)) * D ≤ 11 / 10 * D :=
            mul_le_mul_of_nonneg_right (by linarith) hD0
        _ ≤ _ := by linarith
    have h22 : 22 * δ' * H ≤ η / 2 * H := mul_le_mul_of_nonneg_right (by linarith) hH0
    have hin : PR + D - η * (H - g ^ (-C₁) * D) ≤
        (1 + 22 * τ) * PR + 11 / 5 * PZ + 22 * δ' * S - η / 2 * H := by
      linarith
    have hE := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ 1 + τ ^ 2)
    have k1 : (1 + τ ^ 2) * (1 + 22 * τ) ≤ 1 + 24 * τ := by nlinarith
    have k2 : (1 + τ ^ 2) * (11 / 5) ≤ 3 := by nlinarith
    have k3 : (1 + τ ^ 2) * 22 ≤ 24 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right k1 hPR0, mul_le_mul_of_nonneg_right k2 hPZ0,
      mul_le_mul_of_nonneg_right k3 (mul_nonneg hδ'0 hS0),
      mul_nonneg (sq_nonneg τ) (mul_nonneg hη0.le hH0)]
  · have h8 : 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g ≤ 200 * (Scales.T₀ g ^ 2 / g) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hg0.le
    have hH' : H ≤ 200 * (Scales.T₀ g ^ 2 / g) * PR :=
      hHle.trans (mul_le_mul_of_nonneg_right h8 hPR0)
    have hηH' : η * H / 4 ≤ PR :=
      calc η * H / 4 ≤ η * (200 * (Scales.T₀ g ^ 2 / g) * PR) / 4 := by gcongr
        _ = (η * (50 * (Scales.T₀ g ^ 2 / g))) * PR := by ring
        _ ≤ 1 * PR := mul_le_mul_of_nonneg_right hηT hPR0
        _ = PR := one_mul _
    linarith [mul_nonneg hτ0.le hPR0, mul_nonneg hδ'0 hS0]

end LTSmallExp.Comparison
