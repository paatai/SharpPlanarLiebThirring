import LTFixedRank.Shallow.Blocks.Defs

/-!
# Smallness of the tiny-core radius on the shallow window

Paper, Section 5.4 ("by `us + s/D_{ij} = o(1)` for the tiny ball radius parameter
`s = e^{-ε/γ}`"). With `h = a_q`, `B = log(1/h)` and the window
`I_+ = [h² e^{-γ^{-1/2}}/2, 2 h⁻¹ e^{γ^{-1/2}}]`, both `u s` (uniformly on the window) and `s/D`
for distinct cores tend to zero, provided `γ B → 0`.

The paper states `B = o(1/γ)` (l.475) without proof; it holds because the shallow group carries
no strict power gap, i.e. `h^r → 1` (`FinalStage.shallow_flat`).
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma FinalStage.window_h_nonneg (F : FinalStage T) (n : ℕ) : 0 ≤ F.h n :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `h^r → 1` gives `γ log h → 0` and `h > 0` eventually. -/
theorem gamma_log_h_tendsto (F : FinalStage T) :
    (∀ᶠ n in (𝔘 : Filter ℕ), 0 < F.h n) ∧ IsO1 fun n => T.γ n * Real.log (F.h n) := by
  have hflat : Tendsto (fun n => F.h n ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := F.shallow_flat
  have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < F.h n := by
    filter_upwards [hflat.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with n hn
    rcases (F.window_h_nonneg n).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.zero_rpow (by simp [Exps.r, (T.γ_pos n).ne'])] at hn
      norm_num at hn
  refine ⟨hpos, ?_⟩
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hflat
  rw [Real.log_one] at hlog
  have : (fun n => T.γ n * Real.log (F.h n)) =ᶠ[(𝔘 : Filter ℕ)]
      fun n => (1 / 2 : ℝ) * (Real.log ∘ fun n => F.h n ^ Exps.r (T.γ n)) n := by
    filter_upwards [hpos] with n hn
    simp only [Function.comp, Real.log_rpow hn, Exps.r]
    ring
  unfold IsO1
  rw [tendsto_congr' this]
  simpa using hlog.const_mul (1 / 2 : ℝ)

/-- On the window, `u · rad → 0` uniformly, and `rad / D_{ii'} → 0` for distinct cores. -/
theorem cell_radius_small (C : ShallowCells F) :
    ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ u ∈ shallowWindow (T.γ n) (F.h n), u * C.rad n ≤ δ) ∧
        ∀ i i', i ≠ i' → C.rad n ≤ δ * ‖C.x n i - C.x n i'‖ := by
  intro δ hδ
  obtain ⟨hpos, hlog⟩ := gamma_log_h_tendsto F
  obtain ⟨ε₀, hε₀, hrad⟩ := C.rad_eq
  have hγ := T.γ_lim
  have hsqrt : Tendsto (fun n => Real.sqrt (T.γ n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hγ
    rw [Real.sqrt_zero] at this
    exact this
  set c₁ := |Real.log (δ / 2)|
  set c₂ := |Real.log δ|
  have e1 : ∀ᶠ n in (𝔘 : Filter ℕ), |T.γ n * Real.log (F.h n)| < ε₀ / 4 :=
    (isO1_iff.1 hlog) _ (by positivity)
  have e2 : ∀ᶠ n in (𝔘 : Filter ℕ), Real.sqrt (T.γ n) < ε₀ / 4 :=
    hsqrt.eventually (gt_mem_nhds (by positivity))
  have e3 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * (c₁ + c₂) < ε₀ / 4 := by
    have := (hγ.mul_const (c₁ + c₂)).eventually (gt_mem_nhds (show 0 * (c₁ + c₂) < ε₀ / 4 by
      simp; positivity))
    exact this
  have e4 : ∀ i i', ∀ᶠ n in (𝔘 : Filter ℕ), i ≠ i' →
      T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) < ε₀ / 4 := by
    intro i i'
    by_cases hii : i = i'
    · exact Eventually.of_forall fun _ h => absurd hii h
    · filter_upwards [C.sep_exp i i' hii (ε₀ / 8) (by positivity)] with n hn _
      have hγ := T.γ_pos n
      have hD : 0 < F.h n * ‖C.x n i - C.x n i'‖ := lt_of_lt_of_le (Real.exp_pos _) hn
      have hlog : Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖)) ≤ ε₀ / 8 / T.γ n := by
        rw [one_div, Real.log_inv]
        have := Real.log_le_log (Real.exp_pos _) hn
        rw [Real.log_exp] at this
        linarith
      have hm : max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) ≤ ε₀ / 8 / T.γ n :=
        max_le (by positivity) hlog
      have : T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) ≤ ε₀ / 8 := by
        calc _ ≤ T.γ n * (ε₀ / 8 / T.γ n) := mul_le_mul_of_nonneg_left hm hγ.le
          _ = ε₀ / 8 := by field_simp
      linarith
  have e4' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
      T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) < ε₀ / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; exact e4 i
  filter_upwards [hpos, e1, e2, e3, e4'] with n hh h1 h2 h3 h4
  have hγn := T.γ_pos n
  have hc₁ : 0 ≤ c₁ := abs_nonneg _
  have hc₂ : 0 ≤ c₂ := abs_nonneg _
  have hr : C.rad n = Real.exp (-(ε₀ / T.γ n)) := hrad n
  constructor
  · intro u hu
    have hu2 := hu.2
    -- `γ^{-1/2} = 1/√γ`
    have hrp : T.γ n ^ (-(1 / 2 : ℝ)) = (Real.sqrt (T.γ n))⁻¹ := by
      rw [Real.rpow_neg hγn.le, Real.sqrt_eq_rpow]
    set t := T.γ n ^ (-(1 / 2 : ℝ))
    have hs : 0 < Real.sqrt (T.γ n) := Real.sqrt_pos.2 hγn
    have hγt : T.γ n * t = Real.sqrt (T.γ n) := by
      rw [hrp, ← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hγn.le]
    -- exponent bound
    have hexp : -Real.log (F.h n) + t - ε₀ / T.γ n ≤ Real.log (δ / 2) := by
      have key : T.γ n * (-Real.log (F.h n) + t - ε₀ / T.γ n) ≤ T.γ n * Real.log (δ / 2) := by
        have : T.γ n * (-Real.log (F.h n) + t - ε₀ / T.γ n) =
            -(T.γ n * Real.log (F.h n)) + Real.sqrt (T.γ n) - ε₀ := by
          rw [← hγt]; field_simp
        rw [this]
        have := neg_abs_le (Real.log (δ / 2))
        have := neg_le_abs (T.γ n * Real.log (F.h n))
        have : -(T.γ n * c₁) ≤ T.γ n * Real.log (δ / 2) := by nlinarith
        have : 0 ≤ T.γ n * c₂ := mul_nonneg hγn.le hc₂
        nlinarith
      exact le_of_mul_le_mul_left key hγn
    calc u * C.rad n ≤ 2 * (F.h n)⁻¹ * Real.exp t * Real.exp (-(ε₀ / T.γ n)) := by
          rw [hr]; gcongr
      _ = 2 * Real.exp (-Real.log (F.h n) + t - ε₀ / T.γ n) := by
          simp only [Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log hh]
          ring
      _ ≤ 2 * Real.exp (Real.log (δ / 2)) := by gcongr
      _ = δ := by rw [Real.exp_log (by positivity)]; ring
  · intro i i' hii
    set D := ‖C.x n i - C.x n i'‖
    have hrad0 : 0 < C.rad n := by rw [hr]; exact Real.exp_pos _
    have hD : 0 < D := by
      have hd := C.disjoint n hii
      by_contra hD0
      have hD0 : D = 0 := le_antisymm (not_lt.1 hD0) (norm_nonneg _)
      have hx : C.x n i = C.x n i' := sub_eq_zero.1 (norm_eq_zero.1 hD0)
      have hmem : C.x n i ∈ closedBall (C.x n i) (2 * C.rad n) :=
        mem_closedBall_self (by positivity)
      have hmem' : C.x n i ∈ closedBall (C.x n i') (2 * C.rad n) := hx ▸ hmem
      exact Set.disjoint_left.1 hd hmem hmem'
    have hsep := h4 i i' hii
    have hlogD : Real.log (1 / D) ≤ max 0 (Real.log (1 / (F.h n * D))) + Real.log (F.h n) := by
      have : Real.log (1 / D) = Real.log (1 / (F.h n * D)) + Real.log (F.h n) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hh.ne' hD.ne']; ring
      rw [this]; gcongr; exact le_max_right _ _
    have key : T.γ n * (-(ε₀ / T.γ n)) ≤ T.γ n * (Real.log δ + Real.log D) := by
      have h5 : T.γ n * Real.log (1 / D) < ε₀ / 2 := by
        have := le_abs_self (T.γ n * Real.log (F.h n))
        calc T.γ n * Real.log (1 / D) ≤ T.γ n * (max 0 (Real.log (1 / (F.h n * D))) +
              Real.log (F.h n)) := by gcongr
          _ < ε₀ / 2 := by nlinarith
      have hlD : Real.log (1 / D) = -Real.log D := by rw [one_div, Real.log_inv]
      rw [hlD] at h5
      have := neg_abs_le (Real.log δ)
      have : -(T.γ n * c₂) ≤ T.γ n * Real.log δ := by nlinarith
      have : T.γ n * (-(ε₀ / T.γ n)) = -ε₀ := by field_simp
      have : 0 ≤ T.γ n * c₁ := mul_nonneg hγn.le hc₁
      nlinarith
    have key' := le_of_mul_le_mul_left key hγn
    rw [hr, ← Real.exp_log (mul_pos hδ hD), Real.log_mul hδ.ne' hD.ne']
    exact Real.exp_le_exp.2 key'

end LTFixedRank
