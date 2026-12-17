import LTFixedRank.Shallow.Blocks.Resolvent.DiscData
import LTFixedRank.Shallow.Blocks.Window

/-!
# The interior part of the whole-plane resolvent estimate (paper, Section 5.4, l.595)

`ShallowCells.interior_bg`: on the cut `Ωᶜ ⊆ ⋃_c B̄(X_c, A_c)`, `‖u 𝟙_{Ωᶜ} R_u^𝒲 √Y_i ψ‖ = o(√γ) ‖ψ‖`,
summing `DiscBound.disc_bound` over the components with `u A_c ≤ e^{-κ log s_C} ≤ e^{-κ c'/γ}`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace InteriorAll

/-- `x (1 + log₊(1/(4x))) ≤ 3 √x` for `0 < x ≤ 1`. -/
theorem mul_one_add_logPlus_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (1 + max 0 (log (1 / (4 * x)))) ≤ 3 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hxs : x ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx1
    rw [Real.sqrt_one] at this
    nlinarith [Real.sq_sqrt hx0.le]
  have hlog : max 0 (log (1 / (4 * x))) ≤ 2 / Real.sqrt x := by
    refine max_le (by positivity) ?_
    have h1 : log (1 / (4 * x)) ≤ log (1 / x) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hx0]; linarith)
    have h2 : log (1 / x) = 2 * log (1 / Real.sqrt x) := by
      rw [← Real.log_rpow (by positivity), one_div, one_div, Real.inv_rpow hs.le,
        Real.rpow_two, Real.sq_sqrt hx0.le]
    have h3 : log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [h2] at h1
    calc log (1 / (4 * x)) ≤ 2 * log (1 / Real.sqrt x) := h1
      _ ≤ 2 * (1 / Real.sqrt x) := by linarith
      _ = 2 / Real.sqrt x := by ring
  have h4 : x * max 0 (log (1 / (4 * x))) ≤ 2 * Real.sqrt x := by
    calc x * max 0 (log (1 / (4 * x))) ≤ x * (2 / Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlog hx0.le
      _ = 2 * (x / Real.sqrt x) := by ring
      _ = 2 * Real.sqrt x := by rw [Real.div_sqrt]
  nlinarith

theorem window_pos {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

/-- `e^{-a/γ} ≤ ε γ` for `0 < γ ≤ ε a² / 2`. -/
theorem exp_neg_div_le {a ε γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hγε : γ ≤ ε * a ^ 2 / 2) :
    Real.exp (-(a / γ)) ≤ ε * γ := by
  have h1 : (a / γ) ^ 2 / 2 ≤ Real.exp (a / γ) := by
    have h0 : 0 ≤ a / γ := by positivity
    have := Real.quadratic_le_exp_of_nonneg h0
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h2 : 1 ≤ ε * γ * ((a / γ) ^ 2 / 2) := by
    rw [div_pow, show ε * γ * (a ^ 2 / γ ^ 2 / 2) = ε * a ^ 2 / 2 / γ by field_simp,
      le_div_iff₀ hγ]
    linarith
  have hε : 0 ≤ ε * γ := by
    have : 0 ≤ ε * a ^ 2 / 2 := hγ.le.trans hγε
    have hε0 : 0 ≤ ε := by
      by_contra hneg; push Not at hneg; nlinarith [sq_pos_of_pos ha]
    positivity
  calc 1 ≤ ε * γ * ((a / γ) ^ 2 / 2) := h2
    _ ≤ ε * γ * Real.exp (a / γ) := mul_le_mul_of_nonneg_left h1 hε

/-- The scalar part of the disc bound. -/
theorem disc_scalar {u A M C₀ sμ IC ψn E : ℝ} (hu : 0 < u) (hA : 0 < A) (huA : u * A ≤ 1 / 4)
    (hC₀ : 0 < C₀) (hsμ0 : 0 ≤ sμ) (hsμ : sμ ≤ Real.sqrt 26) (hIC : 0 ≤ IC)
    (hψ : 0 ≤ ψn) (hxe : u * A ≤ E) :
    (u * IC * (A * Real.sqrt M + 2 * Real.sqrt C₀ *
      (4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))) * sμ) * ψn) ^ 2 ≤
      IC ^ 2 * E * (Real.sqrt M + 24 * Real.sqrt C₀ * Real.sqrt 26) ^ 2 * ψn ^ 2 := by
  set x := u * A
  have hx0 : 0 < x := mul_pos hu hA
  have hx1 : x ≤ 1 := by linarith
  have hlog := mul_one_add_logPlus_le hx0 hx1
  have e1 : u * IC * (A * Real.sqrt M + 2 * Real.sqrt C₀ *
      (4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))) * sμ) * ψn =
      IC * (x * Real.sqrt M + 8 * Real.sqrt C₀ * (x * (1 + max 0 (log (1 / (4 * x))))) * sμ) *
        ψn := by
    simp only [x]; ring_nf
  rw [e1]
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hxsx : x ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx1
    rw [Real.sqrt_one] at this
    nlinarith [Real.sqrt_nonneg x, hsx]
  have hin : x * Real.sqrt M + 8 * Real.sqrt C₀ * (x * (1 + max 0 (log (1 / (4 * x))))) * sμ ≤
      Real.sqrt x * (Real.sqrt M + 24 * Real.sqrt C₀ * Real.sqrt 26) := by
    have h1 : x * Real.sqrt M ≤ Real.sqrt x * Real.sqrt M :=
      mul_le_mul_of_nonneg_right hxsx (Real.sqrt_nonneg _)
    have h2 : 8 * Real.sqrt C₀ * (x * (1 + max 0 (log (1 / (4 * x))))) * sμ ≤
        8 * Real.sqrt C₀ * (3 * Real.sqrt x) * Real.sqrt 26 := by
      gcongr
    nlinarith [Real.sqrt_nonneg C₀, Real.sqrt_nonneg x]
  have hin0 : 0 ≤ x * Real.sqrt M + 8 * Real.sqrt C₀ * (x * (1 + max 0 (log (1 / (4 * x))))) *
      sμ := by positivity
  calc (IC * (x * Real.sqrt M + 8 * Real.sqrt C₀ * (x * (1 + max 0 (log (1 / (4 * x))))) * sμ) *
        ψn) ^ 2
      ≤ (IC * (Real.sqrt x * (Real.sqrt M + 24 * Real.sqrt C₀ * Real.sqrt 26)) * ψn) ^ 2 := by
        gcongr
    _ = IC ^ 2 * x * (Real.sqrt M + 24 * Real.sqrt C₀ * Real.sqrt 26) ^ 2 * ψn ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsx]; ring
    _ ≤ _ := by gcongr

end InteriorAll

set_option maxHeartbeats 1600000 in
open InteriorAll in
/-- **The interior part**: `∫_{Ωᶜ} |u R_u^𝒲(√Y_i ψ)|² ≤ ε γ ‖ψ‖²` eventually, uniformly. -/
theorem ShallowCells.interior_bg {j : ℕ} {T : OptSeq j} {F : FinalStage T} (C : ShallowCells F) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i, ∀ ψ : L2,
      ∀ hψ : MemLp (fun x => Real.sqrt (C.Y n i x) * ψ x) 2,
      ∫⁻ x in (F.Ω n)ᶜ, ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε * T.γ n * ‖ψ‖ ^ 2) := by
  intro ε hε
  obtain ⟨K, hK, hcut⟩ := Cutoffs.exists_cutoffs
  obtain ⟨C₀, hC₀, hsh⟩ := Shell.shell_lintegral_le
  obtain ⟨M, hM, hYM⟩ := C.exists_formV_Y_le
  set Fc := F.components
  obtain ⟨κ, hκ, hwin⟩ := Fc.window_small
  obtain ⟨c', hc', hdepth⟩ := Fc.depth
  obtain ⟨hhpos, -⟩ := gamma_log_h_tendsto F
  set IC := Interior.interiorConst (1 / 512) K
  set Λ := Real.sqrt M + 24 * Real.sqrt C₀ * Real.sqrt 26
  set nc := Fc.nc
  set ε' := ε / ((nc : ℝ) * IC ^ 2 * Λ ^ 2 + 1)
  have hε' : 0 < ε' := by positivity
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, LTFixedRank.mass (C.Y n i) Set.univ < 8 * Real.pi * T.γ n :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
      have hγ := T.γ_pos n
      have h4 : 0 < 4 * Real.pi * T.γ n := by positivity
      have := (abs_lt.1 hn).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ h4] at this
      linarith
  have hγsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < min 1 (ε' * (κ * c') ^ 2 / 2) :=
    T.γ_lim.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))
  filter_upwards [C.eventually_bg_data, C.eventually_dirichlet_data, C.eventually_bg_shell, hYM,
    hwin, hdepth, hmass, hγsmall, hhpos] with n hD1 hD2 hD3 hYMn hwinn hdn hmn hγn hhn
  intro u hu i ψ hψ
  have hγ := T.γ_pos n
  have hγ1 : T.γ n ≤ 1 := (hγn.trans_le (min_le_left _ _)).le
  have hu0 : 0 < u := window_pos hhn hu
  obtain ⟨hVd, hV1, hVgap, hYd, hYdisc, hdom⟩ := hD1 u hu
  -- the bound on each disc
  have hdisc : ∀ c, ∫⁻ x in closedBall (Fc.centre n c) (Fc.A n c),
      ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (IC ^ 2 * Real.exp (-(κ * c' / T.γ n)) * Λ ^ 2 * ‖ψ‖ ^ 2) := by
    intro c
    obtain ⟨hWcd, hWcV, hsA, huA, hdeepC, hgapC, δ, -, hδA, hloc⟩ := hD2 u hu c
    have hA := Fc.A_pos n c
    have hb := DiscBound.disc_bound hγ hVd hV1 (hYd i).1 (hYd i).2 hWcd hu0 hVgap hA hM hK
      hdeepC hsA huA hgapC hWcV hδA hloc (hD3 c) (hYMn i c) (hYdisc c i) (hdom c i)
      (hcut (Fc.centre n c) (Fc.A n c) hA) hC₀ (fun R hR => hsh u R hu0 hR) ψ hψ
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hμ : Real.sqrt (∫ y, C.Y n i y) ≤ Real.sqrt 26 := by
      refine Real.sqrt_le_sqrt ?_
      have := hmn i
      rw [LTFixedRank.mass, Measure.restrict_univ] at this
      nlinarith [Real.pi_lt_d2]
    have hxe : u * Fc.A n c ≤ Real.exp (-(κ * c' / T.γ n)) := by
      refine (hwinn c u hu).trans (Real.exp_le_exp.2 ?_)
      have := hdn c
      rw [neg_le_neg_iff, div_le_iff₀ hγ]
      nlinarith
    have hIC : 0 ≤ IC := by simp only [IC, Interior.interiorConst]; positivity
    exact disc_scalar hu0 hA huA hC₀ (Real.sqrt_nonneg _) hμ hIC (norm_nonneg ψ) hxe
  -- sum over the components
  have hcov : (F.Ω n)ᶜ ⊆ ⋃ c, closedBall (Fc.centre n c) (Fc.A n c) := Fc.cut_sub n
  have hexp : Real.exp (-(κ * c' / T.γ n)) ≤ ε' * T.γ n :=
    exp_neg_div_le (by positivity) hγ (hγn.le.trans (min_le_right _ _))
  calc ∫⁻ x in (F.Ω n)ᶜ, ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2
      ≤ ∫⁻ x in ⋃ c, closedBall (Fc.centre n c) (Fc.A n c),
          ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 := lintegral_mono_set hcov
    _ ≤ ∑' c, ∫⁻ x in closedBall (Fc.centre n c) (Fc.A n c),
          ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑ c, ∫⁻ x in closedBall (Fc.centre n c) (Fc.A n c),
          ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 := tsum_fintype _
    _ ≤ ∑ _c : Fin nc, ENNReal.ofReal (IC ^ 2 * Real.exp (-(κ * c' / T.γ n)) * Λ ^ 2 * ‖ψ‖ ^ 2) :=
        Finset.sum_le_sum fun c _ => hdisc c
    _ = ENNReal.ofReal ((nc : ℝ) * (IC ^ 2 * Real.exp (-(κ * c' / T.γ n)) * Λ ^ 2 * ‖ψ‖ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (ε * T.γ n * ‖ψ‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN : 0 ≤ (nc : ℝ) * IC ^ 2 * Λ ^ 2 := by positivity
        have h1 : (nc : ℝ) * (IC ^ 2 * Real.exp (-(κ * c' / T.γ n)) * Λ ^ 2 * ‖ψ‖ ^ 2) ≤
            (nc : ℝ) * IC ^ 2 * Λ ^ 2 * (ε' * T.γ n) * ‖ψ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hN (sq_nonneg ‖ψ‖))
          nlinarith
        have h2 : (nc : ℝ) * IC ^ 2 * Λ ^ 2 * ε' ≤ ε := by
          simp only [ε']
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        have h3 : (nc : ℝ) * IC ^ 2 * Λ ^ 2 * (ε' * T.γ n) * ‖ψ‖ ^ 2 ≤ ε * T.γ n * ‖ψ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hγ.le (sq_nonneg ‖ψ‖))
          nlinarith
        linarith

end LTFixedRank
