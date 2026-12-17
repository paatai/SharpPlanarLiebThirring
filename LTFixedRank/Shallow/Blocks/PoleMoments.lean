import LTFixedRank.Shallow.Blocks.Mixed
import LTFixedRank.Selection.Stability

/-!
# Pole moments of the tiny cores (paper, Section 5.4, l.599)

With `π_i = Y_i dx/μ_i` and `M_l = 1 + max_i ‖ℓ(u|· - X_l|)‖_{L²(π_i)}`, the paper shows
`μ_i M_l² / T_l(u) = o(1)` for every pole, uniformly on the window:

* a pole of finite powered depth is separated from every core, `|x_i - X_l| ≥ e^{-o(1/γ)}`, so
  `ℓ ≤ o(1/γ)` on the core and `μ_i ℓ² = o(1/γ) ≤ o(T_l)`;
* every other pole has `γ T_l(u) → ∞`, and Hölder with `‖Y_i‖_p ≤ Cγ` and
  `‖log₊²(1/|·|)‖_Q ≤ C Q²` gives `∫ Y_i ℓ² ≤ C/γ = o(T_l)`.

`pole_moment_of` proves the hypothesis `hpole` of `blocks_mixed_of` and `blocks_neutral_of` in
this way. The separation alternative is taken in the form `e^{-c/γ} ≤ |x_i - X_l|` for every
`c > 0`. The form in `ShallowCells.pole_alt`, `γ log₊(1/|x_i - X_l|) → 0`, does not exclude
`x_i = X_l`, where `log(1/0) = 0`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma ell_mul_le {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) :
    ell (u * r) ≤ 1 + max 0 (Real.log (1 / u)) + max 0 (Real.log (1 / r)) := by
  rcases hr.lt_or_eq with hr | hr
  · rw [ell, add_assoc]
    gcongr
    rw [show 1 / (u * r) = (1 / u) * (1 / r) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    exact max_zero_add_le _ _
  · rw [← hr, mul_zero]
    simp [ell]

/-- `L^p` bound in `eLpNorm` form gives `MemLp` and the real `lpNorm` bound. -/
theorem lpNorm_le_of_eLpNorm_le {γ M : ℝ} {Y : Plane → ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (h : eLpNorm Y (ENNReal.ofReal (Exps.p γ)) volume ≤ ENNReal.ofReal M) :
    MemLp Y (ENNReal.ofReal (1 + γ)) ∧ lpNorm γ Y ≤ M := by
  have hMem : MemLp Y (ENNReal.ofReal (1 + γ)) := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨hMem, ?_⟩
  have hp : 0 < Exps.p γ := Exps.p_pos hγ
  have hpne : ENNReal.ofReal (Exps.p γ) ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
    hYm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h
  have hZint : Integrable (fun y => Y y ^ Exps.p γ) := by
    have := hMem.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hY0 y), Exps.p,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)]
  have h1 : ∫⁻ y, ‖Y y‖ₑ ^ Exps.p γ = ENNReal.ofReal (∫ y, Y y ^ Exps.p γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZint
      (Eventually.of_forall fun y => Real.rpow_nonneg (hY0 y) _)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_of_nonneg (hY0 y), ENNReal.ofReal_rpow_of_nonneg (hY0 y) hp.le]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _)
    (by positivity)] at h
  have := (ENNReal.ofReal_le_ofReal_iff hM).1 h
  simpa [lpNorm, potInt] using this

/-- On the window, `γ log₊(1/u) → 0` and `γ log u → 0` from above, uniformly. -/
theorem window_log_small (F : FinalStage T) : ∀ η > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      T.γ n * max 0 (Real.log (1 / u)) ≤ η ∧ T.γ n * Real.log u ≤ η := by
  intro η hη
  obtain ⟨hpos, hlog⟩ := gamma_log_h_tendsto F
  have hγ := T.γ_lim
  have hsqrt : Tendsto (fun n => Real.sqrt (T.γ n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hγ
    rw [Real.sqrt_zero] at this
    exact this
  have e1 : ∀ᶠ n in (𝔘 : Filter ℕ), |T.γ n * Real.log (F.h n)| < η / 8 :=
    (isO1_iff.1 hlog) _ (by positivity)
  have e2 : ∀ᶠ n in (𝔘 : Filter ℕ), Real.sqrt (T.γ n) < η / 4 :=
    hsqrt.eventually (gt_mem_nhds (by positivity))
  have e3 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log 2 < η / 4 := by
    have := (hγ.mul_const (Real.log 2)).eventually (gt_mem_nhds (show 0 * Real.log 2 < η / 4 by
      simp; positivity))
    exact this
  filter_upwards [hpos, e1, e2, e3] with n hh h1 h2 h3
  intro u hu
  have hγn := T.γ_pos n
  have hrp : T.γ n ^ (-(1 / 2 : ℝ)) = (Real.sqrt (T.γ n))⁻¹ := by
    rw [Real.rpow_neg hγn.le, Real.sqrt_eq_rpow]
  set t := T.γ n ^ (-(1 / 2 : ℝ))
  have hs : 0 < Real.sqrt (T.γ n) := Real.sqrt_pos.2 hγn
  have hγt : T.γ n * t = Real.sqrt (T.γ n) := by
    rw [hrp, ← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hγn.le]
  have hlow : F.h n ^ 2 * Real.exp (-t) / 2 ≤ u := hu.1
  have hup : u ≤ 2 * (F.h n)⁻¹ * Real.exp t := hu.2
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hlow
  have hab := abs_lt.1 h1
  constructor
  · -- `log(1/u) ≤ log 2 + 2 log(1/h) + t`
    have hl : Real.log (1 / u) ≤ Real.log 2 - 2 * Real.log (F.h n) + t := by
      have : Real.log (F.h n ^ 2 * Real.exp (-t) / 2) ≤ Real.log u :=
        Real.log_le_log (by positivity) hlow
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_exp] at this
      rw [one_div, Real.log_inv]
      push_cast at this
      linarith
    have hγl : T.γ n * Real.log (1 / u) ≤ η := by
      have := mul_le_mul_of_nonneg_left hl hγn.le
      nlinarith
    rcases le_total (Real.log (1 / u)) 0 with h | h
    · rw [max_eq_left h, mul_zero]; exact hη.le
    · rw [max_eq_right h]; exact hγl
  · have hl : Real.log u ≤ Real.log 2 - Real.log (F.h n) + t := by
      have := Real.log_le_log hu0 hup
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
        (by positivity), Real.log_inv, Real.log_exp] at this
      linarith
    have := mul_le_mul_of_nonneg_left hl hγn.le
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **Pole moments** `∫ Y_i ℓ(u|x - X_l|)² = o(T_l(u))` uniformly on the window. -/
theorem pole_moment_of (C : ShallowCells F)
    (hYm : ∀ n i, Measurable (C.Y n i))
    (hYint : ∀ n i, Integrable (C.Y n i))
    (hYlp : ∃ CY : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eLpNorm (C.Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤
        ENNReal.ofReal (CY * T.γ n))
    (hsep : ∀ l, (Tendsto (fun n => T.γ n * Real.log (F.s n l)) (𝔘 : Filter ℕ) atTop) ∨
      ∀ i, ∀ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(c / T.γ n)) ≤ ‖C.x n i - F.X n l‖) :
    ∀ l, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δ * Real.log (F.s n l / u)) := by
  intro l δ hδ
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  obtain ⟨CY₀, hCY⟩ := hYlp
  set CY := |CY₀|
  have hCY' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eLpNorm (C.Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤
        ENNReal.ofReal (CY * T.γ n) := by
    filter_upwards [hCY] with n hn i
    exact (hn i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (T.γ_pos n).le))
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n := by
    rw [eventually_all]
    intro i
    filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
    have hγn := T.γ_pos n
    have h := (abs_lt.1 hn).2
    simp only [mass, Measure.restrict_univ] at h
    have h4 : (0 : ℝ) < 4 * Real.pi * T.γ n := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h4] at h
    linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim.eventually (ge_mem_nhds one_pos)
  have hμ : ∀ n i, (∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n) →
      ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n) := by
    intro n i h
    rw [← ofReal_integral_eq_lintegral_ofReal (hYint n i)
      (Eventually.of_forall (C.cell_nonneg n i))]
    exact ENNReal.ofReal_le_ofReal h
  rcases hsep l with hdeepl | hsepl
  · -- a deep pole: Hölder
    obtain ⟨Cl, hCl, hHol⟩ := Stability.lintegral_logInSq_le
    set K := 64 * Real.pi + 32 * CY * Cl ^ 2
    have hK : 0 ≤ K := by positivity
    filter_upwards [hCY', hmass, hγ1, window_log_small F 1 one_pos,
      hdeepl.eventually_ge_atTop (K / δ + 1), hpos, hdeep] with n hYn hmn hγ1n hwin hsl hhn hdn
    intro u hu i
    have hγn := T.γ_pos n
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    set Y := C.Y n i
    have hY0 := C.cell_nonneg n i
    have hYm' := hYm n i
    obtain ⟨hMem, hlp⟩ := lpNorm_le_of_eLpNorm_le hγn (by positivity) hYm' hY0 (hYn i)
    have hlp0 : 0 ≤ lpNorm (T.γ n) Y :=
      Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _) _
    set Q := Exps.Q (T.γ n)
    have hH := hHol (T.γ n) 1 Y hγn one_pos hYm'.aemeasurable hY0 hMem (F.X n l)
    rw [one_pow, Real.one_rpow, one_mul] at hH
    set Lu := max 0 (Real.log (1 / u))
    have hLu : 0 ≤ Lu := le_max_left _ _
    set A := 1 + Lu
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ x, ENNReal.ofReal (Y x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (Y x) +
          2 * (ENNReal.ofReal (Y x) * ENNReal.ofReal (Stability.logInSq 1 (F.X n l - x))) := by
      intro x
      set m := max 0 (Real.log (1 / ‖x - F.X n l‖))
      have hm : 0 ≤ m := le_max_left _ _
      have hlog : Stability.logInSq 1 (F.X n l - x) = m ^ 2 := by
        rw [Stability.logInSq, norm_sub_rev]
      have hell := ell_mul_le hu0 (norm_nonneg (x - F.X n l))
      have hell0 := (ell_pos (u * ‖x - F.X n l‖)).le
      have hsq : ell (u * ‖x - F.X n l‖) ^ 2 ≤ 2 * A ^ 2 + 2 * m ^ 2 := by
        have h1 : ell (u * ‖x - F.X n l‖) ≤ A + m := hell
        nlinarith [sq_nonneg (A - m)]
      have hYx := hY0 x
      rw [hlog]
      calc ENNReal.ofReal (Y x * ell (u * ‖x - F.X n l‖) ^ 2)
          ≤ ENNReal.ofReal (2 * A ^ 2 * Y x + 2 * (Y x * m ^ 2)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hsq hYx])
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := 2 * A ^ 2) (by positivity),
              ENNReal.ofReal_mul (p := (2 : ℝ)) (q := Y x * m ^ 2) (by norm_num),
              ENNReal.ofReal_mul (p := Y x) (q := m ^ 2) hYx, ENNReal.ofReal_ofNat]
    refine (lintegral_mono hpt).trans ?_
    have hYe : Measurable fun a => ENNReal.ofReal (Y a) := ENNReal.measurable_ofReal.comp hYm'
    rw [lintegral_add_left (hYe.const_mul _), lintegral_const_mul _ hYe,
      lintegral_const_mul' _ _ (by norm_num)]
    set g := T.γ n
    set τ := Real.log (F.s n l / u)
    have hQ : Q ≤ 2 / g := by
      rw [show Q = (1 + g) / g from rfl, div_le_div_iff_of_pos_right hγn]; linarith
    have hQ0 : 0 ≤ Q := (Exps.Q_pos hγn).le
    have hgA : g * A ≤ 2 := by
      have := (hwin u hu).1
      have : g * A = g + g * Lu := by simp only [A]; ring
      linarith
    have hτg : K / δ ≤ g * τ := by
      have hτe : τ = Real.log (F.s n l) - Real.log u := by
        simp only [τ]; rw [Real.log_div (F.s_pos n l).ne' hu0.ne']
      rw [hτe, mul_sub]
      linarith [(hwin u hu).2]
    have hfin : 2 * A ^ 2 * (8 * Real.pi * g) + 2 * (lpNorm g Y * (Cl * (2 * Q)) ^ 2) ≤
        δ * τ := by
      have h1 : 2 * A ^ 2 * (8 * Real.pi * g) ≤ 64 * Real.pi / g := by
        rw [le_div_iff₀ hγn]
        have : 2 * A ^ 2 * (8 * Real.pi * g) * g = 16 * Real.pi * (g * A) ^ 2 := by ring
        rw [this]
        have : (g * A) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hγn.le hA]
        nlinarith [Real.pi_pos]
      have h2 : 2 * (lpNorm g Y * (Cl * (2 * Q)) ^ 2) ≤ 32 * CY * Cl ^ 2 / g := by
        have hQ' : (Cl * (2 * Q)) ^ 2 ≤ (Cl * (2 * (2 / g))) ^ 2 := by gcongr
        calc 2 * (lpNorm g Y * (Cl * (2 * Q)) ^ 2)
            ≤ 2 * (CY * g * (Cl * (2 * (2 / g))) ^ 2) := by gcongr
          _ = 32 * CY * Cl ^ 2 / g := by field_simp; ring
      have h3 : K / g ≤ δ * τ := by
        rw [div_le_iff₀ hγn]
        have := mul_le_mul_of_nonneg_left hτg hδ.le
        rw [mul_div_cancel₀ _ hδ.ne'] at this
        linarith
      calc _ ≤ 64 * Real.pi / g + 32 * CY * Cl ^ 2 / g := add_le_add h1 h2
        _ = K / g := by simp only [K]; ring
        _ ≤ δ * τ := h3
    calc _ ≤ ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (8 * Real.pi * g) +
            2 * ENNReal.ofReal (lpNorm g Y * (Cl * (2 * Q)) ^ 2) := by
          have := hμ n i (hmn i)
          gcongr
      _ = ENNReal.ofReal (2 * A ^ 2 * (8 * Real.pi * g) + 2 * (lpNorm g Y * (Cl * (2 * Q)) ^ 2)) := by
          have e2 : ENNReal.ofReal (2 * (lpNorm g Y * (Cl * (2 * Q)) ^ 2)) =
              2 * ENNReal.ofReal (lpNorm g Y * (Cl * (2 * Q)) ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2 * A ^ 2) (by positivity), e2]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfin
  · -- a separated pole: `ℓ ≤ o(1/γ)` on the core
    obtain ⟨ε₀, hε₀, hrad⟩ := C.rad_eq
    set c := min (min (ε₀ / 2) 1) (δ * cd / (72 * Real.pi))
    have hc : 0 < c := lt_min (lt_min (by positivity) one_pos) (by positivity)
    have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hcε : c ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hcδ : c ≤ δ * cd / (72 * Real.pi) := min_le_right _ _
    have hsep' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        Real.exp (-(c / T.γ n)) ≤ ‖C.x n i - F.X n l‖ := by
      rw [eventually_all]; exact fun i => hsepl i c hc
    have hγc : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * (1 + Real.log 2) ≤ c :=
      (T.γ_lim.mul_const _).eventually (ge_mem_nhds (by simpa using hc))
    have hγ4 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log 4 ≤ ε₀ / 2 :=
      (T.γ_lim.mul_const _).eventually (ge_mem_nhds (by simpa using half_pos hε₀))
    filter_upwards [hsep', hmass, window_log_small F c hc, hγc, hγ4, hpos, hdeep] with
      n hsn hmn hwin hγcn hγ4n hhn hdn
    intro u hu i
    have hγn := T.γ_pos n
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    set g := T.γ n
    set Y := C.Y n i
    have hY0 := C.cell_nonneg n i
    have hYm' := hYm n i
    set Lu := max 0 (Real.log (1 / u))
    have hLu : 0 ≤ Lu := le_max_left _ _
    set L := 1 + Real.log 2 + Lu + c / g
    have hL0 : 0 ≤ L := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
    set d := ‖C.x n i - F.X n l‖
    have hd : Real.exp (-(c / g)) ≤ d := hsn i
    have hd0 : 0 < d := lt_of_lt_of_le (Real.exp_pos _) hd
    have hrad4 : 4 * C.rad n ≤ d := by
      rw [hrad n]
      refine le_trans ?_ hd
      rw [show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : Real.log 4 ≤ ε₀ / 2 / g := by rw [le_div_iff₀ hγn]; linarith
      have : c / g ≤ ε₀ / 2 / g := div_le_div_of_nonneg_right hcε hγn.le
      have : ε₀ / g = ε₀ / 2 / g + ε₀ / 2 / g := by ring
      linarith
    have hlogd : Real.log (1 / d) ≤ c / g := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log (Real.exp_pos _) hd
      rw [Real.log_exp] at this
      linarith
    have hpt : ∀ x, ENNReal.ofReal (Y x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (Y x) := by
      intro x
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hYx : Y x = 0
      · rw [hYx]; simp
      obtain ⟨hxB, -⟩ := C.mem_of_Y_ne_zero hYx
      rw [mem_closedBall, dist_eq_norm] at hxB
      set r := ‖x - F.X n l‖
      have hr : d / 2 ≤ r := by
        have : d ≤ ‖x - C.x n i‖ + r := by
          have := norm_sub_le_norm_sub_add_norm_sub (C.x n i) x (F.X n l)
          rwa [norm_sub_rev (C.x n i) x] at this
        linarith
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
      have hm : max 0 (Real.log (1 / r)) ≤ Real.log 2 + c / g := by
        refine max_le (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity) ?_
        have : Real.log (1 / r) ≤ Real.log (2 / d) :=
          Real.log_le_log (by positivity) (by
            rw [div_le_div_iff₀ hr0 hd0]; linarith)
        rw [show (2 : ℝ) / d = 2 * (1 / d) by ring, Real.log_mul (by norm_num) (by positivity)]
          at this
        linarith
      have hell : ell (u * r) ≤ L := by
        have := ell_mul_le hu0 hr0.le
        simp only [L]; linarith
      have hell0 := (ell_pos (u * r)).le
      have : ell (u * r) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hell0 hell 2
      nlinarith [hY0 x]
    refine (lintegral_mono hpt).trans ?_
    have hYe : Measurable fun a => ENNReal.ofReal (Y a) := ENNReal.measurable_ofReal.comp hYm'
    rw [lintegral_const_mul _ hYe]
    have hμi := hμ n i (hmn i)
    refine le_trans (b := ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (8 * Real.pi * g))
      (by gcongr) ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgL : g * L ≤ 3 * c := by
      have := (hwin u hu).1
      have : g * L = g * (1 + Real.log 2) + g * Lu + c := by
        simp only [L]; field_simp
      linarith
    have hgL0 : 0 ≤ g * L := by positivity
    have hτ : cd / g ≤ Real.log (F.s n l / u) := hdn l u hu
    calc L ^ 2 * (8 * Real.pi * g) = 8 * Real.pi * (g * L) ^ 2 / g := by field_simp
      _ ≤ 8 * Real.pi * (3 * c) ^ 2 / g := by gcongr
      _ = 72 * Real.pi * (c * c) / g := by ring
      _ ≤ 72 * Real.pi * (1 * (δ * cd / (72 * Real.pi))) / g := by gcongr
      _ = δ * (cd / g) := by field_simp
      _ ≤ δ * Real.log (F.s n l / u) := by gcongr

end LTFixedRank
