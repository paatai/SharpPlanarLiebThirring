import LTFixedRank.Shallow.Blocks.Resolvent.ShellForms
import LTFixedRank.Shallow.Blocks.Resolvent.ShellForms.WShell
import LTFixedRank.Shallow.Blocks.Defs

/-!
# The full background near the shell of a component (D3)

`𝒲 = W + Z₀` with `Z₀ = U - Σ Y_i ≤ e^{-b/γ}` (`residual_ae`) and `A_c ≤ 1/2` on the window
(`u A_c ≤ 1` with `u ≥ 2` at the top of the window), so `A_c² ‖Z₀‖_∞ ≤ 1/8`; with
`eventually_formV_W_shell` (constant `1/4`) the form bound of `𝒲` on the shell has constant `3/8`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

open WShell

namespace DiscShell

/-- The component radii are at most `1/2`: `u₀ A_c ≤ 1` at the top `u₀ ≥ 2` of the window. -/
theorem eventually_A_le_half (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c : Fin F.components.nc, F.components.A n c ≤ 1 / 2 := by
  set Cm := F.components
  obtain ⟨κ, hκ, hwin⟩ := Cm.window_small
  obtain ⟨cdp, hcdp, hdepth⟩ := Cm.depth
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  filter_upwards [hwin, hpos, hdepth] with n hwn hhn hdn
  intro c
  have hγ := T.γ_pos n
  have hA := Cm.A_pos n c
  set t := T.γ n ^ (-(1 / 2 : ℝ))
  set u₀ := 2 * (F.h n)⁻¹ * Real.exp t
  have hh1 := h_le_one F n
  have h2 : 2 ≤ u₀ := by
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
    have : 1 ≤ Real.exp t := Real.one_le_exp (Real.rpow_nonneg hγ.le _)
    have : 1 ≤ (F.h n)⁻¹ * Real.exp t := by nlinarith
    simp only [u₀]; linarith
  have hu₀ : u₀ ∈ shallowWindow (T.γ n) (F.h n) := by
    refine ⟨?_, le_rfl⟩
    have : F.h n ^ 2 ≤ 1 := by nlinarith
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ t := Real.rpow_nonneg hγ.le _
      linarith)
    have : F.h n ^ 2 * Real.exp (-t) ≤ 1 := by
      calc F.h n ^ 2 * Real.exp (-t) ≤ 1 * 1 := by gcongr
        _ = 1 := by ring
    linarith
  have huA : u₀ * Cm.A n c ≤ 1 := by
    refine (hwn c u₀ hu₀).trans ?_
    refine Real.exp_le_one_iff.2 ?_
    have hd := hdn c
    have : 0 ≤ Real.log (Cm.sC n c) := by
      by_contra hneg
      push Not at hneg
      have : T.γ n * Real.log (Cm.sC n c) < 0 := mul_neg_of_pos_of_neg hγ hneg
      linarith
    nlinarith
  nlinarith

theorem U_nonneg (n : ℕ) (y : Plane) : 0 ≤ F.U n y := by
    show 0 ≤ F.U₀ n y - F.Z n y
    unfold FinalStage.U₀ FinalStage.Z
    by_cases hy : y ∈ F.Ω n
    · simp only [Set.indicator_of_mem hy]
      linarith [min_le_left (F.V' n y) ((2 * F.Df n y) ^ (1 / T.γ n))]
    · simp only [Set.indicator_of_notMem hy, sub_self, le_refl]

theorem Y_nonneg (C : ShallowCells F) (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ C.Y n i x := by
  rw [C.Y_eq n i]; exact Set.indicator_nonneg (fun y _ => U_nonneg n y) x

theorem sum_Y_le_U (C : ShallowCells F) (n : ℕ) (x : Plane) : ∑ i, C.Y n i x ≤ F.U n x := by
  have hU0 : ∀ y, 0 ≤ F.U n y := U_nonneg n
  have hYle : ∀ i, C.Y n i x ≤ F.U n x := fun i => by
    rw [C.Y_eq n i]; exact Set.indicator_le_self' (fun y _ => hU0 y) x
  by_cases hx : ∃ i, x ∈ closedBall (C.x n i) (2 * C.rad n)
  · obtain ⟨i₀, hi₀⟩ := hx
    rw [Finset.sum_eq_single i₀]
    · exact hYle i₀
    · intro i _ hi
      rw [C.Y_eq n i]
      refine Set.indicator_of_notMem
        (fun h : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n => ?_) _
      exact Set.disjoint_left.1 (C.disjoint n hi) h.1 hi₀
    · simp
  · push Not at hx
    refine (Finset.sum_eq_zero fun i _ => ?_).le.trans (hU0 x)
    rw [C.Y_eq n i]
    exact Set.indicator_of_notMem
      (fun h : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n => hx i h.1) _

theorem bg_facts (C : ShallowCells F) (n : ℕ) :
    Measurable (C.bg n) ∧ MemLp (C.bg n) (ENNReal.ofReal (1 + T.γ n)) ∧ (∀ x, 0 ≤ C.bg n x) ∧
      Measurable (F.U n - ∑ i, C.Y n i) ∧ ∀ x, 0 ≤ (F.U n - ∑ i, C.Y n i) x := by
  have hUm : Measurable (F.U n) :=
    ((V'_measurable F n).indicator (F.Ω_meas n)).sub (Z_measurable F n)
  have hsum : (∑ i, C.Y n i) = fun a => ∑ i, C.Y n i a := by ext; simp
  have hZ₀m : Measurable (F.U n - ∑ i, C.Y n i) := by
    rw [hsum]; exact hUm.sub (Finset.measurable_sum Finset.univ fun i _ => C.Y_meas n i)
  have hZ₀0 : ∀ x, 0 ≤ (F.U n - ∑ i, C.Y n i) x := fun x => by
    simp only [Pi.sub_apply, Finset.sum_apply]; linarith [sum_Y_le_U C n x]
  have hbgm : Measurable (C.bg n) := (W_measurable F n).add hZ₀m
  have hbg0 : ∀ x, 0 ≤ C.bg n x := fun x => add_nonneg (W_nonneg F n x) (hZ₀0 x)
  have hYsum0 : ∀ x, 0 ≤ ∑ i, C.Y n i x := fun x =>
    Finset.sum_nonneg fun i _ => Y_nonneg C n i x
  have hbgle : ∀ x, C.bg n x ≤ F.V' n x := by
    intro x
    show F.W₀ n x + F.Z n x + (F.U₀ n x - F.Z n x - (∑ i, C.Y n i) x) ≤ F.V' n x
    rw [Finset.sum_apply]
    have hYs := hYsum0 x
    unfold FinalStage.W₀ FinalStage.U₀
    by_cases hx : x ∈ F.Ω n
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
      linarith
    · simp only [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx]
      linarith
  have hbgp : MemLp (C.bg n) (ENNReal.ofReal (1 + T.γ n)) :=
    (V'_memLp F n).of_le hbgm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hbg0 x),
        abs_of_nonneg (V'_nonneg F n x)]
      exact hbgle x)
  exact ⟨hbgm, hbgp, hbg0, hZ₀m, hZ₀0⟩

/-- `∫⁻ V g² = formV V g g` for a nonnegative measurable `Lᵖ` potential. -/
theorem lintegral_eq_formV {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) (hV0 : ∀ x, 0 ≤ V x) (g : H1) :
    ∫⁻ x, ENNReal.ofReal (V x * toL2 g x ^ 2) = ENNReal.ofReal (formV V g g) := by
  obtain ⟨C, -, hC⟩ := exists_lintegral_absV_le hγ hVm hV
  have hfin : ∫⁻ x, ENNReal.ofReal (V x * toL2 g x ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) (hC g))
    refine lintegral_congr fun x => ?_
    rw [abs_of_nonneg (hV0 x), ENNReal.ofReal_mul (hV0 x)]
  rw [formV_apply (formBounded_of_memLp hγ hVm hV)]
  have e : (fun x => V x * toL2 g x * toL2 g x) = fun x => V x * toL2 g x ^ 2 := by
    funext x; ring
  have hm : AEStronglyMeasurable (fun x => V x * toL2 g x ^ 2) volume :=
    (hVm.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable _).pow 2)
  rw [e, integral_eq_lintegral_of_nonneg_ae (f := fun x => V x * toL2 g x ^ 2)
    (Eventually.of_forall fun x => by have := hV0 x; positivity) hm, ENNReal.ofReal_toReal hfin]

end DiscShell

open DiscShell

/-- **(D3)** The full background is form-small on the shell, with constant `3/8`. -/
theorem ShallowCells.eventually_bg_shell_proof (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c : Fin F.components.nc, ∀ g : H1,
      (∀ᵐ x ∂volume, (x ∈ ball (F.components.centre n c) (F.components.A n c / 2) ∨
        x ∉ ball (F.components.centre n c) (4 * F.components.A n c)) → toL2 g x = 0) →
      formV (C.bg n) g g ≤
        3 / 8 * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) := by
  obtain ⟨b, b', hb, hb', hres⟩ := C.residual_ae
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(b / T.γ n)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n => Real.exp (-(b / T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
      have hinv : Tendsto (fun n => (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
        tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.2 ⟨T.γ_lim, Eventually.of_forall fun n => T.γ_pos n⟩)
      have h1 : Tendsto (fun n => b / T.γ n) (𝔘 : Filter ℕ) atTop := by
        simp_rw [div_eq_mul_inv]; exact hinv.const_mul_atTop hb
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    exact hlim.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [F.eventually_formV_W_shell, hres, hsmall, eventually_A_le_half F] with
    n hWn hresn hsn hAn
  intro c g hg
  have hγ := T.γ_pos n
  set A := F.components.A n c
  have hA := F.components.A_pos n c
  obtain ⟨hbgm, hbgp, hbg0, hZ₀m, hZ₀0⟩ := bg_facts C n
  set G := ‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2
  have hG0 : 0 ≤ G := by positivity
  set e := Real.exp (-(b / T.γ n))
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hAe : A ^ 2 * e ≤ 1 / 8 := by
    have h1 : A ^ 2 ≤ 1 / 4 := by have := hAn c; nlinarith
    nlinarith
  -- `∫⁻ W g² ≤ (1/4) G`
  have hW := hWn c g hg
  have hWl : ∫⁻ x, ENNReal.ofReal (F.W n x * toL2 g x ^ 2) ≤ ENNReal.ofReal (1 / 4 * G) := by
    rw [lintegral_eq_formV hγ (W_measurable F n) (W_memLp F n) (W_nonneg F n)]
    exact ENNReal.ofReal_le_ofReal hW
  -- `∫⁻ Z₀ g² ≤ e ‖g‖²`
  have hint2 : Integrable fun x => (toL2 g : Plane → ℝ) x ^ 2 :=
    (L2.integrable_inner (toL2 g) (toL2 g)).congr (Filter.Eventually.of_forall fun x => by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  have hZl : ∫⁻ x, ENNReal.ofReal ((F.U n - ∑ i, C.Y n i) x * toL2 g x ^ 2) ≤
      ENNReal.ofReal (1 / 8 * (‖toL2 g‖ ^ 2 / A ^ 2)) := by
    calc ∫⁻ x, ENNReal.ofReal ((F.U n - ∑ i, C.Y n i) x * toL2 g x ^ 2)
        ≤ ∫⁻ x, ENNReal.ofReal (e * toL2 g x ^ 2) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hresn.1] with x hx
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          simpa [Finset.sum_apply] using hx
      _ = ENNReal.ofReal (e * ‖toL2 g‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint2.const_mul _)
            (Eventually.of_forall fun x => by positivity), integral_const_mul, norm_sq_L2']
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : e * ‖toL2 g‖ ^ 2 = A ^ 2 * e * (‖toL2 g‖ ^ 2 / A ^ 2) := by
            rw [show A ^ 2 * e * (‖toL2 g‖ ^ 2 / A ^ 2) = e * ‖toL2 g‖ ^ 2 * (A ^ 2 / A ^ 2) by
              ring, div_self (by positivity), mul_one]
          rw [this]
          exact mul_le_mul_of_nonneg_right hAe (by positivity)
  have hsplit : ∀ x, ENNReal.ofReal (C.bg n x * toL2 g x ^ 2) ≤
      ENNReal.ofReal (F.W n x * toL2 g x ^ 2) +
        ENNReal.ofReal ((F.U n - ∑ i, C.Y n i) x * toL2 g x ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_add (by have := W_nonneg F n x; positivity)
      (by have := hZ₀0 x; positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    show (F.W n x + (F.U n - ∑ i, C.Y n i) x) * toL2 g x ^ 2 = _
    ring
  have hWm : Measurable fun x => ENNReal.ofReal (F.W n x * toL2 g x ^ 2) :=
    ((W_measurable F n).mul (((Lp.stronglyMeasurable (toL2 g)).measurable).pow_const 2)).ennreal_ofReal
  have htot : ∫⁻ x, ENNReal.ofReal (C.bg n x * toL2 g x ^ 2) ≤ ENNReal.ofReal (3 / 8 * G) := by
    refine (lintegral_mono hsplit).trans ?_
    rw [lintegral_add_left hWm]
    refine (add_le_add hWl hZl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ‖toL2 g‖ ^ 2 / A ^ 2 ≤ G := by
      simp only [G]; have := sq_nonneg ‖grad g‖; linarith
    linarith
  exact formV_le_of_lintegral_le hγ hbgm hbgp hbg0 g (by positivity) htot

end LTFixedRank
