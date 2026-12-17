import LTFixedRank.Shallow.Setup
import LTFixedRank.Shallow.Blocks.Resolvent.ScalarGNH1

/-!
# The cells are uniformly form-bounded at every component scale

`exists_formV_Y_le_proof`: `∫ Y_i g² ≤ M (‖∇g‖² + A_c⁻² ‖g‖²)` eventually, for all cells, all
components and all `g ∈ H¹`. From `formV_le_scalar_gn` at momentum `1/A_c`:
`‖Y_i‖_p ≤ Cγ` (`Y_lp`), `L₁ ≤ C'/γ` and `A_c ≤ 1/2` (the top of the window is at least `2` and
`u A_c ≤ 1` there), so `‖Y_i‖_p (L₁ A_c^r)^{1/p} ≤ C max(C', 1) γ^{1 - 1/p} ≤ C max(C', 1)`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

private theorem kSq_one_ne_top_yf (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_yf (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have hi_top : kSq (T.V n) i ≠ ⊤ :=
    ne_top_of_le_ne_top (kSq_one_ne_top_yf n) (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem h_pos_le_yf (F : FinalStage T) (n : ℕ) : 0 < F.h n ∧ F.h n ≤ 1 := by
  have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hm : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hfin : kSq (T.V n) j ≠ ⊤ :=
    ne_top_of_le_ne_top (kSq_one_ne_top_yf n) (kSq_antitone _ hj)
  have hkj : 0 < T.k n j := Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)
  have hle := k_anti_yf (T := T) n (by omega) hm
  exact ⟨div_pos hkj (hkj.trans_le hle), div_le_one_of_le₀ hle (hkj.le.trans hle)⟩

/-- Every component radius is at most `1/2` on the window (`u A_c ≤ 1` at `u = 2h⁻¹e^{γ^{-1/2}}`). -/
private theorem eventually_A_le_yf (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, F.components.A n c ≤ 1 / 2 := by
  obtain ⟨κ, hκ, hws⟩ := F.components.window_small
  obtain ⟨c', hc', hdepth⟩ := F.components.depth
  filter_upwards [hws, hdepth] with n hn hdn c
  obtain ⟨hh, hh1⟩ := h_pos_le_yf F n
  have hγ := T.γ_pos n
  set t := T.γ n ^ (-(1 / 2 : ℝ))
  have ht : 0 ≤ t := by positivity
  set u := 2 * (F.h n)⁻¹ * Real.exp t
  have hu2 : 2 ≤ u := by
    have h1 : 1 ≤ (F.h n)⁻¹ := (one_le_inv₀ hh).2 hh1
    have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht
    nlinarith
  have hmem : u ∈ shallowWindow (T.γ n) (F.h n) := by
    refine ⟨?_, le_rfl⟩
    have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : F.h n ^ 2 ≤ 1 := by nlinarith
    have : F.h n ^ 2 * Real.exp (-t) / 2 ≤ 1 / 2 := by
      have := mul_le_mul this e1 (Real.exp_pos _).le zero_le_one
      linarith
    linarith
  have hlog : 0 ≤ Real.log (F.components.sC n c) := by
    have := hdn c
    by_contra hneg
    push Not at hneg
    nlinarith
  have hb := hn c u hmem
  have hexp : Real.exp (-(κ * Real.log (F.components.sC n c))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hA := F.components.A_pos n c
  nlinarith

theorem ShallowCells.exists_formV_Y_le_proof {F : FinalStage T} (C : ShallowCells F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ c : Fin F.components.nc, ∀ g : H1,
      formV (C.Y n i) g g ≤ M * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) := by
  obtain ⟨C0, hY⟩ := C.Y_lp
  obtain ⟨C1, hC1, hL1⟩ := L1_upper
  refine ⟨max C0 0 * max C1 1, by positivity, ?_⟩
  filter_upwards [hY, eventually_A_le_yf F, T.γ_lim (Iic_mem_nhds one_pos)] with n hYn hAn hγ1 i c g
  have hγ := T.γ_pos n
  have hp := Exps.p_pos hγ
  set γ := T.γ n
  set A := F.components.A n c
  have hA0 : 0 < A := F.components.A_pos n c
  have hA1 : A ≤ 1 := (hAn c).trans (by norm_num)
  have hYm : MemLp (C.Y n i) (ENNReal.ofReal (Exps.p γ)) :=
    memLp_iff.2 (lt_of_le_of_lt (hYn i) ENNReal.ofReal_lt_top)
  have hform := formV_le_scalar_gn hγ (C.Y_meas n i) hYm hA0 g
  have hX : 0 ≤ ‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2 := by positivity
  refine hform.trans (mul_le_mul_of_nonneg_right ?_ hX)
  -- the constant
  have hE : (eLpNorm (C.Y n i) (ENNReal.ofReal (Exps.p γ)) volume).toReal ≤ max C0 0 * γ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((hYn i).trans (ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left C0 0])))
  have hL : L1 γ ≤ C1 / γ := hL1 γ hγ hγ1
  have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hr : 0 ≤ Exps.r γ := by unfold Exps.r; positivity
  have hAr : A ^ Exps.r γ ≤ 1 := Real.rpow_le_one hA0.le hA1 hr
  have hip : 0 < 1 / Exps.p γ := by positivity
  have hip1 : 1 / Exps.p γ ≤ 1 := by
    rw [div_le_one hp]; unfold Exps.p; linarith
  have hLA : (L1 γ * A ^ Exps.r γ) ^ (1 / Exps.p γ) ≤ (max C1 1 / γ) ^ (1 / Exps.p γ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hip.le
    calc L1 γ * A ^ Exps.r γ ≤ L1 γ * 1 := mul_le_mul_of_nonneg_left hAr hL0
      _ ≤ C1 / γ := by rw [mul_one]; exact hL
      _ ≤ max C1 1 / γ := div_le_div_of_nonneg_right (le_max_left _ _) hγ.le
  have hsplit : (max C1 1 / γ) ^ (1 / Exps.p γ) =
      max C1 1 ^ (1 / Exps.p γ) * γ ^ (-(1 / Exps.p γ)) := by
    rw [Real.div_rpow (by positivity) hγ.le, Real.rpow_neg hγ.le, div_eq_mul_inv]
  have hC1p : max C1 1 ^ (1 / Exps.p γ) ≤ max C1 1 := by
    calc max C1 1 ^ (1 / Exps.p γ) ≤ max C1 1 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hip1
      _ = max C1 1 := Real.rpow_one _
  have hip1' : 1 / Exps.p γ < 1 := by
    rw [div_lt_one hp]; unfold Exps.p; linarith
  have hγp : γ * γ ^ (-(1 / Exps.p γ)) ≤ 1 := by
    rw [← Real.rpow_one_add' hγ.le (ne_of_gt (by linarith))]
    refine Real.rpow_le_one hγ.le hγ1 ?_
    linarith
  unfold gnFormConst
  calc (eLpNorm (C.Y n i) (ENNReal.ofReal (Exps.p γ)) volume).toReal *
        (L1 γ * A ^ Exps.r γ) ^ (1 / Exps.p γ)
      ≤ (max C0 0 * γ) * (max C1 1 ^ (1 / Exps.p γ) * γ ^ (-(1 / Exps.p γ))) :=
        mul_le_mul hE (hsplit ▸ hLA) (by positivity) (by positivity)
    _ = max C0 0 * max C1 1 ^ (1 / Exps.p γ) * (γ * γ ^ (-(1 / Exps.p γ))) := by ring
    _ ≤ max C0 0 * max C1 1 * 1 := by
        gcongr
    _ = max C0 0 * max C1 1 := mul_one _

end LTFixedRank
