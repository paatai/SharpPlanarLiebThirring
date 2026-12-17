import LTFixedRank.Shallow.Blocks.Resolvent.DeepSubspace
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Scalar.RankOne
import LTFixedRank.Selection.Cells.Rescale
import LTFixedRank.Shallow.Blocks.Window
import LTFixedRank.Shallow.Blocks.Resolvent.ScalarGNH1

/-!
# The absorbed background is form-small on the shell around a component (H3)

Paper, Section 5.4. For `g` vanishing on `B(X_c, A_c/2)` and outside `B(X_c, 4A_c)`:

* inside `B(X_c, 4A_c)` the compact background is the component potential (disc separation and
  `cut_sub`), and on the shell it is the outer part `Y_out = 𝟙_{|x - X_c| ≥ A_c/2} W_c`;
* `(wf)`: `‖Yt_out‖_p = o(γ)` in disc units, and the `H¹` form of `(scalar)` at momentum `1/A_c`
  with `L₁ ≤ C/γ` gives `∫ Y_out g² ≤ L₁^{1/p} ‖Yt_out‖_p (‖∇g‖² + A_c⁻² ‖g‖²) = o(1)(…)`;
* `Z ≤ M` with `A_c² M ≤ u⁻² M = o(1)` (absorbed screen, `u A_c ≤ 1` on the window).

The `H¹` form of `(scalar)` is `lintegral_absV_sq_le_scalar_gn` (`ScalarGNH1.lean`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace WShell

variable (F : FinalStage T)

theorem V'_measurable (n : ℕ) : Measurable (F.V' n) := by
  have hV := (T.opt n).admissible.1
  rw [F.V'_eq n]
  unfold rescale
  exact measurable_const.mul (hV.comp (measurable_const_add 0 |>.comp (measurable_const_smul _)))

theorem V'_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq n]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

theorem V'_memLp (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hV := (T.opt n).admissible
  have hs : 0 ≤ T.k n (F.m + 1) := Real.sqrt_nonneg _
  rcases hs.lt_or_eq with hs | hs
  · have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
      rw [F.V'_eq n]; funext x; simp [rescale, dilate]
    rw [e]
    exact (admissible_dilate (inv_pos.2 hs) (T.γ_pos n) hV).2.2.1
  · have e : F.V' n = 0 := by
      rw [F.V'_eq n]; funext x; simp [rescale, ← hs]
    rw [e]; exact MemLp.zero

theorem field_measurable (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) := by
  unfold FinalStage.field elField
  have h := (Lp.stronglyMeasurable (toL2 ((T.el n).e i))).measurable
  exact measurable_const.mul (measurable_const.mul (h.comp (measurable_const_smul _)))

theorem Df_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Df n x := by
  unfold FinalStage.Df
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem Df_measurable (n : ℕ) : Measurable (F.Df n) := by
  unfold FinalStage.Df
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (field_measurable F n i).pow_const 2
  · exact measurable_const

theorem Z_measurable (n : ℕ) : Measurable (F.Z n) := by
  unfold FinalStage.Z
  refine Measurable.indicator ?_ (F.Ω_meas n)
  exact (V'_measurable F n).min ((measurable_const.mul (Df_measurable F n)).pow_const _)

theorem Z_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Z n x := by
  unfold FinalStage.Z
  refine Set.indicator_nonneg (fun y _ => le_min (V'_nonneg F n y) ?_) x
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (Df_nonneg F n y)) _

theorem W_le_V' (n : ℕ) (x : Plane) : F.W n x ≤ F.V' n x := by
  show F.W₀ n x + F.Z n x ≤ F.V' n x
  unfold FinalStage.W₀ FinalStage.Z
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx),
      zero_add]
    exact min_le_left _ _
  · simp only [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx, add_zero,
      le_refl]

theorem W_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.W n x :=
  add_nonneg (Set.indicator_nonneg (fun y _ => V'_nonneg F n y) x) (Z_nonneg F n x)

theorem W_measurable (n : ℕ) : Measurable (F.W n) :=
  ((V'_measurable F n).indicator (F.Ω_meas n).compl).add (Z_measurable F n)

theorem W_memLp (n : ℕ) : MemLp (F.W n) (ENNReal.ofReal (1 + T.γ n)) :=
  (V'_memLp F n).of_le (W_measurable F n).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg F n x),
        abs_of_nonneg (V'_nonneg F n x)]
      exact W_le_V' F n x)

theorem h_le_one (n : ℕ) : F.h n ≤ 1 := by
  have hm : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have h1 : kSq (T.V n) 1 ≠ ⊤ := by
    intro h
    have := T.normalized n
    simp [OptSeq.V] at h
    simp [momentum, h] at this
  have hfin : kSq (T.V n) (F.m + 1) ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ (by omega))
  have hk : T.k n j ≤ T.k n (F.m + 1) :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (kSq_antitone _ hm))
  rcases (show 0 ≤ T.k n (F.m + 1) from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · simp [FinalStage.h, ← h0]
  · exact div_le_one_of_le₀ hk h0.le

/-- `∫ V f² = (∫⁻ V f²).toReal` bounds `formV` for a nonnegative `Lᵖ` potential. -/
theorem formV_le_of_lintegral_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) (hV0 : ∀ x, 0 ≤ V x) (g : H1) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (V x * toL2 g x ^ 2) ≤ ENNReal.ofReal B) :
    formV V g g ≤ B := by
  rw [formV_apply (formBounded_of_memLp hγ hVm hV)]
  have e : (fun x => V x * toL2 g x * toL2 g x) = fun x => V x * toL2 g x ^ 2 := by
    funext x; ring
  have hm : AEStronglyMeasurable (fun x => V x * toL2 g x ^ 2) volume :=
    (hVm.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable _).pow 2)
  rw [e, integral_eq_lintegral_of_nonneg_ae (f := fun x => V x * toL2 g x ^ 2)
    (Eventually.of_forall fun x => by have := hV0 x; positivity) hm]
  exact ENNReal.toReal_le_of_le_ofReal hB h

theorem norm_sq_L2' (h : L2) : ‖h‖ ^ 2 = ∫ x, (h : Plane → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem eLpNorm_toReal_eq_lpNorm {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hYm : Measurable Y)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hY0 : ∀ x, 0 ≤ Y x) :
    (eLpNorm Y (ENNReal.ofReal (Exps.p γ)) volume).toReal = lpNorm γ Y := by
  have hp : 0 < Exps.p γ := Exps.p_pos hγ
  have hpne : ENNReal.ofReal (Exps.p γ) ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
    hYm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hZint : Integrable (fun y => Y y ^ Exps.p γ) := by
    have := hYp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hY0 y), Exps.p,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)]
  have h1 : ∫⁻ y, ‖Y y‖ₑ ^ Exps.p γ = ENNReal.ofReal (∫ y, Y y ^ Exps.p γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZint
      (Eventually.of_forall fun y => Real.rpow_nonneg (hY0 y) _)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_of_nonneg (hY0 y), ENNReal.ofReal_rpow_of_nonneg (hY0 y) hp.le]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _)
    (by positivity), ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _) _)]
  simp [lpNorm, potInt]

end WShell

open WShell

set_option maxHeartbeats 1600000 in
/-- **(H3)** The absorbed background is form-small on the shell. -/
theorem FinalStage.eventually_formV_W_shell_proof (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c : Fin F.components.nc, ∀ g : H1,
      (∀ᵐ x ∂volume, (x ∈ ball (F.components.centre n c) (F.components.A n c / 2) ∨
        x ∉ ball (F.components.centre n c) (4 * F.components.A n c)) → toL2 g x = 0) →
      formV (F.W n) g g ≤
        1 / 4 * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) := by
  set Cm := F.components
  obtain ⟨c0, hc0, hZ⟩ := (ShallowCells.absorbed_screen_ae F).1
  obtain ⟨κ, hκ, hwin⟩ := Cm.window_small
  obtain ⟨cdp, hcdp, hdepth⟩ := Cm.depth
  obtain ⟨cL, CL, hcL, hCL, hL1⟩ := L1_bounds
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  set δ := 1 / (8 * (1 + CL))
  have hδ : 0 < δ := by positivity
  have hwf : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, lpNorm (T.γ n) ({ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
      (rescale (Cm.A n c)⁻¹ (Cm.centre n c) (Cm.compPot n c))) ≤ δ * T.γ n := by
    rw [eventually_all]
    intro c
    filter_upwards [(isO1_iff.1 (Cm.wf c)) δ hδ] with n hn
    have hγ := T.γ_pos n
    have h := (abs_lt.1 hn).2
    rw [div_lt_iff₀ hγ] at h
    exact h.le
  have hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c', c ≠ c' →
      5 * max (Cm.A n c) (Cm.A n c') ≤ ‖Cm.centre n c - Cm.centre n c'‖ := by
    have h : ∀ c c' : Fin Cm.nc, ∀ᶠ n in (𝔘 : Filter ℕ), c ≠ c' →
        5 * max (Cm.A n c) (Cm.A n c') ≤ ‖Cm.centre n c - Cm.centre n c'‖ := by
      intro c c'
      by_cases hcc : c = c'
      · exact Eventually.of_forall fun _ h => absurd hcc h
      filter_upwards [(Cm.sep c c' hcc).eventually_ge_atTop 5] with n hn _
      have hmax : 0 < max (Cm.A n c) (Cm.A n c') := lt_max_of_lt_left (Cm.A_pos n c)
      rwa [le_div_iff₀ hmax] at hn
    rw [eventually_all]; intro c; rw [eventually_all]; exact h c
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim.eventually (ge_mem_nhds one_pos)
  have hγc : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ c0 / 2 :=
    T.γ_lim.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hZ, hwin, hwf, hsep, hγ1, hγc, hpos, hdepth] with n hZn hwn hwfn hsepn hγ1n hγcn hhn hdn
  intro c g hg
  have hγ := T.γ_pos n
  set X := Cm.centre n c
  set A := Cm.A n c
  have hA := Cm.A_pos n c
  -- the absorbed part: `Z ≤ M` with `A² M ≤ 1/8`
  set t := T.γ n ^ (-(1 / 2 : ℝ))
  set u₀ := 2 * (F.h n)⁻¹ * Real.exp t
  have hh1 := h_le_one F n
  have hu₀ : u₀ ∈ shallowWindow (T.γ n) (F.h n) := by
    refine ⟨?_, le_rfl⟩
    have h1 : F.h n ^ 2 * Real.exp (-t) / 2 ≤ 1 / 2 := by
      have : F.h n ^ 2 ≤ 1 := by nlinarith
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ t := Real.rpow_nonneg hγ.le _
        linarith)
      have : F.h n ^ 2 * Real.exp (-t) ≤ 1 := by
        calc F.h n ^ 2 * Real.exp (-t) ≤ 1 * 1 := by gcongr
          _ = 1 := by ring
      linarith
    have h2 : 2 ≤ u₀ := by
      have : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
      have : 1 ≤ Real.exp t := Real.one_le_exp (Real.rpow_nonneg hγ.le _)
      have : 1 ≤ (F.h n)⁻¹ * Real.exp t := by nlinarith
      simp only [u₀]; linarith
    linarith
  have hu₀0 : 0 < u₀ := lt_of_lt_of_le (by norm_num) (show (2 : ℝ) ≤ u₀ by
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
    have : 1 ≤ Real.exp t := Real.one_le_exp (Real.rpow_nonneg hγ.le _)
    have : 1 ≤ (F.h n)⁻¹ * Real.exp t := by nlinarith
    simp only [u₀]; linarith)
  obtain ⟨M, hZM, hMint⟩ := hZn u₀ hu₀
  have huA : u₀ * A ≤ 1 := by
    refine (hwn c u₀ hu₀).trans ?_
    refine Real.exp_le_one_iff.2 ?_
    have hd := hdn c
    have : 0 ≤ Real.log (Cm.sC n c) := by
      by_contra hneg
      push_neg at hneg
      have : T.γ n * Real.log (Cm.sC n c) < 0 := mul_neg_of_pos_of_neg hγ hneg
      linarith
    nlinarith
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hAM : A ^ 2 * M' ≤ 1 / 8 := by
    have hA2 : A ^ 2 ≤ (u₀ ^ 2)⁻¹ := by
      have h1 : (u₀ * A) ^ 2 ≤ 1 := by
        calc (u₀ * A) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) huA 2
          _ = 1 := one_pow 2
      calc A ^ 2 = (u₀ * A) ^ 2 * (u₀ ^ 2)⁻¹ := by field_simp
        _ ≤ 1 * (u₀ ^ 2)⁻¹ := by gcongr
        _ = _ := one_mul _
    have hMe : (u₀ ^ 2)⁻¹ * M ≤ Real.exp (-Real.exp (c0 / T.γ n)) := by
      have := le_trans le_add_self hMint
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 this
    have hexp : Real.exp (-Real.exp (c0 / T.γ n)) ≤ 1 / 8 := by
      have h2 : 2 ≤ c0 / T.γ n := by rw [le_div_iff₀ hγ]; linarith
      have h3 : 3 ≤ Real.exp (c0 / T.γ n) := by
        have := Real.add_one_le_exp (c0 / T.γ n); linarith
      have h8 : 8 ≤ Real.exp 3 := by
        have he := Real.exp_one_gt_d9
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have h27 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3
        norm_num at h27
        linarith
      calc Real.exp (-Real.exp (c0 / T.γ n)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
        _ ≤ 1 / 8 := by rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]; linarith
    rcases le_total M 0 with hM0 | hM0
    · rw [show M' = 0 from max_eq_right hM0, mul_zero]; norm_num
    · rw [show M' = M from max_eq_left hM0]
      calc A ^ 2 * M ≤ (u₀ ^ 2)⁻¹ * M := by gcongr
        _ ≤ _ := hMe
        _ ≤ 1 / 8 := hexp
  -- the outer part of the component
  obtain ⟨hPm, hPp, hP0⟩ := Cm.compPot_measurable_memLp n c
  set Yout : Plane → ℝ := {x | A / 2 ≤ ‖x - X‖}.indicator (Cm.compPot n c)
  have hSm : MeasurableSet {x : Plane | A / 2 ≤ ‖x - X‖} :=
    measurableSet_le measurable_const (measurable_id.sub_const X).norm
  have hYm : Measurable Yout := hPm.indicator hSm
  have hYp : MemLp Yout (ENNReal.ofReal (1 + T.γ n)) := hPp.indicator hSm.nullMeasurableSet
  have hY0 : ∀ x, 0 ≤ Yout x := fun x => Set.indicator_nonneg (fun y _ => hP0 y) x
  -- scaling: `‖Y_out‖_p (L₁ A^r)^{1/p} = L₁^{1/p} ‖Yt_out‖_p`
  set Yt := {ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator (rescale A⁻¹ X (Cm.compPot n c))
  have hYt : Yt = rescale A⁻¹ X Yout := by
    funext ξ
    have hn : ‖X + A • ξ - X‖ = A * ‖ξ‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hA]
    by_cases h : 1 / 2 ≤ ‖ξ‖
    · have hmem1 : ξ ∈ {ξ : Plane | 1 / 2 ≤ ‖ξ‖} := h
      have hmem2 : X + A • ξ ∈ {x : Plane | A / 2 ≤ ‖x - X‖} := by
        show A / 2 ≤ ‖X + A • ξ - X‖; rw [hn]; nlinarith
      simp only [Yt, Yout, rescale, inv_inv, Set.indicator_of_mem hmem1,
        Set.indicator_of_mem hmem2]
    · have hmem1 : ξ ∉ {ξ : Plane | 1 / 2 ≤ ‖ξ‖} := h
      have hmem2 : X + A • ξ ∉ {x : Plane | A / 2 ≤ ‖x - X‖} := by
        show ¬ A / 2 ≤ ‖X + A • ξ - X‖
        rw [hn]; intro h'; apply h
        by_contra h''; push_neg at h''; nlinarith
      simp only [Yt, Yout, rescale, inv_inv, Set.indicator_of_notMem hmem1,
        Set.indicator_of_notMem hmem2, mul_zero]
  have hpI := Cells.potInt_rescale (γ := T.γ n) (inv_pos.2 hA) X hY0
  have hp : 0 < Exps.p (T.γ n) := Exps.p_pos hγ
  have hlpYt : lpNorm (T.γ n) Yt = (A ^ Exps.r (T.γ n)) ^ (1 / Exps.p (T.γ n)) *
      lpNorm (T.γ n) Yout := by
    have hA' : (A⁻¹) ^ (-Exps.r (T.γ n)) = A ^ Exps.r (T.γ n) := by
      rw [Real.inv_rpow hA.le, Real.rpow_neg hA.le, inv_inv]
    rw [hYt, lpNorm, hpI, hA', lpNorm,
      Real.mul_rpow (by positivity) (by
        simp only [potInt, setIntegral_univ]
        exact integral_nonneg fun x => Real.rpow_nonneg (hY0 x) _)]
  have hL1n := hL1 (T.γ n) hγ hγ1n
  have hL0 : 0 ≤ L1 (T.γ n) := le_trans (by positivity) hL1n.1
  have hL1p : L1 (T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ (1 + CL) / T.γ n := by
    have hle : L1 (T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ max 1 (L1 (T.γ n)) := by
      have hp1 : 1 / Exps.p (T.γ n) ≤ 1 := by
        rw [div_le_one hp]; simp [Exps.p]; linarith
      rcases le_total (L1 (T.γ n)) 1 with h | h
      · exact (Real.rpow_le_one hL0 h (by positivity)).trans (le_max_left _ _)
      · calc L1 (T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ L1 (T.γ n) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h hp1
          _ = L1 (T.γ n) := Real.rpow_one _
          _ ≤ _ := le_max_right _ _
    refine hle.trans (max_le ?_ ?_)
    · rw [le_div_iff₀ hγ]; nlinarith
    · calc L1 (T.γ n) ≤ CL / T.γ n := hL1n.2
        _ ≤ (1 + CL) / T.γ n := by gcongr; linarith
  have hYt0 : ∀ x, 0 ≤ Yt x := by
    intro x
    refine Set.indicator_nonneg (fun y _ => ?_) x
    simp only [rescale]; exact mul_nonneg (sq_nonneg _) (hP0 _)
  have hlp0 : 0 ≤ lpNorm (T.γ n) Yt := by
    refine Real.rpow_nonneg ?_ _
    simp only [potInt, setIntegral_univ]
    exact integral_nonneg fun x => Real.rpow_nonneg (hYt0 x) _
  have hfac : gnFormConst (T.γ n) Yout A ≤ 1 / 8 := by
    have e : gnFormConst (T.γ n) Yout A = L1 (T.γ n) ^ (1 / Exps.p (T.γ n)) * lpNorm (T.γ n) Yt := by
      rw [gnFormConst, eLpNorm_toReal_eq_lpNorm hγ hYm hYp hY0, hlpYt,
        Real.mul_rpow hL0 (Real.rpow_nonneg hA.le _)]
      ring
    rw [e]
    calc L1 (T.γ n) ^ (1 / Exps.p (T.γ n)) * lpNorm (T.γ n) Yt
        ≤ (1 + CL) / T.γ n * (δ * T.γ n) := by
          gcongr
          exact hwfn c
      _ = 1 / 8 := by simp only [δ]; field_simp
  -- the bound on `∫⁻ Y_out g²`
  have hYg := lintegral_absV_sq_le_scalar_gn hγ hYm hYp hA g
  set Gn := ‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2
  have hGn0 : 0 ≤ Gn := by positivity
  have hYg' : ∫⁻ x, ENNReal.ofReal (Yout x * toL2 g x ^ 2) ≤ ENNReal.ofReal (1 / 8 * Gn) := by
    have e : ∫⁻ x, ENNReal.ofReal (Yout x * toL2 g x ^ 2) =
        ∫⁻ x, ENNReal.ofReal |Yout x| * ENNReal.ofReal (toL2 g x ^ 2) :=
      lintegral_congr fun x => by rw [abs_of_nonneg (hY0 x), ENNReal.ofReal_mul (hY0 x)]
    rw [e]
    refine hYg.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hfac hGn0
  -- pointwise comparison on the shell
  have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (F.W n x * toL2 g x ^ 2) ≤
      ENNReal.ofReal (Yout x * toL2 g x ^ 2) + ENNReal.ofReal (M' * toL2 g x ^ 2) := by
    filter_upwards [hg, hZM] with x hgx hZx
    rw [← ENNReal.ofReal_add (by have := hY0 x; positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x ∈ ball X (A / 2) ∨ x ∉ ball X (4 * A)
    · rw [hgx hx]; simp
    push_neg at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_ball, dist_eq_norm, not_lt] at hx1
    rw [mem_ball, dist_eq_norm] at hx2
    have hW₀ : F.W₀ n x ≤ Yout x := by
      by_cases hxΩ : x ∈ (F.Ω n)ᶜ
      · obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 (Cm.cut_sub n hxΩ)
        rw [mem_closedBall, dist_eq_norm] at hc'
        have hcc : c' = c := by
          by_contra hne
          have h5 := hsepn c c' (Ne.symm hne)
          have h6 : ‖Cm.centre n c - Cm.centre n c'‖ ≤ ‖x - X‖ + ‖x - Cm.centre n c'‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (Cm.centre n c) x (Cm.centre n c')
            rwa [norm_sub_rev (Cm.centre n c) x] at this
          have := le_max_left (Cm.A n c) (Cm.A n c')
          have := le_max_right (Cm.A n c) (Cm.A n c')
          linarith
        rw [hcc] at hc'
        have hin : x ∈ closedBall X A := by rw [mem_closedBall, dist_eq_norm]; exact hc'
        have hout : x ∈ {x : Plane | A / 2 ≤ ‖x - X‖} := hx1
        simp only [Yout, Set.indicator_of_mem hout, FinalComponents.compPot, FinalStage.W₀]
        rw [Set.indicator_of_mem (show x ∈ closedBall (Cm.centre n c) (Cm.A n c) from hin)]
      · simp only [FinalStage.W₀, Set.indicator_of_notMem hxΩ]
        exact hY0 x
    have hWx : F.W n x ≤ Yout x + M' := by
      show F.W₀ n x + F.Z n x ≤ Yout x + M'
      linarith [le_max_left M 0]
    have hg2 : 0 ≤ toL2 g x ^ 2 := sq_nonneg _
    nlinarith
  have hint : ∫⁻ x, ENNReal.ofReal (F.W n x * toL2 g x ^ 2) ≤
      ENNReal.ofReal (1 / 4 * Gn) := by
    refine (lintegral_mono_ae hpt).trans ?_
    have hgm : Measurable fun x => ENNReal.ofReal (M' * toL2 g x ^ 2) :=
      ((((Lp.stronglyMeasurable (toL2 g)).measurable).pow_const 2).const_mul _).ennreal_ofReal
    rw [lintegral_add_right _ hgm]
    have hMg : ∫⁻ x, ENNReal.ofReal (M' * toL2 g x ^ 2) = ENNReal.ofReal (M' * ‖toL2 g‖ ^ 2) := by
      have hint2 : Integrable fun x => (toL2 g : Plane → ℝ) x ^ 2 :=
        (L2.integrable_inner (toL2 g) (toL2 g)).congr (Filter.Eventually.of_forall fun x => by
          simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [← ofReal_integral_eq_lintegral_ofReal (hint2.const_mul _)
        (Eventually.of_forall fun x => by positivity), integral_const_mul, norm_sq_L2']
    rw [hMg]
    have hZp : M' * ‖toL2 g‖ ^ 2 ≤ 1 / 8 * (‖toL2 g‖ ^ 2 / A ^ 2) := by
      have : M' * ‖toL2 g‖ ^ 2 = A ^ 2 * M' * (‖toL2 g‖ ^ 2 / A ^ 2) := by
        rw [show A ^ 2 * M' * (‖toL2 g‖ ^ 2 / A ^ 2) = M' * ‖toL2 g‖ ^ 2 * (A ^ 2 / A ^ 2) by ring,
          div_self (by positivity), mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right hAM (by positivity)
    calc _ ≤ ENNReal.ofReal (1 / 8 * Gn) + ENNReal.ofReal (1 / 8 * (‖toL2 g‖ ^ 2 / A ^ 2)) :=
          add_le_add hYg' (ENNReal.ofReal_le_ofReal hZp)
      _ = ENNReal.ofReal (1 / 8 * Gn + 1 / 8 * (‖toL2 g‖ ^ 2 / A ^ 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 4 * Gn) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ‖toL2 g‖ ^ 2 / A ^ 2 ≤ Gn := by
            simp only [Gn]; have := sq_nonneg ‖grad g‖; linarith
          linarith
  exact formV_le_of_lintegral_le hγ (W_measurable F n) (W_memLp F n) (W_nonneg F n) g
    (by positivity) hint

end LTFixedRank
