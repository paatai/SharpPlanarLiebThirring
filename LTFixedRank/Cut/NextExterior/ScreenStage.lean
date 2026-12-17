import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Screen.ScreenOut
import LTFixedRank.Selection.Stability
import LTFixedRank.Util.Diagonal
import LTFixedRank.Cut.NextExterior.ScreenPoles
import LTFixedRank.Cut.NextExterior.ScreenStage.Transfer
import LTFixedRank.Cut.NextExterior.ScreenStage.ScreenoutEv
import LTFixedRank.Cut.NextExterior.ScreenStage.ComponentHyp
import LTFixedRank.Cut.NextExterior.ScreenStage.Margins
import LTFixedRank.Cut.NextExterior.ScreenStage.ScatterUniform

/-!
# The exterior kernel of a stage (interface)

Paper, Section 4.3, last paragraph, with Section 3: every compact component of the cut satisfies
the hypotheses of Section 3.1 in its slowest native units (`ComponentHyp`), the depths give the
margins `(margins)`, `screenout` gives the exterior kernel bounds with component centres and
response depths, and `screenOut_of_components` passes to the primitive poles with their own depths
`log(s_l/u)`.

Inputs: the cell and component records of the background, the background counts on the window,
boundedness of the potential, the depth of every component at the reference momentum `k`, the
radius bound `k A_c ≤ e^{-κ log(s_C/k)}`, the separation of each component relative to its own
depth `|x_c - x_{c'}| ≥ e^{κ T_c} A_c` (`T_c = log(s_C/k)`), poles within half their component
radius (`hpolein`), and a window of
testing momenta `u > 0` with `|log(u/k)| = o(T_c)`, and the cut's inner radius `A'_c` with
`log(A_c/A'_c) ≥ c₀ T_c` and the far price beyond `A'_c/16` (`hinner`, from the band of Prop. `cut`;
this is the `(farinputs)` of Section 3.1). The constants `c, C` do not depend on the window.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace ScreenStage

/-- `ScreenOut` is monotone in its constants when the depths are nonnegative. -/
theorem screenOut_mono {Γ : Plane → Plane → ℝ} {u : ℝ} {Ω : Set Plane} {m : ℕ}
    {x₀ : Fin m → Plane} {τ : Fin m → ℝ} {c C c' C' : ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hc : c' ≤ c) (hC : C ≤ C') (h : ScreenOut Γ u Ω x₀ τ c C) :
    ScreenOut Γ u Ω x₀ τ c' C' := by
  have hS0 : ∀ x y, 0 ≤ poleSum u x₀ τ x y := fun x y =>
    Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _))
      (hτ i)
  filter_upwards [h] with p hp h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := hp h1 h2
  have hK := besselK0_nonneg (u * ‖p.1 - p.2‖)
  have hS := hS0 p.1 p.2
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hc hK) a1, a2,
    le_trans (mul_le_mul_of_nonneg_right hc hS) a3,
    le_trans a4 (mul_le_mul_of_nonneg_right hC hS)⟩

theorem ss_rescale_rescale (s t : ℝ) (x₀ y : Plane) (g : Plane → ℝ) :
    rescale s x₀ (rescale t y g) = rescale (s * t) (y + t⁻¹ • x₀) g := by
  funext x
  simp only [rescale]
  have e : y + t⁻¹ • (x₀ + s⁻¹ • x) = y + t⁻¹ • x₀ + (s * t)⁻¹ • x := by
    rw [smul_add, smul_smul, mul_inv, mul_comm t⁻¹ s⁻¹, add_assoc]
  rw [e, mul_inv, mul_pow]; ring

theorem ss_rescale_one (g : Plane → ℝ) : rescale 1 0 g = g := by
  funext x; simp [rescale]

/-- No eigenvalue at `-u²` when exactly `N` levels lie strictly below it. -/
theorem noEigenAt_of_counts {V : Plane → ℝ} {u a : ℝ} {N : ℕ} (hu : 0 < u) (hua : u ^ 2 < a)
    (h0 : kSq V (N + 1) = 0) (hN : 1 ≤ N → ENNReal.ofReal a ≤ kSq V N) : NoEigenAt V u := by
  intro j hj heq
  rcases le_or_gt j N with hjN | hjN
  · have h2 := (hN (hj.trans hjN)).trans (kSq_antitone V hjN)
    rw [heq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg u)] at h2
    linarith
  · have h1 := kSq_antitone V (Nat.succ_le_of_lt hjN)
    rw [h0, heq] at h1
    have := ENNReal.ofReal_eq_zero.1 (le_antisymm h1 bot_le)
    nlinarith [sq_pos_of_pos hu]

theorem screenOut_anti {Γ : Plane → Plane → ℝ} {u : ℝ} {Ω₁ Ω₂ : Set Plane} {m : ℕ}
    {x₀ : Fin m → Plane} {τ : Fin m → ℝ} {c C : ℝ} (h : Ω₂ ⊆ Ω₁)
    (hS : ScreenOut Γ u Ω₁ x₀ τ c C) : ScreenOut Γ u Ω₂ x₀ τ c C := by
  filter_upwards [hS] with p hp h1 h2 using hp (h h1) (h h2)

theorem screenOut_of_null {Γ : Plane → Plane → ℝ} {u : ℝ} {Ω Ω' N : Set Plane} {m : ℕ}
    {x₀ : Fin m → Plane} {τ : Fin m → ℝ} {c C : ℝ} (hN : volume N = 0) (hsub : Ω \ Ω' ⊆ N)
    (hS : ScreenOut Γ u Ω' x₀ τ c C) : ScreenOut Γ u Ω x₀ τ c C := by
  have hN' := measure_eq_zero_iff_ae_notMem.1 hN
  have h1 : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae hN'
  have h2 : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae hN'
  filter_upwards [hS, h1, h2] with p hp hp1 hp2 hx hy
  exact hp (by by_contra h; exact hp1 (hsub ⟨hx, h⟩)) (by by_contra h; exact hp2 (hsub ⟨hy, h⟩))

/-- `(screenout)` in the units of the momentum `u` gives `(screenout)` for `W` at `u`. -/
theorem screenOut_unscale {u : ℝ} (hu : 0 < u) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hgap : NoEigenAt W u) {Ω : Set Plane} {m : ℕ} {x₀ : Fin m → Plane}
    {τ : Fin m → ℝ} {c C : ℝ}
    (h : ScreenOut (resolventKernel (rescale u 0 W) 1) 1 Ω (fun i => u • x₀ i) τ c C) :
    ScreenOut (resolventKernel W u) u {x | u • x ∈ Ω} x₀ τ c C := by
  have hgr := Dilation.noEigenAt_rescale hu hgap
  rw [div_self hu.ne'] at hgr
  have h4 := Dilation.screenOut_rescale (inv_pos.2 hu) hγ (Cells.memLp_rescale hγ hu 0 hWm hW0 hWp)
    (ch_integrable_rescale hu 0 hW1) (measurable_const.mul (hWm.comp (measurable_const.add (measurable_const_smul _))))
    (fun x => mul_nonneg (sq_nonneg _) (hW0 _))
    one_pos hgr h
  have e1 : rescale u⁻¹ 0 (rescale u 0 W) = W := by
    rw [ss_rescale_rescale, inv_mul_cancel₀ hu.ne', smul_zero, add_zero, ss_rescale_one]
  have e2 : (1 : ℝ) / u⁻¹ = u := by rw [one_div, inv_inv]
  rw [e1, e2] at h4
  simp only [inv_inv, inv_smul_smul₀ hu.ne'] at h4
  exact h4

/-- The exterior kernel of a stage along one sequence of testing momenta. -/
theorem screen_of_stage_seq {j : ℕ} {T : OptSeq j} {Ω : ℕ → Set Plane} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
    (P : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) npole X s)
    (Cc : CutComponents T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) Ω npole X s
      (fun n l => P.seed n l + P.add n l))
    (hΩ : ∀ n, MeasurableSet (Ω n))
    (hext : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ Ω n, ∀ i, Cc.A n i ≤ ‖x - Cc.centre n i‖)
    (hbdd : ∀ n, ∃ M, ∀ᵐ x ∂(volume : Measure Plane), T.V n x ≤ M)
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hdeep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c / T.γ n ≤ Real.log (Cc.sC n i / k n))
    (hsmall : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      k n * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / k n))))
    (hsep : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
      Real.exp (κ * Real.log (Cc.sC n i / k n)) * Cc.A n i ≤ ‖Cc.centre n i - Cc.centre n i'‖)
    (hpolein : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ‖X n l - Cc.centre n (Cc.comp l)‖ ≤ Cc.A n (Cc.comp l) / 2)
    (hinner : ∃ A' : ℕ → Fin Cc.nc → ℝ, ∃ c₀ > 0,
      (∀ n i, 0 < A' n i ∧ A' n i < Cc.A n i) ∧
      (∀ i, Tendsto (fun n => Cc.sC n i * A' n i) (𝔘 : Filter ℕ) atTop) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        c₀ * Real.log (Cc.sC n i / k n) ≤ Real.log (Cc.A n i / A' n i)) ∧
      ∀ i, IsO1 fun n => Real.log (Cc.sC n i / k n) *
        (Cc.sC n i * Cc.A n i) ^ (2 / Exps.Q (T.γ n)) *
        lpNorm (T.γ n) (rescale (Cc.sC n i) (Cc.centre n i)
          ({x | A' n i / 16 ≤ ‖x - Cc.centre n i‖}.indicator
            ((closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n))))))
    (u : ℕ → ℝ) (hu : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n)
    (huw : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      |Real.log (u n / k n)| ≤ ε * Real.log (Cc.sC n i / k n))
    (hcount : ∀ᶠ n in (𝔘 : Filter ℕ), kSq ((Ω n)ᶜ.indicator (T.V n)) (npole + 1) = 0 ∧
      (1 ≤ npole → ENNReal.ofReal (4 * u n ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) npole)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) (u n)) (u n) (Ω n) (X n)
        (fun l => Real.log (s n l / u n)) c C := by
  classical
  obtain ⟨A', c₀, hc₀, hA', hsA', hgap', hfar⟩ := hinner
  obtain ⟨cd, hcd, hdeepE⟩ := hdeep
  obtain ⟨κs, hκs, hsmallE⟩ := hsmall
  -- the background, its parts in the discs, in the units of `u`
  have hVm : ∀ n, Measurable (T.V n) := fun n => (T.opt n).admissible.1
  have hV0 : ∀ n x, 0 ≤ T.V n x := fun n => (T.opt n).admissible.2.1
  have hVp : ∀ n, MemLp (T.V n) (ENNReal.ofReal (1 + T.γ n)) := fun n => (T.opt n).admissible.2.2.1
  have hW0m : ∀ n, Measurable ((Ω n)ᶜ.indicator (T.V n)) :=
    fun n => (hVm n).indicator (hΩ n).compl
  have hW00 : ∀ n x, 0 ≤ (Ω n)ᶜ.indicator (T.V n) x :=
    fun n x => Set.indicator_nonneg (fun y _ => hV0 n y) x
  have hW0p : ∀ n, MemLp ((Ω n)ᶜ.indicator (T.V n)) (ENNReal.ofReal (1 + T.γ n)) :=
    fun n => (hVp n).indicator (hΩ n).compl.nullMeasurableSet
  have hW0i : ∀ n, Integrable ((Ω n)ᶜ.indicator (T.V n)) := by
    intro n
    rw [show (Ω n)ᶜ.indicator (T.V n) = _ from P.sum n]
    exact integrable_finsetSum' _ fun l _ => (P.seed_integrable n l).add (P.add_integrable n l)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin Cc.nc → Plane → ℝ, ∀ n i,
      g n i = (closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n)) :=
    ⟨_, fun _ _ => rfl⟩
  have hgm : ∀ n i, Measurable (g n i) := fun n i => by
    rw [hg]; exact (hW0m n).indicator measurableSet_closedBall
  have hg0 : ∀ n i x, 0 ≤ g n i x := fun n i x => by
    rw [hg]; exact Set.indicator_nonneg (fun y _ => hW00 n y) x
  have hgi : ∀ n i, Integrable (g n i) := fun n i => by
    rw [hg]; exact (hW0i n).indicator measurableSet_closedBall
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Fin Cc.nc → Plane → ℝ, ∀ n i, V n i = rescale (u n) 0 (g n i) :=
    ⟨_, fun _ _ => rfl⟩
  have hVint : ∀ n i, 0 < u n → Integrable (V n i) := fun n i hun => by
    rw [hV]; exact ch_integrable_rescale hun 0 (hgi n i)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Fin Cc.nc → ℝ, ∀ n i, τ n i = responseDepth
      (discNative (Cc.sC n i) (Cc.centre n i) (Cc.A n i) ((Ω n)ᶜ.indicator (T.V n)))
      (u n / Cc.sC n i) := ⟨_, fun _ _ => rfl⟩
  have hdisc : ∀ n i, 0 < u n →
      discNative (Cc.sC n i) (Cc.centre n i) (Cc.A n i) ((Ω n)ᶜ.indicator (T.V n)) =
        rescale (Cc.sC n i / u n) (u n • Cc.centre n i) (V n i) := by
    intro n i hun
    rw [hV, ss_rescale_rescale, hg, discNative, div_mul_cancel₀ _ hun.ne',
      inv_smul_smul₀ hun.ne', zero_add]
  have hVdisc : ∀ n i, 0 < u n → V n i = rescale (u n / Cc.sC n i) (-(Cc.sC n i • Cc.centre n i))
      (discNative (Cc.sC n i) (Cc.centre n i) (Cc.A n i) ((Ω n)ᶜ.indicator (T.V n))) := by
    intro n i hun
    rw [discNative, ss_rescale_rescale, hV, hg, div_mul_cancel₀ _ (Cc.sC_pos n i).ne', smul_neg,
      inv_smul_smul₀ (Cc.sC_pos n i).ne', add_neg_cancel]
  -- each component in its slowest native units
  have hcomp := fun i => componentHyp_of_cut P Cc k hk ⟨cd, hcd, hdeepE⟩ ⟨κs, hκs, hsmallE⟩ A' c₀
    hc₀ hA' hsA' hgap' hfar u hu huw i
  choose σ hσ hH using hcomp
  have H := fun i => (hH i).some
  have hh : ∀ i, 1 ≤ (Finset.univ.filter fun l => Cc.comp l = i).card := by
    intro i
    obtain ⟨l, hl, -⟩ := Cc.sC_eq 0 i
    exact Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  -- depths and margins
  have hτlow : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (1 - ε) * (Real.log (1 / (u n / Cc.sC n i)) - Real.log (Cc.sC n i * A' n i)) ≤ τ n i := by
    intro i ε hε
    filter_upwards [hσ i, (depth_bounds (H i) (hh i)).1 ε hε] with n h1 h2
    rw [h1] at h2
    rw [hτ]; exact h2
  have hτup : ∀ i, ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ),
      τ n i ≤ C * Real.log (1 / (u n / Cc.sC n i)) := by
    intro i
    obtain ⟨C, hC⟩ := (depth_bounds (H i) (hh i)).2
    refine ⟨C, ?_⟩
    filter_upwards [hσ i, hC] with n h1 h2
    rw [h1] at h2
    rw [hτ]; exact h2
  obtain ⟨δ, hδ, hm0, hm1, hm2, hτlim⟩ := stage_margins T.γ T.γ_pos T.γ_lim k u hk hu Cc.centre
    Cc.sC Cc.A A' τ Cc.sC_pos hA' hsA' ⟨cd, hcd, hdeepE⟩ ⟨κs, hκs, hsmallE⟩ hsep c₀ hc₀ hgap' huw
    hτlow hτup
  -- scalar consequences of the depths
  have hscal : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 2 * u n < Cc.sC n i ∧ u n * Cc.A n i ≤ 1 ∧
      Real.log (Cc.sC n i / u n) ≤ 2 * Real.log (Cc.sC n i / k n) ∧
      1 ≤ Real.log (Cc.sC n i / u n) := by
    have hε₁ : 0 < min (1 / 2 : ℝ) (κs / 2) := lt_min (by norm_num) (by positivity)
    filter_upwards [hu, huw _ hε₁, hsmallE, hdeepE,
      (tendsto_div_gamma T.γ_pos T.γ_lim hcd).eventually_ge_atTop 2] with n hun hw hsm hd hg2 i
    have hT : 2 ≤ Real.log (Cc.sC n i / k n) := hg2.trans (hd i)
    have hsC := Cc.sC_pos n i
    have hkn := hk n
    have hA := Cc.A_pos n i
    have e1 : Real.log (Cc.sC n i / u n) =
        Real.log (Cc.sC n i / k n) - Real.log (u n / k n) := by
      rw [Real.log_div hsC.ne' hun.ne', Real.log_div hsC.ne' hkn.ne', Real.log_div hun.ne' hkn.ne']
      ring
    have hw' := abs_le.1 (hw i)
    have hT0 : 0 ≤ Real.log (Cc.sC n i / k n) := by linarith
    have hεT : min (1 / 2 : ℝ) (κs / 2) * Real.log (Cc.sC n i / k n) ≤
        1 / 2 * Real.log (Cc.sC n i / k n) := mul_le_mul_of_nonneg_right (min_le_left _ _) hT0
    have hεT2 : min (1 / 2 : ℝ) (κs / 2) * Real.log (Cc.sC n i / k n) ≤
        κs / 2 * Real.log (Cc.sC n i / k n) := mul_le_mul_of_nonneg_right (min_le_right _ _) hT0
    have hL1 : 1 ≤ Real.log (Cc.sC n i / u n) := by rw [e1]; linarith
    refine ⟨?_, ?_, by rw [e1]; linarith, hL1⟩
    · have h2 : Real.log 2 < Real.log (Cc.sC n i / u n) :=
        lt_of_lt_of_le (by have := Real.log_two_lt_d9; linarith) hL1
      have := (Real.log_lt_log_iff (by norm_num) (by positivity)).1 h2
      rw [lt_div_iff₀ hun] at this; linarith
    · have hkA : Real.log (k n * Cc.A n i) ≤ -(κs * Real.log (Cc.sC n i / k n)) := by
        have := Real.log_le_log (by positivity) (hsm i); rwa [Real.log_exp] at this
      have e2 : Real.log (u n * Cc.A n i) = Real.log (u n / k n) + Real.log (k n * Cc.A n i) := by
        rw [Real.log_mul hun.ne' hA.ne', Real.log_div hun.ne' hkn.ne', Real.log_mul hkn.ne' hA.ne']
        ring
      have hκT := mul_nonneg hκs.le hT0
      have hle : Real.log (u n * Cc.A n i) ≤ 0 := by rw [e2]; linarith
      rw [← Real.exp_log (by positivity : 0 < u n * Cc.A n i)]
      exact Real.exp_le_one_iff.2 hle
  have hτpos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < τ n i :=
    Filter.eventually_all.2 fun i => (hτlim i).eventually_gt_atTop 0
  -- disjoint discs
  have hdist : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i j, i ≠ j →
      Cc.A n i + Cc.A n j < ‖Cc.centre n i - Cc.centre n j‖ := by
    have h1 : ∀ i j, i ≠ j → ∀ᶠ n in (𝔘 : Filter ℕ),
        Cc.A n i + Cc.A n j < ‖Cc.centre n i - Cc.centre n j‖ := by
      intro i j hij
      filter_upwards [(Cc.sep i j hij).eventually_gt_atTop 2] with n hn
      have hm : 0 < max (Cc.A n i) (Cc.A n j) := lt_max_of_lt_left (Cc.A_pos n i)
      rw [lt_div_iff₀ hm] at hn
      linarith [le_max_left (Cc.A n i) (Cc.A n j), le_max_right (Cc.A n i) (Cc.A n j)]
    have h2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i j, i ≠ j →
        Cc.A n i + Cc.A n j < ‖Cc.centre n i - Cc.centre n j‖ := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun n h => absurd hij h
      · exact (h1 i j hij).mono fun n hn _ => hn
    exact h2
  have hsum : ∀ᶠ n in (𝔘 : Filter ℕ), ∑ i, g n i = (Ω n)ᶜ.indicator (T.V n) := by
    filter_upwards [hdist] with n hn
    funext x
    rw [Finset.sum_apply]
    simp only [hg]
    by_cases hx : x ∈ (Ω n)ᶜ
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (Cc.cut_sub n hx)
      rw [Finset.sum_eq_single i (fun j _ hji => Set.indicator_of_notMem (fun hj =>
        Set.disjoint_left.1 (closedBall_disjoint_closedBall (by rw [dist_eq_norm]; exact hn j i hji))
          hj hi) _) (by simp), Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : x ∈ closedBall (Cc.centre n i) (Cc.A n i)
      · rw [Set.indicator_of_mem hi, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hi]
  have hsumV : ∀ᶠ n in (𝔘 : Filter ℕ), ∑ i, V n i = rescale (u n) 0 ((Ω n)ᶜ.indicator (T.V n)) := by
    filter_upwards [hsum] with n hn
    simp only [hV]
    rw [← ch_rescale_sum, hn]
  -- the gaps
  have hgapW : ∀ᶠ n in (𝔘 : Filter ℕ), NoEigenAt ((Ω n)ᶜ.indicator (T.V n)) (u n) := by
    filter_upwards [hcount, hu] with n hn hun
    exact noEigenAt_of_counts hun (by nlinarith) hn.1 hn.2
  have hgapV : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, NoEigenAt (V n i) 1 := by
    filter_upwards [Filter.eventually_all.2 Cc.count, hscal, hu] with n hn hs hun i
    rw [hV]
    have h1 : NoEigenAt (g n i) (u n) := by
      rw [hg]
      refine noEigenAt_of_counts hun ?_ (hn i).2 (fun _ => (hn i).1)
      have := (hs i).1; nlinarith
    have := Dilation.noEigenAt_rescale hun h1
    rwa [div_self hun.ne'] at this
  have hgapS : ∀ᶠ n in (𝔘 : Filter ℕ), NoEigenAt (∑ i, V n i) 1 := by
    filter_upwards [hsumV, hgapW, hu] with n h1 h2 hun
    rw [h1]
    have := Dilation.noEigenAt_rescale hun h2
    rwa [div_self hun.ne'] at this
  -- admissibility, supports, boundedness in the units of `u`
  have hadm : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, Admissible (T.γ n) (V n i) := by
    refine Filter.eventually_all.2 fun i => ?_
    filter_upwards [hσ i, hu] with n h1 hun
    have h2 := (H i).admissible n
    rw [h1] at h2
    rw [hVdisc n i hun]
    exact Cells.admissible_rescale (T.γ_pos n) (div_pos hun (Cc.sC_pos n i)) _ h2
  have hsuppV : ∀ n i x, 0 < u n → V n i x ≠ 0 →
      ‖x - u n • Cc.centre n i‖ ≤ u n * Cc.A n i := by
    intro n i x hun hx
    rw [hV] at hx
    have h1 := ch_rescale_ne_zero hx
    rw [hg, zero_add] at h1
    have h2 : (u n)⁻¹ • x ∈ closedBall (Cc.centre n i) (Cc.A n i) := by
      by_contra h; exact h1 (Set.indicator_of_notMem h _)
    rw [mem_closedBall, dist_eq_norm] at h2
    have : x - u n • Cc.centre n i = u n • ((u n)⁻¹ • x - Cc.centre n i) := by
      rw [smul_sub, smul_inv_smul₀ hun.ne']
    rw [this, norm_smul, Real.norm_of_nonneg hun.le]
    exact mul_le_mul_of_nonneg_left h2 hun.le
  have hbddV : ∀ n i, 0 < u n → ∃ M, ∀ᵐ x ∂(volume : Measure Plane), V n i x ≤ M := by
    intro n i hun
    obtain ⟨M, hM⟩ := hbdd n
    refine ⟨(u n)⁻¹ ^ 2 * max M 0, ?_⟩
    have hg' : ∀ᵐ x ∂(volume : Measure Plane), g n i x ≤ max M 0 := by
      filter_upwards [hM] with x hx
      rw [hg]
      by_cases h1 : x ∈ closedBall (Cc.centre n i) (Cc.A n i)
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : x ∈ (Ω n)ᶜ
        · rw [Set.indicator_of_mem h2]; exact hx.trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem h2]; exact le_max_right _ _
      · rw [Set.indicator_of_notMem h1]; exact le_max_right _ _
    filter_upwards [(Dilation.qmp_inv_smul hun).ae hg'] with x hx
    rw [hV]; simp only [rescale, zero_add]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  -- the point-source formula of each component in the units of `u`
  have hpointV : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      u n * Cc.A n i ≤ ‖p.1 - u n • Cc.centre n i‖ → u n * Cc.A n i ≤ ‖p.2 - u n • Cc.centre n i‖ →
      |2 * Real.pi * resolventKernel (V n i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          besselK0 ‖p.1 - u n • Cc.centre n i‖ * besselK0 ‖p.2 - u n • Cc.centre n i‖ / τ n i| ≤
        ε * besselK0 ‖p.1 - u n • Cc.centre n i‖ * besselK0 ‖p.2 - u n • Cc.centre n i‖ /
          τ n i := by
    intro i ε hε
    filter_upwards [hσ i, component_screen (H i) (hh i) ε hε, hu, hadm, hgapV] with n h1 h2 hun
      hadmn hgp
    rw [h1] at h2
    have hsu : 0 < Cc.sC n i / u n := div_pos (Cc.sC_pos n i) hun
    have hmom : (1 : ℝ) / (Cc.sC n i / u n) = u n / Cc.sC n i := one_div_div _ _
    have key := pointBound_of_rescale hsu (u n • Cc.centre n i) (T.γ_pos n) (hadmn i).2.2.1
      (hVint n i hun) (hadmn i).1 (hadmn i).2.1 one_pos (hgp i) (S := Cc.sC n i * Cc.A n i)
      (τ := τ n i) (ε := ε) (by rw [← hdisc n i hun, hmom, hτ]; exact h2)
    have e : Cc.sC n i * Cc.A n i / (Cc.sC n i / u n) = u n * Cc.A n i := by
      field_simp [(Cc.sC_pos n i).ne']
    rw [e] at key
    simpa only [one_mul] using key
  -- the scattering formula of each component in the units of `u`
  choose Csi hCsi using fun i => component_scatter_unif (H i) (hh i)
  obtain ⟨Cs, hCsle⟩ : ∃ Cs : ℝ, ∀ i, Csi i ≤ Cs :=
    ⟨∑ i, |Csi i|, fun i => (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |Csi i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩
  have hscatV : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ R : ℝ, 16 * (u n * Cc.A n i) ≤ R →
      R ≤ 1 → ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → R ≤ ‖z - u n • Cc.centre n i‖) → ∀ M : ℝ,
      (∀ x, ‖x - u n • Cc.centre n i‖ < R → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, u n * Cc.A n i ≤ ‖x - u n • Cc.centre n i‖ →
        |scattered (V n i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - u n • Cc.centre n i‖ *
              (∫ z, freeKernel 1 (u n • Cc.centre n i - z) * f z) / τ n i| ≤
          (ε + Cs * Real.sqrt (τ n i) * (u n * Cc.A n i) / R) *
            besselK0 ‖x - u n • Cc.centre n i‖ * M / τ n i := by
    intro i ε hε
    filter_upwards [hσ i, hCsi i ε hε, hu, hadm, hgapV, hτpos] with n h1 h2 hun hadmn hgp hτp
    rw [h1] at h2
    intro R hR16 hR1 f hf hfc hfs M hM
    have hsC := Cc.sC_pos n i
    have hsu : 0 < Cc.sC n i / u n := div_pos hsC hun
    have hmom : (1 : ℝ) / (Cc.sC n i / u n) = u n / Cc.sC n i := one_div_div _ _
    have hR0 : 0 < R := lt_of_lt_of_le (by have := Cc.A_pos n i; positivity) hR16
    have hsR : Cc.sC n i / u n * R / (Cc.sC n i / u n) = R := by field_simp
    have hSs : Cc.sC n i * Cc.A n i / (Cc.sC n i / u n) = u n * Cc.A n i := by field_simp
    have h16 : 16 * (Cc.sC n i * Cc.A n i) ≤ Cc.sC n i / u n * R := by
      have e : 16 * (Cc.sC n i * Cc.A n i) = Cc.sC n i / u n * (16 * (u n * Cc.A n i)) := by
        field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hR16 hsu.le
    have hkR : u n / Cc.sC n i * (Cc.sC n i / u n * R) ≤ 1 := by
      have e : u n / Cc.sC n i * (Cc.sC n i / u n * R) = R := by field_simp
      rw [e]; exact hR1
    have key := scatterBound_of_rescale hsu (u n • Cc.centre n i) (T.γ_pos n) (hadmn i).2.2.1
      (hVint n i hun) (hadmn i).1 (hadmn i).2.1 one_pos (hgp i) (S := Cc.sC n i * Cc.A n i)
      (R := Cc.sC n i / u n * R) (τ := τ n i)
      (B := ε + Csi i * Real.sqrt (τ n i) * (Cc.sC n i * Cc.A n i) / (Cc.sC n i / u n * R))
      (by rw [← hdisc n i hun, hmom, hτ]; exact h2 _ h16 hkR) f hf hfc
      (fun z hz => by rw [hsR]; exact hfs z hz) M (fun x hx => hM x (by rwa [hsR] at hx))
    rw [hSs] at key
    filter_upwards [key] with x hx hxA
    have hb := hx hxA
    simp only [one_mul] at hb
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (u n • Cc.centre n i) (by simpa using hR0))
    have hBeq : Csi i * Real.sqrt (τ n i) * (Cc.sC n i * Cc.A n i) / (Cc.sC n i / u n * R) =
        Csi i * Real.sqrt (τ n i) * (u n * Cc.A n i) / R := by field_simp
    rw [hBeq] at hb
    refine hb.trans ?_
    have hK := besselK0_nonneg ‖x - u n • Cc.centre n i‖
    have h3 : Csi i * Real.sqrt (τ n i) * (u n * Cc.A n i) / R ≤
        Cs * Real.sqrt (τ n i) * (u n * Cc.A n i) / R := by
      apply div_le_div_of_nonneg_right _ hR0.le
      apply mul_le_mul_of_nonneg_right _ (by have := Cc.A_pos n i; positivity)
      exact mul_le_mul_of_nonneg_right (hCsle i) (Real.sqrt_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right (add_le_add (le_refl ε) h3) (mul_nonneg hK hM0)
    calc (ε + Csi i * Real.sqrt (τ n i) * (u n * Cc.A n i) / R) *
          besselK0 ‖x - u n • Cc.centre n i‖ * M / τ n i
        = (ε + Csi i * Real.sqrt (τ n i) * (u n * Cc.A n i) / R) *
          (besselK0 ‖x - u n • Cc.centre n i‖ * M) / τ n i := by ring
      _ ≤ (ε + Cs * Real.sqrt (τ n i) * (u n * Cc.A n i) / R) *
          (besselK0 ‖x - u n • Cc.centre n i‖ * M) / τ n i :=
          div_le_div_of_nonneg_right h4 (hτp i).le
      _ = _ := by ring
  -- `screenout` in the units of `u`
  have hdisjU : ∀ᶠ n in (𝔘 : Filter ℕ), Pairwise fun i j =>
      Disjoint (closedBall (u n • Cc.centre n i) (u n * Cc.A n i))
        (closedBall (u n • Cc.centre n j) (u n * Cc.A n j)) := by
    filter_upwards [hdist, hu] with n hn hun i j hij
    apply closedBall_disjoint_closedBall
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hun.le, ← mul_add]
    exact mul_lt_mul_of_pos_left (hn i j hij) hun
  have hm2U : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i j, i ≠ j → δ * τ n i ≤
      besselK0 (u n * Cc.A n i) - besselK0 ‖u n • Cc.centre n i - u n • Cc.centre n j‖ := by
    filter_upwards [hm2, hu] with n hn hun i j hij
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hun.le]; exact hn i j hij
  obtain ⟨σ₀, hσ₀, hG⟩ := exists_reindex (hu.and hadm)
  obtain ⟨c1, C1, hc1, hS1⟩ := screenout_ev (fun n => T.γ (σ₀ n)) (fun n => T.γ_pos _)
    (fun n i => V (σ₀ n) i) (fun n i => u (σ₀ n) • Cc.centre (σ₀ n) i)
    (fun n i => u (σ₀ n) * Cc.A (σ₀ n) i) (fun n i => τ (σ₀ n) i)
    (fun n i => (hG n).2 i) (fun n i x hx => hsuppV _ i x (hG n).1 hx)
    (fun n i => mul_pos (hG n).1 (Cc.A_pos _ i)) (eventually_comp_reindex hσ₀ hdisjU)
    (fun n i => hbddV _ i (hG n).1) (eventually_comp_reindex hσ₀ hgapS)
    (eventually_comp_reindex hσ₀ hgapV) (fun i ε hε => eventually_comp_reindex hσ₀ (hpointV i ε hε))
    Cs (fun i ε hε => eventually_comp_reindex hσ₀ (hscatV i ε hε)) δ hδ
    (eventually_comp_reindex hσ₀ hm0) (eventually_comp_reindex hσ₀ hm1)
    (eventually_comp_reindex hσ₀ hm2U) (fun i => tendsto_comp_reindex hσ₀ (hτlim i))
  -- back to the physical units, on the strict exterior of the discs
  have hS3 : ∀ᶠ n in (𝔘 : Filter ℕ), ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) (u n))
      (u n) {x | ∀ i, Cc.A n i < ‖x - Cc.centre n i‖} (Cc.centre n) (τ n) c1 C1 := by
    filter_upwards [hσ₀, hS1, hsumV, hu, hgapW] with n h1 h2 h3 hun hgw
    rw [h1, h3] at h2
    refine screenOut_anti ?_ (screenOut_unscale hun (T.γ_pos n) (hW0p n) (hW0i n) (hW0m n)
      (hW00 n) hgw (x₀ := Cc.centre n) h2)
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, mem_closedBall,
      dist_eq_norm]
    intro i
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hun.le, not_le]
    exact mul_lt_mul_of_pos_left (hx i) hun
  -- comparability of the depths
  choose Cu hCu using hτup
  have hlow2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, Real.log (Cc.sC n i / u n) ≤ 4 / c₀ * τ n i := by
    filter_upwards [Filter.eventually_all.2 (fun i => hτlow i (1 / 2) (by norm_num)), hgap', hscal,
      hu] with n h1 h2 h3 hun i
    obtain ⟨-, -, hlog⟩ := log_ids hun (hk n) (Cc.sC_pos n i) (Cc.A_pos n i) (hA' n i).1
    have hτ1 := h1 i
    rw [hlog] at hτ1
    have hinv : 0 ≤ Real.log (u n * Cc.A n i)⁻¹ := by
      rw [Real.log_inv]
      exact neg_nonneg.2 (Real.log_nonpos (by have := Cc.A_pos n i; positivity) (h3 i).2.1)
    have hL := (h3 i).2.2.1
    have hgi := h2 i
    have := mul_le_mul_of_nonneg_left hL hc₀.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith
  set κ : ℝ := 1 + 4 / c₀ + ∑ i, |Cu i| with hκ
  have hsumC : 0 ≤ ∑ i, |Cu i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hκ1 : 1 ≤ κ := by have : 0 ≤ 4 / c₀ := by positivity
                         linarith
  have hκC : ∀ i, Cu i ≤ κ := fun i => by
    have := (le_abs_self (Cu i)).trans (Finset.single_le_sum (f := fun i => |Cu i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    have : 0 ≤ 4 / c₀ := by positivity
    linarith
  have hκc : 4 / c₀ ≤ κ := by linarith
  obtain ⟨c2, C2, hc2, hcomp2⟩ := screenOut_of_components (nc := Cc.nc) (npole := npole) hc1
    (le_max_right C1 0) hκ1
  refine ⟨c2, C2, hc2, ?_⟩
  filter_upwards [hS3, hu, hτpos, hscal, hlow2, Filter.eventually_all.2 hCu, hpolein, hext] with n
    hS hun hτp hs hl2 hup hpin hex
  have hS' := screenOut_mono (fun i => (hτp i).le) le_rfl (le_max_left C1 0) hS
  have hS'' := screenOut_anti (Set.inter_subset_right (s := Ω n)) hS'
  have hLsl : ∀ l, Real.log (Cc.sC n (Cc.comp l) / u n) ≤ Real.log (s n l / u n) := fun l =>
    Real.log_le_log (div_pos (Cc.sC_pos n _) hun)
      (div_le_div_of_nonneg_right (Cc.sC_le n l) hun.le)
  have hTl : ∀ l, 0 < Real.log (s n l / u n) := fun l =>
    lt_of_lt_of_le one_pos ((hs _).2.2.2.trans (hLsl l))
  have hX : ∀ l, ‖X n l - Cc.centre n (Cc.comp l)‖ ≤ Cc.A n (Cc.comp l) / 2 ∧
      u n * ‖X n l - Cc.centre n (Cc.comp l)‖ ≤ 1 := by
    intro l
    refine ⟨hpin l, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hpin l) hun.le
    have h2 := (hs (Cc.comp l)).2.1
    have h3 : 0 ≤ u n * Cc.A n (Cc.comp l) := by have := Cc.A_pos n (Cc.comp l); positivity
    nlinarith
  have hd : ∀ l, τ n (Cc.comp l) ≤ κ * Real.log (s n l / u n) := by
    intro l
    have h1 := hup (Cc.comp l)
    rw [one_div_div] at h1
    have hL0 : 0 ≤ Real.log (Cc.sC n (Cc.comp l) / u n) := zero_le_one.trans (hs _).2.2.2
    calc τ n (Cc.comp l) ≤ Cu (Cc.comp l) * Real.log (Cc.sC n (Cc.comp l) / u n) := h1
      _ ≤ κ * Real.log (Cc.sC n (Cc.comp l) / u n) := mul_le_mul_of_nonneg_right (hκC _) hL0
      _ ≤ κ * Real.log (s n l / u n) := mul_le_mul_of_nonneg_left (hLsl l) (by linarith)
  have he : ∀ i, ∃ l, Cc.comp l = i ∧ Real.log (s n l / u n) ≤ κ * τ n i := by
    intro i
    obtain ⟨l, hl, hsl⟩ := Cc.sC_eq n i
    refine ⟨l, hl, ?_⟩
    rw [← hsl]
    exact (hl2 i).trans (mul_le_mul_of_nonneg_right hκc (hτp i).le)
  have hP := hcomp2 (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) (u n)) (u n)
    (Ω n ∩ {x | ∀ i, Cc.A n i < ‖x - Cc.centre n i‖}) (Cc.centre n) (Cc.A n) (τ n) (X n) Cc.comp
    (fun l => Real.log (s n l / u n)) hun (Cc.A_pos n) hτp hTl
    (fun i => (Cc.sC_eq n i).imp fun l h => h.1) (fun x hx i => hx.2 i) hX ⟨hd, he⟩ hS''
  refine screenOut_of_null (N := ⋃ i, sphere (Cc.centre n i) (Cc.A n i))
    (measure_iUnion_null fun i => Measure.addHaar_sphere volume _ _) ?_ hP
  rintro x ⟨hxΩ, hxΩ'⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hxΩ'
  obtain ⟨i, hi⟩ := hxΩ' hxΩ
  exact Set.mem_iUnion.2 ⟨i, by rw [mem_sphere, dist_eq_norm]; exact le_antisymm hi (hex x hxΩ i)⟩

end ScreenStage

open ScreenStage in
theorem screen_of_stage {j : ℕ} {T : OptSeq j} {Ω : ℕ → Set Plane} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
    (P : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) npole X s)
    (Cc : CutComponents T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) Ω npole X s
      (fun n l => P.seed n l + P.add n l))
    (hΩ : ∀ n, MeasurableSet (Ω n))
    (hext : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ Ω n, ∀ i, Cc.A n i ≤ ‖x - Cc.centre n i‖)
    (hbdd : ∀ n, ∃ M, ∀ᵐ x ∂(volume : Measure Plane), T.V n x ≤ M)
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hdeep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c / T.γ n ≤ Real.log (Cc.sC n i / k n))
    (hsmall : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      k n * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / k n))))
    (hsep : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
      Real.exp (κ * Real.log (Cc.sC n i / k n)) * Cc.A n i ≤ ‖Cc.centre n i - Cc.centre n i'‖)
    (hpolein : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ‖X n l - Cc.centre n (Cc.comp l)‖ ≤ Cc.A n (Cc.comp l) / 2)
    (hinner : ∃ A' : ℕ → Fin Cc.nc → ℝ, ∃ c₀ > 0,
      (∀ n i, 0 < A' n i ∧ A' n i < Cc.A n i) ∧
      (∀ i, Tendsto (fun n => Cc.sC n i * A' n i) (𝔘 : Filter ℕ) atTop) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        c₀ * Real.log (Cc.sC n i / k n) ≤ Real.log (Cc.A n i / A' n i)) ∧
      ∀ i, IsO1 fun n => Real.log (Cc.sC n i / k n) *
        (Cc.sC n i * Cc.A n i) ^ (2 / Exps.Q (T.γ n)) *
        lpNorm (T.γ n) (rescale (Cc.sC n i) (Cc.centre n i)
          ({x | A' n i / 16 ≤ ‖x - Cc.centre n i‖}.indicator
            ((closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n)))))) :
    ∃ c C : ℝ, 0 < c ∧ ∀ Win : ℕ → Set ℝ,
      (∀ n, ∀ u ∈ Win n, 0 < u) →
      (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n, ∀ i,
        |Real.log (u / k n)| ≤ ε * Real.log (Cc.sC n i / k n)) →
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n,
        kSq ((Ω n)ᶜ.indicator (T.V n)) (npole + 1) = 0 ∧
          (1 ≤ npole → ENNReal.ofReal (4 * u ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) npole)) →
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n,
        ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) u) u (Ω n) (X n)
          (fun l => Real.log (s n l / u)) c C := by
  obtain ⟨cd, hcd, hdeep'⟩ := hdeep
  -- the eventual conditions on a testing momentum
  let R : ℕ → ℕ → ℝ → Prop := fun j n u => 0 < u ∧
    (∀ i, |Real.log (u / k n)| ≤ 1 / ((j : ℝ) + 1) * Real.log (Cc.sC n i / k n)) ∧
    kSq ((Ω n)ᶜ.indicator (T.V n)) (npole + 1) = 0 ∧
    (1 ≤ npole → ENNReal.ofReal (4 * u ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) npole)
  let Pm : ℕ → ℕ → ℝ → Prop := fun m n u => (∀ l, 0 ≤ Real.log (s n l / u)) →
    ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) u) u (Ω n) (X n)
      (fun l => Real.log (s n l / u)) (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hmono : ∀ m m' n u, m ≤ m' → Pm m n u → Pm m' n u := by
    intro m m' n u hm h hτ
    have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
    refine screenOut_mono hτ ?_ (by linarith) (h hτ)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hseq : ∀ a : ℕ → ℝ, (∀ j, ∀ᶠ n in (𝔘 : Filter ℕ), R j n (a n)) →
      ∃ m, ∀ᶠ n in (𝔘 : Filter ℕ), Pm m n (a n) := by
    intro a ha
    have hu : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < a n := (ha 0).mono fun n h => h.1
    have huw : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        |Real.log (a n / k n)| ≤ ε * Real.log (Cc.sC n i / k n) := by
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      filter_upwards [ha j, hdeep'] with n hn hd i
      have hT : 0 ≤ Real.log (Cc.sC n i / k n) :=
        le_trans (div_nonneg hcd.le (T.γ_pos n).le) (hd i)
      exact (hn.2.1 i).trans (mul_le_mul_of_nonneg_right hj.le hT)
    have hcount : ∀ᶠ n in (𝔘 : Filter ℕ), kSq ((Ω n)ᶜ.indicator (T.V n)) (npole + 1) = 0 ∧
        (1 ≤ npole → ENNReal.ofReal (4 * a n ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) npole) :=
      (ha 0).mono fun n h => h.2.2
    obtain ⟨c, C, hc, hS⟩ := screen_of_stage_seq P Cc hΩ hext hbdd k hk ⟨cd, hcd, hdeep'⟩ hsmall
      hsep hpolein hinner a hu huw hcount
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / c) C)
    refine ⟨m, ?_⟩
    filter_upwards [hS] with n hn hτ
    have h1 : 1 / c < (m : ℝ) + 1 := by linarith [le_max_left (1 / c) C]
    have h2 : C ≤ (m : ℝ) + 1 := by linarith [le_max_right (1 / c) C]
    refine screenOut_mono hτ ?_ h2 hn
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hc] at h1
    linarith
  obtain ⟨m, hm⟩ := uniform_of_seq R Pm hmono hseq
  refine ⟨1 / ((m : ℝ) + 1), (m : ℝ) + 1, by positivity, fun Win hWpos hWin hWc => ?_⟩
  have hR : ∀ j, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ Win n, R j n x := by
    intro j
    filter_upwards [hWin (1 / ((j : ℝ) + 1)) (by positivity), hWc] with n h1 h2 x hx
    exact ⟨hWpos n x hx, fun i => h1 x hx i, (h2 x hx).1, (h2 x hx).2⟩
  filter_upwards [hm Win hR, hWin (1 / 2) (by norm_num), hdeep'] with n hn hw hd u hu
  refine hn u hu fun l => ?_
  have hup := hWpos n u hu
  have hsC := Cc.sC_pos n (Cc.comp l)
  have hT : 0 ≤ Real.log (Cc.sC n (Cc.comp l) / k n) :=
    le_trans (div_nonneg hcd.le (T.γ_pos n).le) (hd _)
  have h1 : Real.log (Cc.sC n (Cc.comp l) / u) =
      Real.log (Cc.sC n (Cc.comp l) / k n) - Real.log (u / k n) := by
    rw [Real.log_div hsC.ne' hup.ne', Real.log_div hsC.ne' (hk n).ne',
      Real.log_div hup.ne' (hk n).ne']; ring
  have h2 := (abs_le.1 (hw u hu (Cc.comp l))).2
  have h3 : 0 ≤ Real.log (Cc.sC n (Cc.comp l) / u) := by rw [h1]; linarith
  exact h3.trans (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (Cc.sC_le n l) hup.le))

end LTFixedRank
