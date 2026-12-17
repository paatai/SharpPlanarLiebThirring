import LTFixedRank.Cut.NextExterior.StepComponents.Count

/-!
# The compact components of the next stage (interface)

The components of the next cut are the connected components of the fixed edge graph `G` (the
edge graph of the transition is `G` at every valid index, `TransGood`). In normalized units
component `c` (represented by a site) has centre `stepX` of its slowest centre `cen G`, radius
`A_c = 2 A^{(k₊)}_c / k₊ = 2 e^{θ T_c}/s_c` (`T_c = log(s_c/k₊)`) and slowest momentum
`s_C = stepS` of the centre. Off the valid indices `stepΩ = Set.univ` and the record is trivial.

The conclusion is a `CutComponents` record together with exactly the further inputs of
`screen_of_stage` at the reference momentum `k = k₊ = k_{b+1}` and `disc_sub`.

Proof route:
* `nc`, `comp`: the connected components of `G` (`G.ConnectedComponent`, enumerated);
* `sC_le`, `hslow`: `cen_le`, `cen_mk`;
* `hpolein` (each pole in the inner half of its disc): `Cut.dist_cen_le` (at most `m - 1` edges)
  gives `|x_l - x_c| ≤ (m-1) e^{(θ-σ-1) T_c}` in `k₊` units, i.e. `(m-1) e^{-σ T_c} · A/2`
  physically, and `(m-1) e^{-σ T_c} < 1` eventually (`Regime.m_lt`, `hsmall_all`);
* `pole_in`, `cut_sub`, `disc_sub`, `hext`: `dist_cen_le`, `closedBall_subset_nextΩ_compl`, the
  definition of `nextΩ`;
* `sep`, `hsep` (`κ = σ/2`): `Cut.nonedge_dist` at both endpoints, `e^{σT/2} ≥ 2` eventually;
* `sA_large`, `hdeep`, `hsmall` (= `comp_small`): the depths `γ T_m ≥ c`,
  `A_c k₊ = 2 e^{-(1-θ) T_c}`, `T_c ≥ T_m`;
* `wf` (disc units, outer half) and `hinner` (`A' = min(80(m+1)e^{(θ-σ)T_c}/s_c, A/2)`, `c₀ = σ/2`):
  `Cut.CutSeqHyp.cut_wf`, `cut_protected`, `Band.log_shell_ratio`, `lpNorm_le_of_eLpNorm`;
* `cell_in`: the support property of `step_cells`;
* `count`: the component part of `cut_counts`, with the retained eigenfunctions of `T.el n`, the
  level map `idx l = l` (pole `l` is level `l + 1`: `S.npole_eq`, `S.pole_le`, the new sites have momentum
  `k_b ≤ k_{a+l}`), the mass decay of `GroupFields.mass_decay` on the next exterior, IMS
  separation from `hsep`, and `hslow` dichotomy from the zero power ratios between groups;
* the global count (last conjunct): the global part of the same `cut_counts` application, with
  `s = k_b`, the slowest pole, so that the count covers all poles.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank


/-- The group fields with all new sites retained, as the case `m = b` of `GroupFieldsR`. -/
theorem GroupFields.toR {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ} {Sel : GroupSeeds T S b}
    (F : GroupFields S b Sel) : GroupFieldsR S b b le_rfl Sel := by
  have hc : ∀ (h : b + 1 - S.a ≤ b + 1 - S.a) (l : Fin (b + 1 - S.a)), Fin.castLE h l = l :=
    fun _ l => Fin.ext rfl
  have hset : ∀ n y, deepSetR S b le_rfl Sel n y ⊆ deepSet S b Sel n y := by
    intro n y x hx
    refine ⟨hx.1, hx.2.1, fun l => ?_⟩
    have := hx.2.2 l
    rwa [GroupSeeds.ret, hc] at this
  refine ⟨?_, fun hb => ?_, fun hb => ?_, F.separation⟩
  · obtain ⟨C, hC⟩ := F.retainF
    refine ⟨C, hC.mono fun n hn i h1 h2 => ?_⟩
    simpa only [GroupSeeds.ret, hc] using hn i h1 h2
  · obtain ⟨C, hC⟩ := F.mass_decay hb
    exact ⟨C, hC.mono fun n hn y hy E hE hEd => hn y hy E hE (hEd.trans (hset n y))⟩
  · obtain ⟨C, hC⟩ := F.deepfar hb
    exact ⟨C, hC.mono fun n hn y hy E hE hEd => hn y hy E hE (hEd.trans (hset n y))⟩

open StepComp in
theorem step_componentsR {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b m : ℕ}
    (ham : S.a ≤ m) (hm : m ≤ b) (hmj : m < j) (_hbj : b ≤ j) (Sel : GroupSeeds T S b)
    (F : GroupFieldsR S b m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n)
    (Pc : PoleCells T.γ
        (fun n => (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (S.npole + (m + 1 - S.a)) (stepXR Sel hm) (stepSR Sel hm))
    (hPc : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n → ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
        T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
          (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l))) :
    ∃ Cc : CutComponents T.γ
        (fun n => (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G)) (S.npole + (m + 1 - S.a))
        (stepXR Sel hm) (stepSR Sel hm) (fun n l => Pc.seed n l + Pc.add n l),
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n, ∀ i,
        Cc.A n i ≤ ‖x - Cc.centre n i‖) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, closedBall (Cc.centre n i) (Cc.A n i) ⊆
        (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ) ∧
      (∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        c / T.γ n ≤ Real.log (Cc.sC n i / T.k n (m + 1))) ∧
      (∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        T.k n (m + 1) * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / T.k n (m + 1))))) ∧
      (∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
        Real.exp (κ * Real.log (Cc.sC n i / T.k n (m + 1))) * Cc.A n i ≤
          ‖Cc.centre n i - Cc.centre n i'‖) ∧
      (∀ n i, ∃ l, Cc.comp l = i ∧ Cc.sC n i = stepSR Sel hm n l) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
        ‖stepXR Sel hm n l - Cc.centre n (Cc.comp l)‖ ≤ Cc.A n (Cc.comp l) / 2) ∧
      (∃ A' : ℕ → Fin Cc.nc → ℝ, ∃ c₀ > 0,
        (∀ n i, 0 < A' n i ∧ A' n i < Cc.A n i) ∧
        (∀ i, Tendsto (fun n => Cc.sC n i * A' n i) (𝔘 : Filter ℕ) atTop) ∧
        (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
          c₀ * Real.log (Cc.sC n i / T.k n (m + 1)) ≤ Real.log (Cc.A n i / A' n i)) ∧
        ∀ i, IsO1 fun n => Real.log (Cc.sC n i / T.k n (m + 1)) *
          (Cc.sC n i * Cc.A n i) ^ (2 / Exps.Q (T.γ n)) *
          lpNorm (T.γ n) (rescale (Cc.sC n i) (Cc.centre n i)
            ({x | A' n i / 16 ≤ ‖x - Cc.centre n i‖}.indicator
              ((closedBall (Cc.centre n i) (Cc.A n i)).indicator
                ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))))) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ),
        kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
            (S.npole + (m + 1 - S.a) + 1) = 0 ∧
          ENNReal.ofReal (T.k n m ^ 2 / 2) ≤
            kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
              (S.npole + (m + 1 - S.a))) := by
  classical
  have hk : ∀ n, 0 < T.k n (m + 1) := fun n =>
    stepK_pos T (by omega) n (show 1 ≤ m + 1 by omega) hmj
  have hσ : 0 ≤ σ := h.σ_pos.le
  have hθσ : θ - σ ≤ 1 := by linarith [h.θσ_le, h.σ_pos]
  set R := cellR Sel hm θ σ ν C₁ C₂ G Pc with hRd
  have hR : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n → R n := hPc
  have hRdef : ∀ n, R n → ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
      T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
        (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l)) := fun _ h => h
  have hQ : ∀ᶠ n in (𝔘 : Filter ℕ), Q Sel hm θ σ ν C₁ C₂ G R n := by
    have hmT : Tendsto (fun n => -σ * (transDataR Sel hm n).Tm) (𝔘 : Filter ℕ) atBot := by
      have := tendsto_neg_atTop_atBot.comp (h.tendsto_Tm.const_mul_atTop h.σ_pos)
      refine this.congr fun n => ?_
      simp [neg_mul]
    have h0 : Tendsto (fun n => (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) - 1) *
        Real.exp (-σ * (transDataR Sel hm n).Tm)) (𝔘 : Filter ℕ)
        (𝓝 ((((S.npole + (m + 1 - S.a) : ℕ) : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmT)
    filter_upwards [hP, hR, h0.eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))]
      with n h1 h3 h2
    exact ⟨h1, h2.le, h3 h1⟩
  -- the cells vanish off the valid indices (the cut is empty there)
  have hcell0 : ∀ n, ¬ TransGoodR Sel hm θ σ ν C₁ C₂ G n → ∀ l x, Pc.seed n l x + Pc.add n l x = 0 := by
    intro n hn l x
    have hsum := congrFun (Pc.sum n) x
    rw [stepΩ_of_badR Sel hm θ σ hn, Set.compl_univ, Set.indicator_empty, Finset.sum_apply] at hsum
    have h0 : ∀ l' ∈ Finset.univ, 0 ≤ (Pc.seed n l' + Pc.add n l') x := fun l' _ =>
      add_nonneg (Pc.seed_nonneg n l' x) (Pc.add_nonneg n l' x)
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 hsum.symm l (Finset.mem_univ l)
    simpa using this
  have hθ1 : θ < 1 := by linarith [h.θσ_le, h.σ_pos]
  have hθ0 : 0 < θ := lt_trans h.σ_pos h.σ_lt_θ
  have hTc : ∀ n, Q Sel hm θ σ ν C₁ C₂ G R n → ∀ c,
      (transDataR Sel hm n).Tm ≤ (transDataR Sel hm n).T (cn Sel hm G n c) := fun n hn c => hn.1.1.Tm_le _
  have hsA : ∀ n c, sC Sel hm G n c * A0 Sel hm θ G n c =
      2 * Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c)) := by
    intro n c
    have hs := stepS_posR Sel hm hmj ham n (cn Sel hm G n c)
    have e1 : sC Sel hm G n c =
        T.k n (m + 1) * Real.exp ((transDataR Sel hm n).T (cn Sel hm G n c)) := by
      change stepSR Sel hm n _ = _ * Real.exp (Real.log (stepSR Sel hm n _ / T.k n (m + 1)))
      rw [Real.exp_log (div_pos hs (hk n)), mul_div_cancel₀ _ (hk n).ne']
    have e2 : Real.exp ((transDataR Sel hm n).T (cn Sel hm G n c)) *
        Real.exp ((θ - 1) * (transDataR Sel hm n).T (cn Sel hm G n c)) =
        Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c)) := by rw [← Real.exp_add]; ring_nf
    have hk0 := (hk n).ne'
    rw [e1]; unfold A0 Cut.physA; rw [← e2]; field_simp
  have hkA : ∀ n c, T.k n (m + 1) * A0 Sel hm θ G n c =
      2 * Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c) := by
    intro n c; have hk0 := (hk n).ne'; unfold A0; field_simp
  have hN1 : (0 : ℝ) < (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) := by positivity
  have hs : ∀ n c, 0 < sC Sel hm G n c := fun n c => stepS_posR Sel hm hmj ham n _
  have hbig : ∀ᶠ n in (𝔘 : Filter ℕ), Q Sel hm θ σ ν C₁ C₂ G R n ∧ ∀ c,
      160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) ≤ Real.exp (σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n c)) := by
    have hlim : Tendsto (fun n => Real.exp (σ / 2 * (transDataR Sel hm n).Tm)) (𝔘 : Filter ℕ)
        atTop := h.tendsto_exp_mul_Tm (by linarith [h.σ_pos])
    filter_upwards [hQ, hlim.eventually_ge_atTop (160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1))] with n hn h1
    exact ⟨hn, fun c => h1.trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hTc n hn c) (by linarith [h.σ_pos])))⟩
  have ht0 : ∀ n, Q Sel hm θ σ ν C₁ C₂ G R n → ∀ c, 0 ≤ (transDataR Sel hm n).T (cn Sel hm G n c) :=
    fun n hn c => hn.1.2.2.2.2.2.1 _
  have hain : ∀ n, (Q Sel hm θ σ ν C₁ C₂ G R n ∧ ∀ c,
      160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) ≤ Real.exp (σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n c))) → ∀ c,
      160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) * Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) / sC Sel hm G n c ≤
        A0 Sel hm θ G n c / 2 ∧
      σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n c) ≤ Real.log (A0 Sel hm θ G n c /
        (160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) * Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) / sC Sel hm G n c)) :=
    fun n hn c => ain_real (hs n c) hN1 h.σ_pos (ht0 n hn.1 c) (hsA n c) (hn.2 c)
  have hV0 : ∀ n y, 0 ≤ T.V n y := fun n => (V_admissible T n).2.1
  have hcore : ∀ c' : Fin (nc G), ∃ bw : ℕ → ℝ,
      Tendsto (fun n => max (bw n) 0) (𝔘 : Filter ℕ) (𝓝 0) ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (Q Sel hm θ σ ν C₁ C₂ G R n ∧ ∀ c,
        160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) ≤ Real.exp (σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n c))) ∧ 0 < T.γ n ∧
      c ≤ T.γ n * (transDataR Sel hm n).Tm ∧
      (transDataR Sel hm n).T (cn Sel hm G n c') *
          (2 * Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c'))) ^ (2 * T.γ n / (1 + T.γ n)) *
          lpNorm (T.γ n) (innerF Sel hm θ σ ν C₁ C₂ G n c') ≤ max (bw n) 0 ∧
      MemLp (innerF Sel hm θ σ ν C₁ C₂ G n c') (ENNReal.ofReal (1 + T.γ n)) := by
    intro c'
    obtain ⟨bw, hbw, hbwle⟩ := h.cut_wf (rep G c')
    refine ⟨bw, by simpa using hbw.max (tendsto_const_nhds (x := (0 : ℝ))), ?_⟩
    filter_upwards [hbig, h.cut_protected, hbwle, h.γ_pos, h.γT] with n hn hprot hw hγ hγT
    change 0 < T.γ n at hγ
    change _ ≤ T.γ n * (transDataR Sel hm n).Tm at hγT
    have hQn := hn.1
    have hai := hain n hn c'
    have hG := hQn.1.2.2.1
    have htpos : 0 < (transDataR Sel hm n).T (cn Sel hm G n c') := by
      have h1 : 0 < (transDataR Sel hm n).Tm := by
        have := h.c_pos
        by_contra hh
        push_neg at hh
        nlinarith
      exact lt_of_lt_of_le h1 (hTc n hQn c')
    refine ⟨hn, hγ, hγT, ?_⟩
    set a := ain Sel hm θ σ G n c' with ha
    set W := (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n) with hWdef
    set F := innerF Sel hm θ σ ν C₁ C₂ G n c' with hFdef
    have hW : ∀ y, W y ≤ T.V n y := fun y => by
      by_cases hy : y ∈ (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ
      · rw [hWdef, Set.indicator_of_mem hy]
      · rw [hWdef, Set.indicator_of_notMem hy]; exact hV0 n y
    have hFm : Measurable F := Cut.CutData.measurable_rescale (f := ({x | a / 16 ≤ ‖x - centre Sel hm G n c'‖}.indicator
          ((closedBall (centre Sel hm G n c') (A0 Sel hm θ G n c')).indicator W)))
      (((((V_admissible T n).1).indicator (measurableSet_stepΩR Sel hm θ σ _ n).compl).indicator
        measurableSet_closedBall).indicator (measurableSet_le measurable_const
          (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)) _ _
    have hF0' : ∀ X, 0 ≤ F X := fun X => Cut.CutData.rescale_nonneg (fun y =>
      Set.indicator_nonneg (fun z _ => Set.indicator_nonneg (fun w _ =>
        Set.indicator_nonneg (fun v _ => hV0 n v) w) z) y) _ _ X
    have hWf0 : ∀ X, 0 ≤ (transDataR Sel hm n).Wf θ σ (rep G c') X := fun X =>
      Cut.CutData.rescale_nonneg (fun y => Set.indicator_nonneg (fun z _ =>
        Cut.CutData.rescale_nonneg (fun v => hV0 n v) _ _ z) y) _ _ X
    have hae : ∀ᵐ X ∂(volume : Measure Plane), ‖(sC Sel hm G n c')⁻¹ • X‖ ≠ A0 Sel hm θ G n c' := by
      refine ae_iff.2 (measure_mono_null (fun X hX => ?_)
        (Measure.addHaar_sphere volume (0 : Plane) (sC Sel hm G n c' * A0 Sel hm θ G n c')))
      simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hX
      rw [mem_sphere_zero_iff_norm, ← hX, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hs n c'), mul_inv_cancel_left₀ (hs n c').ne']
    have hle : eLpNorm F (ENNReal.ofReal (1 + T.γ n)) volume ≤
        eLpNorm ((transDataR Sel hm n).Wf θ σ (rep G c')) (ENNReal.ofReal (1 + T.γ n)) volume := by
      refine eLpNorm_mono_ae hFm.aestronglyMeasurable (hae.mono fun X hX => ?_)
      rw [Real.norm_of_nonneg (hF0' X), Real.norm_of_nonneg (hWf0 X)]
      exact inner_le_Wf Sel hm θ σ ν C₁ C₂ G R hQn h.σ_pos h.σ_le_ν h.θσ_le hθ1.le (hk n) hprot c'
        (hs n c') ha hW X hX
    rw [c_eq Sel hm θ σ G hG, comp_rep] at hw
    change ENNReal.ofReal ((transDataR Sel hm n).T (cn Sel hm G n c')) *
        ENNReal.ofReal ((2 * Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c'))) ^
          (2 * T.γ n / (1 + T.γ n))) *
        eLpNorm ((transDataR Sel hm n).Wf θ σ (rep G c')) (ENNReal.ofReal (1 + T.γ n)) volume ≤
      ENNReal.ofReal (bw n) at hw
    set t := (transDataR Sel hm n).T (cn Sel hm G n c') with htdef
    have hPpos : 0 < (2 * Real.exp (θ * t)) ^ (2 * T.γ n / (1 + T.γ n)) :=
      Real.rpow_pos_of_pos (by positivity) _
    set P := (2 * Real.exp (θ * t)) ^ (2 * T.γ n / (1 + T.γ n)) with hP
    have hM : ENNReal.ofReal t * ENNReal.ofReal P * eLpNorm F (ENNReal.ofReal (1 + T.γ n))
        volume ≤ ENNReal.ofReal (max (bw n) 0) :=
      calc _ ≤ ENNReal.ofReal t * ENNReal.ofReal P *
            eLpNorm ((transDataR Sel hm n).Wf θ σ (rep G c')) (ENNReal.ofReal (1 + T.γ n)) volume := by
            gcongr
        _ ≤ ENNReal.ofReal (bw n) := hw
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    rw [← ENNReal.ofReal_mul htpos.le, mul_comm] at hM
    have hE := (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (mul_pos htpos hPpos)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hM
    rw [← ENNReal.ofReal_div_of_pos (mul_pos htpos hPpos)] at hE
    have hL := lpNorm_le_of_eLpNorm_le' hγ
      (div_nonneg (le_max_right _ _) (mul_pos htpos hPpos).le) hFm hF0' hE
    refine ⟨?_, lt_of_le_of_lt hE ENNReal.ofReal_lt_top⟩
    calc t * P * lpNorm (T.γ n) F ≤ t * P * (max (bw n) 0 / (t * P)) := by gcongr
      _ = max (bw n) 0 := by field_simp
  refine ⟨{ nc := nc G
            centre := centre Sel hm G
            A := A Sel hm θ σ ν C₁ C₂ G R
            A_pos := fun n c => lt_of_lt_of_le (A0_pos Sel hm θ G n (hk n) c) (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) c)
            sC := sC Sel hm G
            sC_pos := fun n c => stepS_posR Sel hm hmj ham n _
            comp := comp G
            sC_le := ?_
            sC_eq := ?_
            pole_in := ?_
            cut_sub := ?_
            disc_sub := ?_
            sep := ?_
            sA_large := ?_
            wf := ?_
            cell_in := ?_
            count := ?_ }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sC_le
    intro n l
    have h1 := Cut.cen_le G (transDataR Sel hm n).T (SimpleGraph.Reachable.refl l)
    rw [← cn_comp] at h1
    have h2 := stepS_posR Sel hm hmj ham n (cn Sel hm G n (comp G l))
    have h3 := stepS_posR Sel hm hmj ham n l
    show stepSR Sel hm n _ ≤ _
    have := (Real.log_le_log_iff (div_pos h2 (hk n)) (div_pos h3 (hk n))).1 h1
    exact (div_le_div_iff_of_pos_right (hk n)).1 this
  · -- sC_eq
    intro n c
    exact ⟨cn Sel hm G n c, comp_cn Sel hm G n c, rfl⟩
  · -- pole_in
    intro n l
    show ‖stepXR Sel hm n l - centre Sel hm G n (comp G l)‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n (comp G l)
    by_cases hn : Q Sel hm θ σ ν C₁ C₂ G R n
    · rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
      have := polein Sel hm θ σ ν C₁ C₂ G R hn hσ hθσ (hk n) l
      have := A0_pos Sel hm θ G n (hk n) (comp G l)
      linarith
    · exact A_of_not_Q Sel hm θ σ ν C₁ C₂ G R hn (hk n) _ l
  · -- cut_sub
    intro n y hy
    by_cases hn : TransGoodR Sel hm θ σ ν C₁ C₂ G n
    · rw [stepΩ_of_goodR Sel hm θ σ hn] at hy
      simp only [nextΩR, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, cutClosedR,
        Set.mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      rw [mem_cut_iff Sel hm θ σ G hn.2.2.1 (hk n)] at hi
      exact Set.mem_iUnion.2 ⟨comp G i, mem_closedBall_iff_norm.2
        (hi.trans (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) _))⟩
    · rw [stepΩ_of_badR Sel hm θ σ hn] at hy
      exact absurd hy (by simp)
  · -- disc_sub
    filter_upwards [hQ] with n hn c
    show closedBall (centre Sel hm G n c) (A Sel hm θ σ ν C₁ C₂ G R n c) ⊆ _
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, stepΩ_of_goodR Sel hm θ σ hn.1]
    have := closedBall_subset_nextΩ_complR Sel hm θ σ n (hk n) (rep G c)
    rw [hn.1.2.2.1, ← cn_comp, comp_rep] at this
    exact this
  · -- sep
    intro c c' hcc
    have hlim : Tendsto (fun n => Real.exp (σ * (transDataR Sel hm n).Tm) / 2) (𝔘 : Filter ℕ) atTop :=
      (h.tendsto_exp_mul_Tm h.σ_pos).atTop_div_const two_pos
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [hQ] with n hn
    show _ ≤ ‖centre Sel hm G n c - centre Sel hm G n c'‖ /
      max (A Sel hm θ σ ν C₁ C₂ G R n c) (A Sel hm θ σ ν C₁ C₂ G R n c')
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
    have hs := centre_sep Sel hm θ σ ν C₁ C₂ G R hn h.θσ_le hθ1.le (hk n) hcc
    set p := Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c)
    set p' := Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c')
    have hmax : max (A0 Sel hm θ G n c) (A0 Sel hm θ G n c') = 2 * max p p' / T.k n (m + 1) := by
      unfold A0
      rcases le_total p p' with hp | hp
      · rw [max_eq_right hp, max_eq_right (by gcongr; exact (hk n).le)]
      · rw [max_eq_left hp, max_eq_left (by gcongr; exact (hk n).le)]
    have hp0 : 0 < max p p' := lt_max_of_lt_left (Cut.physA_pos _)
    have hmin : Real.exp (σ * (transDataR Sel hm n).Tm) ≤ Real.exp (σ *
        min ((transDataR Sel hm n).T (cn Sel hm G n c)) ((transDataR Sel hm n).T (cn Sel hm G n c'))) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_min (hTc n hn c) (hTc n hn c')) hσ)
    have hkn := hk n
    rw [hmax, le_div_iff₀ (div_pos (mul_pos two_pos hp0) hkn)]
    calc Real.exp (σ * (transDataR Sel hm n).Tm) / 2 * (2 * max p p' / T.k n (m + 1))
        = Real.exp (σ * (transDataR Sel hm n).Tm) * max p p' / T.k n (m + 1) := by ring
      _ ≤ _ := by gcongr
      _ ≤ _ := hs
  · -- sA_large
    intro c
    refine tendsto_atTop_mono' _ ?_ ((h.tendsto_exp_mul_Tm hθ0).const_mul_atTop two_pos)
    filter_upwards [hQ] with n hn
    show 2 * Real.exp (θ * (transDataR Sel hm n).Tm) ≤ sC Sel hm G n c * A Sel hm θ σ ν C₁ C₂ G R n c
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, hsA]
    gcongr
    exact hTc n hn c
  · -- wf
    intro i
    obtain ⟨bw, hbw', hcb⟩ := hcore i
    have hO0 : ∀ n (ξ : Plane), 0 ≤ {ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
        (rescale (A Sel hm θ σ ν C₁ C₂ G R n i)⁻¹ (centre Sel hm G n i)
          ((closedBall (centre Sel hm G n i) (A Sel hm θ σ ν C₁ C₂ G R n i)).indicator
            ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))) ξ :=
      fun n ξ => Set.indicator_nonneg (fun z _ => Cut.CutData.rescale_nonneg (fun y =>
        Set.indicator_nonneg (fun w _ => Set.indicator_nonneg (fun v _ => hV0 n v) w) y) _ _ z) ξ
    refine squeeze_zero' ?_ ?_ (by simpa using hbw'.div_const c)
    · filter_upwards [hcb] with n hn
      exact div_nonneg (lpNorm_nonneg' _ (hO0 n)) hn.2.1.le
    · filter_upwards [hcb] with n hn
      obtain ⟨hn, hγ, hγT, hb, hmem⟩ := hn
      have hai := hain n hn i
      have hA0 := A0_pos Sel hm θ G n (hk n) i
      have hsi := hs n i
      have htpos : 0 < (transDataR Sel hm n).T (cn Sel hm G n i) := by
        have h1 : 0 < (transDataR Sel hm n).Tm := by
          have := h.c_pos
          by_contra hh
          push_neg at hh
          nlinarith
        exact lt_of_lt_of_le h1 (hTc n hn.1 i)
      have hct : c ≤ (transDataR Sel hm n).T (cn Sel hm G n i) * T.γ n := by
        nlinarith [hTc n hn.1 i]
      change lpNorm (T.γ n) ({ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
          (rescale (A Sel hm θ σ ν C₁ C₂ G R n i)⁻¹ (centre Sel hm G n i)
            ((closedBall (centre Sel hm G n i) (A Sel hm θ σ ν C₁ C₂ G R n i)).indicator
              ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))))) / T.γ n ≤
        max (bw n) 0 / c
      rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn.1]
      set F := innerF Sel hm θ σ ν C₁ C₂ G n i with hFdef
      set lam := (sC Sel hm G n i * A0 Sel hm θ G n i)⁻¹ with hlam
      have hlam0 : 0 < lam := inv_pos.2 (mul_pos hsi hA0)
      have hF0 : ∀ X, 0 ≤ F X := fun X => Cut.CutData.rescale_nonneg (fun y =>
        Set.indicator_nonneg (fun z _ => Set.indicator_nonneg (fun w _ =>
          Set.indicator_nonneg (fun v _ => hV0 n v) w) z) y) _ _ X
      have hR0 : ∀ ξ, 0 ≤ rescale lam 0 F ξ := fun ξ => Cut.CutData.rescale_nonneg hF0 _ _ ξ
      have hpt : ∀ ξ, {ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
          (rescale (A0 Sel hm θ G n i)⁻¹ (centre Sel hm G n i)
            ((closedBall (centre Sel hm G n i) (A0 Sel hm θ G n i)).indicator
              ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))) ξ ≤
          rescale lam 0 F ξ := by
        intro ξ
        by_cases hξ : 1 / 2 ≤ ‖ξ‖
        · rw [Set.indicator_of_mem (show ξ ∈ {ξ : Plane | 1 / 2 ≤ ‖ξ‖} from hξ)]
          have hann : centre Sel hm G n i + A0 Sel hm θ G n i • ξ ∈
              {x | ain Sel hm θ σ G n i / 16 ≤ ‖x - centre Sel hm G n i‖} := by
            rw [Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hA0]
            have : ain Sel hm θ σ G n i ≤ A0 Sel hm θ G n i / 2 := hai.1
            have hain0 : 0 < ain Sel hm θ σ G n i := by
              unfold ain; have := hs n i; positivity
            nlinarith
          simp only [hFdef, innerF, rescale, hlam, inv_inv, zero_add, smul_smul]
          rw [show (sC Sel hm G n i)⁻¹ * (sC Sel hm G n i * A0 Sel hm θ G n i) = A0 Sel hm θ G n i by
            field_simp, Set.indicator_of_mem hann]
          apply le_of_eq
          field_simp
        · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : Plane | 1 / 2 ≤ ‖ξ‖} from hξ)]
          exact hR0 ξ
      have hFp : Integrable (fun x => F x ^ Exps.p (T.γ n)) := by
        have := hmem.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
        refine this.congr (Eventually.of_forall fun y => ?_)
        simp [Real.norm_eq_abs, abs_of_nonneg (hF0 y), Exps.p,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + T.γ n)]
      have hRp : Integrable (fun ξ => rescale lam 0 F ξ ^ Exps.p (T.γ n)) := by
        have h1 := (hFp.comp_smul (inv_pos.2 hlam0).ne').const_mul ((lam⁻¹ ^ 2) ^ Exps.p (T.γ n))
        refine h1.congr (Eventually.of_forall fun ξ => ?_)
        simp only [rescale, zero_add]
        rw [Real.mul_rpow (by positivity) (hF0 _)]
      have hlpO : lpNorm (T.γ n) ({ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
          (rescale (A0 Sel hm θ G n i)⁻¹ (centre Sel hm G n i)
            ((closedBall (centre Sel hm G n i) (A0 Sel hm θ G n i)).indicator
              ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))))) ≤
          lpNorm (T.γ n) (rescale lam 0 F) := by
        have hO0' := hO0 n
        rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn.1] at hO0'
        unfold lpNorm potInt
        simp only [Measure.restrict_univ]
        refine Real.rpow_le_rpow (integral_nonneg fun ξ => Real.rpow_nonneg (hO0' ξ) _)
          (integral_mono_of_nonneg (Eventually.of_forall fun ξ => Real.rpow_nonneg (hO0' ξ) _) hRp
            (Eventually.of_forall fun ξ => Real.rpow_le_rpow (hO0' ξ) (hpt ξ)
              (Exps.p_pos hγ).le)) (by have := Exps.p_pos hγ; positivity)
      have hlpR : lpNorm (T.γ n) (rescale lam 0 F) =
          (sC Sel hm G n i * A0 Sel hm θ G n i) ^ (2 * T.γ n / (1 + T.γ n)) * lpNorm (T.γ n) F := by
        unfold lpNorm
        rw [Cells.potInt_rescale hlam0 0 hF0, Real.mul_rpow (Real.rpow_nonneg hlam0.le _)
          (by unfold potInt; exact setIntegral_nonneg MeasurableSet.univ fun x _ =>
            Real.rpow_nonneg (hF0 x) _), ← Real.rpow_mul hlam0.le, hlam,
          Real.inv_rpow (mul_pos hsi hA0).le, ← Real.rpow_neg (mul_pos hsi hA0).le]
        congr 2
        unfold Exps.r Exps.p
        field_simp
      rw [hlpR, hsA n i] at hlpO
      have hX : (2 * Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n i))) ^
          (2 * T.γ n / (1 + T.γ n)) * lpNorm (T.γ n) F ≤
          max (bw n) 0 / (transDataR Sel hm n).T (cn Sel hm G n i) := by
        rw [le_div_iff₀ htpos]; linarith
      calc _ ≤ (2 * Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n i))) ^
            (2 * T.γ n / (1 + T.γ n)) * lpNorm (T.γ n) F / T.γ n := by gcongr
        _ ≤ max (bw n) 0 / (transDataR Sel hm n).T (cn Sel hm G n i) / T.γ n := by gcongr
        _ = max (bw n) 0 / ((transDataR Sel hm n).T (cn Sel hm G n i) * T.γ n) := by rw [div_div]
        _ ≤ max (bw n) 0 / c := div_le_div_of_nonneg_left (le_max_right _ _) h.c_pos hct
  · -- cell_in
    intro n l x hx
    show ‖x - centre Sel hm G n (comp G l)‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n (comp G l)
    by_cases hq : Q Sel hm θ σ ν C₁ C₂ G R n
    · have h1 := hRdef n hq.2.2 l x hx
      rw [← cn_comp, show ∀ i, (transDataR Sel hm n).x i = T.k n (m + 1) • stepXR Sel hm n i from
        fun i => rfl, smul_mem_closedBall_iff (hk n)] at h1
      exact h1.trans (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) _)
    · by_cases hn : TransGoodR Sel hm θ σ ν C₁ C₂ G n
      · have hW : x ∈ (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ := by
          by_contra hxo
          have hsum := congrFun (Pc.sum n) x
          rw [Set.indicator_of_notMem hxo, Finset.sum_apply] at hsum
          have h0 : ∀ l' ∈ Finset.univ, 0 ≤ (Pc.seed n l' + Pc.add n l') x := fun l' _ =>
            add_nonneg (Pc.seed_nonneg n l' x) (Pc.add_nonneg n l' x)
          exact hx (by simpa using
            (Finset.sum_eq_zero_iff_of_nonneg h0).1 hsum.symm l (Finset.mem_univ l))
        rw [stepΩ_of_goodR Sel hm θ σ hn] at hW
        simp only [nextΩR, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, cutClosedR,
          Set.mem_iUnion] at hW
        obtain ⟨i, hi⟩ := hW
        rw [mem_cut_iff Sel hm θ σ G hn.2.2.1 (hk n)] at hi
        exact disc_of_not_Q Sel hm θ σ ν C₁ C₂ G R hq (hk n) _ i hi
      · exact absurd (hcell0 n hn l x) hx
  · exact (step_count hj S ham hm hmj Sel F hwin h G hP Pc hPc).1
  · -- hext
    filter_upwards [hQ] with n hn x hx c
    show A Sel hm θ σ ν C₁ C₂ G R n c ≤ ‖x - centre Sel hm G n c‖
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
    rw [stepΩ_of_goodR Sel hm θ σ hn.1] at hx
    simp only [nextΩR, Set.mem_ofPred_eq, cutClosedR, Set.mem_iUnion, not_exists] at hx
    have := hx (rep G c)
    rw [mem_cut_iff Sel hm θ σ G hn.1.2.2.1 (hk n), comp_rep] at this
    exact (not_le.1 this).le
  · -- disc_sub (conclusion)
    filter_upwards [hQ] with n hn c
    show closedBall (centre Sel hm G n c) (A Sel hm θ σ ν C₁ C₂ G R n c) ⊆ _
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, stepΩ_of_goodR Sel hm θ σ hn.1]
    have := closedBall_subset_nextΩ_complR Sel hm θ σ n (hk n) (rep G c)
    rw [hn.1.2.2.1, ← cn_comp, comp_rep] at this
    exact this
  · -- hdeep
    refine ⟨c, h.c_pos, ?_⟩
    filter_upwards [hQ, h.γT, h.γ_pos] with n hn h1 h2 i
    change c ≤ T.γ n * (transDataR Sel hm n).Tm at h1
    change 0 < T.γ n at h2
    change c / T.γ n ≤ (transDataR Sel hm n).T (cn Sel hm G n i)
    calc c / T.γ n ≤ (transDataR Sel hm n).Tm := by rw [div_le_iff₀ h2]; linarith
      _ ≤ _ := hTc n hn i
  · -- hsmall
    refine ⟨(1 - θ) / 2, by linarith, ?_⟩
    filter_upwards [hQ, h.tendsto_Tm.eventually_ge_atTop (2 * Real.log 2 / (1 - θ))]
      with n hn hM i
    change T.k n (m + 1) * A Sel hm θ σ ν C₁ C₂ G R n i ≤
      Real.exp (-((1 - θ) / 2 * (transDataR Sel hm n).T (cn Sel hm G n i)))
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, hkA]
    set t := (transDataR Sel hm n).T (cn Sel hm G n i)
    have htM : 2 * Real.log 2 / (1 - θ) ≤ t := hM.trans (hTc n hn i)
    have hl : Real.log 2 ≤ (1 - θ) / 2 * t := by
      rw [div_le_iff₀ (by linarith)] at htM; nlinarith
    have h2 : 2 ≤ Real.exp ((1 - θ) / 2 * t) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ _ := Real.exp_le_exp.2 hl
    set E := Real.exp (-((1 - θ) / 2 * t))
    have e1 : Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n i) = E * E := by
      change Real.exp ((θ - 1) * t) = E * E
      simp only [E, ← Real.exp_add]; ring_nf
    have e2 : E * Real.exp ((1 - θ) / 2 * t) = 1 := by
      simp only [E, ← Real.exp_add]; simp
    have hE : 0 < E := Real.exp_pos _
    rw [e1]
    calc 2 * (E * E) ≤ Real.exp ((1 - θ) / 2 * t) * (E * E) := by gcongr
      _ = E * (E * Real.exp ((1 - θ) / 2 * t)) := by ring
      _ = E := by rw [e2, mul_one]
  · -- hsep
    refine ⟨σ / 2, by linarith [h.σ_pos], ?_⟩
    filter_upwards [hQ, h.tendsto_Tm.eventually_ge_atTop (2 * Real.log 2 / σ)] with n hn hM i i' hii
    change Real.exp (σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n i)) * A Sel hm θ σ ν C₁ C₂ G R n i ≤ _
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
    have hs := centre_sep Sel hm θ σ ν C₁ C₂ G R hn h.θσ_le hθ1.le (hk n) hii
    set t := (transDataR Sel hm n).T (cn Sel hm G n i)
    have htM : 2 * Real.log 2 / σ ≤ t := hM.trans (hTc n hn i)
    have h2 : 2 ≤ Real.exp (σ * t / 2) := by
      have hl : Real.log 2 ≤ σ * t / 2 := by
        rw [div_le_iff₀ h.σ_pos] at htM; nlinarith
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ _ := Real.exp_le_exp.2 hl
    have ha := sep_aux (a' := (transDataR Sel hm n).T (cn Sel hm G n i')) h.θσ_le h2
    refine le_trans ?_ hs
    unfold A0 Cut.physA
    rw [show σ / 2 * t = σ * t / 2 by ring, mul_div_assoc', div_le_div_iff_of_pos_right (hk n)]
    exact ha
  · -- hslow
    intro n c
    exact ⟨cn Sel hm G n c, comp_cn Sel hm G n c, rfl⟩
  · -- hpolein
    filter_upwards [hQ] with n hn l
    show ‖stepXR Sel hm n l - centre Sel hm G n (comp G l)‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n (comp G l) / 2
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
    exact polein Sel hm θ σ ν C₁ C₂ G R hn hσ hθσ (hk n) l
  · -- hinner
    refine ⟨fun n c => min (160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) * Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) /
        sC Sel hm G n c) (A Sel hm θ σ ν C₁ C₂ G R n c / 2), σ / 2, by linarith [h.σ_pos], ?_, ?_, ?_, ?_⟩
    · intro n c
      beta_reduce
      have hA := lt_of_lt_of_le (A0_pos Sel hm θ G n (hk n) c) (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) c)
      have := hs n c
      refine ⟨lt_min (by positivity) (by change 0 < A Sel hm θ σ ν C₁ C₂ G R n c / 2; linarith), ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by change A Sel hm θ σ ν C₁ C₂ G R n c / 2 < _; linarith)
    · intro c
      have hlim := (h.tendsto_exp_mul_Tm (sub_pos.2 h.σ_lt_θ)).const_mul_atTop
        (show (0 : ℝ) < 160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) by positivity)
      refine tendsto_atTop_mono' _ ?_ hlim
      filter_upwards [hbig] with n hn
      have hai := hain n hn c
      beta_reduce
      change _ ≤ sC Sel hm G n c * min _ (A Sel hm θ σ ν C₁ C₂ G R n c / 2)
      rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn.1, min_eq_left hai.1, mul_div_assoc',
        mul_div_cancel_left₀ _ (hs n c).ne']
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (hTc n hn.1 c) (by linarith [h.σ_lt_θ]))) (by positivity)
    · filter_upwards [hbig] with n hn c
      have hai := hain n hn c
      beta_reduce
      change σ / 2 * (transDataR Sel hm n).T (cn Sel hm G n c) ≤
        Real.log (A Sel hm θ σ ν C₁ C₂ G R n c / min _ (A Sel hm θ σ ν C₁ C₂ G R n c / 2))
      rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn.1, min_eq_left hai.1]
      exact hai.2
    · intro c
      obtain ⟨bw, hbw', hcb⟩ := hcore c
      have hF0 : ∀ n (a : ℝ) (X : Plane), 0 ≤ rescale (sC Sel hm G n c) (centre Sel hm G n c)
          ({x | a / 16 ≤ ‖x - centre Sel hm G n c‖}.indicator
            ((closedBall (centre Sel hm G n c) (A Sel hm θ σ ν C₁ C₂ G R n c)).indicator
              ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))) X :=
        fun n a X => Cut.CutData.rescale_nonneg (fun y => Set.indicator_nonneg (fun z _ =>
          Set.indicator_nonneg (fun w _ => Set.indicator_nonneg (fun v _ => hV0 n v) w) z) y) _ _ X
      refine squeeze_zero' ?_ ?_ hbw'
      · filter_upwards [hbig] with n hn
        beta_reduce
        refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (by
          have := hs n c
          have := lt_of_lt_of_le (A0_pos Sel hm θ G n (hk n) c) (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) c)
          change 0 ≤ sC Sel hm G n c * A Sel hm θ σ ν C₁ C₂ G R n c
          positivity) _)) (lpNorm_nonneg' _ (hF0 n _))
        change 0 ≤ (transDataR Sel hm n).T (cn Sel hm G n c)
        exact ht0 n hn.1 c
      · filter_upwards [hcb] with n hn
        obtain ⟨hn, hγ, -, hb, -⟩ := hn
        have hai := hain n hn c
        beta_reduce
        have hq : 2 / Exps.Q (T.γ n) = 2 * T.γ n / (1 + T.γ n) := by
          unfold Exps.Q; field_simp
        change Real.log (sC Sel hm G n c / T.k n (m + 1)) *
            (sC Sel hm G n c * A Sel hm θ σ ν C₁ C₂ G R n c) ^ (2 / Exps.Q (T.γ n)) *
            lpNorm (T.γ n) (rescale (sC Sel hm G n c) (centre Sel hm G n c)
              ({x | min (ain Sel hm θ σ G n c) (A Sel hm θ σ ν C₁ C₂ G R n c / 2) / 16 ≤
                ‖x - centre Sel hm G n c‖}.indicator
                ((closedBall (centre Sel hm G n c) (A Sel hm θ σ ν C₁ C₂ G R n c)).indicator
                  ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))))) ≤
          max (bw n) 0
        rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn.1,
          min_eq_left (show ain Sel hm θ σ G n c ≤ A0 Sel hm θ G n c / 2 from hai.1), hsA n c, hq]
        exact hb
  · exact (step_count hj S ham hm hmj Sel F hwin h G hP Pc hPc).2

/-- **The compact components of the next stage**, all new sites retained (`m = b`). -/
theorem step_components {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b : ℕ} (hab : S.a ≤ b)
    (hbj : b < j) (Sel : GroupSeeds T S b) (F : GroupFields S b Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transData Sel) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (b + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGood Sel θ σ ν C₁ C₂ G n)
    (Pc : PoleCells T.γ
        (fun n => (stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (S.npole + (b + 1 - S.a)) (stepX Sel) (stepS Sel))
    (hPc : ∀ᶠ n in (𝔘 : Filter ℕ), TransGood Sel θ σ ν C₁ C₂ G n → ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
        T.k n (b + 1) • x ∈ closedBall ((transData Sel n).x (Cut.cen G (transData Sel n).T l))
          (2 * Cut.physA (transData Sel n).T θ (Cut.cen G (transData Sel n).T l))) :
    ∃ Cc : CutComponents T.γ
        (fun n => (stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G)) (S.npole + (b + 1 - S.a))
        (stepX Sel) (stepS Sel) (fun n l => Pc.seed n l + Pc.add n l),
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n, ∀ i,
        Cc.A n i ≤ ‖x - Cc.centre n i‖) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, closedBall (Cc.centre n i) (Cc.A n i) ⊆
        (stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ) ∧
      (∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        c / T.γ n ≤ Real.log (Cc.sC n i / T.k n (b + 1))) ∧
      (∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
        T.k n (b + 1) * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / T.k n (b + 1))))) ∧
      (∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
        Real.exp (κ * Real.log (Cc.sC n i / T.k n (b + 1))) * Cc.A n i ≤
          ‖Cc.centre n i - Cc.centre n i'‖) ∧
      (∀ n i, ∃ l, Cc.comp l = i ∧ Cc.sC n i = stepS Sel n l) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
        ‖stepX Sel n l - Cc.centre n (Cc.comp l)‖ ≤ Cc.A n (Cc.comp l) / 2) ∧
      (∃ A' : ℕ → Fin Cc.nc → ℝ, ∃ c₀ > 0,
        (∀ n i, 0 < A' n i ∧ A' n i < Cc.A n i) ∧
        (∀ i, Tendsto (fun n => Cc.sC n i * A' n i) (𝔘 : Filter ℕ) atTop) ∧
        (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
          c₀ * Real.log (Cc.sC n i / T.k n (b + 1)) ≤ Real.log (Cc.A n i / A' n i)) ∧
        ∀ i, IsO1 fun n => Real.log (Cc.sC n i / T.k n (b + 1)) *
          (Cc.sC n i * Cc.A n i) ^ (2 / Exps.Q (T.γ n)) *
          lpNorm (T.γ n) (rescale (Cc.sC n i) (Cc.centre n i)
            ({x | A' n i / 16 ≤ ‖x - Cc.centre n i‖}.indicator
              ((closedBall (Cc.centre n i) (Cc.A n i)).indicator
                ((stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))))) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ),
        kSq ((stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
            (S.npole + (b + 1 - S.a) + 1) = 0 ∧
          ENNReal.ofReal (T.k n b ^ 2 / 2) ≤
            kSq ((stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
              (S.npole + (b + 1 - S.a))) :=
  step_componentsR hj S hab le_rfl hbj hbj.le Sel F.toR hwin h G hP Pc hPc

end LTFixedRank
