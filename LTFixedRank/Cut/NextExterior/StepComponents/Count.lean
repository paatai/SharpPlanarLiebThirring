import LTFixedRank.Cut.NextExterior.StepComponents.Construction
import LTFixedRank.Cut.NextExterior.StepComponents.CountAux

/-!
# The compact components of the next stage: counts (interface)

The `count` field of the `CutComponents` record built in `Construction.lean`, and the global counts
of the next exterior potential, from one application of `cut_counts` (`Counts.lean`) with
`V = T.V n` and the cells `Pc.seed + Pc.add` of `step_cells`.

Route (see `internal/step-components-status.md` in the Project store):
* eigenfunctions: the retained levels `≤ m` of `T.el n`, `idx` the identity
  `Fin (npole + (m + 1 - a)) → Fin m` (`S.npole_eq`); `hmark` from `GroupStage.native` (old pole
  `l` has native `k_g`, `g ≥ l + 1`) and `k_m ≤ k_{a+j}` for the retained new sites;
* `hmass`: `GroupFieldsR.mass_decay` (`m < j`) on the next exterior (it lies in the old exterior and in
  `deepSet` at depth `e^{θ T_m}`, from `polein`);
* `hHS`: `poleCells_hs` (native) converted to physical units, `ρ_phys = ρ / s_l`;
* `hsep`: `centre_sep`, `s_C A_C = 2 e^{θ T_C}`;
* `hslow`: `GroupStage.native`; unequal natives have `γ log(s_C/s_l) → ∞` (zero gap), then
  `PoleCells.ρ_log` gives `u ρ_phys → ∞` at `u = s_C/2` and the cell is Birman–Schwinger negligible;
* the global count is read off at the slowest pole momentum `k_m`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

open StepComp in
theorem step_count {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b m : ℕ}
    (ham : S.a ≤ m) (hm : m ≤ b) (hmj : m < j) (Sel : GroupSeeds T S b)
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
    (hPc : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n →
      cellR Sel hm θ σ ν C₁ C₂ G Pc n) :
    (∀ i : Fin (nc G), ∀ᶠ n in (𝔘 : Filter ℕ),
      ENNReal.ofReal (sC Sel hm G n i ^ 2 / 4) ≤
          kSq ((closedBall (centre Sel hm G n i)
              (A Sel hm θ σ ν C₁ C₂ G (cellR Sel hm θ σ ν C₁ C₂ G Pc) n i)).indicator
            ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))
            (Finset.univ.filter fun l => comp G l = i).card ∧
        kSq ((closedBall (centre Sel hm G n i)
              (A Sel hm θ σ ν C₁ C₂ G (cellR Sel hm θ σ ν C₁ C₂ G Pc) n i)).indicator
            ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)))
          ((Finset.univ.filter fun l => comp G l = i).card + 1) = 0) ∧
    (∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
          (S.npole + (m + 1 - S.a) + 1) = 0 ∧
        ENNReal.ofReal (T.k n m ^ 2 / 2) ≤
          kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
            (S.npole + (m + 1 - S.a))) := by
  classical
  have ha1 := S.one_le_a
  have hk : ∀ n, 0 < T.k n (m + 1) := fun n =>
    stepK_pos T (by omega) n (show 1 ≤ m + 1 by omega) hmj
  have hσ : 0 ≤ σ := h.σ_pos.le
  have hθσ : θ - σ ≤ 1 := by linarith [h.θσ_le, h.σ_pos]
  set R := cellR Sel hm θ σ ν C₁ C₂ G Pc with hRd
  have hR : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n → R n := hPc
  have hRdef : ∀ n, R n → ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
      T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
        (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l)) :=
    fun _ h => h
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
  have hcell0 : ∀ n, ¬ TransGoodR Sel hm θ σ ν C₁ C₂ G n →
      ∀ l x, Pc.seed n l x + Pc.add n l x = 0 := by
    intro n hn l x
    have hsum := congrFun (Pc.sum n) x
    rw [stepΩ_of_badR Sel hm θ σ hn, Set.compl_univ, Set.indicator_empty, Finset.sum_apply] at hsum
    have h0 : ∀ l' ∈ Finset.univ, 0 ≤ (Pc.seed n l' + Pc.add n l') x := fun l' _ =>
      add_nonneg (Pc.seed_nonneg n l' x) (Pc.add_nonneg n l' x)
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 hsum.symm l (Finset.mem_univ l)
    simpa using this
  have hθ1 : θ < 1 := by linarith [h.θσ_le, h.σ_pos]
  have hTc : ∀ n, Q Sel hm θ σ ν C₁ C₂ G R n → ∀ c,
      (transDataR Sel hm n).Tm ≤ (transDataR Sel hm n).T (cn Sel hm G n c) :=
    fun n hn c => hn.1.1.Tm_le _
  have hsl : ∀ n l, 0 < stepSR Sel hm n l := fun n l => stepS_posR Sel hm hmj ham n l
  have hs : ∀ n c, 0 < sC Sel hm G n c := fun n c => hsl n _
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
  -- the cells
  set cell : ℕ → Fin (S.npole + (m + 1 - S.a)) → Plane → ℝ := fun n l => Pc.seed n l + Pc.add n l
    with hcelldef
  have hsum : ∀ n, ∑ l, cell n l =
      (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n) :=
    fun n => (Pc.sum n).symm
  have hV0 : ∀ n y, 0 ≤ T.V n y := fun n => (V_admissible T n).2.1
  have hle : ∀ n x, ∑ l, cell n l x ≤ T.V n x := by
    intro n x
    rw [← Finset.sum_apply, hsum n]
    by_cases hx : x ∈ (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hV0 n x
  -- the natives `s_l = k_{g_l}`
  obtain ⟨g, hg1, hgm, hz, hsg, hmk⟩ : ∃ g : Fin (S.npole + (m + 1 - S.a)) → ℕ,
      (∀ l, 1 ≤ g l) ∧ (∀ l, g l ≤ m) ∧ (∀ l l', g l < g l' → T.ZeroGap (g l)) ∧
      (∀ n l, stepSR Sel hm n l = T.k n (g l)) ∧
      (∀ l : Fin (S.npole + (m + 1 - S.a)), (l : ℕ) + 1 ≤ g l) := by
    set g₀ : Fin S.npole → ℕ := fun l => Classical.choose (S.native l)
    have hg₀ : ∀ l : Fin S.npole, (l : ℕ) + 1 ≤ g₀ l ∧ g₀ l < S.a ∧ T.ZeroGap (g₀ l) ∧
        ∀ n, S.s n l = T.k n (g₀ l) := fun l => Classical.choose_spec (S.native l)
    refine ⟨Fin.append g₀ (fun _ => m), fun l => ?_, fun l => ?_, fun l l' hll' => ?_,
      fun n l => ?_, fun l => ?_⟩
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Fin.append_left]; have := (hg₀ l).1; omega
      · simp only [Fin.append_right]; omega
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Fin.append_left]; have := (hg₀ l).2.1; omega
      · simp only [Fin.append_right]; exact le_rfl
    · have hl' : Fin.append g₀ (fun _ => m) l' ≤ m := by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l'
        · simp only [Fin.append_left]; have := (hg₀ l).2.1; omega
        · simp only [Fin.append_right]; exact le_rfl
      revert hll'
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Fin.append_left]; exact fun _ => (hg₀ l).2.2.1
      · simp only [Fin.append_right]; intro h; omega
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [stepSR, Fin.append_left]; exact (hg₀ l).2.2.2 n
      · simp only [stepSR, Fin.append_right]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Fin.append_left, Fin.val_castAdd]; exact (hg₀ l).1
      · simp only [Fin.append_right, Fin.val_natAdd]
        have := l.2; have := S.npole_eq; omega
  have hgj : ∀ l, g l < j := fun l => lt_of_le_of_lt (hgm l) hmj
  -- the retained eigenfunctions (levels `≤ m`)
  set ι : ∀ n, Fin m → Fin (T.el n).M := fun n i => Fin.cast (T.el_M n).symm (Fin.castLE hmj.le i)
    with hιdef
  have hι : ∀ n, Function.Injective (ι n) := fun n i i' hii' => by
    simpa [ι, Fin.ext_iff] using hii'
  have hιv : ∀ n i, ((ι n i : Fin (T.el n).M) : ℕ) = i := fun n i => rfl
  set κ : ℕ → Fin m → ℝ := fun n i => (T.el n).κ (ι n i) with hκdef
  set e : ℕ → Fin m → H1 := fun n i => (T.el n).e (ι n i) with hedef
  have hκk : ∀ n i, κ n i = T.k n ((i : ℕ) + 1) := fun n i =>
    (T.el n).κ_eq (ι n i) (by rw [hιv]; omega)
  have hN : S.npole + (m + 1 - S.a) = m := by have := S.npole_eq; omega
  set idx : Fin (S.npole + (m + 1 - S.a)) → Fin m := Fin.cast hN with hidxdef
  have hidx : Function.Injective idx := Fin.cast_injective hN
  have hmark : ∀ n l, stepSR Sel hm n l ≤ κ n (idx l) := by
    intro n l
    rw [hsg, hκk]
    exact stepK_antitone T n (by omega) (by simpa [idx] using hmk l)
  -- the mass of the retained eigenfunctions in the next exterior
  have hmass : ∀ ε' > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ∫⁻ x, ENNReal.ofReal ((T.V n x - ∑ l, cell n l x) * toL2 (e n i) x ^ 2) ≤
        ENNReal.ofReal (ε' * κ n i ^ 2) := by
    intro ε' hε'
    obtain ⟨C, hC⟩ := F.mass_decay hmj
    have hinv : Tendsto (fun n => (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop := h.tendsto_inv_γ
    have hpow := Cut.eventually_pow_le_exp hinv 2 (mul_pos (lt_trans h.σ_pos h.σ_lt_θ) h.c_pos)
      one_pos
    have hdec : Tendsto (fun n => (T.γ n)⁻¹ ^ 1 * Real.exp (-(T.γ n)⁻¹)) (𝔘 : Filter ℕ) (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hinv
    filter_upwards [hC, hP, h.γT, hpow, hinv.eventually_ge_atTop 4,
      (tendsto_order.1 hdec).2 (ε' / (|C| + 1)) (by positivity)] with n hCn hn hγT hpw h4 hd i
    change c ≤ T.γ n * (transDataR Sel hm n).Tm at hγT
    have hγn := T.γ_pos n
    set E := nextΩR Sel hm θ σ n
    set y := (T.γ n)⁻¹ ^ 2
    have hEm : MeasurableSet E := measurableSet_nextΩR Sel hm θ σ n
    have hθ0 : 0 < θ := lt_trans h.σ_pos h.σ_lt_θ
    -- depth of the next exterior
    have hy : y ≤ Real.exp (θ * (transDataR Sel hm n).Tm) := by
      have hpw' : y ≤ Real.exp (θ * c * (T.γ n)⁻¹) := by simpa using hpw
      refine hpw'.trans (Real.exp_le_exp.2 ?_)
      have : c / T.γ n ≤ (transDataR Sel hm n).Tm := by rw [div_le_iff₀ hγn]; linarith
      rw [show θ * c * (T.γ n)⁻¹ = θ * (c / T.γ n) by ring]
      exact mul_le_mul_of_nonneg_left this hθ0.le
    have hcl : ∀ x ∈ E, ∀ l, y ≤ stepSR Sel hm n l * ‖x - stepXR Sel hm n l‖ := by
      intro x hx l
      have h1 := clearance_of_nextΩR Sel hm n (hk n) (hsl n) hn.2.2.2.1 hx l
      refine hy.trans (le_trans (Real.exp_le_exp.2 ?_) h1.le)
      exact mul_le_mul_of_nonneg_left (hn.1.Tm_le l) hθ0.le
    have hEdeep : E ⊆ deepSetR S m hm Sel n y := by
      intro x hx
      refine ⟨nextΩ_subsetR Sel hm n hn.1 (h.σ_pos.le.trans h.σ_le_ν) hn.2.2.2.2.2.1 hn.2.2.2.1
        hn.2.1 hx, fun l => ?_, fun l => ?_⟩
      · have := hcl x hx (Fin.castAdd _ l)
        simpa [stepSR, stepXR] using this
      · have := hcl x hx (Fin.natAdd _ l)
        simpa [stepSR, stepXR, seedX, GroupSeeds.X] using this
    have hsumi := hCn y le_rfl E hEm hEdeep
    have hVB := formBounded_of_memLp hγn (V_admissible T n).1 (V_admissible T n).2.2.1
    have hint : Integrable fun x => T.V n x * toL2 (e n i) x ^ 2 :=
      (hVB.1 (e n i) (e n i)).congr (Eventually.of_forall fun x => by ring)
    have hnn : ∀ i' ∈ Finset.univ.filter (fun i' : Fin (T.el n).M => (i' : ℕ) + 1 ≤ m),
        0 ≤ ((T.el n).κ i')⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i') x ^ 2 :=
      fun i' _ => mul_nonneg (by positivity)
        (setIntegral_nonneg hEm fun x _ => mul_nonneg (hV0 n x) (sq_nonneg _))
    have hone := (Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨Finset.mem_univ (ι n i),
      by rw [hιv]; omega⟩)).trans hsumi
    have hκ0 : 0 < κ n i := (T.el n).κ_pos _
    have hI : ∫ x in E, T.V n x * toL2 (e n i) x ^ 2 ≤ ε' * κ n i ^ 2 := by
      have h1 : ∫ x in E, T.V n x * toL2 (e n i) x ^ 2 ≤
          κ n i ^ 2 * (C / T.γ n * Real.exp (-(y / 4))) := by
        have := hone
        change (κ n i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 (e n i) x ^ 2 ≤ _ at this
        rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at this
        exact this
      refine h1.trans ?_
      rw [mul_comm (ε')]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hy4 : Real.exp (-(y / 4)) ≤ Real.exp (-(T.γ n)⁻¹) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        simp only [y]; nlinarith
      have hd' : (T.γ n)⁻¹ * Real.exp (-(T.γ n)⁻¹) * (|C| + 1) < ε' := by
        rw [pow_one] at hd; exact (lt_div_iff₀ (by positivity)).1 hd
      calc C / T.γ n * Real.exp (-(y / 4)) ≤ (|C| + 1) * ((T.γ n)⁻¹ * Real.exp (-(T.γ n)⁻¹)) := by
            rw [div_eq_mul_inv, mul_assoc]
            have : 0 ≤ (T.γ n)⁻¹ * Real.exp (-(y / 4)) := by positivity
            calc C * ((T.γ n)⁻¹ * Real.exp (-(y / 4))) ≤ (|C| + 1) * ((T.γ n)⁻¹ * Real.exp (-(y / 4))) :=
                  mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) this
              _ ≤ _ := by gcongr
        _ ≤ ε' := by linarith
    have hpt : ∀ x, (T.V n x - ∑ l, cell n l x) * toL2 (e n i) x ^ 2 =
        E.indicator (fun x => T.V n x * toL2 (e n i) x ^ 2) x := by
      intro x
      rw [← Finset.sum_apply, hsum n, stepΩ_of_goodR Sel hm θ σ hn]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx]; ring
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.indicator hEm)
      (Eventually.of_forall fun x => Set.indicator_nonneg
        (fun x _ => mul_nonneg (hV0 n x) (sq_nonneg _)) x), integral_indicator hEm]
    exact ENNReal.ofReal_le_ofReal hI
  -- slowest momenta of the components
  have hsC : ∀ n l, sC Sel hm G n (comp G l) ≤ stepSR Sel hm n l := by
    intro n l
    have h1 := Cut.cen_le G (transDataR Sel hm n).T (SimpleGraph.Reachable.refl l)
    rw [← cn_comp] at h1
    have h2 := hsl n (cn Sel hm G n (comp G l))
    have h3 := hsl n l
    show stepSR Sel hm n _ ≤ _
    have := (Real.log_le_log_iff (div_pos h2 (hk n)) (div_pos h3 (hk n))).1 h1
    exact (div_le_div_iff_of_pos_right (hk n)).1 this
  have hsC_eq : ∀ n c, ∃ l, comp G l = c ∧ sC Sel hm G n c = stepSR Sel hm n l :=
    fun n c => ⟨cn Sel hm G n c, comp_cn Sel hm G n c, rfl⟩
  have cell_in : ∀ n l x, cell n l x ≠ 0 →
      ‖x - centre Sel hm G n (comp G l)‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n (comp G l) := by
    intro n l x hx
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
          exact hx (by
            show (Pc.seed n l + Pc.add n l) x = 0
            simpa using (Finset.sum_eq_zero_iff_of_nonneg h0).1 hsum.symm l (Finset.mem_univ l))
        rw [stepΩ_of_goodR Sel hm θ σ hn] at hW
        simp only [nextΩR, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, cutClosedR,
          Set.mem_iUnion] at hW
        obtain ⟨i, hi⟩ := hW
        rw [mem_cut_iff Sel hm θ σ G hn.2.2.1 (hk n)] at hi
        exact disc_of_not_Q Sel hm θ σ ν C₁ C₂ G R hq (hk n) _ i hi
      · exact absurd (hcell0 n hn l x) hx
  -- separation of the component discs
  have hsep : ∀ c c', c ≠ c' → Tendsto (fun n => sC Sel hm G n c *
      (‖centre Sel hm G n c - centre Sel hm G n c'‖ - A Sel hm θ σ ν C₁ C₂ G R n c -
        A Sel hm θ σ ν C₁ C₂ G R n c')) (𝔘 : Filter ℕ) atTop := by
    intro c c' hcc
    have hlim := tendsto_atTop_add_const_right _ (-4) (h.tendsto_exp_mul_Tm h.σ_pos)
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [hQ, (h.tendsto_exp_mul_Tm h.σ_pos).eventually_ge_atTop 4] with n hn h4
    rw [A_of_Q Sel hm θ σ ν C₁ C₂ G R hn, A_of_Q Sel hm θ σ ν C₁ C₂ G R hn]
    have hsp := centre_sep Sel hm θ σ ν C₁ C₂ G R hn h.θσ_le hθ1.le (hk n) hcc
    set p := Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c)
    set p' := Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c')
    have hmin : Real.exp (σ * (transDataR Sel hm n).Tm) ≤ Real.exp (σ *
        min ((transDataR Sel hm n).T (cn Sel hm G n c)) ((transDataR Sel hm n).T (cn Sel hm G n c'))) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_min (hTc n hn c) (hTc n hn c')) hσ)
    have hkn := hk n
    have hp : p ≤ max p p' := le_max_left _ _
    have hp' : p' ≤ max p p' := le_max_right _ _
    have hp0 : 0 < p := Cut.physA_pos _
    have hA0 : A0 Sel hm θ G n c = 2 * p / T.k n (m + 1) := rfl
    have hA0' : A0 Sel hm θ G n c' = 2 * p' / T.k n (m + 1) := rfl
    -- `‖X_c - X_c'‖ - A_c - A_c' ≥ (e^{σ T_m} - 4) p / k₊`
    have hd : (Real.exp (σ * (transDataR Sel hm n).Tm) - 4) * (p / T.k n (m + 1)) ≤
        ‖centre Sel hm G n c - centre Sel hm G n c'‖ - A0 Sel hm θ G n c - A0 Sel hm θ G n c' := by
      rw [hA0, hA0']
      have e1 : (Real.exp (σ * (transDataR Sel hm n).Tm) - 4) * (p / T.k n (m + 1)) ≤
          (Real.exp (σ * (transDataR Sel hm n).Tm) - 4) * (max p p' / T.k n (m + 1)) := by
        gcongr
      have e2 : Real.exp (σ * (transDataR Sel hm n).Tm) * (max p p' / T.k n (m + 1)) ≤
          ‖centre Sel hm G n c - centre Sel hm G n c'‖ := by
        refine le_trans ?_ hsp
        rw [mul_div_assoc']
        gcongr
      have e3 : 2 * p / T.k n (m + 1) + 2 * p' / T.k n (m + 1) ≤ 4 * (max p p' / T.k n (m + 1)) := by
        rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hkn]; linarith
      nlinarith
    have hsAc := hsA n c
    have hT0 : 0 ≤ (transDataR Sel hm n).T (cn Sel hm G n c) := hn.1.2.2.2.2.2.1 _
    have hE1 : 1 ≤ Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c)) :=
      Real.one_le_exp (mul_nonneg (lt_trans h.σ_pos h.σ_lt_θ).le hT0)
    have hsp' : sC Sel hm G n c * (p / T.k n (m + 1)) =
        Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c)) := by
      rw [hA0] at hsAc
      field_simp at hsAc ⊢
      linarith
    calc Real.exp (σ * (transDataR Sel hm n).Tm) + -4
        ≤ (Real.exp (σ * (transDataR Sel hm n).Tm) - 4) *
            Real.exp (θ * (transDataR Sel hm n).T (cn Sel hm G n c)) := by nlinarith
      _ = sC Sel hm G n c * ((Real.exp (σ * (transDataR Sel hm n).Tm) - 4) * (p / T.k n (m + 1))) := by
          rw [← hsp']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (hs n c).le
  -- the slow cells of other components
  have hslow : ∀ c l, comp G l ≠ c → (∀ᶠ n in (𝔘 : Filter ℕ), sC Sel hm G n c ≤ stepSR Sel hm n l) ∨
      Tendsto (fun n => eig (bsMul (cell n l) (sC Sel hm G n c / 2)) 1) (𝔘 : Filter ℕ) (𝓝 0) := by
    intro c l _
    rcases CountAux.native_dichotomy T g hg1 hgj hz (stepSR Sel hm) hsg (comp G) (sC Sel hm G) hsC
      hsC_eq c l with h1 | h1
    · exact Or.inl (Eventually.of_forall h1)
    · right
      refine CountAux.poleCells_slow T.γ_pos T.γ_lim hsl Pc l (fun n => half_pos (hs n c)) ?_
      have h2 : Tendsto (fun n => -(T.γ n * Real.log 2)) (𝔘 : Filter ℕ) (𝓝 0) := by
        simpa using (T.γ_lim.mul_const (Real.log 2)).neg
      refine (h1.atTop_add h2).congr fun n => ?_
      rw [show sC Sel hm G n c / 2 / stepSR Sel hm n l = sC Sel hm G n c / stepSR Sel hm n l / 2 by
        ring, Real.log_div (by have := hs n c; have := hsl n l; positivity) two_ne_zero]
      ring
  have hHS := fun l => CountAux.poleCells_hs_phys T.γ_pos T.γ_lim hsl Pc l
  have H := CountAux.cut_counts_ev T.γ T.γ_pos T.γ_lim T.V (V_admissible T) cell
    (fun n l => Pc.ρ n l / stepSR Sel hm n l) (fun n l => div_pos (Pc.ρ_pos n l) (hsl n l))
    (CountAux.poleCells_admissible T.γ_pos Pc) hle Pc.disjoint hHS (stepSR Sel hm) hsl (comp G)
    (centre Sel hm G) (A Sel hm θ σ ν C₁ C₂ G R) (sC Sel hm G)
    (fun n c => lt_of_lt_of_le (A0_pos Sel hm θ G n (hk n) c)
      (A0_le_A Sel hm θ σ ν C₁ C₂ G R n (hk n) c)) hsC hsC_eq cell_in hsep κ e
    (fun n i => (T.el n).κ_pos _) (fun n => (T.el n).orthonormal.comp _ (hι n))
    (fun n i => (T.el n).eigen _) idx hidx hmark hmass hslow
  refine ⟨fun c => ?_, ?_⟩
  · filter_upwards [H.2 c] with n hn
    rw [hsum n] at hn
    exact hn
  · -- the global count at the slowest pole `k_m`
    have hpos : 0 < m + 1 - S.a := by omega
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin (S.npole + (m + 1 - S.a)), ∀ n, stepSR Sel hm n l₀ = T.k n m :=
      ⟨Fin.natAdd S.npole ⟨0, hpos⟩, fun n => by simp only [stepSR, Fin.append_right]⟩
    filter_upwards [H.1] with n hn
    obtain ⟨h1, h2⟩ := hn
    rw [hsum n] at h1 h2
    refine ⟨h2, ?_⟩
    have hall : (Finset.univ.filter fun l' => stepSR Sel hm n l₀ ≤ stepSR Sel hm n l') =
        Finset.univ := by
      refine Finset.filter_true_of_mem fun l' _ => ?_
      rw [hl₀ n, hsg]
      exact stepK_antitone T n (hg1 l') (hgm l')
    have := h1 l₀
    rw [hall, Finset.card_univ, Fintype.card_fin, hl₀ n] at this
    exact this

end LTFixedRank
