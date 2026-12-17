import LTFixedRank.Tree.Split.ChildConstruct

/-!
# The slow-site sum `d⁰` of a child tends to zero

Paper, Section 6.3. For `i` with `l_i ≤ y` and a slow site `s` (`l_s > y`), `d_is ≥ l_s > y` and
`L⁻¹ log(H_1/w) → x_{R-1} ≤ y` (`R = #{l ≤ y}`, sorted lists agree), so `w D_is / e ≥ e^{cL}` and
`K(w D_is / e)² → 0`.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

namespace ChildD0

/-- `d⁰ → 0`: every slow site is at the scale `w e^{cL}` from the sites of rank `≤ y`. -/
theorem d0_tendsto (P : TreeNode C) (E : WideEq P) (y : ℝ)
    (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) : Tendsto (d0 P E y) (𝔘 : Filter ℕ) (𝓝 0) := by
  classical
  set R := (Finset.univ.filter (fun a => E.l a ≤ y)).card with hRdef
  have hc : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hterm : ∀ i ∈ P.sitesWhere (E.l · ≤ y), ∀ s ∈ P.sitesWhere (y < E.l ·),
      Tendsto (fun n => besselK0 (wLow P E y n * ‖C.x n i - C.x n s‖ / Real.exp 1) ^ 2)
        (𝔘 : Filter ℕ) (𝓝 0) := by
    intro i hi s hs
    simp only [TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hs
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hs
    have hab : a ≠ b := by rintro rfl; linarith
    have hR1 : 1 ≤ R := Finset.card_pos.2 ⟨a, by simp [ha]⟩
    have hRc : R ≤ P.sites.card := (Finset.card_filter_le _ _).trans (by simp)
    set a₀ : Fin P.sites.card := ⟨R - 1, by omega⟩ with ha₀
    have hxa : E.x a₀ ≤ y := by
      by_contra hcon
      push Not at hcon
      obtain ⟨σ, hσ⟩ := E.perm
      have hcard : (Finset.univ.filter (fun b => E.x b ≤ y)).card = R := by
        refine Finset.card_equiv σ fun b => ?_
        simp [hσ]
      have hsub : Finset.univ.filter (fun b => E.x b ≤ y) ⊆ Finset.Iio a₀ := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_Iio]
        by_contra hba
        push Not at hba
        exact absurd (hcon.trans_le (E.mono hba)) (not_lt.2 hb)
      have := Finset.card_le_card hsub
      rw [hcard, Fin.card_Iio] at this
      simp only [a₀] at this
      omega
    have hd : y < E.d a b := lt_of_lt_of_le hb ((le_max_right _ _).trans (E.d_ge a b hab))
    set g := (E.d a b - y) / 2 with hg
    have hg0 : 0 < g := by simp only [g]; linarith
    have hnd := (E.tendsto_d a b).eventually (lt_mem_nhds (show E.d a b - g / 2 < E.d a b by linarith))
    have hnx := (E.tendsto_x a₀).eventually (gt_mem_nhds (show E.x a₀ < E.x a₀ + g / 2 by linarith))
    have hbound : ∀ᶠ n in (𝔘 : Filter ℕ),
        besselK0 (wLow P E y n * ‖C.x n (P.siteEmb a) - C.x n (P.siteEmb b)‖ / Real.exp 1) ^ 2 ≤
          Real.exp (-(g * P.width n)) ^ 2 := by
      filter_upwards [hnd, hnx, hL.eventually_gt_atTop (2 / g), P.hyp.root_pos] with n h1 h2 hLn hp
      have hL0 : 0 < P.width n := lt_trans (by positivity) hLn
      have hgL : 2 < g * P.width n := by rwa [div_lt_iff₀ hg0, mul_comm] at hLn
      have hr1 := hp 1 le_rfl hc
      have hrR := hp R hR1 hRc
      have hsa : P.siteEmb a ∈ P.sites := Finset.orderEmbOfFin_mem _ rfl a
      have hsb : P.siteEmb b ∈ P.sites := Finset.orderEmbOfFin_mem _ rfl b
      have hne : P.siteEmb a ≠ P.siteEmb b := fun h => hab (P.siteEmb.injective h)
      have hD : 0 < ‖C.x n (P.siteEmb a) - C.x n (P.siteEmb b)‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n _ hsa _ hsb hne))
      set D := ‖C.x n (P.siteEmb a) - C.x n (P.siteEmb b)‖
      simp only [TreeNode.nd, if_neg hab] at h1
      have h1' : E.d a b - g / 2 < Real.log (P.root n 1 * D) / P.width n :=
        h1.trans_le (min_le_left _ _)
      have hdist : P.dist n a b = D := rfl
      simp only [TreeNode.nx] at h2
      have ha1 : (a₀ : ℕ) + 1 = R := by simp only [a₀]; omega
      rw [ha1] at h2
      rw [lt_div_iff₀ hL0] at h1'
      rw [div_lt_iff₀ hL0] at h2
      have hw : wLow P E y n = P.root n R := rfl
      have hlog : g * P.width n < Real.log (wLow P E y n * D) := by
        have e1 : Real.log (wLow P E y n * D) =
            Real.log (P.root n 1 * D) - Real.log (P.root n 1 / P.root n R) := by
          rw [hw, Real.log_mul hrR.ne' hD.ne', Real.log_mul hr1.ne' hD.ne',
            Real.log_div hr1.ne' hrR.ne']
          ring
        rw [e1]
        nlinarith
      have hwpos : 0 < wLow P E y n * D := mul_pos hrR hD
      have hz : g * P.width n - 1 < Real.log (wLow P E y n * D / Real.exp 1) := by
        rw [Real.log_div hwpos.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
      have hz' : g * P.width n < wLow P E y n * D / Real.exp 1 := by
        have h3 := Real.add_one_le_exp (g * P.width n - 1)
        have h4 := Real.exp_lt_exp.2 hz
        rw [Real.exp_log (div_pos hwpos (Real.exp_pos _))] at h4
        linarith
      have hzpos : 0 < wLow P E y n * D / Real.exp 1 := by linarith
      have hK := besselK0_le_exp_sqrt hzpos
      have hsq : Real.sqrt (Real.pi / (2 * (wLow P E y n * D / Real.exp 1))) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one (by positivity)]
        nlinarith [Real.pi_lt_four]
      have hK1 : besselK0 (wLow P E y n * D / Real.exp 1) ≤ Real.exp (-(g * P.width n)) :=
        hK.trans ((mul_le_of_le_one_right (Real.exp_pos _).le hsq).trans
          (Real.exp_le_exp.2 (by linarith)))
      exact pow_le_pow_left₀ (besselK0_nonneg _) hK1 2
    have hlim : Tendsto (fun n => Real.exp (-(g * P.width n)) ^ 2) (𝔘 : Filter ℕ) (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop hg0)).pow 2
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) hbound hlim
  have hsum : Tendsto (fun n => ∑ i ∈ P.sitesWhere (E.l · ≤ y), ∑ s ∈ P.sitesWhere (y < E.l ·),
      besselK0 (wLow P E y n * ‖C.x n i - C.x n s‖ / Real.exp 1) ^ 2) (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun s hs => hterm i hi s hs
  have := (hL.inv_tendsto_atTop).mul hsum
  rw [zero_mul] at this
  exact this

end ChildD0

end LTFixedRank
