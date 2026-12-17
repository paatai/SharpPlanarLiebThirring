import LTSmallExp.Comparison.Reduction.BandOffsumPCompact
import LTSmallExp.Comparison.TraceExp.AssemblyPole

/-!
# Section 10: (offsum), the slow receivers, compact case: the hypotheses at the receivers

(Paper, lines 1144–1149, 1349–1357, 1737–1775.) The templates of a compact configuration have the
core bounds, and its sites satisfy the hypotheses `OffsumP.PairHyp` of the bound at a receiving
point, with the self energies `e_j = eSelf j`:

* (pack) between a center and a support, with `max`, and with `min` when `s_ij ≥ 2J/g`: the
  (pack) of the supports, and `x_i ∈ tsupport C_i` (as in `CompactConfig.pack_center`);
* the separation `A/2 ≤ max(t_i, t_i')|x_i − x_i'|` of the centers, in the same way;
* the microscopic radius `t_j|y − x_j| ≤ 1` of the cores (`CoreBounds.supp`);
* the witness bound (gain) `cw L(v_ji)²/(g⁻¹ + s_ji) ≤ e_j` for `e^{4d}t_j < t_i`
  (`gain_witness_core`, with the pole field bounds `sitePoleField_bounds`).
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace CompactConfig

/-- **The hypotheses at the receivers, compact case**: the core bounds of the templates and
`OffsumP.PairHyp` with the self energies `eSelf`. -/
theorem eventually_pairHyp : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 →
    0 < κc.cξ → 0 < κc.Cξ → ∃ cw M : ℝ, 0 < cw ∧ 0 < M ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → (∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j)) ∧
        OffsumP.PairHyp g cw cc.t cc.x cc.C (cc.eSelf g κc) := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨M, hM, hcb⟩ := coreBounds_of_template
  obtain ⟨c₁, C₁, hc₁, hC₁, hpf⟩ := sitePoleField_bounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  obtain ⟨cw, hcw, hgain⟩ := gain_witness_core c₁ C₁ 20 M hc₁ hM
  refine ⟨cw, M, hcw, hM, fun ν hν hν2 => ?_⟩
  filter_upwards [hcb β ν hβ hν hν2, hpf ν hν hν2, hgain, self_mem_nhdsWithin]
    with g hcbg hpfg hgaing hg
  have hg : 0 < g := hg
  intro ι _ cc hh hsv
  have hcore : ∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j) := fun j =>
    hcbg (cc.t j) (cc.t j) (cc.x j) (cc.C j) (hh.t_pos j) (cc.siteHyp hh j).core_meas
      (cc.siteHyp hh j).core_nonneg (hh.template j) (hh.t_pos j)
      (by rw [div_self (hh.t_pos j).ne', Real.log_one, abs_zero]; norm_num)
  refine ⟨hcore, ?_⟩
  refine
    { t_pos := hh.t_pos
      e_nonneg := fun i => respEnergy_nonneg (fastWeight_nonneg hg.le hcore _) _
      pack_max := fun i j hij y hy => ?_
      pack_min := fun i j hij hs y hy => ?_
      sep := fun i i' hne => ?_
      core := fun j y hy => ?_
      witness := fun i j hij => ?_ }
  · rw [max_comm]
    exact cc.pack_center hh (Ne.symm hij) hy
  · have hclosed : IsClosed {y' : Plane | Scales.A g / 2 ≤ min (cc.t i) (cc.t j) * dist y y'} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_const.dist continuous_id))
    have hs' : 2 * Scales.J g / g ≤ |Real.log (cc.t j / cc.t i)| := by
      rwa [← inv_div (cc.t i) (cc.t j), Real.log_inv, abs_neg]
    have hsub : Function.support (cc.C i) ⊆
        {y' : Plane | Scales.A g / 2 ≤ min (cc.t i) (cc.t j) * dist y y'} := fun y' hy' => by
      have h := (hh.pack j i (Ne.symm hij) y y' hy hy').2 hs'
      rw [min_comm] at h
      exact h
    exact hclosed.closure_subset_iff.2 hsub (hh.center_mem i)
  · have hclosed : IsClosed {p : Plane × Plane |
        Scales.A g / 2 ≤ max (cc.t i) (cc.t i') * dist p.1 p.2} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_fst.dist continuous_snd))
    have hsub : Function.support (cc.C i) ×ˢ Function.support (cc.C i') ⊆
        {p : Plane × Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t i') * dist p.1 p.2} := by
      rintro ⟨y, y'⟩ ⟨hy, hy'⟩
      exact (hh.pack i i' hne y y' hy hy').1
    have hmem : (cc.x i, cc.x i') ∈
        closure (Function.support (cc.C i) ×ˢ Function.support (cc.C i')) := by
      rw [closure_prod_eq]
      exact ⟨hh.center_mem i, hh.center_mem i'⟩
    have hm := hclosed.closure_subset_iff.2 hsub hmem
    exact hm
  · have ht := hh.t_pos j
    calc cc.t j * dist y (cc.x j) ≤ cc.t j * (1 / (100 * cc.t j)) :=
          mul_le_mul_of_nonneg_left ((hcore j).supp y hy) ht.le
      _ = 1 / 100 := by rw [mul_one_div, div_mul_eq_div_div_swap, div_self ht.ne']
      _ ≤ 1 := by norm_num
  · have hpole : pole (cc.C j + 0) = cc.t j := congrArg pole (add_zero (cc.C j))
    have hu := hpfg (cc.t j) (cc.x j) (cc.C j) 0 (cc.siteHyp hh j) (hsv j)
    rw [hpole] at hu
    exact hgaing ι cc.t cc.x cc.C hcore (Scales.d₀' g) (Scales.d₀'_pos hg).le j i hij
      (cc.poleField g κc j) hu

end CompactConfig

end LTSmallExp.Comparison
