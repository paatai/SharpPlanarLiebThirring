import LTSmallExp.Comparison.TraceExp.AssemblyCore
import LTSmallExp.Comparison.TraceExp.AssemblyPole
import LTSmallExp.Comparison.TraceExp.AssemblyCompactAux
import LTSmallExp.Comparison.Fields.SiteVecUniform

/-!
# Section 10: the summation over the bands, compact case

(paper, lines 1712, 1847–1885.) `CompactBandRemSumStatement` from `AssemblyCore.bandRem_sum` for the
bands `CompactConfig.bandSites g n`, with the poles `p_i = t_i`, the cores `C_i`, the pole fields
`CompactConfig.poleField g κc`, `A = CompactConfig.activeBands g` and
`E_in = E_exc = E_h = E_b = D' = 0`.

## Proof
* The constants: `C_F` the largest of the constants of (fastF), of the diagonal of `F` and of
  (cubes); `c_F`, `c_Q`, `c_o` those of the diagonal of `F`, the coupling and (offsum); `M_c` of
  `coreBounds_of_template`; `c_u, C_u'` of `sitePoleField_bounds` with `R₀ = 20`; `C_M = 1`;
  `c_i = 1`; `β₀ = 1`, `ν₀ = 1/2`, `M ≥ max(M₀, 1)`.
* The identifications hold by definition: `(cc.bandSites g n).fast =
  bandFastSet d (bandMom g n) cc.t`, `(cc.bandSites g n).poleField κc i = cc.poleField g κc i`
  and `cc.offG g κc = AssemblyCore.offG g d cc.t cc.x cc.C (cc.poleField g κc)`; `active_iff`
  from `log(t_i/e^{dn}) = log t_i − dn`; `mem_A` as `mem_Icc_of_abs_log_le`.
* The core bounds by `coreBounds_of_template` (`t_i = pole C_i`); the separation
  `e^{−1}K ≤ A/2 ≤ max(t_i, t_j)|x_i − x_j|` by `CompactConfig.Hyp.pack`, the centers lying in
  the closed supports; the pole field bounds by `CompactConfig.siteHyp`, `sitePoleField_bounds`
  and `pole (C_i + 0) = t_i`.
* `Y₀ = 0`, so the middle operator of `S₀` is the identity; the moments vanish (`Z = 0`);
  `I_i = 0`; `n_exc + Σ|A'_i| = 0` (`CompactConfig.bandData_exc`, `CompactConfig.bandData_excA`);
  the right sides of (col) and the far sums vanish (`CompactConfig.bandExt_colBound`,
  `CompactConfig.bandExt_bSum`), so all the tsums of the inputs are `0`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace AssemblyCompact

/-- **The summation over the bands, compact case** (lines 1712, 1847–1885), from the common
core `AssemblyCore.bandRem_sum`. -/
theorem compactBandRemSum (hF : CompactFastFStatement) (hFd : CompactFDiagStatement)
    (hU : CompactCubesStatement) (hoff : CompactOffsumStatement)
    (hQ : CompactCouplingStatement) : CompactBandRemSumStatement := by
  intro CI hCI
  obtain ⟨Mc, hMc, hcore⟩ := coreBounds_of_template
  refine ⟨1, one_pos, fun β hβ _ => ⟨1 / 2, one_half_pos, fun ν hν hν2 κc hκCI hCJ hcJ hρ hρ1
    hcξ hCξ Cu Cψ C₁ c₁ ε' K W Cb _ _ hC₁ hc₁ hε' hεc hK hW hCb => ?_⟩⟩
  obtain ⟨CFa, hCFa, hFa⟩ := hF β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cF, _, hcF, _, hFb⟩ := hFd β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CFc, hCFc, hUc⟩ := hU β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨co, hco, hoffc⟩ := hoff β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cQ, hcQ, hQc⟩ := hQ β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cu, Cu', hcu, hCu', hpole⟩ :=
    sitePoleField_bounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = max CFa CFc := ⟨_, rfl⟩
  have hCFa' : CFa ≤ CF := hCF ▸ le_max_left _ _
  have hCFc' : CFc ≤ CF := hCF ▸ le_max_right _ _
  obtain ⟨M₀, hM₀⟩ := AssemblyCore.bandRem_sum κc Cu Cψ 1 C₁ c₁ ε' K W Cb Mc cu Cu' 20 CF cF cQ co 1
    (by rw [hκCI]; exact hCI.le) hCJ.le hcJ hC₁ hc₁ hε' hεc hK hW hCb hMc hcu hCu'
    (hCFa.le.trans hCFa') hcF hcQ hco one_pos
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  obtain ⟨c', C, c'', hc', -, -, hcoreM⟩ := hM₀ M (le_of_max_le_left hM)
  have hM1 : 1 ≤ M := le_of_max_le_right hM
  refine ⟨c', hc', ?_⟩
  filter_upwards [hcoreM, hFa ν M hν hν2 hM1, hFb ν M hν hν2 hM1, hUc ν hν hν2, hoffc ν hν hν2,
    hQc ν hν hν2, hpole ν hν hν2, hcore β ν hβ hν hν2, Ioo_mem_nhdsGT one_pos] with
    g hgcore hgF hgFd hgU hgoff hgQ hgpole hgcb hg01
  obtain ⟨hg, hg1⟩ := hg01
  intro ι _ cc h hSV hHyp P hP
  have ht := h.t_pos
  have hb : ∀ n (i : ↥((cc.bandSites g n).active)),
      (cc.bandSites g n).ext.bSum (fun j => cc.t j.1 / bandMom g n) i = 0 :=
    fun n i => cc.bandExt_bSum g hg n _ i
  have hcb : ∀ n (i : ↥((cc.bandSites g n).active)) (z : ℂ),
      (cc.bandSites g n).ext.colBound i z = 0 :=
    fun n i z => cc.bandExt_colBound g hg n i z
  have hin : AssemblyCore.Inputs g M κc Cu Cψ 1 C₁ c₁ ε' Mc cu Cu' 20 CF cF cQ co 1
      (cc.bandSites g) cc.t cc.x cc.C (cc.poleField g κc) P (cc.activeBands g) 0 0 0 0 0 :=
    { g_eq := fun _ => rfl
      κ_eq := fun _ => rfl
      pl_eq := fun _ => rfl
      C_eq := fun _ => rfl
      ext_g := fun _ => rfl
      ext_K := fun _ => rfl
      active_iff := fun n i => mem_active_iff ht n i
      fast_eq := fun _ => rfl
      poleField_eq := fun _ _ => rfl
      mem_A := fun _ _ hi => mem_activeBands hg ht hi
      core := fun j => hgcb (cc.t j) (cc.t j) (cc.x j) (cc.C j) (ht j) (cc.siteHyp h j).core_meas
        (cc.siteHyp h j).core_nonneg (h.template j) (ht j)
        (by rw [div_self (ht j).ne', Real.log_one, abs_zero]; norm_num)
      sep := fun _ _ hjj => sep_of_hyp h hg hg1 hjj
      pole := fun i => by
        have h1 := hgpole (cc.t i) (cc.x i) (cc.C i) 0 (cc.siteHyp h i) (hSV i)
        rw [add_zero] at h1
        exact h1
      hyp := hHyp
      cutoffs := fun n => (hP n).2.2.2
      choice := fun n => ⟨(hP n).1, (hP n).2.1, (hP n).2.2.1⟩
      siteMass_nonneg := fun n k => by
        simp [ExtData.siteMass, BandSites.bandData, CompactConfig.bandSites, CompactConfig.bandExt]
      middle := fun n z _ => by
        have hY : ((cc.bandSites g n).bandData (g ^ M) κc).Y₀ = 0 := by
          funext y
          simp [ExtData.Y₀, ExtData.Xκ, BandSites.bandData, CompactConfig.bandSites,
            CompactConfig.bandExt]
        rw [hY, sqrtMulC_zero]
        simp only [ContinuousLinearMap.comp_zero, add_zero]
        exact ContinuousLinearMap.norm_id_le
      fastF := fun n z hz => by
        have h1 := (hgF ι cc h hSV n z hz).2
        rw [mul_assoc _ _ ((cc.bandSites g n).eSum κc)] at h1
        rw [mul_assoc _ _ ((cc.bandSites g n).eSum κc)]
        exact le_rpow_of_le (schattenPow_nonneg _ _) hCFa hCFa' hg hg1.le h1
      fDiag := fun n k hk => by
        have h1 := hgFd ι cc h hSV n k hk
        rw [cc.bandExt_bSum g hg n (fun j => cc.t j.1 / bandMom g n) ((cc.bandSites g n).enum k),
          mul_zero, sub_zero] at h1
        rw [hb n, mul_zero, sub_zero]
        exact h1
      cubes := fun n => by
        obtain ⟨h1, h2⟩ := hgU ι cc h hSV n
        exact ⟨fun z hz => le_rpow_of_le (schattenPow_nonneg _ _) hCFc hCFc' hg hg1.le (h1 z hz).2,
          fun k => le_rpow_of_le (norm_nonneg _) hCFc hCFc' hg hg1.le (h2 k)⟩
      coupling := hgQ ι cc h hSV
      offsum := by
        rw [add_zero]
        exact hgoff ι cc h hSV
      inner := by simp [CompactConfig.bandSites]
      inner_nonneg := fun _ _ _ => le_rfl
      inner_le := fun _ _ _ => (Real.exp_pos _).le
      exc := by
        have h1 : ∀ n, ((cc.bandSites g n).bandData (g ^ M) κc).exc (P n) = ∅ :=
          fun n => cc.bandData_exc g M κc n (P n)
        have h2 : ∀ n k, ((cc.bandSites g n).bandData (g ^ M) κc).excA (P n) k = 0 :=
          fun n k => cc.bandData_excA g M κc n (P n) k
        simp [h1, h2]
      oneside := by simp [hb, hcb]
      oneside_full := by simp [hb, hcb] }
  have key := hgcore ι (cc.bandSites g) cc.t cc.x cc.C (cc.poleField g κc) P (cc.activeBands g)
    0 0 0 0 0 hin le_rfl le_rfl le_rfl le_rfl le_rfl
  simp only [mul_zero, add_zero] at key
  exact key

end AssemblyCompact

end LTSmallExp.Comparison
