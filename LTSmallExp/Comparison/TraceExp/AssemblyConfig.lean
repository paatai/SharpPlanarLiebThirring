import LTSmallExp.Comparison.TraceExp.AssemblyCore
import LTSmallExp.Comparison.TraceExp.AssemblyPole
import LTSmallExp.Comparison.TraceExp.AssemblyCompactAux
import LTSmallExp.Comparison.TraceExp.AssemblyConfigAux
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# Section 10: the summation over the bands of a configuration

(paper, lines 1847–1885.) `BandRemSumStatement` from `AssemblyCore.bandRem_sum` for the bands
`Config.bandSites g c₀ C_Z β n` of a configuration, with the poles `p_i`, the cores `C_i`, the pole
fields `Config.poleField g κc`, `A = Config.activeBands g` and the right sides
`E_in = C_in(g log²(1/g) + β²)(P_in + S)` of (inner), `E_exc = e^{−c_x K}(P_in + S) + g²𝔅` of (exc)
(with `m = 2`, `ε = 1`), `E_h = C_h(1 + T/J)𝔅/J + e^{−c_h K}(ℋ + S + P_in) + e^{−c_h T}𝒫(R)` of
(oneside), `E_b = C_b e^{C_b dT}(1 + T/J)𝔅/J + e^{−c_b K}(ℋ + S + P_in) + e^{−c_b T}𝒫(R)` of its full
version and `D' = S + Σd_i` of (offsum).

## Proof
* The constants: `C_in` of (inner) and `c_i` of its pointwise bound; `β₀ = min(1, 1/(32(2C_I + 1)C_in))`,
  so that `(2C_I + 1)C_in β² ≤ 1/32`; `ν₀ = 1/2`; `C_F` the largest of the constants of (fastF), of
  the diagonal of `F` and of (cubes); `c_F`, `c_Q`, `c_o` those of the diagonal of `F`, the coupling
  and (offsum); `C_M, g₀` of `S₀TraceStatement`; `M_c` of `coreBounds_of_template`; `c_u, C_u'` of
  `sitePoleField_bounds` with `R₀ = 20`; `M ≥ max(M₀, 1)`; `c₀ ≤ 10 min(c_h, c_b)`; the gain `c′`
  of the core and the constant `C(4C_h + C_b + 1)` of `𝔅`.
* The identifications hold by definition: the bands have `g`, `κ_n = e^{dn}`, `p`, `C` and the
  exterior data of the configuration, `(cfg.bandSites g c₀ C_Z β n).poleField κc i =
  cfg.poleField g κc i` and `cfg.offG g κc = AssemblyCore.offG g d p x C (cfg.poleField g κc)`;
  the active and fast sites and the active bands by `AssemblyConfig.mem_active_iff`,
  `AssemblyConfig.fast_eq` and `AssemblyConfig.mem_activeBands`.
* The core bounds by `coreBounds_of_template` and the pole field bounds by `sitePoleField_bounds`,
  through `Config.siteHyp` (`p_i = pole(C_i + σ_i)`); the separation by (i) and `e^{−1}t_i ≤ p_i`;
  the moments are nonnegative since `Z_κ ≥ 0`; the middle operator by `S₀TraceStatement`.
* (fastF), (cubes) with the loss `C_F g^{−C_F}`; the diagonal of `F` with `C_F b_i ≥ C b_i`; the
  coupling, (offsum), (inner), (oneside) and its full version as stated; `n_exc + Σ|A'_i| ≤
  excCost` (`Config.bandData_excCost_le`, `C₁ > 0`) summed by (exc), `ε' ≤ c₁`.
* The right side of the core is absorbed by `AssemblyConfig.absorb`, with `D_* = Σd_i + P_in + S`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace AssemblyConfig

/-- **The summation over the bands** (lines 1847–1885), from the common core
`AssemblyCore.bandRem_sum`. -/
theorem bandRemSum (hF : FastFStatement) (hFd : FDiagStatement) (hU : CubesStatement)
    (hoff : OffsumStatement) (hQ : CouplingStatement) (hS₀ : S₀TraceStatement)
    (hin : InnerSumStatement) (hip : InnerPointStatement) (hexc : ExcStatement)
    (hos : OnesideStatement) (hosf : OnesideFullStatement) : BandRemSumStatement := by
  intro c hc CI hCI
  obtain ⟨Cin, hCin, hinS⟩ := hin c hc
  obtain ⟨ci, hci, hipS⟩ := hip c hc
  obtain ⟨Mc, hMc, hcore⟩ := coreBounds_of_template
  have hA : 0 < (2 * CI + 1) * Cin := mul_pos (by linarith) hCin
  refine ⟨min 1 (1 / (32 * ((2 * CI + 1) * Cin))),
    lt_min one_pos (div_pos one_pos (mul_pos (by norm_num) hA)), fun β hβ hββ =>
    ⟨1 / 2, one_half_pos, fun ν hν hν2 CZ hCZ κc hκCI hCJ hcJ hρ hρ1 hcξ hCξ
      Cu Cψ C₁ c₁ ε' K W Cb _ _ hC₁ hc₁ hε' hεc hK hW hCb => ?_⟩⟩
  have hβA : (2 * CI + 1) * Cin * β ^ 2 ≤ 1 / 32 := by
    have h1 : β ≤ 1 / (32 * ((2 * CI + 1) * Cin)) := hββ.trans (min_le_right _ _)
    have h2 : β ^ 2 ≤ β := by nlinarith [hββ.trans (min_le_left _ _)]
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hA.le
    have e : (2 * CI + 1) * Cin * (1 / (32 * ((2 * CI + 1) * Cin))) = 1 / 32 := by
      field_simp
    linarith
  obtain ⟨CFa, hCFa, hFa⟩ := hF c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cF, CFb, hcF, hCFb, hFb⟩ := hFd c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CFc, hCFc, hUc⟩ := hU c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨co, hco, hoffc⟩ := hoff c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cQ, hcQ, hQc⟩ := hQ c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CM, g₀, -, hg₀, hS⟩ := hS₀ Cu Cψ
  obtain ⟨cx, hcx, hexS⟩ := hexc c hc CZ hCZ C₁ c₁ ε' hC₁ hε' (by linarith)
  obtain ⟨ch, Ch, hch, hCh, hosS⟩ := hos c hc CZ hCZ
  obtain ⟨cb, Cbb, hcb, hCbb, hosfS⟩ := hosf c hc CZ hCZ
  obtain ⟨cu, Cu', hcu, hCu', hpole⟩ :=
    sitePoleField_bounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = max CFa (max CFb CFc) := ⟨_, rfl⟩
  have hCFa' : CFa ≤ CF := hCF ▸ le_max_left _ _
  have hCFb' : CFb ≤ CF := hCF ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCFc' : CFc ≤ CF := hCF ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨M₀, hM₀⟩ := AssemblyCore.bandRem_sum κc Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' 20 CF cF cQ
    co ci (by rw [hκCI]; exact hCI.le) hCJ.le hcJ hC₁ hc₁ hε' hεc hK hW hCb hMc hcu hCu'
    (hCFa.le.trans hCFa') hcF hcQ hco hci
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  obtain ⟨c', C, c'', hc', hC, hc'', hcoreM⟩ := hM₀ M (le_of_max_le_left hM)
  have hM1 : 1 ≤ M := le_of_max_le_right hM
  refine ⟨10 * min ch cb, mul_pos (by norm_num) (lt_min hch hcb), fun c₀ hc₀ hc₀s => ?_⟩
  refine ⟨c', C * (4 * Ch + Cbb + 1), hc', mul_pos hC (by linarith), fun ε hε => ?_⟩
  filter_upwards [hcoreM, hFa ν c₀ CZ M hν hν2 hc₀ hCZ hM1, hFb ν c₀ CZ M hν hν2 hc₀ hCZ hM1,
    hUc ν c₀ CZ hν hν2 hc₀ hCZ, hoffc ν c₀ CZ hν hν2 hc₀ hCZ, hQc ν c₀ CZ hν hν2 hc₀ hCZ,
    hpole ν hν hν2, hcore β ν hβ hν hν2, Config.siteHyp c β ν c₀ hc, hinS β ν c₀ hβ.le,
    hipS β ν c₀ hβ.le, hexS β ν c₀ 2 1 one_pos, hosS β ν c₀ hβ hc₀, hosfS β ν c₀ hβ hc₀,
    absorb hCI.le hCin hβA hC hCh hCbb hcx hch hcb hc'' hc₀s hε,
    Ioo_mem_nhdsGT (lt_min one_pos hg₀)] with
    g hgcore hgF hgFd hgU hgoff hgQ hgpole hgcb hgsite hgin hgip hgexc hgos hgosf hgabs hg01
  obtain ⟨hg, hg1⟩ := hg01
  have hg1' : g < 1 := hg1.trans_le (min_le_left _ _)
  have hgg₀ : g ≤ g₀ := hg1.le.trans (min_le_right _ _)
  intro ι _ cfg B hb hh hB hSV hHyp P hP
  have hpl : ∀ i, 0 < cfg.pl g i := Config.pl_pos hg hb hh
  have hs := hgsite ι cfg hb hh
  have hB0 : 0 ≤ B := B_nonneg hb hB
  have hT : 0 < Scales.T₀ g := Real.rpow_pos_of_pos hg _
  have hJ : 0 < Scales.J g := Real.rpow_pos_of_pos hg _
  have hTJ : 0 ≤ 1 + Scales.T₀ g / Scales.J g := add_nonneg zero_le_one (div_nonneg hT.le hJ.le)
  have hP0 := cfg.Pin_nonneg g
  have hS0 := cfg.surplus_nonneg g hg hb
  have hd0 : 0 ≤ ∑ i, cfg.dfc g i := Finset.sum_nonneg fun i _ => cfg.dfc_nonneg g hg hb i
  have hH0 := cfg.HH_nonneg g
  have hQ0 : 0 ≤ price g (cfg.R g) := price_nonneg (cfg.R_nonneg g)
  have hPS : 0 ≤ cfg.Pin g + cfg.surplus g := add_nonneg hP0 hS0
  have hHSP : 0 ≤ cfg.HH g + cfg.surplus g + cfg.Pin g := add_nonneg (add_nonneg hH0 hS0) hP0
  have hin' : AssemblyCore.Inputs g M κc Cu Cψ CM C₁ c₁ ε' Mc cu Cu' 20 CF cF cQ co ci
      (cfg.bandSites g c₀ CZ β) (cfg.pl g) cfg.x (cfg.C g) (cfg.poleField g κc) P
      (cfg.activeBands g)
      (Cin * (g * Real.log (1 / g) ^ 2 + β ^ 2) * (cfg.Pin g + cfg.surplus g))
      (Real.exp (-(cx * Scales.K g)) * (cfg.Pin g + cfg.surplus g) + 1 * g ^ 2 * B)
      (Ch * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
        Real.exp (-(ch * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
        Real.exp (-(ch * Scales.T₀ g)) * price g (cfg.R g))
      (Cbb * Real.exp (Cbb * Scales.d₀' g * Scales.T₀ g) *
          (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
        Real.exp (-(cb * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
        Real.exp (-(cb * Scales.T₀ g)) * price g (cfg.R g))
      (cfg.Dprime g) :=
    { g_eq := fun _ => rfl
      κ_eq := fun _ => rfl
      pl_eq := fun _ => rfl
      C_eq := fun _ => rfl
      ext_g := fun _ => rfl
      ext_K := fun _ => rfl
      active_iff := fun n i => mem_active_iff hpl n i
      fast_eq := fun n => fast_eq cfg g n
      poleField_eq := fun _ _ => rfl
      mem_A := fun _ _ hi => mem_activeBands hg hpl hi
      core := fun j => hgcb (cfg.pl g j) (cfg.t j) (cfg.x j) (cfg.C g j) (hb.t_pos j)
        (hs j).core_meas (hs j).core_nonneg (hs j).template (hpl j) (hs j).pole_near
      sep := fun _ _ hjj => sep_of_hyp hh hb.t_pos
        (fun i => exp_neg_one_mul_le (hb.t_pos i) (hpl i) (hs i).pole_near) hjj
      pole := fun i => hgpole (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i) (hs i) (hSV i)
      hyp := hHyp
      cutoffs := fun n => (hP n).2.2.2
      choice := fun n => ⟨(hP n).1, (hP n).2.1, (hP n).2.2.1⟩
      siteMass_nonneg := fun n _ => integral_nonneg fun _ =>
        mul_nonneg (bandExt_Z_nonneg cfg (g := g) (c₀ := c₀) hCZ n _) (Real.exp_pos _).le
      middle := fun n z hz => hS _ _ (P n) (hHyp n) (hP n).2.2.2 hgg₀ z hz
      fastF := fun n z hz => by
        have h1 := (hgF ι cfg hb hh hSV n z hz).2
        rw [mul_assoc _ _ ((cfg.bandSites g c₀ CZ β n).eSum κc)] at h1
        rw [mul_assoc _ _ ((cfg.bandSites g c₀ CZ β n).eSum κc)]
        exact AssemblyCompact.le_rpow_of_le (schattenPow_nonneg _ _) hCFa hCFa' hg hg1'.le h1
      fDiag := fun n k hk => by
        have h1 := hgFd ι cfg hb hh hSV n k hk
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCFb' (Real.rpow_nonneg hg.le M))
          (bSum_nonneg (cfg.bandExt g c₀ CZ n) (fun j => cfg.pl g j.1 / bandMom g n)
            ((cfg.bandSites g c₀ CZ β n).enum k))
        show cF * g ^ M * (cfg.bandSites g c₀ CZ β n).eBand κc
            ((cfg.bandSites g c₀ CZ β n).site k) -
            CF * g ^ M * (cfg.bandExt g c₀ CZ n).bSum (fun j => cfg.pl g j.1 / bandMom g n)
              ((cfg.bandSites g c₀ CZ β n).enum k) ≤ _
        linarith
      cubes := fun n => by
        obtain ⟨h1, h2⟩ := hgU ι cfg hb hh hSV n
        exact ⟨fun z hz => AssemblyCompact.le_rpow_of_le (schattenPow_nonneg _ _) hCFc hCFc' hg
            hg1'.le (h1 z hz).2,
          fun k => AssemblyCompact.le_rpow_of_le (norm_nonneg _) hCFc hCFc' hg hg1'.le (h2 k)⟩
      coupling := hgQ ι cfg hb hh hSV
      offsum := hgoff ι cfg hb hh hSV
      inner := hgin ι cfg hb hh
      inner_nonneg := fun n i _ => innerWeight_nonneg cfg g β n i
      inner_le := fun n i hi => hgip ι cfg hb hh n i hi
      exc := by
        refine le_trans (tsum_le_tsum fun n =>
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) (hgexc ι cfg B hb hh hB)
        have h1 := cfg.bandData_excCost_le (g := g) (c₀ := c₀) (CZ := CZ) (β := β) (M := M) κc
          (P n) n hCZ (by rw [(hP n).1]; exact hC₁.le)
        rw [(hP n).1, (hP n).2.1, (hP n).2.2.1] at h1
        exact h1
      oneside := hgos ι cfg B hb hh hB
      oneside_full := hgosf ι cfg B hb hh hB }
  have key := hgcore ι (cfg.bandSites g c₀ CZ β) (cfg.pl g) cfg.x (cfg.C g) (cfg.poleField g κc)
    P (cfg.activeBands g) _ _ _ _ _ hin'
    (mul_nonneg (mul_nonneg hCin.le (add_nonneg (mul_nonneg hg.le (sq_nonneg _)) (sq_nonneg _)))
      hPS)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le hPS)
      (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg g)) hB0))
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hCh.le hTJ) hB0) hJ.le)
      (mul_nonneg (Real.exp_pos _).le hHSP)) (mul_nonneg (Real.exp_pos _).le hQ0))
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbb.le
      (Real.exp_pos _).le) hTJ) hB0) hJ.le) (mul_nonneg (Real.exp_pos _).le hHSP))
      (mul_nonneg (Real.exp_pos _).le hQ0))
    (add_nonneg hS0 hd0)
  rw [hκCI] at key
  exact key.trans (hgabs (cfg.Pin g) (cfg.surplus g) (∑ i, cfg.dfc g i) (cfg.HH g)
    (price g (cfg.R g)) B hP0 hS0 hd0 hH0 hQ0 hB0)

end AssemblyConfig

end LTSmallExp.Comparison
