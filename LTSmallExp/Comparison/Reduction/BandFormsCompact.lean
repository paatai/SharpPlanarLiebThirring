import LTSmallExp.Comparison.Reduction.BandFormsGeneral
import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Fields.SiteVecUniform
import LTSmallExp.Comparison.Reduction.CompactSquares
import LTSmallExp.Comparison.Reduction.BandGaps.GapsConst
import LTSmallExp.Comparison.Reduction.BandGaps.Estimate
import LTSmallExp.Comparison.Reduction.CompactGaps.Instance

/-!
# Section 9: (realform) for compact configurations

The band data of a compact configuration satisfy (realform) (lines 1531–1573, 1712): the steps of
`Reduction/BandForms.lean` with `σ = D = R = 0`, `θ = 0`, `Z_κ = 0` and `α = 1`, the packing in
place of the separation.

* `CompactConfig.bandSites_pieces`: for a bounded potential the pieces of a band satisfy the
  hypotheses of the general steps. The well pieces are the templates in band units, the tails,
  inner pieces and residual vanish, and the fast cores have positive mass by the template mass
  bound.
* `CompactRealformSquaresStatement` (completing the squares) and `CompactRealformGapsStatement`
  (the gaps): the two steps of `Reduction/BandForms.lean` which use the configuration, for the
  bands of a compact configuration. The (inner) coupling is void here, since `D_m = 0` and
  `I_i = 0`. Completing the squares (`CompactConfig.realform_squares`) follows from the facts
  of `Reduction/CompactSquares.lean`, with `b = B_t = B_m = 0`. The gaps follow from the gap
  hypotheses of the compact bands (`BandGaps.compact_gapHyp_eventually`) by
  `screen_le_real_eventually` with `C' = 0` (`CompactConfig.inner_coupling`,
  `CompactConfig.realform_gaps_of_gapHyp`).
* `CompactConfig.bandData_realform`: (realform) for the band data, from the general steps
  (Birman–Schwinger with split sources, one restriction per fast site) and the two steps above.
  The coefficient `C_I` of `diag(I_i)` plays no role, since `I_i = 0`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 negCount formIndex)

/-! ### The pieces -/

/-- **The pieces of a band of a compact configuration** (lines 1144–1149, 1531): if `V = Σ C_i`
is bounded, the pieces are measurable, nonnegative and bounded, their sum is the band potential
(the well pieces are the templates in band units, all other pieces vanish), and the fast cores
have positive mass (the template mass bound with `ν < 1`). -/
theorem CompactConfig.bandSites_pieces {ι : Type*} [Fintype ι] (cc : CompactConfig ι)
    {g β ν : ℝ} (hg : 0 < g) (hν : ν < 1) (hh : cc.Hyp g β ν) (hV : BddAbove (Set.range cc.V))
    (n : ℤ) :
    (cc.bandSites g n).PiecesOK ∧
      ∀ j ∈ (cc.bandSites g n).fast,
        0 < mass ((cc.bandSites g n).bs ((cc.bandSites g n).C j)) := by
  classical
  set S := cc.bandSites g n with hS
  have hκ : 0 < S.κ := Real.exp_pos _
  have hbs : ∀ (W : Plane → ℝ) (y : Plane), S.bs W y = (S.κ ^ 2)⁻¹ * W (S.κ⁻¹ • y) :=
    fun _ _ => rfl
  have hbsm : ∀ W : Plane → ℝ, Measurable W → Measurable (S.bs W) := fun W hW =>
    measurable_const.mul (hW.comp (measurable_const_smul _))
  have hbs0 : ∀ W : Plane → ℝ, (∀ y, 0 ≤ W y) → ∀ y, 0 ≤ S.bs W y := fun W hW y =>
    mul_nonneg (by positivity) (hW _)
  have hCm : ∀ i, Measurable (cc.C i) := fun i => (cc.siteHyp hh i).core_meas
  have hC0 : ∀ i y, 0 ≤ cc.C i y := fun i => (cc.siteHyp hh i).core_nonneg
  have hY : ∀ i, S.Y i = cc.C i := fun i =>
    funext fun z => show cc.C i z + 0 = cc.C i z from add_zero _
  have hDin : ∀ j, S.Din j = 0 := fun _ => rfl
  have hwell : ∀ i, S.wellPiece i = S.bs (cc.C i) := by
    intro i
    simp only [BandSites.wellPiece, hY]
    split_ifs <;> rfl
  have htail : ∀ i, S.tailPiece i = 0 := by
    intro i
    funext y
    simp only [BandSites.tailPiece]
    split_ifs
    · show (S.κ ^ 2)⁻¹ * 0 = 0
      exact mul_zero _
    · rfl
  have hvf : ∀ j, S.vfPiece j = 0 := by
    intro j
    funext y
    simp only [BandSites.vfPiece]
    split_ifs
    · show (S.κ ^ 2)⁻¹ * 0 = 0
      exact mul_zero _
    · rfl
  have hmid : S.midPiece = 0 := by
    funext y
    simp only [BandSites.midPiece, hbs, hDin, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
  have hres : S.resPiece = 0 := by
    funext y
    show (S.κ ^ 2)⁻¹ * 0 = 0
    exact mul_zero _
  have hsum : ∀ y, S.pieceSum y = S.bs S.V y := by
    intro y
    simp only [BandSites.pieceSum, hwell, htail, hvf, hmid, hres, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, hbs, ← Finset.mul_sum]
    rfl
  have hmass : ∀ W : Plane → ℝ, mass (S.bs W) = mass W := by
    intro W
    simp only [mass, hbs]
    rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ) W, inv_pow,
      inv_inv, inv_mul_cancel_left₀ (pow_pos hκ 2).ne']
  refine ⟨⟨fun i => ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun i y => ?_, fun i y => ?_,
    fun j y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => (hsum y).ge⟩, fun j _ => ?_⟩
  · rw [hwell]
    exact hbsm _ (hCm i)
  · rw [htail]
    exact measurable_zero
  · rw [hvf]
    exact measurable_zero
  · rw [hmid]
    exact measurable_zero
  · rw [hres]
    exact measurable_zero
  · rw [hwell]
    exact hbs0 _ (hC0 i) y
  · rw [htail]
    exact le_rfl
  · rw [hvf]
    exact le_rfl
  · rw [hmid]
    exact le_rfl
  · rw [hres]
    exact le_rfl
  · obtain ⟨B, hB⟩ := hV
    refine ⟨(S.κ ^ 2)⁻¹ * B, fun y => ?_⟩
    rw [hsum y, hbs]
    exact mul_le_mul_of_nonneg_left (hB ⟨_, rfl⟩) (by positivity)
  · rw [hmass]
    have ht := (hh.template j).abs_mass_sub_le
    rw [mass_rescale (hh.t_pos j)] at ht
    have h1 := (abs_le.1 ht).1
    have hpg : 0 < 4 * Real.pi * g := by positivity
    show 0 < mass (cc.C j)
    nlinarith

/-! ### The steps which use the configuration -/

/-- **Completing the squares, compact case** (lines 1536–1559, 1712): `fastRedForm ≤ screenForm`
on the bands of a compact configuration, as in `RealformSquaresStatement`. There are no tails
and no very fast inner pieces, so only the fast neutrals are paired with `w` (cost
`Σ m_j Var_{μ_j⁰} w`, by (variance)); `θ = 0`, `Z_κ = 0` and `u = 0`. -/
def CompactRealformSquaresStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ Cs cs : ℝ, 0 < Cs ∧ 0 < cs ∧ ∀ M : ℝ, 0 < M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ (n : ℤ) (x : ℝ), x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
          ∀ f : BandSrc ι,
            (cc.bandSites g n).fastRedForm x f f ≤
              (cc.bandSites g n).screenForm (g ^ M) κc Cs cs x f

/-- **The gaps, compact case** (lines 1438–1449, 1561–1573, 1712): `screenForm ≤ realForm (Φ f)`
on the bands of a compact configuration, as in `RealformGapsStatement`. The (inner) coupling is
void (`D_m = 0`, `I_i = 0`), the exterior couplings vanish (`R = 0`, `θ = 0`, `Z_κ = 0`), and the
off-site interactions are controlled by the packing. -/
def CompactRealformGapsStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.CI →
    ∀ Cs cs : ℝ, 0 < Cs → 0 < cs →
    ∃ CJ cJ M₁ : ℝ, 0 < CJ ∧ 0 < cJ ∧ ∀ M : ℝ, M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ (n : ℤ) (x : ℝ), x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
          ∀ f : BandSrc ι,
            (cc.bandSites g n).screenForm (g ^ M) κc Cs cs x f ≤
              ((cc.bandSites g n).bandData (g ^ M) { κc with CJ := CJ, cJ := cJ }).realForm
                Finset.univ x ((cc.bandSites g n).Φ κc x f) ((cc.bandSites g n).Φ κc x f)

/-- **Completing the squares, compact case** (lines 1536–1559, 1712): the band estimate
`SquaresData.fastRedForm_le` with `ε = 1/400`, `a = e^{−c'/g}`, `b = 0`, `B_c = C/g`,
`B_t = B_m = 0`, `C_s = 2`, `c_s = c'/2` and `λ = g^M`, where `c'` is the constant of (variance);
(tails) and (very) hold with any factor, and the geometric facts are `compact_squaresGeom`. -/
theorem CompactConfig.realform_squares : CompactRealformSquaresStatement := by
  intro β hβ
  obtain ⟨ν₁, hν₁, c', hc', hvarev⟩ := compact_varianceB β hβ (1 / 400) (by norm_num)
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ (by norm_num), fun ν hν hνle κc hρ _ _ hCξ => ?_⟩
  have hνv : ν ≤ ν₁ := hνle.trans (min_le_left _ _)
  have hν2 : ν ≤ 1 / 2 := hνle.trans (min_le_right _ _)
  refine ⟨2, c' / 2, two_pos, half_pos hc', fun M hM => ?_⟩
  obtain ⟨C, hC, hgeomev⟩ := compact_squaresGeom β ν hβ hν hν2 κc hρ
  have hA := Squares.eventually_exp_neg_rpow_le (t := c') (p := 1) (q := 39 / 1000) (c' / 2) 3
    hc' one_pos (by norm_num)
  have hH := Squares.eventually_exp_neg_rpow_le (t := c' / 2) (p := 1) (q := 0) 0 3
    (half_pos hc') one_pos one_pos
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), g * (1 + C + κc.Cξ ^ 2) ≤ 1 / 200 := by
    have hpos : 0 < 1 + C + κc.Cξ ^ 2 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (200 * (1 + C + κc.Cξ ^ 2)))]
      with g hg
    have h := hg.2.le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [hvarev, hgeomev, hA, hH, Squares.eventually_rpow_le_sixth hM, hsmall,
    self_mem_nhdsWithin] with g hv hgm hA hH hgM hsmall hg0
  intro ι _ cc hh hsv n x hx f
  have hg0' : (0 : ℝ) < g := hg0
  have hg1 : g ≤ 1 := by nlinarith [mul_nonneg hg0'.le (add_nonneg hC.le (sq_nonneg κc.Cξ))]
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0'.le hg1 (by norm_num)
  have hxlog : -Real.log 2 ≤ x := by
    have := Real.log_two_gt_d9
    linarith [hx.1]
  have hgeo := hgm ι cc hh hsv n x hx
  have hvS := hv ν hν hνv ι cc hh n x hxlog
  obtain ⟨hPO, hmass⟩ := cc.bandSites_pieces hg0' (by linarith) hh hh.V_bdd n
  have hD : (cc.bandSites g n).SquaresData κc x (1 / 400) (Real.exp (-(c' / g))) 0 (C / g) 0 0 :=
    { g_pos := hg0'
      pieces := hPO
      part := hgeo.part
      disj := hgeo.disj
      core_int := hgeo.core_int
      core_mass_pos := hmass
      core_mass_le := hgeo.core_mass_le
      variance := hvS
      tails := cc.tailsB n (Real.exp_pos _).le
      very := cc.veryB n x le_rfl
      core_zero := hgeo.core_zero
      res_zero := hgeo.res_zero
      act_tail := hgeo.act_tail
      act_mass := hgeo.act_mass
      act_int := hgeo.act_int
      xi_meas := hgeo.xi_meas
      xi_le := hgeo.xi_le
      form_off := hgeo.form_off
      form_on := hgeo.form_on
      form_mid := hgeo.form_mid
      qb_le := hgeo.qb_le
      qb_nonneg := hgeo.qb_nonneg
      ugram := fun f U hU => (cc.bandSites g n).ugram_le κc x hgeo.xi_real f U hU }
  have haE : Real.exp (-(c' / g)) ≤ g ^ 3 * Real.exp (-(c' / 2 * Scales.K g)) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hA
    exact hA
  have hH3 : Real.exp (-(c' / 2 / g)) ≤ g ^ 3 := by
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hH
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hH
    exact hH
  have haH : Real.exp (-(c' / g)) ≤ g ^ 3 * Real.exp (-(c' / 2 / g)) := by
    have e : Real.exp (-(c' / g)) = Real.exp (-(c' / 2 / g)) * Real.exp (-(c' / 2 / g)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hH3 (Real.exp_pos _).le
  have hK : 0 ≤ Scales.K g := Real.rpow_nonneg hg0'.le _
  have hE1 : Real.exp (-(c' / 2 * Scales.K g)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos hc').le hK))
  have h0E : (0 : ℝ) ≤ g ^ 3 * Real.exp (-(c' / 2 * Scales.K g)) := by positivity
  have hsf0 : 0 ≤ (cc.bandSites g n).srcFactor κc := by
    show 0 ≤ κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi * g)
    positivity
  have hsf : (cc.bandSites g n).srcFactor κc * g ≤ 3 * κc.Cξ := by
    have e : (cc.bandSites g n).srcFactor κc * g =
        κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi) := by
      show κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi * g) * g = _
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : Real.exp (-(2 / (3 * g))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 hCξ.le
    have h3 := mul_lt_mul_of_pos_right Real.pi_gt_three hCξ
    nlinarith
  obtain ⟨ha, hb, hcN, hcU, hcR, hlN, hlU⟩ := Squares.squares_consts hg0' hsmall hC haE haH h0E
    le_rfl h0E le_rfl h0E (Real.exp_pos _) hE1 (Real.exp_pos _) hsf0 hsf
  refine hD.fastRedForm_le f (lam := g ^ M) (Cs := 2) (cs := c' / 2) hg1 (by norm_num)
    (by norm_num) (Real.exp_pos _).le ha le_rfl hb (Real.rpow_nonneg hg0'.le _) hgM
    (div_nonneg hC.le hg0'.le) le_rfl le_rfl hcN hcU hcR ?_ hlU
  have e : g ^ (-(2 : ℝ)) = (g ^ 2)⁻¹ := by
    rw [Real.rpow_neg hg0'.le, Real.rpow_two]
  show _ ≤ 2 * g ^ (-(2 : ℝ))
  rw [e]
  exact hlN

/-- **(inner), compact case**: the coupling of `D_m` to the active fields is void, since
`D_m = 0` and `I_i = 0`, so it holds with `C' = 0` for any coefficient `A_g C_I ≥ 0`. -/
theorem CompactConfig.inner_coupling {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}
    (n : ℤ) (κc : BandConsts) (x : ℝ) {Ag : ℝ} (hAg : 0 ≤ Ag) (hCI : 0 ≤ κc.CI) :
    ∃ C' : ℝ, C' ≤ Ag * κc.CI ∧ ∀ c : ι → ℝ,
      ∫ y, (cc.bandSites g n).midPiece y *
          ((∑ i ∈ (cc.bandSites g n).active, c i • reL2 ((cc.bandSites g n).actField κc i x) :
            L2) : Plane → ℝ) y ^ 2 ≤
        C' * ∑ i ∈ (cc.bandSites g n).active, (cc.bandSites g n).innerW i * c i ^ 2 := by
  refine ⟨0, mul_nonneg hAg hCI, fun c => ?_⟩
  rw [cc.bandSites_midPiece]
  simp

/-- **The gaps, compact case, from the gap hypotheses** (lines 1438–1449, 1561–1573, 1712):
`screen_le_real_eventually` with the estimate `screen_le_real`, applied to the gap hypotheses of
the compact bands (gaps `min(c₁, 1)`, `c₂dg` and `1/2`) and the void (inner) coupling. -/
theorem CompactConfig.realform_gaps_of_gapHyp (hgap : BandGaps.CompactGapHypStatement) :
    CompactRealformGapsStatement := by
  obtain ⟨c₁, c₂, C₀, c'', hc₁, hc₂, hC₀, hc'', hG⟩ := hgap
  intro β hβ
  obtain ⟨ν₀, hν₀, hGβ⟩ := hG β hβ
  refine ⟨ν₀, hν₀, fun ν hν hνν κc hρ _ hcξ hCξ hCI Cs cs hCs hcs => ?_⟩
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, hev⟩ :=
    BandGaps.screen_le_real_eventually BandGaps.screen_le_real hc₁ hc₂ hC₀ hc'' hCI hCs hcs
  refine ⟨CJ, cJ, M₁, hCJ, hcJ, fun M hM => ?_⟩
  filter_upwards [hev M hM, hGβ ν hν hνν κc hρ hcξ hCξ] with g hS hGg
  intro ι _ cc hh hsv n x hx f
  exact hS (cc.bandSites g n) ν β x rfl (hGg ι cc hh hsv n x hx)
    (cc.inner_coupling n κc x (by positivity) hCI.le) f

/-- **The gaps, compact case** (lines 1438–1449, 1561–1573, 1712): the bands of a compact
configuration satisfy the gap hypotheses (`BandGaps.compact_gapHyp_eventually`). -/
theorem CompactConfig.realform_gaps : CompactRealformGapsStatement :=
  CompactConfig.realform_gaps_of_gapHyp BandGaps.compact_gapHyp_eventually

/-! ### (realform) -/

/-- **(realform)** for the band data of a compact configuration (lines 1531–1573, 1712), from the
steps: `N_V(e^x) ≤ n_+(bandSrcForm) ≤ #fast + n_+(fastRedForm) ≤ #fast + n_+(realForm) ≤
#fast + n_≥(realForm)`, the third inequality along `Φ`. The quantifiers are those of
`CompactConfig.bandData_hyp`; the coefficient `C_I` is arbitrary, since `I_i = 0`. -/
theorem CompactConfig.bandData_realform : ∃ CI₀ : ℝ, 0 < CI₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI →
    ∃ CJ cJ M₁ : ℝ, 0 < CJ ∧ 0 < cJ ∧ ∀ M : ℝ, M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ,
          let D := cc.bandData g M { κc with CJ := CJ, cJ := cJ } n
          ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
            negCount D.V (Real.exp x) ≤ D.nFast + formIndex (Ici 0) (D.realForm Finset.univ x) := by
  refine ⟨1, one_pos, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hsq⟩ := CompactConfig.realform_squares β hβ
  obtain ⟨ν₂, hν₂, hgap⟩ := CompactConfig.realform_gaps β hβ
  refine ⟨min ν₁ (min ν₂ (1 / 2)), lt_min hν₁ (lt_min hν₂ one_half_pos),
    fun ν hν hνν κc hρ hρ1 hcξ hCξ hCI => ?_⟩
  have hν1 : ν ≤ ν₁ := hνν.trans (min_le_left _ _)
  have hν2 : ν ≤ ν₂ := hνν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 : ν < 1 := by
    have := hνν.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hCI0 : 0 < κc.CI := lt_of_lt_of_le (by positivity) hCI
  obtain ⟨Cs, cs, hCs, hcs, hsq2⟩ := hsq ν hν hν1 κc hρ hρ1 hcξ hCξ
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, hgap2⟩ := hgap ν hν hν2 κc hρ hρ1 hcξ hCξ hCI0 Cs cs hCs hcs
  refine ⟨CJ, cJ, max M₁ 1, hCJ, hcJ, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  filter_upwards [hsq2 M hM0, hgap2 M ((le_max_left _ _).trans hM), self_mem_nhdsWithin]
    with g hsq3 hgap3 hg
  intro ι _ cc hh hsv n
  obtain ⟨hPO, hmass⟩ := cc.bandSites_pieces hg hν3 hh hh.V_bdd n
  refine Filter.Eventually.of_forall fun x hx => ?_
  set S := cc.bandSites g n with hS
  set D := S.bandData (g ^ M) { κc with CJ := CJ, cJ := cJ } with hD
  have hle : ∀ f : BandSrc ι,
      S.fastRedForm x f f ≤ D.realForm Finset.univ x (S.Φ κc x f) (S.Φ κc x f) := fun f =>
    (hsq3 ι cc hh hsv n x hx f).trans (hgap3 ι cc hh hsv n x hx f)
  have h3 : formIndex (Ioi 0) (S.fastRedForm x) ≤
      formIndex (Ioi 0) (D.realForm Finset.univ x) := by
    refine formIndex_le_of_le_comp (fun a ha b hab => mem_Ioi.2 (lt_of_lt_of_le ha hab))
      (S.Φ κc x) (fun f _ hf h0 => ?_) hle
    have h := hle f
    simp only [h0, map_zero] at h
    exact lt_irrefl _ (lt_of_lt_of_le hf h)
  have h4 : formIndex (Ioi 0) (D.realForm Finset.univ x) ≤
      formIndex (Ici 0) (D.realForm Finset.univ x) :=
    LTFixedRank.formIndex_mono Ioi_subset_Ici_self
  calc negCount (S.bs S.V) (Real.exp x)
      ≤ formIndex (Ioi 0) (S.bandSrcForm x) := BandSites.negCount_le_formIndex_bandSrcForm hPO x
    _ ≤ S.fast.card + formIndex (Ioi 0) (S.fastRedForm x) :=
      BandSites.formIndex_bandSrcForm_le_fast hPO hg hmass x
    _ ≤ S.fast.card + formIndex (Ici 0) (D.realForm Finset.univ x) :=
      add_le_add le_rfl (h3.trans h4)

end LTSmallExp.Comparison
