import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.Reduction.BandFormsGeneral
import LTSmallExp.Comparison.Reduction.Squares.Pieces
import LTSmallExp.Comparison.Reduction.InnerCoupling
import LTSmallExp.Comparison.Reduction.BandGaps

/-!
# Section 9: the steps of (realform)

(paper, lines 1417–1460 and 1531–1573.) The inequality (realform) of `RealFormData.Hyp` for the
band data of a configuration (`Reduction/BandData.lean`), split into steps that can be proved
separately:

* `BandSites.negCount_le_bandSrcForm` (Birman–Schwinger with the pieces of `V` as sources):
  `N_V(e^x) ≤ n_+` of the band form `bandSrcForm`;
* `BandSites.bandSrcForm_fast` (one restriction per fast site, lines 1531–1535): `n_+` of the
  band form is at most `#fast + n_+` of `fastRedForm`;
* `realform_squares` (completing the squares against (variance), (tails), (very), lines
  1536–1559): `fastRedForm ≤ screenForm` pointwise;
* `realform_inner` (the (inner) coupling, lines 1453–1460);
* `realform_gaps` (the gaps, (inner) and (res), lines 1438–1449 and 1561–1573):
  `screenForm f ≤ realForm (Φ f)` pointwise;
* `Config.bandData_realform`: (realform) from these steps (proved).

The definitions and the statements of the steps are in `Reduction/BandFormsDefs.lean`.

## Design notes

### Representation
* *Band units.* Everything is in band units (`κ = 1`), with `k = e^x` real and the real resolvent
  `G = LTFixedRank.resolvent 0 (e^x)`, as in `RealFormData.realForm`. The statements (variance),
  (tails), (very) and (res) are in physical units; they enter through the dilation `y ↦ κy`
  (`Config.bandScale`), which preserves masses, Dirichlet integrals, `L²` norms of inputs
  `κ⁻¹f(·/κ)` and the forms.
* *Source tuples.* `BandSrc ι = (ι → L²) × (ι → L²) × (ι → L²) × L² × L²`: the `L²` inputs of the
  well pieces (the core `C_j` for a fast site, the whole well `Y_i` otherwise), of the tails of
  the fast sites, of the very fast inner pieces `D_j` (`a_j > 100K`), of `D_m = Σ_{a_j ≤ 100K} D_j`
  and of `R`. A source is `√P f` for the piece `P`, its penalty `‖f‖²`; in source coordinates of
  a site `hμ` with `f = h√Y/∫Y` this is the penalty `∫h² dμ/∫Y` of the paper.
* *Band form.* `bandSrcForm x f = 2π(⟪Sf, G Sf⟫ − ‖f‖²)`, `S f = Σ √P f_P` (line 1531, multiplied
  by `2π`).
* *One restriction per fast site.* The fast core input is `(b_j/m_j)√C_j + h_j`, `h_j ⊥ √C_j`
  (source `(b_j + h̃_j)μ_j⁰`, `h̃_j` neutral). Replacing `−b_j²/m_j` by `+g⁻¹b_j²` and minimizing in
  `b` gives the Schur complement `⟪Sf', GSf'⟫ − aᵀΓ⁻¹a − ‖f'‖²` with `f' = fastProj f`,
  `a_j = ⟪μ_j⁰, GSf'⟫` and `Γ = g⁻¹ + (⟪μ_j⁰, Gμ_l⁰⟫)`, equal by Woodbury to
  `sup_w(2⟨s,w⟩ − ‖w‖_k² − g Σ |A_j w|²) − ‖f'‖²` (line 1535). The minimizing graph has
  codimension `#fast`.
* *Screened functional.* `screenForm` is a function, not a form: the main energy of the active,
  slow, `D_m` and residual inputs, minus `2πλ E_{k,q}(U + u)`, plus the costs of line 1546 and
  the remainder of line 1550, with constants `Cs, cs`. Here `U = Σ c_i u_i` for the active
  scalars `c_i = ⟪f_i, √Y_i⟫/∫ξ_i dμ_i` (`actCoef`), `u = G√R f_R`, `‖𝒰c‖² = cᵀ(𝒰ᵀ𝒰)c`, and
  `‖f‖²` of the paper is `compNorm`: the active neutral, slow and `D_m` inputs.
* *The map `Φ`.* `Φ f = (c(f), f_R)`, linear; (realform) follows from
  `fastRedForm f f ≤ realForm (Φ f) (Φ f)` by (I1) of `Comparison/Inertia.lean`.

### Formal readings
* `m_j ≤ C g` on fast cores (needed to pay `m_j Var_{μ_j⁰}` with (variance), line 1543) is
  `OneSiteGaps.mass_core_le` through `Config.siteHyp`: `∫C_j ≤ 4πg(1 + ν)`.
* (res) is used in the gap step (`realform_gaps`), where the exterior couplings of the
  complementary variables are completed against half of each gap (line 1568).
* The fixed coefficients of `screenForm` are those the gap step needs: `g` in front of
  `∫θ|f_R|²` (the `o(1)` of line 1546), `1/4` in front of `∫Z_κ u²` (for `C_Z` large),
  `e^{−cs/g}` in front of `‖u‖_k²` (`≤ τ/20` for small `g`).
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 toL2Fun negCount formIndex)
open LTFixedRank.Exps (r)

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-! ### The general steps -/

/-- **Birman–Schwinger with split sources** (line 1531): if the pieces dominate the band
potential, `N_V(e^x) ≤ n_+` of the band form. A test space on which the energy is negative maps
injectively by `φ ↦ (√P φ)_P`, and `⟪Vφ, G_k Vφ⟫ ≥ (∫Vφ²)²/‖φ‖_k² > ∫Vφ²` there. -/
theorem negCount_le_bandSrcForm (hS : S.PiecesOK) (x : ℝ) :
    negCount (S.bs S.V) (Real.exp x) ≤ formIndex (Ioi 0) (S.bandSrcForm x) :=
  negCount_le_formIndex_bandSrcForm hS x

/-- **One restriction per fast site** (lines 1531–1535): with `g > 0` and fast cores of positive
mass, `n_+(bandSrcForm) ≤ #fast + n_+(fastRedForm)`. Replace `−b_j²/m_j` by `+g⁻¹b_j²` (which
increases the form), restrict to the graph of the minimizer in the scalars `b` (codimension
`#fast`, `formIndex_le_comp_add_finrank`), where the form is the Schur complement. -/
theorem bandSrcForm_fast (hS : S.PiecesOK) (hg : 0 < S.g)
    (hm : ∀ j ∈ S.fast, 0 < mass (S.bs (S.C j))) (x : ℝ) :
    formIndex (Ioi 0) (S.bandSrcForm x) ≤ S.fast.card + formIndex (Ioi 0) (S.fastRedForm x) :=
  formIndex_bandSrcForm_le_fast hS hg hm x

end BandSites

/-! ### The steps for configurations -/

/-- The pieces of a band of a configuration (lines 1114–1119, 1418): `C_i, σ_i, D_j, R` are
measurable, nonnegative and bounded, `V ≤ Σ Y_i + Σ D_j + R`, and fast cores have positive mass
(the template mass bound). -/
theorem Config.bandSites_pieces : ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (CZ : ℝ) (n : ℤ),
        (cfg.bandSites g c₀ CZ β n).PiecesOK ∧
        ∀ j ∈ (cfg.bandSites g c₀ CZ β n).fast,
          0 < mass ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C j)) := by
  intro c β ν c₀ hc hβ hν hν2
  filter_upwards [self_mem_nhdsWithin] with g hg
  intro ι _ cfg hb hh CZ n
  classical
  set S := cfg.bandSites g c₀ CZ β n with hS
  have hκ : 0 < S.κ := Real.exp_pos _
  have hbs : ∀ (W : Plane → ℝ) (y : Plane), S.bs W y = (S.κ ^ 2)⁻¹ * W (S.κ⁻¹ • y) :=
    fun _ _ => rfl
  have hbsm : ∀ W : Plane → ℝ, Measurable W → Measurable (S.bs W) := fun W hW =>
    measurable_const.mul (hW.comp (measurable_const_smul _))
  have hbs0 : ∀ W : Plane → ℝ, (∀ y, 0 ≤ W y) → ∀ y, 0 ≤ S.bs W y := fun W hW y =>
    mul_nonneg (by positivity) (hW _)
  have hV0 := hb.V_nonneg
  have hsum : ∀ y, S.pieceSum y = S.bs S.V y := by
    intro y
    have hwt : ∀ i, S.wellPiece i y + S.tailPiece i y = S.bs (cfg.Y g i) y := by
      intro i
      simp only [BandSites.wellPiece, BandSites.tailPiece]
      split_ifs
      · simp only [hbs, Config.Y, Pi.add_apply, mul_add]
        rfl
      · simp only [Pi.zero_apply, add_zero]
        rfl
    have hvf : ∀ j, S.vfPiece j y =
        if j ∈ S.veryFast then S.bs (cfg.D g j) y else 0 := by
      intro j
      simp only [BandSites.vfPiece]
      split_ifs <;> rfl
    have hmid : S.midPiece y =
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ S.veryFast), S.bs (cfg.D g j) y := by
      simp only [BandSites.midPiece, hbs, Finset.mul_sum]
      rfl
    have hD : ∑ j, S.vfPiece j y + S.midPiece y = ∑ j, S.bs (cfg.D g j) y := by
      rw [Finset.sum_congr rfl fun j _ => hvf j, ← Finset.sum_filter, hmid,
        Finset.sum_filter_add_sum_filter_not]
    have hres : S.resPiece y = S.bs (cfg.R g) y := rfl
    calc S.pieceSum y
        = ∑ i, S.bs (cfg.Y g i) y + ∑ j, S.bs (cfg.D g j) y + S.bs (cfg.R g) y := by
          simp only [BandSites.pieceSum]
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hwt i, hres]
          linarith [hD]
      _ = S.bs S.V y := by
          simp only [hbs, ← Finset.mul_sum, ← mul_add]
          show _ = (S.κ ^ 2)⁻¹ * cfg.V (S.κ⁻¹ • y)
          rw [cfg.decomp g hb (S.κ⁻¹ • y)]
  have hmass : ∀ W : Plane → ℝ, mass (S.bs W) = mass W := by
    intro W
    simp only [mass, hbs]
    rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ) W, inv_pow,
      inv_inv, inv_mul_cancel_left₀ (pow_pos hκ 2).ne']
  refine ⟨⟨fun i => ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun i y => ?_, fun i y => ?_,
    fun j y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => (hsum y).ge⟩, fun j _ => ?_⟩
  · simp only [BandSites.wellPiece]
    split_ifs
    · exact hbsm _ (cfg.measurable_C g hb i)
    · exact hbsm _ (cfg.measurable_Y g hb i)
  · simp only [BandSites.tailPiece]
    split_ifs
    · exact hbsm _ (cfg.measurable_tail g hb i)
    · exact measurable_const
  · simp only [BandSites.vfPiece]
    split_ifs
    · exact hbsm _ (cfg.measurable_D g hb j)
    · exact measurable_const
  · exact hbsm _ (Finset.measurable_sum _ fun j _ => cfg.measurable_D g hb j)
  · exact hbsm _ (cfg.measurable_R g hb)
  · simp only [BandSites.wellPiece]
    split_ifs
    · exact hbs0 _ (cfg.C_nonneg g i) y
    · exact hbs0 _ (cfg.Y_nonneg g hV0 i) y
  · simp only [BandSites.tailPiece]
    split_ifs
    · exact hbs0 _ (cfg.tail_nonneg g hV0 i) y
    · exact le_rfl
  · simp only [BandSites.vfPiece]
    split_ifs
    · exact hbs0 _ (cfg.D_nonneg g j) y
    · exact le_rfl
  · exact hbs0 _ (fun z => Finset.sum_nonneg fun j _ => cfg.D_nonneg g j z) y
  · exact hbs0 _ (cfg.R_nonneg g) y
  · obtain ⟨B, hB⟩ := hb.V_bdd
    refine ⟨(S.κ ^ 2)⁻¹ * B, fun y => ?_⟩
    rw [hsum y, hbs]
    exact mul_le_mul_of_nonneg_left (hB ⟨_, rfl⟩) (by positivity)
  · rw [hmass]
    have ht := (hh.template j).abs_mass_sub_le
    rw [mass_rescale (hb.t_pos j)] at ht
    have h1 := (abs_le.1 ht).1
    have hpg : 0 < 4 * Real.pi * g := mul_pos (mul_pos four_pos Real.pi_pos) hg
    show 0 < mass (cfg.C g j)
    nlinarith

/-- **Completing the squares** (lines 1536–1559). -/
theorem realform_squares : RealformSquaresStatement :=
  realform_squares_of_pieces Config.bandSites_pieces

/-- **The (inner) coupling** (lines 1453–1460). -/
theorem realform_inner : RealformInnerStatement :=
  InnerCoupling.realform_inner_proof

/-- **The gaps** (lines 1438–1449 and 1561–1573). -/
theorem realform_gaps : RealformGapsStatement :=
  BandGaps.realform_gaps_proof

/-- **(realform)** for the band data of a configuration (lines 1531–1573), from the steps:
`N_V(e^x) ≤ n_+(bandSrcForm) ≤ #fast + n_+(fastRedForm) ≤ #fast + n_+(realForm) ≤ #fast +
n_≥(realForm)`, the third inequality by (I1) along `Φ`. The coefficient `C_I` of `diag(I_i)` is
any number `≥ C_{I,0}(1 + C_ξ)²`, `C_{I,0}` depending on `c` only. -/
theorem Config.bandData_realform : ∀ c : ℝ, 0 < c → ∃ CI₀ : ℝ, 0 < CI₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ CZ₀ : ℝ, ∀ CZ : ℝ, CZ₀ ≤ CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI →
    ∃ CJ cJ M₁ : ℝ, 0 < CJ ∧ 0 < cJ ∧ ∀ c₀ M : ℝ, 0 < c₀ → M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ,
          let D := cfg.bandData g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } n
          ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
            negCount D.V (Real.exp x) ≤ D.nFast + formIndex (Ici 0) (D.realForm Finset.univ x) := by
  intro c hc
  obtain ⟨A, hA, hinn⟩ := realform_inner c hc
  obtain ⟨Ag, hAg, hgap⟩ := realform_gaps c hc
  refine ⟨A / Ag, div_pos hA hAg, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hsq⟩ := realform_squares c β hc hβ
  obtain ⟨ν₂, hν₂, hgap'⟩ := hgap β hβ
  refine ⟨min ν₁ (min ν₂ (1 / 2)), lt_min hν₁ (lt_min hν₂ one_half_pos), fun ν hν hνν => ?_⟩
  have hν1 : ν ≤ ν₁ := hνν.trans (min_le_left _ _)
  have hν2 : ν ≤ ν₂ := hνν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 : ν ≤ 1 / 2 := hνν.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CZ₁, hsq1⟩ := hsq ν hν hν1
  refine ⟨max CZ₁ 1, fun CZ hCZ κc hρ hcξ hCξ hCI => ?_⟩
  have hCZ0 : 0 < CZ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hCZ)
  have hAI : A * (1 + κc.Cξ) ^ 2 ≤ Ag * κc.CI := by
    have h := mul_le_mul_of_nonneg_left hCI hAg.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hAg.ne'] at h
  have hCI0 : 0 < κc.CI := lt_of_lt_of_le (by positivity) hCI
  obtain ⟨Cs, cs, hCs, hcs, hsq2⟩ := hsq1 CZ ((le_max_left _ _).trans hCZ) κc hρ hcξ hCξ
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, hgap2⟩ :=
    hgap' ν hν hν2 CZ hCZ0 κc hρ hcξ hCξ hCI0 Cs cs hCs hcs
  refine ⟨CJ, cJ, max M₁ 1, hCJ, hcJ, fun c₀ M hc₀ hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  filter_upwards [hsq2 c₀ M hc₀ hM0, hgap2 c₀ M hc₀ ((le_max_left _ _).trans hM),
    hinn β ν c₀ CZ hβ hν hν3 hc₀ κc hρ hcξ hCξ,
    Config.bandSites_pieces c β ν c₀ hc hβ hν hν3, self_mem_nhdsWithin]
    with g hsq3 hgap3 hinn3 hpc hg
  intro ι _ cfg hb hh hsv n
  obtain ⟨hPO, hmass⟩ := hpc ι cfg hb hh CZ n
  refine Filter.Eventually.of_forall fun x hx => ?_
  set S := cfg.bandSites g c₀ CZ β n with hS
  set D := S.bandData (g ^ M) { κc with CJ := CJ, cJ := cJ } with hD
  have hle : ∀ f : BandSrc ι,
      S.fastRedForm x f f ≤ D.realForm Finset.univ x (S.Φ κc x f) (S.Φ κc x f) := fun f =>
    (hsq3 ι cfg hb hh hsv n x hx f).trans
      (hgap3 ι cfg hb hh hsv n x hx ⟨_, hAI, hinn3 ι cfg hb hh hsv n x hx⟩ f)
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
      ≤ formIndex (Ioi 0) (S.bandSrcForm x) := S.negCount_le_bandSrcForm hPO x
    _ ≤ S.fast.card + formIndex (Ioi 0) (S.fastRedForm x) := S.bandSrcForm_fast hPO hg hmass x
    _ ≤ S.fast.card + formIndex (Ici 0) (D.realForm Finset.univ x) :=
      add_le_add le_rfl (h3.trans h4)

end LTSmallExp.Comparison
