import LTSmallExp.Comparison.Reduction.BandFastFDiagCompact
import LTSmallExp.Comparison.Reduction.BandFastFCut
import LTSmallExp.Comparison.Reduction.BandFastFDecay
import LTSmallExp.Comparison.Reduction.BandFastFSrc
import LTSmallExp.Comparison.Reduction.BandDataSites
import LTSmallExp.Comparison.Reduction.BandBasicFields

/-!
# Section 10: (fastF), the diagonal, configurations

(paper, lines 1577–1593.) Let `i` be an active site at its mark `z_i = log a_i`, `u = u_i(z_i)`
its field and `f = f_i(z_i)` its source in band units, so that `(−Δ + a_i²)u = f`. The weight `q`
of the retained fast cores and the weight `W₀` of the omitted ones add up to the weight `Ŵ` of all
fast cores. With the minimizer `w` of `E_{1,q}(u)` (so that `‖B_q u‖² = E_{1,q}(u)`) and the
cutoff `χ` near `ℬ₀`, which is `1` on the omitted cores, `w + χ(u − w)` is a competitor for
`e_{iℓ} = E_{1,Ŵ}(u)` (`BandSites.eBand_le_cut`):
`e_{iℓ} ≤ (4 + 4B²)‖B_q u‖² + 4(∫ χ² f u + ∫ |∇χ|² u²)`.
Since `Re F_ii(z_i) ≥ (λ/2)‖B_q u‖²` (`BandSites.re_Fm_diag_ge`) and the localized energy is at most
a multiple of `b_i` (`FastF.loc_le_bSum`, by the decay of `u` and `f`), this is
`Re F_ii(z_i) ≥ c λ e_{iℓ} − C λ b_i` (`Config.configFDiag`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 innerU complexL2 rescale)
open LTFixedRank.ExteriorBound (Cutoff mulH1)
open PairEntry (reSrc)

namespace BandSites

variable {ι : Type*} {S : BandSites ι} {κc : BandConsts} {i : ι}

/-- **The cutoff competitor for `e_{iℓ}`** (lines 1589–1593). -/
theorem eBand_le_cut (H : S.DiagHyp κc i) {M : ℝ}
    (hWm : Measurable (fastWeight S.g S.C S.fast)) (hW0 : ∀ y, 0 ≤ fastWeight S.g S.C S.fast y)
    (hWM : ∀ y, fastWeight S.g S.C S.fast y ≤ M)
    (hqm : Measurable S.qb) (hq0 : ∀ y, 0 ≤ S.qb y) (hqb : BddAbove (range S.qb))
    {W₀ : Plane → ℝ} (hW₀m : Measurable W₀) (hW₀0 : ∀ y, 0 ≤ W₀ y) (hW₀b : BddAbove (range W₀))
    (hsplit : ∀ y, S.bs (fastWeight S.g S.C S.fast) y = S.qb y + W₀ y)
    {χ : Plane → ℝ} {B : ℝ} (hc : Cutoff χ 1 B) (hχ0 : ∀ y, 0 ≤ χ y)
    (hWχ : ∀ y, χ y ≠ 1 → W₀ y = 0) (ha : 1 ≤ 2 * Real.exp (Real.log (S.a i)) ^ 2) :
    S.eBand κc i ≤ (4 + 4 * B ^ 2) * ‖FastF.bqVec S.qb (complexL2 (fieldL2 H))‖ ^ 2 +
      4 * ((∫ y, χ y ^ 2 * srcL2 H y * fieldL2 H y) +
        ∫ y, ‖fderiv ℝ χ y‖ ^ 2 * fieldL2 H y ^ 2) := by
  obtain ⟨w, hw⟩ := FastF.exists_H1_bqVec hqm hq0 hqb (fieldL2 H)
  obtain ⟨u, hu, hweak⟩ := exists_H1_fieldL2 H
  have hE := eBand_le H hWm hW0 hWM (w + mulH1 hc (u - w))
  have hC := FastF.cutoff_competitor_le ha hc hχ0 hweak hqm hq0 hqb hW₀m hW₀0 hW₀b hWχ (w := w)
  simp only [hsplit] at hE
  rw [← hu] at hE hw ⊢
  rw [← hw]
  have hint : 0 ≤ ∫ y, S.qb y * (toL2 u y - toL2 w y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  have h3 : 0 ≤ (3 + 4 * B ^ 2) * ∫ y, S.qb y * (toL2 u y - toL2 w y) ^ 2 :=
    mul_nonneg (by positivity) hint
  linarith

/-- The lower bound for the diagonal from the competitor bound for `e_{iℓ}`. -/
theorem re_Fm_diag_ge_of_le {lam : ℝ} (hlam : 0 ≤ lam) {k : Fin S.nAct}
    (H : S.DiagHyp κc (S.site k)) (hs : |Real.exp (2 * S.zmk k) - 1| ≤ 1 / 4) {B L : ℝ}
    (hE : S.eBand κc (S.site k) ≤
      (4 + 4 * B ^ 2) * ‖FastF.bqVec S.qb (complexL2 (fieldL2 H))‖ ^ 2 + 4 * L) :
    lam / (8 + 8 * B ^ 2) * S.eBand κc (S.site k) - lam * L / (2 + 2 * B ^ 2) ≤
      (S.Fm lam κc (S.zmk k) k k).re := by
  have hA := S.re_Fm_diag_ge hlam H hs
  have hB : 0 < 4 + 4 * B ^ 2 := by positivity
  have key : lam / (8 + 8 * B ^ 2) * S.eBand κc (S.site k) - lam * L / (2 + 2 * B ^ 2) =
      lam / 2 * ((S.eBand κc (S.site k) - 4 * L) / (4 + 4 * B ^ 2)) := by
    field_simp
    ring
  rw [key]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA
  rw [div_le_iff₀ hB]
  linarith

/-- The field at the mark decays like the pole field. -/
theorem fieldL2_decay (H : S.DiagHyp κc i) {c₁ C₁ : ℝ}
    (hPF : PoleFieldBounds c₁ C₁ 20 (S.a i) (S.xb i) (S.bandVec H.vec i).poleField) :
    ∀ᵐ y, 20 ≤ S.a i * dist y (S.xb i) →
      |fieldL2 H y| ≤ C₁ * Lfun (S.a i * dist y (S.xb i)) := by
  filter_upwards [fieldL2_ae H] with y hy hfar
  rw [hy, ← S.bandVec_poleField H.vec]
  exact hPF.le_far y hfar

/-- The source at the mark decays like the site density. -/
theorem srcL2_decay (H : S.DiagHyp κc i) (hY0 : ∀ y, 0 ≤ S.bs (S.Y i) y) {C₃ : ℝ}
    (ha : S.a i ≤ 20)
    (hdens : ∀ y, 1 ≤ dist y (S.xb i) →
      dens (S.bs (S.Y i)) y ≤ C₃ * Lfun (S.a i * dist y (S.xb i))) :
    ∀ᵐ y, 20 ≤ S.a i * dist y (S.xb i) →
      |srcL2 H y| ≤ κc.Cξ * C₃ * Lfun (S.a i * dist y (S.xb i)) := by
  filter_upwards [H.memLp_reSrc.coeFn_toLp] with y hy hfar
  have hd : 1 ≤ dist y (S.xb i) := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ S.a i * dist y (S.xb i) := le_trans (by norm_num) hfar
    have : S.a i * dist y (S.xb i) < 20 := by
      rcases le_or_gt (S.a i) 0 with h | h
      · nlinarith [dist_nonneg (x := y) (y := S.xb i)]
      · nlinarith [dist_nonneg (x := y) (y := S.xb i)]
    linarith
  have h1 : |((S.bandVec H.vec i).ξ (Real.log (S.a i)) y).re| ≤ κc.Cξ :=
    (Complex.abs_re_le_norm _).trans ((S.bandVec H.vec i).bound _ H.mem_siteDisk y)
  have h2 : 0 ≤ dens (S.bs (S.Y i)) y := dens_nonneg hY0 y
  rw [srcL2, hy, reSrc, abs_mul, abs_of_nonneg h2, mul_assoc]
  exact mul_le_mul h1 (hdens y hd) h2 ((abs_nonneg _).trans h1)

/-- The pole field bounds of the band-unit site vector, from those of any site vector of a well
`Cc + σ` equal to the band-unit well. -/
theorem poleFieldBounds_bandVec (H : S.DiagHyp κc i) {c₁ C₁ : ℝ} {Cc σ : Plane → ℝ}
    (e : S.bs (S.Y i) = Cc + σ)
    (h : ∀ sv : SiteVector S.g (Cc + σ) κc.ρ κc.cξ κc.Cξ,
      PoleFieldBounds c₁ C₁ 20 (pole (Cc + σ)) (S.xb i) sv.poleField) :
    PoleFieldBounds c₁ C₁ 20 (S.a i) (S.xb i) (S.bandVec H.vec i).poleField := by
  rw [H.a_eq]
  generalize S.bandVec H.vec i = sv
  revert sv
  rw [e]
  exact h

end BandSites

/-! ### Finitely many bad squares -/

namespace ExtData

variable {ι : Type*} (E : ExtData ι)

/-- There are finitely many bad squares when `R` and `Z_κ` have compact support. -/
theorem bad_finite_of_compact (hg : 0 < E.g) (hR : HasCompactSupport E.R)
    (hZ : HasCompactSupport E.Z) : E.bad.Finite := by
  obtain ⟨MR, hMR⟩ := hR.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨MZ, hMZ⟩ := hZ.isBounded.subset_closedBall (0 : Plane)
  have hsupp : ∀ (f : Plane → ℝ) (M : ℝ), tsupport f ⊆ closedBall 0 M →
      ∀ y, M < ‖y‖ → f y = 0 := fun f M hM y hy => by
    by_contra hne
    have := hM (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hmeet : ∀ n ∈ E.bad, ∃ y ∈ unitSquare n, ‖y‖ ≤ max MR MZ := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have hq : (0 : ℝ) < 1 + E.g / 2 := by linarith
    have hg20 : 0 < E.g ^ 20 := pow_pos hg 20
    rcases hn with hn | hn
    · rw [RealFormData.Hyp.sqLpNorm_eq_zero_of_eqOn hq fun y hy => hsupp _ _ hMR y
        ((le_max_left _ _).trans_lt (hcon y hy))] at hn
      linarith
    · rw [RealFormData.Hyp.sqLpNorm_eq_zero_of_eqOn hq fun y hy => hsupp _ _ hMZ y
        ((le_max_right _ _).trans_lt (hcon y hy))] at hn
      linarith
  refine (Set.finite_Icc (fun _ : Fin 2 => -(⌈max MR MZ⌉ + 1))
    (fun _ => ⌈max MR MZ⌉ + 1)).subset fun n hn => ?_
  obtain ⟨y, hy, hyM⟩ := hmeet n hn
  have hM : max MR MZ ≤ ⌈max MR MZ⌉ := Int.le_ceil _
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := (hy a).2
    have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le y a).trans hyM))).1
    have h3 : ((-(⌈max MR MZ⌉ + 1) : ℤ) : ℝ) < (n a : ℝ) + 1 := by push_cast; linarith
    have h4 : -(⌈max MR MZ⌉ + 1) < n a + 1 := by exact_mod_cast h3
    show -(⌈max MR MZ⌉ + 1) ≤ n a
    linarith
  · have h1 := (hy a).1
    have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le y a).trans hyM))).2
    have h3 : (n a : ℝ) ≤ ((⌈max MR MZ⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

theorem farBad_finite (hg : 0 < E.g) (hR : HasCompactSupport E.R)
    (hZ : HasCompactSupport E.Z) : E.farBad.Finite :=
  (E.bad_finite_of_compact hg hR hZ).subset fun _ hn => hn.1

end ExtData

/-! ### Cores of sites -/

/-- The core of a site vanishes beyond `e^{−β/g}/t` from its center. -/
theorem SiteHyp.core_eq_zero {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}
    (H : SiteHyp g ν β t x Cc σ) {y : Plane} (hy : Real.exp (-β / g) < t * dist y x) :
    Cc y = 0 := by
  by_contra hne
  have ht := H.t_pos
  have hmem : t • (y - x) ∈ Function.support (LTFixedRank.rescale t x Cc) := by
    rw [Function.mem_support, LTFixedRank.rescale, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      add_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht.ne')) hne
  have h := H.template.support_subset hmem
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h
  linarith

/-! ### Configurations -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- The cores of the omitted fast sites lie within `21/2` of `ℬ₀` (line 1577): an omitted center
is within ten of a square of `ℬ₀`, and a fast core has band-unit radius at most
`e^{1/10} e^{−β/g} ≤ 1/2`. -/
theorem omitted_near {ν β c₀ CZ : ℝ} (hg : 0 < g) (hpl : ∀ j, 0 < cfg.pl g j)
    (hSH : ∀ j, SiteHyp g ν β (cfg.t j) (cfg.x j) (cfg.C g j) (cfg.tail g j))
    (hsmall : Real.exp (1 / 10) * Real.exp (-β / g) ≤ 1 / 2) (n : ℤ) {y : Plane}
    (hy : (cfg.bandSites g c₀ CZ β n).bs
      (fastWeight g (cfg.C g) (cfg.bandSites g c₀ CZ β n).omitted) y ≠ 0) :
    ∃ m ∈ (cfg.bandExt g c₀ CZ n).farBad, infDist y (unitSquare m) < 21 / 2 := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set z := (bandMom g n)⁻¹ • y with hz
  have hy' : ∑ j ∈ (cfg.bandSites g c₀ CZ β n).omitted, dens (cfg.C g j) z ≠ 0 := by
    intro h0
    apply hy
    show ((bandMom g n) ^ 2)⁻¹ * (g * ∑ j ∈ (cfg.bandSites g c₀ CZ β n).omitted,
      dens (cfg.C g j) ((bandMom g n)⁻¹ • y)) = 0
    rw [← hz, h0, mul_zero, mul_zero]
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
  have hCj : cfg.C g j z ≠ 0 := fun h => hj0 (dens_eq_zero h)
  obtain ⟨hjf, m, hm, hjm⟩ := Finset.mem_filter.1 hj
  refine ⟨m, hm, ?_⟩
  have hfast : 2 * Scales.d₀' g < Real.log (cfg.pl g j / bandMom g n) :=
    (Finset.mem_filter.1 hjf).2
  have hpj := hpl j
  have htj := (hSH j).t_pos
  have h1 : bandMom g n < cfg.pl g j := by
    have hl : 0 < Real.log (cfg.pl g j / bandMom g n) := by
      linarith [Scales.d₀'_pos hg]
    have := (Real.log_pos_iff (div_pos hpj hκ).le).1 hl
    rwa [one_lt_div hκ] at this
  have h2 : cfg.pl g j ≤ Real.exp (1 / 10) * cfg.t j := by
    have hn := (hSH j).pole_near
    have hl : Real.log (cfg.pl g j / cfg.t j) ≤ 1 / 10 := (abs_le.1 hn).2
    have := (Real.log_le_iff_le_exp (div_pos hpj htj)).1 hl
    rwa [div_le_iff₀ htj] at this
  have h3 : cfg.t j * dist z (cfg.x j) ≤ Real.exp (-β / g) := by
    by_contra hlt
    push Not at hlt
    exact hCj ((hSH j).core_eq_zero hlt)
  have h4 : dist y (bandMom g n • cfg.x j) = bandMom g n * dist z (cfg.x j) := by
    have hy : y = bandMom g n • z := by
      rw [hz, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    rw [hy, dist_smul₀, Real.norm_of_nonneg hκ.le]
  have h5 : dist y (bandMom g n • cfg.x j) ≤ 1 / 2 := by
    rw [h4]
    have hd0 := dist_nonneg (x := z) (y := cfg.x j)
    have hb : bandMom g n * dist z (cfg.x j) * cfg.t j ≤
        Real.exp (1 / 10) * Real.exp (-β / g) * cfg.t j := by
      calc bandMom g n * dist z (cfg.x j) * cfg.t j
          = bandMom g n * (cfg.t j * dist z (cfg.x j)) := by ring
        _ ≤ bandMom g n * Real.exp (-β / g) := mul_le_mul_of_nonneg_left h3 hκ.le
        _ ≤ Real.exp (1 / 10) * cfg.t j * Real.exp (-β / g) :=
            mul_le_mul_of_nonneg_right (h1.le.trans h2) (Real.exp_pos _).le
        _ = Real.exp (1 / 10) * Real.exp (-β / g) * cfg.t j := by ring
    have := le_of_mul_le_mul_right hb htj
    linarith
  have h6 := infDist_le_infDist_add_dist (s := unitSquare m) (x := y)
    (y := bandMom g n • cfg.x j)
  have hjm' : infDist (bandMom g n • cfg.x j) (unitSquare m) < 10 := hjm
  linarith

/-- For small `g` the band-unit radius `e^{1/10} e^{−β/g}` of the fast cores is at most `1/2`. -/
theorem eventually_core_small {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (1 / 10) * Real.exp (-β / g) ≤ 1 / 2 := by
  have h1 : Tendsto (fun g : ℝ => -β / g) (𝓝[>] 0) atBot := by
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hβ
    have h' := tendsto_neg_atTop_atBot.comp h
    refine h'.congr fun g => ?_
    simp only [Function.comp_apply, div_eq_mul_inv, neg_mul]
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (1 / 10))
  rw [mul_zero] at h2
  exact h2.eventually (ge_mem_nhds (by norm_num))

/-- **(fastF), the diagonal** (lines 1583, 1591–1593): `Re F_ii(z_i) ≥ c₁λe_{iℓ} − Cλb_i`. -/
theorem configFDiag : FDiagStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨B₁, hB₁, hcut⟩ := FastF.cutoff_cutF
  obtain ⟨A, hA, hloc⟩ := FastF.loc_le_bSum
  obtain ⟨cP, CP, hcP, hCP, hPF⟩ :=
    SiteVector.poleField_bounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  refine ⟨1 / (8 + 8 * B₁ ^ 2), A * (CP * (κc.Cξ * Real.exp 2) + CP ^ 2) / (2 + 2 * B₁ ^ 2),
    by positivity, by positivity, fun ν c₀ CZ M hν hν2 hc₀ hCZ hM => ?_⟩
  filter_upwards [Config.siteHyp c β ν c₀ hc, Config.eventually_activeSite c β ν c₀ hc hν2 one_pos,
    hPF ν hν hν2, FastF.dens_le_Lfun β ν hβ hν hν2,
    FastF.eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
    Scales.tendsto_K.eventually_ge_atTop 2000, eventually_core_small hβ, self_mem_nhdsWithin]
    with g hSH hAct hPFg hDg hd hK hsmall hg
  intro ι _ cfg hb hh hsv n k hk
  classical
  have hg0 : 0 < g := hg
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hSHj := hSH ι cfg hb hh
  have hpl : ∀ j, 0 < cfg.pl g j := Config.pl_pos hg0 hb hh
  have hi : (cfg.bandSites g c₀ CZ β n).site k ∈ cfg.active g (bandMom g n) :=
    ((cfg.bandSites g c₀ CZ β n).enum k).2
  obtain ⟨hSHi, hlogt, -, -⟩ :=
    hAct ι cfg hb hh (bandMom g n) hκ _ (Finset.mem_filter.1 hi).2
  have H : (cfg.bandSites g c₀ CZ β n).DiagHyp κc ((cfg.bandSites g c₀ CZ β n).site k) :=
    ⟨cfg.bandSites_vecHyp hg0 hb hh hsv n, rfl, hρ, cfg.memLp_dens_bandScale hb hκ _⟩
  -- the band-unit well
  have e : (cfg.bandSites g c₀ CZ β n).bs
      ((cfg.bandSites g c₀ CZ β n).Y ((cfg.bandSites g c₀ CZ β n).site k)) =
      rescale (bandMom g n) 0 (cfg.C g ((cfg.bandSites g c₀ CZ β n).site k)) +
        rescale (bandMom g n) 0 (cfg.tail g ((cfg.bandSites g c₀ CZ β n).site k)) := by
    funext y
    show ((bandMom g n) ^ 2)⁻¹ *
        (cfg.C g ((cfg.bandSites g c₀ CZ β n).site k) ((bandMom g n)⁻¹ • y) +
          cfg.tail g ((cfg.bandSites g c₀ CZ β n).site k) ((bandMom g n)⁻¹ • y)) =
      (bandMom g n)⁻¹ ^ 2 * cfg.C g ((cfg.bandSites g c₀ CZ β n).site k) (0 + (bandMom g n)⁻¹ • y) +
        (bandMom g n)⁻¹ ^ 2 *
          cfg.tail g ((cfg.bandSites g c₀ CZ β n).site k) (0 + (bandMom g n)⁻¹ • y)
    rw [zero_add, inv_pow]
    ring
  have hPFi := BandSites.poleFieldBounds_bandVec H e fun sv => hPFg _ _ _ _ hSHi hlogt sv
  have hdens : ∀ y, 1 ≤ dist y ((cfg.bandSites g c₀ CZ β n).xb
      ((cfg.bandSites g c₀ CZ β n).site k)) →
      dens ((cfg.bandSites g c₀ CZ β n).bs
        ((cfg.bandSites g c₀ CZ β n).Y ((cfg.bandSites g c₀ CZ β n).site k))) y ≤
        Real.exp 2 * Lfun ((cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) *
          dist y ((cfg.bandSites g c₀ CZ β n).xb ((cfg.bandSites g c₀ CZ β n).site k))) := by
    intro y hy
    have h := hDg _ _ _ _ hSHi hlogt y hy
    rwa [← e, ← H.a_eq] at h
  have hY0 : ∀ y, 0 ≤ (cfg.bandSites g c₀ CZ β n).bs
      ((cfg.bandSites g c₀ CZ β n).Y ((cfg.bandSites g c₀ CZ β n).site k)) y := fun y =>
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (cfg.Y_nonneg g hb.V_nonneg _ _)
  -- the mark
  have hapos : 0 < (cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) :=
    div_pos (hpl _) hκ
  have hz : |Real.log ((cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k))| ≤
      11 / 200 := by
    have h := hk
    simp only [BandSites.zmk] at h
    linarith
  have hea : Real.exp (Real.log ((cfg.bandSites g c₀ CZ β n).a
      ((cfg.bandSites g c₀ CZ β n).site k))) =
      (cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) := Real.exp_log hapos
  have ha1 : 1 - 11 / 200 ≤ (cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) := by
    have := Real.add_one_le_exp (Real.log ((cfg.bandSites g c₀ CZ β n).a
      ((cfg.bandSites g c₀ CZ β n).site k)))
    rw [hea] at this
    linarith [(abs_le.1 hz).1]
  have ha2 : (cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) ≤ 2 := by
    rw [← hea, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 ((abs_le.1 hz).2.trans (by linarith [Real.log_two_gt_d9]))
  have ha' : 1 ≤ 2 * Real.exp (Real.log ((cfg.bandSites g c₀ CZ β n).a
      ((cfg.bandSites g c₀ CZ β n).site k))) ^ 2 := by
    rw [hea]
    nlinarith
  have hs : |Real.exp (2 * (cfg.bandSites g c₀ CZ β n).zmk k) - 1| ≤ 1 / 4 := by
    have h2 : |2 * (cfg.bandSites g c₀ CZ β n).zmk k| ≤ 11 / 100 := by
      rw [abs_mul, abs_two]
      linarith
    have := Real.abs_exp_sub_one_le (h2.trans (by norm_num))
    linarith
  -- the weights
  obtain ⟨BV, hBV⟩ := hb.V_bdd
  have hCB : ∀ j y, cfg.C g j y ≤ BV := fun j y =>
    (Set.indicator_le_self' (fun y _ => cfg.W_nonneg g y) y).trans
      ((cfg.W_le_V g hb.V_nonneg y).trans (hBV (mem_range_self y)))
  have hCm : ∀ j, Measurable (cfg.C g j) := fun j => (hSHj j).core_meas
  have hC0 : ∀ j y, 0 ≤ cfg.C g j y := fun j => (hSHj j).core_nonneg
  obtain ⟨hWm, hW0, hWM⟩ := fastWeight_facts hg0.le hCm hC0 hCB
    (cfg.bandSites g c₀ CZ β n).fast
  obtain ⟨hqm, hq0, hqb⟩ := (cfg.bandSites g c₀ CZ β n).bs_facts
    (fastWeight_facts hg0.le hCm hC0 hCB
      ((cfg.bandSites g c₀ CZ β n).fast \ (cfg.bandSites g c₀ CZ β n).omitted)).1
    (fastWeight_facts hg0.le hCm hC0 hCB _).2.1 (fastWeight_facts hg0.le hCm hC0 hCB _).2.2
  obtain ⟨hOm, hO0, hOb⟩ := (cfg.bandSites g c₀ CZ β n).bs_facts
    (fastWeight_facts hg0.le hCm hC0 hCB (cfg.bandSites g c₀ CZ β n).omitted).1
    (fastWeight_facts hg0.le hCm hC0 hCB _).2.1 (fastWeight_facts hg0.le hCm hC0 hCB _).2.2
  have hsub : (cfg.bandSites g c₀ CZ β n).omitted ⊆ (cfg.bandSites g c₀ CZ β n).fast :=
    fun j hj => (Finset.mem_filter.1 hj).1
  have hsplit : ∀ y, (cfg.bandSites g c₀ CZ β n).bs (fastWeight (cfg.bandSites g c₀ CZ β n).g
      (cfg.bandSites g c₀ CZ β n).C (cfg.bandSites g c₀ CZ β n).fast) y =
      (cfg.bandSites g c₀ CZ β n).qb y + (cfg.bandSites g c₀ CZ β n).bs
        (fastWeight g (cfg.C g) (cfg.bandSites g c₀ CZ β n).omitted) y := by
    intro y
    show ((bandMom g n) ^ 2)⁻¹ * (g * ∑ j ∈ (cfg.bandSites g c₀ CZ β n).fast,
        dens (cfg.C g j) ((bandMom g n)⁻¹ • y)) =
      ((bandMom g n) ^ 2)⁻¹ * (g * ∑ j ∈ (cfg.bandSites g c₀ CZ β n).fast \
        (cfg.bandSites g c₀ CZ β n).omitted, dens (cfg.C g j) ((bandMom g n)⁻¹ • y)) +
      ((bandMom g n) ^ 2)⁻¹ * (g * ∑ j ∈ (cfg.bandSites g c₀ CZ β n).omitted,
        dens (cfg.C g j) ((bandMom g n)⁻¹ • y))
    rw [← Finset.sum_sdiff hsub]
    ring
  -- the cutoff near the far bad squares
  have hWχ : ∀ y, FastF.cutF (cfg.bandExt g c₀ CZ n).farBad y ≠ 1 →
      (cfg.bandSites g c₀ CZ β n).bs
        (fastWeight g (cfg.C g) (cfg.bandSites g c₀ CZ β n).omitted) y = 0 := by
    intro y hy
    by_contra h0
    obtain ⟨m, hm, hym⟩ := cfg.omitted_near hg0 hpl hSHj hsmall n h0
    exact hy (FastF.cutF_eq_one hm hym)
  have hE := BandSites.eBand_le_cut H hWm hW0 hWM hqm hq0 hqb hOm hO0 hOb hsplit
    (hcut (cfg.bandExt g c₀ CZ n).farBad) (FastF.cutF_nonneg _) hWχ ha'
  -- the localized energy
  have hRcs : HasCompactSupport (cfg.R g) :=
    hb.V_compact.mono fun y hy => Function.mem_support.2 fun hV =>
      (Function.mem_support.1 hy) (le_antisymm ((cfg.R_le_V g hb.V_nonneg y).trans hV.le)
        (cfg.R_nonneg g y))
  have hZcs : HasCompactSupport (bandScale (bandMom g n) fun y =>
      ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) :=
    Config.hasCompactSupport_bandScale hκ.ne' (cfg.hasCompactSupport_Zsum CZ _)
  have hF : (cfg.bandExt g c₀ CZ n).farBad.Finite :=
    (cfg.bandExt g c₀ CZ n).farBad_finite hg0 (Config.hasCompactSupport_bandScale hκ.ne' hRcs)
      hZcs
  have hFK : ∀ m ∈ (cfg.bandExt g c₀ CZ n).farBad, Scales.K g / 16 ≤
      infDist ((cfg.bandSites g c₀ CZ β n).xb ((cfg.bandSites g c₀ CZ β n).site k))
        (unitSquare m) := fun m hm => hm.2 ((cfg.bandSites g c₀ CZ β n).enum k)
  have hL := hloc _ (Scales.K g) CP (κc.Cξ * Real.exp 2) _ _ (by linarith) ha2 hCP.le
    (by positivity) hF hFK hK _ _ (BandSites.fieldL2_decay H hPFi)
    (BandSites.srcL2_decay H hY0 (by linarith) hdens)
  have hFm := BandSites.re_Fm_diag_ge_of_le (Real.rpow_nonneg hg0.le M) H hs hE
  have hlam : 0 ≤ g ^ M := Real.rpow_nonneg hg0.le M
  have h2 : 0 < 2 + 2 * B₁ ^ 2 := by positivity
  have hbS : (cfg.bandExt g c₀ CZ n).bSum (fun j => cfg.pl g j.1 / bandMom g n)
      ((cfg.bandSites g c₀ CZ β n).enum k) =
      ∑' m : {m : Fin 2 → ℤ // m ∈ (cfg.bandExt g c₀ CZ n).farBad},
        Lfun ((cfg.bandSites g c₀ CZ β n).a ((cfg.bandSites g c₀ CZ β n).site k) *
          infDist ((cfg.bandSites g c₀ CZ β n).xb ((cfg.bandSites g c₀ CZ β n).site k))
            (unitSquare m.1)) ^ 2 := rfl
  rw [hbS]
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hlam) h2.le
  have e1 : ∀ X : ℝ, 1 / (8 + 8 * B₁ ^ 2) * g ^ M * X = g ^ M / (8 + 8 * B₁ ^ 2) * X :=
    fun X => by ring
  have e2 : ∀ X : ℝ, A * (CP * (κc.Cξ * Real.exp 2) + CP ^ 2) / (2 + 2 * B₁ ^ 2) * g ^ M * X =
      g ^ M * (A * (CP * (κc.Cξ * Real.exp 2) + CP ^ 2) * X) / (2 + 2 * B₁ ^ 2) :=
    fun X => by ring
  rw [e1, e2]
  linarith

end Config

end LTSmallExp.Comparison
