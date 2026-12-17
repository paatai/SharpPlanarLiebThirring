import LTSmallExp.Comparison.Reduction.BandFastF
import LTSmallExp.Comparison.Reduction.BandFastFDiag
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.CompactBandGeom

/-!
# Section 10: (fastF), the diagonal, compact case

(paper, lines 1576–1593, 1712.) A compact configuration has no residual and no smeared potential,
so no square is bad, `ℬ₀ = ∅`, no fast site is omitted and `b_i = 0`. The weight `q` is the
band-unit weight of all fast cores, the minimizer `w` of `E_{1,q}(u_i)` is itself a competitor
for `e_{iℓ}`, and `Re F_ii(z_i) ≥ (λ/2) e_{iℓ}` (`CompactConfig.compactFDiag`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 innerU complexL2)

/-! ### Band weights -/

theorem measurable_dens {C : Plane → ℝ} (hC : Measurable C) : Measurable (dens C) :=
  hC.div_const _

theorem dens_nonneg {C : Plane → ℝ} (hC : ∀ y, 0 ≤ C y) (y : Plane) : 0 ≤ dens C y :=
  div_nonneg (hC y) (integral_nonneg hC)

theorem dens_le {C : Plane → ℝ} (hC : ∀ y, 0 ≤ C y) {B : ℝ} (hB : ∀ y, C y ≤ B) (y : Plane) :
    dens C y ≤ B / mass C :=
  div_le_div_of_nonneg_right (hB y) (integral_nonneg hC)

theorem fastWeight_facts {ι : Type*} {g : ℝ} (hg : 0 ≤ g) {C : ι → Plane → ℝ}
    (hCm : ∀ j, Measurable (C j)) (hC0 : ∀ j y, 0 ≤ C j y) {B : ℝ} (hCB : ∀ j y, C j y ≤ B)
    (S : Finset ι) :
    Measurable (fastWeight g C S) ∧ (∀ y, 0 ≤ fastWeight g C S y) ∧
      ∀ y, fastWeight g C S y ≤ g * ∑ j ∈ S, B / mass (C j) :=
  ⟨measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_dens (hCm j)),
    fun y => mul_nonneg hg (Finset.sum_nonneg fun j _ => dens_nonneg (hC0 j) y),
    fun y => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => dens_le (hC0 j) (hCB j) y) hg⟩

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

theorem bs_facts {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {M : ℝ}
    (hWM : ∀ y, W y ≤ M) :
    Measurable (S.bs W) ∧ (∀ y, 0 ≤ S.bs W y) ∧ BddAbove (range (S.bs W)) := by
  refine ⟨measurable_const.mul (hWm.comp (measurable_const_smul _)),
    fun y => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (hW0 _), ⟨(S.κ ^ 2)⁻¹ * M, ?_⟩⟩
  rintro _ ⟨y, rfl⟩
  exact mul_le_mul_of_nonneg_left (hWM _) (inv_nonneg.2 (sq_nonneg _))

end BandSites

/-! ### The compact case -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}

theorem bandExt_bad_eq (hg : 0 < g) (n : ℤ) : (cc.bandExt g n).bad = ∅ := by
  ext m
  simp only [ExtData.bad, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  have hq : (1 + g / 2 : ℝ) ≠ 0 := by positivity
  have hq' : (1 + g / 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero hq
  have h0 : sqLpNorm (1 + g / 2) (0 : Plane → ℝ) m = 0 := by
    simp [sqLpNorm, Real.zero_rpow hq, Real.zero_rpow hq']
  have hg20 : 0 < g ^ 20 := by positivity
  change ¬(g ^ 20 < sqLpNorm (1 + g / 2) 0 m ∨ g ^ 20 < sqLpNorm (1 + g / 2) 0 m)
  rw [h0]
  intro h
  rcases h with h | h <;> linarith

theorem bandExt_farBad_eq (hg : 0 < g) (n : ℤ) : (cc.bandExt g n).farBad = ∅ := by
  ext m
  simp only [ExtData.farBad, mem_ofPred_eq, mem_empty_iff_false, cc.bandExt_bad_eq hg n,
    false_and]

theorem bandExt_bSum_eq (hg : 0 < g) (n : ℤ) (a : ↥(cc.active g (bandMom g n)) → ℝ)
    (i : ↥(cc.active g (bandMom g n))) : (cc.bandExt g n).bSum a i = 0 := by
  have : IsEmpty {m : Fin 2 → ℤ // m ∈ (cc.bandExt g n).farBad} := by
    rw [cc.bandExt_farBad_eq hg n]
    exact ⟨fun m => m.2⟩
  simp only [ExtData.bSum]
  exact tsum_empty

theorem bandSites_omitted (hg : 0 < g) (n : ℤ) : (cc.bandSites g n).omitted = ∅ := by
  classical
  ext j
  simp only [BandSites.omitted, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ ⟨m, hm, _⟩
  have hm' : m ∈ (cc.bandExt g n).farBad := hm
  rw [cc.bandExt_farBad_eq hg n] at hm'
  exact hm'

theorem bandSites_qb (hg : 0 < g) (n : ℤ) :
    (cc.bandSites g n).qb =
      (cc.bandSites g n).bs (fastWeight g cc.C (cc.fast g (bandMom g n))) := by
  classical
  rw [BandSites.qb, cc.bandSites_omitted hg n, Finset.sdiff_empty]
  rfl

theorem memLp_C {β ν : ℝ} (hg : 0 < g) (h : cc.Hyp g β ν) (hν : ν < 1)
    (hV : BddAbove (range cc.V)) (i : ι) : MemLp (cc.C i) 2 := by
  obtain ⟨B, hB⟩ := hV
  have H := cc.siteHyp h i
  have hC0 : ∀ y, 0 ≤ cc.C i y := H.core_nonneg
  have hCB : ∀ y, cc.C i y ≤ B := fun y => (cc.C_le_V h i y).trans (hB (mem_range_self y))
  have hmass : 0 < mass (cc.C i) := by
    have hm := (h.template i).abs_mass_sub_le
    rw [mass_rescale (h.t_pos i)] at hm
    have h4 : 0 < 4 * Real.pi * g := by positivity
    have := (abs_le.1 hm).1
    nlinarith
  have hint : Integrable (cc.C i) := by
    by_contra hC
    rw [mass, integral_undef hC] at hmass
    exact lt_irrefl _ hmass
  have hm := H.core_meas
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hint.const_mul B).mono' (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hCB y) (hC0 y)

/-- **(fastF), the diagonal, compact case**, for a bounded potential: `Re F_ii(z_i) ≥ (λ/2)e_{iℓ}`
at the marks with `|z_i| ≤ 11d/20`. -/
theorem re_Fm_diag_ge {β ν M : ℝ} {κc : BandConsts} (hg : 0 < g)
    (hd : Scales.d₀' g ≤ 1 / 10) (hρ : 0 < κc.ρ) (h : cc.Hyp g β ν) (hν : ν < 1)
    (hV : BddAbove (range cc.V)) (hsv : cc.SiteVecs g κc) (n : ℤ)
    (k : Fin (cc.bandSites g n).nAct) (hk : |(cc.bandSites g n).zmk k| ≤ 11 / 20 * Scales.d₀' g) :
    1 / 2 * g ^ M * (cc.bandSites g n).eBand κc ((cc.bandSites g n).site k) ≤
      ((cc.bandSites g n).Fm (g ^ M) κc ((cc.bandSites g n).zmk k) k k).re := by
  have H : (cc.bandSites g n).DiagHyp κc ((cc.bandSites g n).site k) :=
    ⟨cc.bandSites_vecHyp h hsv n, cc.bandSites_pl n _, hρ,
      cc.memLp_dens_bs h (cc.memLp_C hg h hν hV) n _⟩
  have hs : |Real.exp (2 * (cc.bandSites g n).zmk k) - 1| ≤ 1 / 4 := by
    have h2 : |2 * (cc.bandSites g n).zmk k| ≤ 11 / 100 := by
      rw [abs_mul, abs_two]
      have := Scales.d₀'_pos hg
      nlinarith
    have := Real.abs_exp_sub_one_le (h2.trans (by norm_num))
    linarith
  obtain ⟨B, hB⟩ := hV
  have hCB : ∀ j y, cc.C j y ≤ B := fun j y => (cc.C_le_V h j y).trans (hB (mem_range_self y))
  obtain ⟨hWm, hW0, hWM⟩ := fastWeight_facts hg.le (fun j => (cc.siteHyp h j).core_meas)
    (fun j => (cc.siteHyp h j).core_nonneg) hCB (cc.fast g (bandMom g n))
  obtain ⟨hqm, hq0, hqb⟩ := (cc.bandSites g n).bs_facts hWm hW0 hWM
  rw [← cc.bandSites_qb hg n] at hqm hq0 hqb
  obtain ⟨w, hw⟩ := FastF.exists_H1_bqVec hqm hq0 hqb (BandSites.fieldL2 H)
  have hE := BandSites.eBand_le H hWm hW0 hWM w
  have hA := (cc.bandSites g n).re_Fm_diag_ge (Real.rpow_nonneg hg.le M) H hs
  have hq' : (cc.bandSites g n).bs (fastWeight (cc.bandSites g n).g (cc.bandSites g n).C
      (cc.bandSites g n).fast) = (cc.bandSites g n).qb := (cc.bandSites_qb hg n).symm
  rw [hq', hw] at hE
  have hgM : 0 ≤ g ^ M := Real.rpow_nonneg hg.le M
  calc 1 / 2 * g ^ M * (cc.bandSites g n).eBand κc ((cc.bandSites g n).site k) ≤
        g ^ M / 2 * ‖FastF.bqVec (cc.bandSites g n).qb
          (complexL2 (BandSites.fieldL2 H))‖ ^ 2 := by
        rw [show 1 / 2 * g ^ M = g ^ M / 2 by ring]
        exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ _ := hA

/-- **(fastF), the diagonal, compact case** (lines 1583, 1591–1593, 1712), with `c₁ = 1/2`: the
sum over far bad squares is empty. -/
theorem compactFDiag : CompactFDiagStatement := by
  intro β _ κc hρ _ _ _
  refine ⟨1 / 2, 1, by norm_num, one_pos, fun ν M _ hν _ => ?_⟩
  filter_upwards [FastF.eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
    self_mem_nhdsWithin] with g hd hg ι _ cc h hsv n k hk
  rw [cc.bandExt_bSum_eq hg n (fun j => cc.t j.1 / bandMom g n) ((cc.bandSites g n).enum k),
    mul_zero, sub_zero]
  exact cc.re_Fm_diag_ge hg hd hρ h (by linarith) h.V_bdd hsv n k hk

end CompactConfig

end LTSmallExp.Comparison
