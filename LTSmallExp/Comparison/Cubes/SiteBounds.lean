import LTSmallExp.Comparison.Cubes.BandBrackets
import LTSmallExp.Comparison.Cubes.MatrixCubes

/-!
# Section 9: the weighted gradient integrals of one active site of a band

For an active site `i = site k` of a band with `d ≤ 1/50` (so `a_i ≤ 21/20` and
`Re e^w ≥ 19/20` on the band rectangle), the local bound (F2) of the gradient columns with
constant `H`, the brackets of `BandBrackets` and the energy step give (`CubesHyp.site_bounds`):
* `∫ e^{|y−x_i|/20} W |∇u_i(w)|² ≤ 10⁴ H²` on the band rectangle (`lintegral_expWeight_le`);
* `(∫ e^{|y−x_i|/20} W |∇u_i(w)|²)³ ≤ 8 (10⁴H²) (10⁴H² K_tot)² e_i²` on the band rectangle
  (`lintegral_expWeight_le_young` and `cube_le_of_forall`, then `δ → 0`);
* `𝒯_i ≤ K_tot e_i` (`setLIntegral_exp_neg_le`);
* `∫ W |∇u_i(z_i)|² ≤ 2 H² K_tot e_i` at the mark (`lintegral_layerWeight_le`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace Cubes

theorem le_mul_of_forall_pos {x c e : ℝ} (h : ∀ δ : ℝ, 0 < δ → x ≤ c * (e + δ)) :
    x ≤ c * e := by
  have hlim : Tendsto (fun δ : ℝ => c * (e + δ)) (𝓝[>] 0) (𝓝 (c * e)) := by
    have : Tendsto (fun δ : ℝ => c * (e + δ)) (𝓝 0) (𝓝 (c * (e + 0))) :=
      (continuous_const.mul (continuous_const.add continuous_id)).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ)

theorem le_mul_sq_of_forall_pos {x c e : ℝ} (h : ∀ δ : ℝ, 0 < δ → x ≤ c * (e + δ) ^ 2) :
    x ≤ c * e ^ 2 := by
  have hlim : Tendsto (fun δ : ℝ => c * (e + δ) ^ 2) (𝓝[>] 0) (𝓝 (c * e ^ 2)) := by
    have : Tendsto (fun δ : ℝ => c * (e + δ) ^ 2) (𝓝 0) (𝓝 (c * (e + 0) ^ 2)) :=
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2)).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ)

theorem re_exp_ge_of_mem_bandRect {d : ℝ} (hd : d ≤ 1 / 50) {w : ℂ} (hw : w ∈ bandRect d) :
    19 / 20 ≤ (Complex.exp w).re := by
  simp only [bandRect, Set.mem_ofPred_eq] at hw
  obtain ⟨hre, him⟩ := hw
  rw [Complex.exp_re]
  have hd0 : 0 < d := by have := abs_nonneg w.re; linarith
  have h1 : 1 + w.re ≤ Real.exp w.re := by linarith [Real.add_one_le_exp w.re]
  have h2 : 1 - w.im ^ 2 / 2 ≤ Real.cos w.im := Real.one_sub_sq_div_two_le_cos
  have hre' := (abs_lt.1 hre).1
  have him2 : w.im ^ 2 ≤ (7 / 10 * d) ^ 2 := by
    rw [← sq_abs w.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him.le 2
  have a1 : 493 / 500 ≤ 1 + w.re := by linarith
  have a2 : 9999 / 10000 ≤ 1 - w.im ^ 2 / 2 := by nlinarith
  calc (19 / 20 : ℝ) ≤ 493 / 500 * (9999 / 10000) := by norm_num
    _ ≤ (1 + w.re) * (1 - w.im ^ 2 / 2) := mul_le_mul a1 a2 (by norm_num) (by linarith)
    _ ≤ Real.exp w.re * Real.cos w.im := mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le

theorem mem_bandRect_conj {d : ℝ} {w : ℂ} (hw : w ∈ bandRect d) :
    (starRingEnd ℂ) w ∈ bandRect d := by
  simp only [bandRect, Set.mem_ofPred_eq, Complex.conj_re, Complex.conj_im, abs_neg] at hw ⊢
  exact hw

theorem exp_le_of_le_one_div_25 {x : ℝ} (hx : x ≤ 1 / 25) : Real.exp x ≤ 21 / 20 := by
  have h1 : Real.exp x ≤ Real.exp (1 / 25) := Real.exp_le_exp.2 hx
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 25) (by norm_num [abs_of_pos])
  have h3 := (abs_le.1 h2).2
  norm_num at h3
  linarith

end Cubes

open Cubes
open LTFixedRank (H1)

namespace BandSites.CubesHyp

variable {ι : Type} [Fintype ι] {S : BandSites ι} {κc : BandConsts} {ν β M : ℝ}

omit [Fintype ι] in
theorem a_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hd : Scales.d₀' S.g ≤ 1 / 50) {i : ι} (hi : i ∈ S.active) : S.a i ≤ 21 / 20 := by
  have h := (hC.mem_active i).1 hi
  have hlog : Real.log (S.a i) ≤ 1 / 25 := by linarith [(abs_le.1 h).2]
  rw [← Real.exp_log (hC.a_pos hν hg i)]
  exact exp_le_of_le_one_div_25 hlog

omit [Fintype ι] in
theorem abs_log_t_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hd : Scales.d₀' S.g ≤ 1 / 50) {i : ι} (hi : i ∈ S.active) :
    |Real.log (S.t i / S.κ)| ≤ 1 := by
  have h := (hC.mem_active i).1 hi
  have hp := (hC.site i).pole_near
  have ht := (hC.site i).t_pos
  have hκ := hC.vec.κ_pos
  have e1 : S.pl i = pole (S.C i + S.σ i) := hC.pl_eq i
  have hpl : 0 < S.pl i := by
    rw [e1]
    exact OneSiteGaps.pole_pos (hC.site i) hν hg
  have e : Real.log (S.t i / S.κ) =
      Real.log (S.a i) - Real.log (pole (S.C i + S.σ i) / S.t i) := by
    rw [BandSites.a, ← e1, Real.log_div ht.ne' hκ.ne', Real.log_div hpl.ne' hκ.ne',
      Real.log_div hpl.ne' ht.ne']
    ring
  rw [e]
  have hd0 := d₀'_nonneg hg.le
  calc |Real.log (S.a i) - Real.log (pole (S.C i + S.σ i) / S.t i)|
      ≤ |Real.log (S.a i)| + |Real.log (pole (S.C i + S.σ i) / S.t i)| := abs_sub _ _
    _ ≤ 2 * Scales.d₀' S.g + 1 / 10 := add_le_add h hp
    _ ≤ 1 := by linarith

theorem bandKtot_pos {Cf M g : ℝ} (hCf : 1 ≤ Cf) (hg : 0 < g) : 0 < bandKtot Cf M g := by
  have hA := locA_pos
  have h1 := bandK_nonneg (Cf := Cf) (M := M) (Λ := 30 * Scales.K g) hg zero_le_one
  have h2 := bracketConst_nonneg 1
  have h3 : 0 < 160 * locA * Cf ^ 2 * (1 + M ^ 2) / g * Real.exp 224 := by
    have : 0 < Cf := by linarith
    positivity
  unfold bandKtot
  positivity

/-- **The weighted gradient integrals of one active site of a band.** -/
theorem site_bounds (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) (hM : 0 < M) (hd : Scales.d₀' S.g ≤ 1 / 50) {k : Fin S.nAct} {Cf : ℝ}
    (hF : S.SiteFieldBounds κc hC.vec (S.site k) Cf) {H : ℝ} (hH : 0 < H)
    (hG : ∀ w ∈ siteDisk (S.bs (S.Y (S.site k))) (κc.ρ / 2), ∀ (m : Fin 2) (n : Fin 2 → ℤ),
      ∫⁻ y in unitSquare n, ‖(S.gradCol κc m (S.site k) w : Plane → ℂ) y‖ₑ ^ (2 + S.g) ≤
        ENNReal.ofReal ((H * Lfun ((Complex.exp w).re *
          infDist (S.xb (S.site k)) (unitSquare n))) ^ (2 + S.g))) :
    (∀ w ∈ bandRect (Scales.d₀' S.g), expGradInt S κc w k ≤ ENNReal.ofReal (10 ^ 4 * H ^ 2)) ∧
    (∀ w ∈ bandRect (Scales.d₀' S.g), (expGradInt S κc w k).toReal ^ 3 ≤
      8 * (10 ^ 4 * H ^ 2) * (10 ^ 4 * H ^ 2 * bandKtot Cf M S.g) ^ 2 *
        S.eBand κc (S.site k) ^ 2) ∧
    S.srcErr (S.site k) ≤ bandKtot Cf M S.g * S.eBand κc (S.site k) ∧
    (∫⁻ y, ENNReal.ofReal (cubeWeight S y) *
        ∑ m, ‖(S.gradCol κc m (S.site k) (S.zmk k) : Plane → ℂ) y‖ₑ ^ 2).toReal ≤
      2 * H ^ 2 * bandKtot Cf M S.g * S.eBand κc (S.site k) := by
  have hi : S.site k ∈ S.active := (S.enum k).2
  have hai0 := hC.a_pos hν hg (S.site k)
  have hai := hC.a_le hν hg hd hi
  have hai2 : S.a (S.site k) ≤ 2 := by linarith
  have hKt := bandKtot_pos (M := M) hF.one_le hg
  have he0 := hC.eBand_nonneg hg.le (S.site k)
  have hbr : ∀ δ : ℝ, 0 < δ → ∃ v : H1,
      layerBracketSum (bandBs S κc Cf M (S.site k) v) (bandBl S κc Cf M (S.site k) v) ≤
        ENNReal.ofReal (bandKtot Cf M S.g * (S.eBand κc (S.site k) + δ)) := fun δ hδ => by
    obtain ⟨v, hv⟩ := hC.exists_tsum_localBracket_le hg hi hF hδ
    exact ⟨v, hC.layerBracketSum_band_le hν hg hg1 Cf hδ hv⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · have hρ := re_exp_ge_of_mem_bandRect hd hw
    exact lintegral_expWeight_le hg hg1 hH.le (by linarith) (measurableSet_Ωs S)
      (measurableSet_Ωl S) (hG w (hF.disk hw))
  · have hρ := re_exp_ge_of_mem_bandRect hd hw
    refine le_mul_sq_of_forall_pos fun δ hδ => ?_
    obtain ⟨v, hv⟩ := hbr δ hδ
    have hβ : 0 < 10 ^ 4 * H ^ 2 * (bandKtot Cf M S.g * (S.eBand κc (S.site k) + δ)) := by
      positivity
    have hY : ∀ lam : ℝ, 0 < lam → (expGradInt S κc w k).toReal ≤ 10 ^ 4 * H ^ 2 / lam ^ 2 +
        10 ^ 4 * H ^ 2 * (bandKtot Cf M S.g * (S.eBand κc (S.site k) + δ)) * lam := by
      intro lam hlam
      have h := lintegral_expWeight_le_young hg hg1 hH.le hai0 hai hρ (measurableSet_Ωs S)
        (measurableSet_Ωl S) (hG w (hF.disk hw)) (hC.vol_Ωs_mul_Lfun_le hν hg hg1 hM hF hai2 v)
        (hC.vol_Ωl_mul_Lfun_le hν hg hg1 hM hF hai2 v) hlam
      have h2 : expGradInt S κc w k ≤ ENNReal.ofReal (10 ^ 4 * H ^ 2 / lam ^ 2) +
          ENNReal.ofReal (10 ^ 4 * H ^ 2 * lam) *
            ENNReal.ofReal (bandKtot Cf M S.g * (S.eBand κc (S.site k) + δ)) :=
        h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv zero_le))
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)] at h2
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans (le_of_eq ?_)
      ring
    have h3 := cube_le_of_forall (by positivity) hβ hY
    calc (expGradInt S κc w k).toReal ^ 3
        ≤ 8 * (10 ^ 4 * H ^ 2) *
            (10 ^ 4 * H ^ 2 * (bandKtot Cf M S.g * (S.eBand κc (S.site k) + δ))) ^ 2 := h3
      _ = 8 * (10 ^ 4 * H ^ 2) * (10 ^ 4 * H ^ 2 * bandKtot Cf M S.g) ^ 2 *
            (S.eBand κc (S.site k) + δ) ^ 2 := by ring
  · refine le_mul_of_forall_pos fun δ hδ => ?_
    obtain ⟨v, hv⟩ := hbr δ hδ
    have hT := setLIntegral_exp_neg_le hg hg1 hai0 (by linarith : S.a (S.site k) ≤ 26)
      (measurableSet_Ωl S 0) (hC.vol_Ωl_mul_Lfun_le hν hg hg1 hM hF hai2 v 0)
    have hle : ∑' n, bandBl S κc Cf M (S.site k) v 0 n ≤
        layerBracketSum (bandBs S κc Cf M (S.site k) v) (bandBl S κc Cf M (S.site k) v) := by
      unfold layerBracketSum
      refine le_trans ?_ le_add_self
      refine le_trans (le_of_eq ?_) (le_tsum _ 0)
      rw [layerCoef, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
        one_mul]
    rw [BandSites.srcErr, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (Real.exp_pos _).le) (Continuous.aestronglyMeasurable (by fun_prop))]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hT.trans (hle.trans hv))
  · refine le_mul_of_forall_pos fun δ hδ => ?_
    obtain ⟨v, hv⟩ := hbr δ hδ
    have hz : ((S.zmk k : ℝ) : ℂ) ∈ siteDisk (S.bs (S.Y (S.site k))) (κc.ρ / 2) := by
      rw [siteDisk, mem_ball, BandSites.zmk, hC.pole_bs_Y, dist_self]
      exact half_pos hF.rho_pos
    have hre : (Complex.exp (S.zmk k : ℂ)).re = S.a (S.site k) := by
      rw [Complex.exp_ofReal_re, BandSites.zmk, Real.exp_log hai0]
    have hG' : ∀ (m : Fin 2) (n : Fin 2 → ℤ), ∫⁻ y in unitSquare n,
        ‖(S.gradCol κc m (S.site k) (S.zmk k) : Plane → ℂ) y‖ₑ ^ (2 + S.g) ≤
          ENNReal.ofReal ((H * Lfun (S.a (S.site k) *
            infDist (S.xb (S.site k)) (unitSquare n))) ^ (2 + S.g)) := by
      intro m n
      have := hG _ hz m n
      rwa [hre] at this
    have h := lintegral_layerWeight_le hg hg1 hH.le hai0 (measurableSet_Ωs S)
      (measurableSet_Ωl S) hG' (hC.vol_Ωs_mul_Lfun_le hν hg hg1 hM hF hai2 v)
      (hC.vol_Ωl_mul_Lfun_le hν hg hg1 hM hF hai2 v)
    have h2 := h.trans (mul_le_mul_of_nonneg_left hv zero_le)
    rw [← ENNReal.ofReal_mul (by positivity)] at h2
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans (le_of_eq ?_)
    ring

end BandSites.CubesHyp

end LTSmallExp.Comparison
