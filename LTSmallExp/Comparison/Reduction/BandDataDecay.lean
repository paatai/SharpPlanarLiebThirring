import LTSmallExp.Comparison.Reduction.BandDataOps
import LTSmallExp.Comparison.Reduction.BandDataDecayDom
import LTSmallExp.Comparison.Reduction.BandDataDecayGrad
import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# Section 9: the field bounds of the band data

The field bounds `RealFormData.DecayFields` of the band data of a band (lines 1577–1578,
1594–1600). With `f = f_i` and `v = G_{k,q} f`, the field is `u_i^λ = G_k s_i^λ = (1 − λ) G_k f +
λ v` and `|G_k f|, |v| ≤ G_ρ |f|` (`norm_le_of_resolventEq`); Caccioppoli's inequality
(`caccioppoli_square`) bounds `∇G_k f` and `∇G_k (f − q v) = ∇v` on unit squares, and
`s_i^λ = f` where `q = 0`, which holds within three of `ℬ₀`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C freeKernel)

/-! ### Elementary bounds on `L` -/

theorem exp_neg_two_mul_le_Lfun {v : ℝ} (hv : 0 ≤ v) : Real.exp (-(2 * v)) ≤ Lfun v := by
  have h0 : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have h1a : Real.sqrt (1 + v) ≤ 1 + v := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h1 : Real.sqrt (1 + v) ≤ Real.exp v := h1a.trans (by linarith [Real.add_one_le_exp v])
  rw [Lfun, le_div_iff₀ h0]
  calc Real.exp (-(2 * v)) * Real.sqrt (1 + v) ≤ Real.exp (-(2 * v)) * Real.exp v := by gcongr
    _ = Real.exp (-v) := by rw [← Real.exp_add]; ring_nf

theorem Lfun_sub_le_exp_mul {c v : ℝ} (hc : 0 ≤ c) (hcv : c ≤ v) :
    Lfun (v - c) ≤ Real.exp c * Real.sqrt (1 + c) * Lfun v := by
  have h1 : 0 < Real.sqrt (1 + (v - c)) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have h3 : Real.sqrt (1 + v) ≤ Real.sqrt (1 + c) * Real.sqrt (1 + (v - c)) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h4 : Real.exp (-(v - c)) = Real.exp c * Real.exp (-v) := by
    rw [← Real.exp_add]; ring_nf
  rw [Lfun, Lfun, h4, div_le_iff₀ h1]
  calc Real.exp c * Real.exp (-v)
      = Real.exp c * (Real.exp (-v) / Real.sqrt (1 + v)) * Real.sqrt (1 + v) := by
        field_simp
    _ ≤ Real.exp c * (Real.exp (-v) / Real.sqrt (1 + v)) *
        (Real.sqrt (1 + c) * Real.sqrt (1 + (v - c))) := by gcongr
    _ = Real.exp c * Real.sqrt (1 + c) * (Real.exp (-v) / Real.sqrt (1 + v)) *
        Real.sqrt (1 + (v - c)) := by ring

theorem exp_two_mul_mul_sqrt_le {a : ℝ} (ha : a ≤ 3) :
    Real.exp (2 * a) * Real.sqrt (1 + 2 * a) ≤ 2187 := by
  have h1 : Real.exp (2 * a) ≤ 729 := by
    calc Real.exp (2 * a) ≤ Real.exp 6 := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
      _ = 729 := by norm_num
  have h2 : Real.sqrt (1 + 2 * a) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  calc Real.exp (2 * a) * Real.sqrt (1 + 2 * a) ≤ 729 * 3 :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
    _ = 2187 := by norm_num

theorem exp_neg_le_Lfun {a r : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3) (hr : 0 ≤ r) :
    Real.exp (-(3333 * r)) ≤ Lfun (a * r) :=
  (Real.exp_le_exp.2 (by nlinarith)).trans (exp_neg_two_mul_le_Lfun (mul_nonneg ha0 hr))

/-! ### Resolvents and their combinations -/

theorem mulL2C_zero_eq (u : L2C) : mulL2C (fun _ => ((0 : ℝ) : ℂ)) u = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C (m := fun _ => ((0 : ℝ) : ℂ)) (b := 0) measurable_const
      (fun _ => by simp) u,
    Lp.coeFn_zero ℂ 2 volume] with y h1 h2
  rw [h1, h2]
  simp

theorem norm_freeResC_le_kernel {s : ℂ} (hs : 0 < s.re) (f : L2C) :
    ∀ᵐ w ∂volume, ‖(freeResC s f : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (Real.sqrt s.re) (w - y) * ‖(f : Plane → ℂ) y‖ := by
  refine norm_le_of_resolventEq hs (q := fun _ => 0) measurable_const (fun _ => le_rfl)
    (b := 0) (fun _ => le_rfl) ?_
  simp only [mulL2C_zero_eq, sub_zero]

theorem norm_fastResC_le_kernel {s : ℂ} (hs : 0 < s.re) {q : Plane → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (Set.range q)) (f : L2C) :
    ∀ᵐ w ∂volume, ‖(fastResC q s f : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (Real.sqrt s.re) (w - y) * ‖(f : Plane → ℂ) y‖ := by
  obtain ⟨b, hb⟩ := hqb
  exact norm_le_of_resolventEq hs hq hq0 (fun y => hb (mem_range_self y))
    (fastResC_apply_eq hq hq0 ⟨b, hb⟩ hs f)

/-- `G_k(f − λ q G_{k,q} f) = (1 − λ) G_k f + λ G_{k,q} f` (lines 1559–1560). -/
theorem freeResC_sub_smul_mulL2C {s : ℂ} (hs : 0 < s.re) {q : Plane → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (Set.range q)) (lam : ℂ) (f : L2C) :
    freeResC s (f - lam • mulL2C (fun y => (q y : ℂ)) (fastResC q s f)) =
      (1 - lam) • freeResC s f + lam • fastResC q s f := by
  have hv := fastResC_apply_eq hq hq0 hqb hs f
  have hGQ : freeResC s (mulL2C (fun y => (q y : ℂ)) (fastResC q s f)) =
      freeResC s f - fastResC q s f := by
    conv_rhs => rw [hv]
    rw [map_sub, sub_sub_cancel]
  rw [map_sub, map_smul, hGQ]
  module

theorem freeGradC_sub_smul (j : Fin 2) (s lam : ℂ) (f m : L2C) :
    freeGradC j s (f - lam • m) = (1 - lam) • freeGradC j s f + lam • freeGradC j s (f - m) := by
  rw [show f - lam • m = (1 - lam) • f + lam • (f - m) by module, map_add, map_smul, map_smul]

theorem coeFn_smul_add_smul (c d : ℂ) (u v : L2C) :
    ((c • u + d • v : L2C) : Plane → ℂ) =ᵐ[volume] fun y => c * u y + d * v y := by
  filter_upwards [Lp.coeFn_add (c • u) (d • v), Lp.coeFn_smul c u, Lp.coeFn_smul d v]
    with y h1 h2 h3
  simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]

theorem norm_one_sub_mul_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℂ) :
    ‖(1 - (t : ℂ)) * a + (t : ℂ) * b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
  have e : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  calc _ ≤ ‖(1 - (t : ℂ)) * a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
      rw [norm_mul, norm_mul, e, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]

theorem norm_one_sub_mul_add_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℂ) :
    ‖(1 - (t : ℂ)) * a + (t : ℂ) * b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h := norm_one_sub_mul_add_le ht0 ht1 a b
  calc _ ≤ ((1 - t) * ‖a‖ + t * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (‖a‖ - ‖b‖))]

/-- Convexity: if `∫_A |∇G_k f|² ≤ M` and `∫_A |∇G_k (f − m)|² ≤ M`, then
`∫_A |∇G_k (f − λ m)|² ≤ M` for `0 ≤ λ ≤ 1`. -/
theorem setIntegral_gradSq_sub_smul_le {s : ℂ} {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (f m : L2C) (A : Set Plane) {M : ℝ}
    (hX : ∫ y in A, ∑ j : Fin 2, ‖(freeGradC j s f : Plane → ℂ) y‖ ^ 2 ≤ M)
    (hY : ∫ y in A, ∑ j : Fin 2, ‖(freeGradC j s (f - m) : Plane → ℂ) y‖ ^ 2 ≤ M) :
    ∫ y in A, ∑ j : Fin 2, ‖(freeGradC j s (f - (lam : ℂ) • m) : Plane → ℂ) y‖ ^ 2 ≤ M := by
  have hint : ∀ u : L2C,
      Integrable (fun y => ∑ j : Fin 2, ‖(freeGradC j s u : Plane → ℂ) y‖ ^ 2) volume :=
    fun u => integrable_finsetSum _ fun j _ => BandDataGrad.integrable_norm_sq _
  have hpt : ∀ᵐ y ∂volume,
      ∑ j : Fin 2, ‖(freeGradC j s (f - (lam : ℂ) • m) : Plane → ℂ) y‖ ^ 2 ≤
        (1 - lam) * ∑ j : Fin 2, ‖(freeGradC j s f : Plane → ℂ) y‖ ^ 2 +
        lam * ∑ j : Fin 2, ‖(freeGradC j s (f - m) : Plane → ℂ) y‖ ^ 2 := by
    have hj : ∀ j : Fin 2, ∀ᵐ y ∂volume,
        ‖(freeGradC j s (f - (lam : ℂ) • m) : Plane → ℂ) y‖ ^ 2 ≤
          (1 - lam) * ‖(freeGradC j s f : Plane → ℂ) y‖ ^ 2 +
          lam * ‖(freeGradC j s (f - m) : Plane → ℂ) y‖ ^ 2 := by
      intro j
      filter_upwards [coeFn_smul_add_smul (1 - (lam : ℂ)) (lam : ℂ) (freeGradC j s f)
        (freeGradC j s (f - m))] with y hy
      rw [freeGradC_sub_smul, hy]
      exact norm_one_sub_mul_add_sq_le hl0 hl1 _ _
    filter_upwards [ae_all_iff.2 hj] with y hy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hy j
  calc _ ≤ ∫ y in A, ((1 - lam) * ∑ j : Fin 2, ‖(freeGradC j s f : Plane → ℂ) y‖ ^ 2 +
        lam * ∑ j : Fin 2, ‖(freeGradC j s (f - m) : Plane → ℂ) y‖ ^ 2) :=
        setIntegral_mono_ae_restrict (hint _).integrableOn
          (((hint f).const_mul _).add ((hint _).const_mul _)).integrableOn (ae_restrict_of_ae hpt)
    _ = (1 - lam) * (∫ y in A, ∑ j : Fin 2, ‖(freeGradC j s f : Plane → ℂ) y‖ ^ 2) +
        lam * ∫ y in A, ∑ j : Fin 2, ‖(freeGradC j s (f - m) : Plane → ℂ) y‖ ^ 2 := by
        rw [integral_add ((hint f).const_mul _).integrableOn ((hint _).const_mul _).integrableOn,
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - lam) * M + lam * M :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by linarith))
          (mul_le_mul_of_nonneg_left hY hl0)
    _ = M := by ring

/-! ### The constant -/

/-- The constant of Caccioppoli's inequality on unit squares. -/
def caccConst : ℝ := caccioppoli_square.choose

theorem caccConst_pos : 0 < caccConst := caccioppoli_square.choose_spec.1

/-- The constant `C_u` of the field bounds of the band data. -/
def decayConst (κc : BandConsts) : ℝ := 10 ^ 8 * (1 + caccConst) * κc.Cξ

theorem decayConst_pos {κc : BandConsts} (h : 0 < κc.Cξ) : 0 < decayConst κc :=
  mul_pos (mul_pos (by norm_num) (by linarith [caccConst_pos])) h

/-! ### The band data -/

namespace BandSites

variable {ι : Type*}

/-- The facts behind the field bounds of the band data: the weight `q` is a bounded measurable
nonnegative function vanishing within three of `ℬ₀` (lines 1356, 1577), and the active sources
satisfy `G_ρ |f_i| ≲ L(ρ|w − x_i|)` and `|f_i(y)| ≲ e^{−3333|y − x_i|}` away from the center
(lines 1241, 1243–1244, 1594–1600). -/
structure DecayHyp (S : BandSites ι) (κc : BandConsts) (lam : ℝ) : Prop where
  d_le : Scales.d₀' S.g ≤ 1
  lam_nonneg : 0 ≤ lam
  lam_le : lam ≤ 1
  Cξ_pos : 0 < κc.Cξ
  K_ge : 8 ≤ S.ext.K
  ext_x : ∀ i : ↥S.active, S.ext.x i = S.xb i
  q_meas : Measurable S.qb
  q_nonneg : ∀ y, 0 ≤ S.qb y
  q_bdd : BddAbove (Set.range S.qb)
  q_zero : ∀ y, (∃ m ∈ S.ext.farBad, infDist y (unitSquare m) < 3) → S.qb y = 0
  kernel : ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g), ∀ w : Plane, 2 ≤ dist w (S.xb i) →
    ∫ y, freeKernel (bandRho z) (w - y) * ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤
      5400 * κc.Cξ * Lfun (bandRho z * dist w (S.xb i))
  tail : ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g), ∀ᵐ y ∂volume, 1 ≤ dist y (S.xb i) →
    ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤ 8 * κc.Cξ * Real.exp (-(3333 * dist y (S.xb i)))

variable {S : BandSites ι} {κc : BandConsts} {lam : ℝ}

theorem farBad_of_bandData [Fintype ι] {n : Fin 2 → ℤ} (hn : n ∈ (S.bandData lam κc).farBad) :
    n ∈ S.ext.farBad := by
  obtain ⟨hbad, hfar⟩ := hn
  refine ⟨hbad, fun i => ?_⟩
  have h1 : S.ext.K / 16 ≤ infDist (S.ext.x (S.enum (S.enum.symm i))) (unitSquare n) :=
    hfar (S.enum.symm i)
  rwa [Equiv.apply_symm_apply] at h1

namespace DecayHyp

variable (h : S.DecayHyp κc lam)
include h

theorem rho_ge {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) : 1 / 8 ≤ bandRho z :=
  bandRho_ge h.d_le hz

theorem rho_le {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) : bandRho z ≤ 3 :=
  bandRho_le h.d_le hz

theorem re_pos {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) : 0 < (Complex.exp (2 * z)).re :=
  lt_of_lt_of_le (by norm_num) (re_exp_two_mul_ge h.d_le hz)

theorem q_normBound : ∃ b : ℝ, ∀ y, ‖((S.qb y : ℝ) : ℂ)‖ ≤ b := by
  obtain ⟨b, hb⟩ := h.q_bdd
  exact ⟨b, fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h.q_nonneg y)]
    exact hb (mem_range_self y)⟩

/-- `|u_i^λ| ≤ G_ρ |f_i|`. -/
theorem lamField_dom {i : ι} {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    ∀ᵐ w ∂volume, ‖(freeResC (Complex.exp (2 * z)) (S.lamSrc lam κc i z) : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (bandRho z) (w - y) * ‖(S.actSrc κc i z : Plane → ℂ) y‖ := by
  have e := freeResC_sub_smul_mulL2C (h.re_pos hz) h.q_meas h.q_nonneg h.q_bdd (lam : ℂ)
    (S.actSrc κc i z)
  filter_upwards [norm_freeResC_le_kernel (h.re_pos hz) (S.actSrc κc i z),
    norm_fastResC_le_kernel (h.re_pos hz) h.q_meas h.q_nonneg h.q_bdd (S.actSrc κc i z),
    coeFn_smul_add_smul (1 - (lam : ℂ)) (lam : ℂ) (freeResC (Complex.exp (2 * z))
      (S.actSrc κc i z)) (fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z))]
    with w hw1 hw2 hw3
  have hw1' : ‖(freeResC (Complex.exp (2 * z)) (S.actSrc κc i z) : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (bandRho z) (w - y) * ‖(S.actSrc κc i z : Plane → ℂ) y‖ := hw1
  have hw2' : ‖(fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z) : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (bandRho z) (w - y) * ‖(S.actSrc κc i z : Plane → ℂ) y‖ := hw2
  have hl1 : 0 ≤ 1 - lam := by linarith [h.lam_le]
  rw [lamSrc, e, hw3]
  refine (norm_one_sub_mul_add_le h.lam_nonneg h.lam_le _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hw1' hl1)
    (mul_le_mul_of_nonneg_left hw2' h.lam_nonneg)).trans (le_of_eq ?_)
  ring

/-- The sup bound on a unit square at distance `D ≥ 5` from the center. -/
theorem sup_bound {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g))
    {n : Fin 2 → ℤ} (hD : 5 ≤ infDist (S.xb i) (unitSquare n)) :
    ∀ᵐ y ∂volume, y ∈ unitSquare n →
      ‖(freeResC (Complex.exp (2 * z)) (S.lamSrc lam κc i z) : Plane → ℂ) y‖ ≤
        5400 * κc.Cξ * Lfun (bandRho z * infDist (S.xb i) (unitSquare n)) := by
  have ha := h.rho_ge hz
  have hC := h.Cξ_pos
  filter_upwards [h.lamField_dom (i := i) hz] with y hy hmem
  have hDy : infDist (S.xb i) (unitSquare n) ≤ dist y (S.xb i) := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem hmem
  refine hy.trans ((h.kernel i hi z hz y (by linarith)).trans ?_)
  exact mul_le_mul_of_nonneg_left (Lfun_le_of_le (mul_nonneg (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_left hDy (by linarith))) (by linarith)

/-- Near a unit square at distance `D ≥ 5`: `G_ρ |f_i| ≤ A₀` with `A₀ = 2·10⁷ C_ξ L(ρD)`. -/
theorem kernel_near {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g))
    {n : Fin 2 → ℤ} (hD : 5 ≤ infDist (S.xb i) (unitSquare n)) {y : Plane}
    (hy : infDist y (unitSquare n) < 2) :
    ∫ w, freeKernel (bandRho z) (y - w) * ‖(S.actSrc κc i z : Plane → ℂ) w‖ ≤
      2 * 10 ^ 7 * κc.Cξ * Lfun (bandRho z * infDist (S.xb i) (unitSquare n)) := by
  have ha := h.rho_ge hz
  have ha3 := h.rho_le hz
  have hC := h.Cξ_pos
  have hr : infDist (S.xb i) (unitSquare n) - 2 < dist y (S.xb i) := by
    have := infDist_le_infDist_add_dist (x := S.xb i) (y := y) (s := unitSquare n)
    rw [dist_comm] at this
    linarith
  have hk := h.kernel i hi z hz y (by linarith)
  generalize infDist (S.xb i) (unitSquare n) = D at hD hr ⊢
  generalize bandRho z = a at ha ha3 hk ⊢
  generalize dist y (S.xb i) = r at hr hk
  have h1 : Lfun (a * r) ≤ Lfun (a * D - 2 * a) := by
    rw [show a * D - 2 * a = a * (D - 2) by ring]
    exact Lfun_le_of_le (by nlinarith) (mul_le_mul_of_nonneg_left hr.le (by linarith))
  have h2 : Lfun (a * D - 2 * a) ≤ 2187 * Lfun (a * D) :=
    (Lfun_sub_le_exp_mul (by linarith) (by nlinarith)).trans (mul_le_mul_of_nonneg_right
      (exp_two_mul_mul_sqrt_le ha3) (Lfun_nonneg _))
  have hL := Lfun_nonneg (a * D)
  calc _ ≤ 5400 * κc.Cξ * Lfun (a * r) := hk
    _ ≤ 5400 * κc.Cξ * (2187 * Lfun (a * D)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
    _ ≤ 2 * 10 ^ 7 * κc.Cξ * Lfun (a * D) := by nlinarith [mul_nonneg hC.le hL]

/-- Near a unit square at distance `D ≥ 5`: `|f_i| ≤ B₀` with `B₀ = 8 C_ξ L(ρD)`. -/
theorem src_near {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g))
    {n : Fin 2 → ℤ} (hD : 5 ≤ infDist (S.xb i) (unitSquare n)) :
    ∀ᵐ y ∂volume, infDist y (unitSquare n) < 2 →
      ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤
        8 * κc.Cξ * Lfun (bandRho z * infDist (S.xb i) (unitSquare n)) := by
  have ha := h.rho_ge hz
  have ha3 := h.rho_le hz
  have hC := h.Cξ_pos
  filter_upwards [h.tail i hi z hz] with y hy hnear
  have hr : infDist (S.xb i) (unitSquare n) - 2 < dist y (S.xb i) := by
    have := infDist_le_infDist_add_dist (x := S.xb i) (y := y) (s := unitSquare n)
    rw [dist_comm] at this
    linarith
  have hy' := hy (by linarith)
  generalize infDist (S.xb i) (unitSquare n) = D at hD hr ⊢
  generalize bandRho z = a at ha ha3 ⊢
  generalize dist y (S.xb i) = r at hr hy'
  have haD : a * D ≤ 3 * D := mul_le_mul_of_nonneg_right ha3 (by linarith)
  have h1 : Real.exp (-(3333 * r)) ≤ Lfun (a * D) :=
    (Real.exp_le_exp.2 (by nlinarith)).trans (exp_neg_two_mul_le_Lfun (by nlinarith))
  exact hy'.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- The gradient bound on a unit square at distance `D ≥ 5` from the center, from Caccioppoli's
inequality for `G_k f_i` and `G_{k,q} f_i` and the convexity of `|·|²`. -/
theorem grad_bound {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g))
    {n : Fin 2 → ℤ} (hD : 5 ≤ infDist (S.xb i) (unitSquare n)) :
    ∫ y in unitSquare n, ∑ j : Fin 2,
        ‖(freeGradC j (Complex.exp (2 * z)) (S.lamSrc lam κc i z) : Plane → ℂ) y‖ ^ 2 ≤
      (decayConst κc * Lfun (bandRho z * infDist (S.xb i) (unitSquare n))) ^ 2 := by
  have hs := h.re_pos hz
  have hC := h.Cξ_pos
  have hcac := caccioppoli_square.choose_spec.2
  obtain ⟨P, hP⟩ : ∃ P, P = κc.Cξ * Lfun (bandRho z * infDist (S.xb i) (unitSquare n)) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg hC.le (Lfun_nonneg _)
  have hA : ∀ u : L2C, (∀ᵐ w ∂volume, ‖(u : Plane → ℂ) w‖ ≤
      ∫ y, freeKernel (bandRho z) (w - y) * ‖(S.actSrc κc i z : Plane → ℂ) y‖) →
      ∀ᵐ y ∂volume, infDist y (unitSquare n) < 2 → ‖(u : Plane → ℂ) y‖ ≤ 2 * 10 ^ 7 * P := by
    intro u hu
    filter_upwards [hu] with y hy hnear
    rw [hP, ← mul_assoc]
    exact hy.trans (h.kernel_near hi hz hD hnear)
  have hB : ∀ᵐ y ∂volume, infDist y (unitSquare n) < 2 →
      ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤ 8 * P := by
    filter_upwards [h.src_near hi hz hD] with y hy hnear
    rw [hP, ← mul_assoc]
    exact hy hnear
  have hX := hcac (Complex.exp (2 * z)) hs (fun _ : Plane => (0 : ℝ)) measurable_const
    (fun _ => le_rfl) ⟨0, by rintro _ ⟨y, rfl⟩; exact le_rfl⟩ (S.actSrc κc i z)
    (freeResC (Complex.exp (2 * z)) (S.actSrc κc i z)) (by simp only [mulL2C_zero_eq, sub_zero])
    n (2 * 10 ^ 7 * P) (8 * P) (mul_nonneg (by norm_num) hP0) (mul_nonneg (by norm_num) hP0)
    (hA _ (norm_freeResC_le_kernel hs _)) hB
  simp only [mulL2C_zero_eq, sub_zero] at hX
  have hY := hcac (Complex.exp (2 * z)) hs S.qb h.q_meas h.q_nonneg h.q_bdd (S.actSrc κc i z) _
    (fastResC_apply_eq h.q_meas h.q_nonneg h.q_bdd hs _) n (2 * 10 ^ 7 * P) (8 * P)
    (mul_nonneg (by norm_num) hP0) (mul_nonneg (by norm_num) hP0)
    (hA _ (norm_fastResC_le_kernel hs h.q_meas h.q_nonneg h.q_bdd _)) hB
  have hc0 := caccioppoli_square.choose_spec.1
  have key : caccioppoli_square.choose * (16 * 10 ^ 7 + 4 * 10 ^ 14) ≤
      10 ^ 16 * (1 + caccioppoli_square.choose) ^ 2 := by
    nlinarith [sq_nonneg caccioppoli_square.choose]
  refine (setIntegral_gradSq_sub_smul_le h.lam_nonneg h.lam_le _ _ _ hX hY).trans ?_
  calc caccioppoli_square.choose * (2 * 10 ^ 7 * P * (8 * P) + (2 * 10 ^ 7 * P) ^ 2)
      = caccioppoli_square.choose * (16 * 10 ^ 7 + 4 * 10 ^ 14) * P ^ 2 := by ring
    _ ≤ 10 ^ 16 * (1 + caccioppoli_square.choose) ^ 2 * P ^ 2 :=
        mul_le_mul_of_nonneg_right key (sq_nonneg P)
    _ = _ := by rw [hP, decayConst, caccConst]; ring

/-- Near `ℬ₀` and away from the centers, `s_i^λ = f_i` and `|f_i(y)| ≤ 8 C_ξ L(ρ|y − x_i|)`. -/
theorem src_small {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    ∀ᵐ y ∂volume, 1 ≤ dist y (S.xb i) →
      (∃ m ∈ S.ext.farBad, infDist y (unitSquare m) < 3) →
      ‖(S.lamSrc lam κc i z : Plane → ℂ) y‖ ≤
        decayConst κc * Lfun (bandRho z * dist y (S.xb i)) := by
  obtain ⟨b, hb⟩ := h.q_normBound
  filter_upwards [h.tail i hi z hz, Lp.coeFn_sub (S.actSrc κc i z) ((lam : ℂ) •
      mulL2C (fun y => (S.qb y : ℂ)) (fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z))),
    Lp.coeFn_smul (lam : ℂ) (mulL2C (fun y => (S.qb y : ℂ))
      (fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z))),
    coeFn_mulL2C (m := fun y => ((S.qb y : ℝ) : ℂ)) (Complex.measurable_ofReal.comp h.q_meas) hb
      (fastResC S.qb (Complex.exp (2 * z)) (S.actSrc κc i z))] with y hy h1 h2 h3 hfar hbad
  have hq : S.qb y = 0 := h.q_zero y hbad
  have he : (S.lamSrc lam κc i z : Plane → ℂ) y = (S.actSrc κc i z : Plane → ℂ) y := by
    rw [lamSrc, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, hq]
    simp
  have ha := h.rho_ge hz
  have ha3 := h.rho_le hz
  have hC := h.Cξ_pos
  have hCc := caccConst_pos
  have hL := Lfun_nonneg (bandRho z * dist y (S.xb i))
  rw [he]
  calc _ ≤ 8 * κc.Cξ * Real.exp (-(3333 * dist y (S.xb i))) := hy hfar
    _ ≤ 8 * κc.Cξ * Lfun (bandRho z * dist y (S.xb i)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_Lfun (by linarith) ha3 (by linarith))
          (by linarith)
    _ ≤ decayConst κc * Lfun (bandRho z * dist y (S.xb i)) := by
        unfold decayConst
        nlinarith [mul_nonneg hC.le hL, mul_nonneg (mul_nonneg hCc.le hC.le) hL]

end DecayHyp

/-- **The field bounds of the band data**, from the facts about the weight and the sources. -/
theorem DecayHyp.decayFields [Fintype ι] (h : S.DecayHyp κc lam) :
    (S.bandData lam κc).DecayFields (decayConst κc) where
  Cu_pos := decayConst_pos h.Cξ_pos
  decay := fun k z hz n hD => by
    have hx : (S.bandData lam κc).x k = S.xb (S.site k) := h.ext_x (S.enum k)
    rw [hx] at hD ⊢
    have hC := h.Cξ_pos
    have hCc := caccConst_pos
    refine ⟨?_, h.grad_bound (show S.site k ∈ S.active from (S.enum k).2) hz hD⟩
    filter_upwards [h.sup_bound (show S.site k ∈ S.active from (S.enum k).2) hz hD] with y hy hmem
    refine (hy hmem).trans ?_
    have hL := Lfun_nonneg (bandRho z * infDist (S.xb (S.site k)) (unitSquare n))
    unfold decayConst
    nlinarith [mul_nonneg hC.le hL, mul_nonneg (mul_nonneg hCc.le hC.le) hL]
  src_small := fun k z hz => by
    have hx : ∀ l, (S.bandData lam κc).x l = S.xb (S.site l) := fun l => h.ext_x (S.enum l)
    filter_upwards [h.src_small (show S.site k ∈ S.active from (S.enum k).2) hz] with y hy hfar hbad
    rw [hx]
    have hK : (S.bandData lam κc).K = S.ext.K := rfl
    refine hy ?_ ?_
    · have := hfar k
      rw [hx, hK] at this
      linarith [h.K_ge]
    · obtain ⟨m, hm, hm3⟩ := hbad
      exact ⟨m, farBad_of_bandData hm, hm3⟩

end BandSites

end LTSmallExp.Comparison
