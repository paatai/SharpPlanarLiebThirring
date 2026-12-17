import LTSmallExp.Comparison.Fields.OneSiteKernel
import LTSmallExp.Variation.Far

/-!
# One site: fields of site vectors (paper, Section 8, lines 1241–1248)

Bounds for the field `u = G_k(ξ μ_Y)` of a coordinate `ξ` of a well `Y = C + σ` satisfying the
site hypotheses, stated for a family `ξ : ℂ → Plane → ℂ` with the properties of site vectors
that are used.

* `field_pole_ge_aux` (F3, line 1247): at the pole `z = log p` the field is real and
  `u ≥ c L(p|y − x|)`: the core carries almost all of `μ_Y` in the disc of radius `e^{-β/g}/t`
  about `x`, `Re ξ ≥ 0` there with `μ_Y`-mean `≈ 1`, and `K₀(p(D + δ)) ≥ c L(pD)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0C besselK0 besselK1 freeKernel ell rescale)
open OneSiteKernel

namespace OneSiteFields

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

/-! ### Site facts -/

lemma integral_siteMeasure_complex {Y : Plane → ℝ} (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y)
    (f : Plane → ℂ) : ∫ y, f y ∂siteMeasure Y = ∫ y, (dens Y y : ℂ) * f y := by
  have hm : Measurable fun y => (dens Y y).toNNReal :=
    (OneSiteGaps.measurable_dens hY).real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := volume) hm f
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hd _), Complex.real_smul] at this
  exact this

lemma mass_ge (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    2 * Real.pi * g ≤ mass (Cc + σ) := by
  have h1 : mass (Cc + σ) = mass Cc + mass σ :=
    integral_add (OneSiteBasic.integrable_core H hν hg) (OneSiteGaps.integrable_tail H)
  have h2 : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
  linarith [OneSiteBasic.mass_core_ge H hν hg]

lemma mass_pos (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    0 < mass (Cc + σ) :=
  lt_of_lt_of_le (by positivity) (mass_ge H hν hg)

lemma dens_eq (Cc σ : Plane → ℝ) (y : Plane) :
    dens (Cc + σ) y = Cc y / mass (Cc + σ) + σ y / mass (Cc + σ) := by
  simp only [dens, Pi.add_apply, add_div]

lemma dens_nonneg (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) (y : Plane) :
    0 ≤ dens (Cc + σ) y :=
  div_nonneg (add_nonneg (H.core_nonneg y) (H.tail_nonneg y)) (mass_pos H hν hg).le

lemma integrable_dens (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    Integrable (dens (Cc + σ)) :=
  ((OneSiteBasic.integrable_core H hν hg).add (OneSiteGaps.integrable_tail H)).div_const _

lemma memLp_dens (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) :
    MemLp (dens (Cc + σ)) (ENNReal.ofReal (1 + g)) := by
  have e : dens (Cc + σ) = fun y => (mass (Cc + σ))⁻¹ * (Cc + σ) y := by
    funext y; simp only [dens, div_eq_inv_mul]
  rw [e]
  exact ((OneSiteGaps.isPot_core H hg).add (OneSiteGaps.isPot_tail H hg)).memLp.const_mul _

/-- The core lives in the disc of radius `e^{-β/g}/t` about `x`. -/
lemma core_supp (H : SiteHyp g ν β t x Cc σ) {x' : Plane} (h : Cc x' ≠ 0) :
    dist x' x ≤ Real.exp (-β / g) / t := by
  have ht := H.t_pos
  have hmem : t • (x' - x) ∈ Function.support (rescale t x Cc) := by
    simp only [Function.mem_support, LTFixedRank.rescale]
    have : x + t⁻¹ • (t • (x' - x)) = x' := by
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
    rw [this]
    exact mul_ne_zero (by positivity) h
  have h2 := H.template.support_subset hmem
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h2
  rw [le_div_iff₀ ht]; linarith [mul_comm t (dist x' x)]

/-- `mass σ / mass (C + σ) ≤ 4g`. -/
lemma mass_tail_div_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    mass σ / mass (Cc + σ) ≤ 4 * g := by
  have hm := mass_ge H hν hg
  have hmpos := mass_pos H hν hg
  have h1 := OneSiteGaps.mass_tail_le H
  have he : Real.exp (-(1 / (2 * g))) ≤ 2 * g := OneSiteBasic.exp_neg_inv_le (by positivity)
  have he2 : Real.exp (-(1 / g)) = Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / (2 * g))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have he0 := Real.exp_pos (-(1 / (2 * g)))
  have h2 : Real.exp (-(1 / g)) ≤ 4 * g ^ 2 := by rw [he2]; nlinarith
  rw [div_le_iff₀ hmpos]
  have hπ := Real.pi_gt_three
  calc mass σ ≤ 2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10 := h1
    _ ≤ 2 * Real.pi * Real.exp (-(1 / g)) := by
        have : 0 ≤ 2 * Real.pi * Real.exp (-(1 / g)) := by positivity
        linarith [div_le_self this (by norm_num : (1 : ℝ) ≤ 10 ^ 10)]
    _ ≤ 2 * Real.pi * (4 * g ^ 2) := by gcongr
    _ = 4 * g * (2 * Real.pi * g) := by ring
    _ ≤ 4 * g * mass (Cc + σ) := by gcongr

/-! ### (F3) -/

/-- (F3) for a coordinate `ξ` real on the real axis, bounded by `C`, with `μ_Y`-mean
`1 + O(e^{-c/g})` and nonnegative real part at the pole. -/
theorem field_pole_ge_aux (β c C : ℝ) (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C) (ν : ℝ)
    (hν2 : ν ≤ 1 / 2) : ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      ∀ ρ : ℝ, 0 < ρ → ∀ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ξ (conj z) y = conj (ξ z y)) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2),
        ‖(∫ y, ξ z y ∂siteMeasure (Cc + σ)) - 1‖ ≤ Real.exp (-(c / g))) →
      (∀ y, 0 ≤ (ξ ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y).re) →
      ∀ y, (potC (Complex.exp ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))
          (fun y' => ξ ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y' * dens (Cc + σ) y') y).im = 0 ∧
        Real.exp (-3) / 100 * Lfun (pole (Cc + σ) * dist y x) ≤
          (potC (Complex.exp ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))
            (fun y' => ξ ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y' * dens (Cc + σ) y') y).re := by
  have hε0 : 0 < min (min (c / 4) (1 / (16 * C))) (min (β / 10) (1 / 2)) :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT hε0] with g ⟨hg, hgε⟩
  have hgc : g ≤ c / 4 := hgε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgC : g ≤ 1 / (16 * C) := hgε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgβ : g ≤ β / 10 := hgε.trans ((min_le_right _ _).trans (min_le_left _ _))
  intro t x Cc σ H ρ hρ ξ hξm hbound hconj hmean hnn y
  set Y := Cc + σ with hY
  set p := pole Y with hp
  set z₀ : ℂ := ((Real.log p : ℝ) : ℂ) with hz₀
  set m := mass Y with hm
  set ξ₀ := ξ z₀ with hξ₀
  have ht := H.t_pos
  have hp0 : 0 < p := OneSiteGaps.pole_pos H hν2 hg
  have hmpos : 0 < m := mass_pos H hν2 hg
  have hexp : Complex.exp z₀ = (p : ℂ) := by
    rw [hz₀, ← Complex.ofReal_exp, Real.exp_log hp0]
  have hz₀mem : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  have hc0 : conj z₀ = z₀ := by rw [hz₀]; exact Complex.conj_ofReal _
  have hreal : ∀ y', ξ₀ y' = ((ξ₀ y').re : ℂ) := by
    intro y'
    have h := hconj z₀ hz₀mem y'
    rw [hc0] at h
    exact (Complex.conj_eq_iff_re.1 h.symm).symm
  have hYm : Measurable Y := H.core_meas.add H.tail_meas
  have hdm : Measurable (dens Y) := OneSiteGaps.measurable_dens hYm
  have hd0 : ∀ y', 0 ≤ dens Y y' := dens_nonneg H hν2 hg
  have hb0 : ∀ y', |(ξ₀ y').re| ≤ C := fun y' =>
    (Complex.abs_re_le_norm _).trans (hbound z₀ hz₀mem y')
  have hrem : Measurable fun x' => (ξ₀ x').re := Complex.measurable_re.comp (hξm z₀)
  set F : Plane → ℝ := fun x' => freeKernel p (y - x') * ((ξ₀ x').re * dens Y x') with hF
  have hu : potC (Complex.exp z₀) (fun y' => ξ₀ y' * dens Y y') y = ((∫ x', F x' : ℝ) : ℂ) := by
    rw [potC, hexp, ← integral_complex_ofReal]
    congr 1; funext x'
    rw [OneSiteBasic.greenC_ofReal, hreal x']
    simp only [hF]; push_cast; ring
  rw [hu, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  set D := dist y x with hD
  set δ := Real.exp (-β / g) / t with hδ
  have hδ0 : 0 < δ := by positivity
  have hr1 : (1 : ℝ) < 1 + g := by linarith
  have hCp : MemLp (fun x' => m⁻¹ * Cc x') (ENNReal.ofReal (1 + g)) :=
    (OneSiteGaps.isPot_core H hg).memLp.const_mul _
  have hFint : Integrable F := by
    have htm : AEStronglyMeasurable (fun x' => (ξ₀ x').re * dens Y x') volume :=
      (hrem.mul hdm).aestronglyMeasurable
    have hs : MemLp (fun x' => C * dens Y x') (ENNReal.ofReal (1 + g)) :=
      (memLp_dens H hg).const_mul C
    refine integrable_freeKernel_mul_of_abs_le hp0 hr1 hs htm (fun x' => ?_) y
    rw [abs_mul, abs_mul, abs_of_nonneg (hd0 x'), abs_of_pos hC]
    exact mul_le_mul_of_nonneg_right (hb0 x') (hd0 x')
  set f : Plane → ℝ := fun x' => (ξ₀ x').re * (Cc x' / m) with hf
  have hf0 : ∀ x', 0 ≤ Cc x' / m := fun x' => div_nonneg (H.core_nonneg x') hmpos.le
  set G : Plane → ℝ := fun x' => freeKernel p (y - x') * f x' with hG
  have hGint : Integrable G := by
    have htm : AEStronglyMeasurable (fun x' => (ξ₀ x').re * (Cc x' / m)) volume :=
      (hrem.mul (H.core_meas.div_const m)).aestronglyMeasurable
    have hs : MemLp (fun x' => C * (m⁻¹ * Cc x')) (ENNReal.ofReal (1 + g)) := hCp.const_mul C
    refine integrable_freeKernel_mul_of_abs_le hp0 hr1 hs htm (fun x' => ?_) y
    rw [abs_mul, abs_mul, abs_of_nonneg (hf0 x'), abs_of_pos hC, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hmpos.le), abs_of_nonneg (H.core_nonneg x')]
    calc |(ξ₀ x').re| * (Cc x' / m) ≤ C * (Cc x' / m) :=
          mul_le_mul_of_nonneg_right (hb0 x') (hf0 x')
      _ = C * (m⁻¹ * Cc x') := by ring
  have hFG : ∫ x', G x' ≤ ∫ x', F x' := integral_mono hGint hFint fun x' => by
    simp only [hF, hG, hf]
    have h1 : Cc x' / m ≤ dens Y x' := by
      rw [hY, dens_eq]; have := div_nonneg (H.tail_nonneg x') hmpos.le; linarith
    have h2 := LTFixedRank.freeKernel_nonneg p (y - x')
    have h3 := hnn x'
    gcongr
  set K := (2 * Real.pi)⁻¹ * besselK0 (p * (D + δ)) with hK
  have hfint : Integrable f := by
    refine Integrable.mono' (((OneSiteBasic.integrable_core H hν2 hg).div_const m).const_mul C)
      (hrem.mul (H.core_meas.div_const m)).aestronglyMeasurable (Eventually.of_forall fun x' => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x')]
    exact mul_le_mul_of_nonneg_right (hb0 x') (hf0 x')
  have hne : ∀ᵐ x' : Plane, x' ≠ y := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure Plane)) y)
    simpa using this
  have hKG : ∫ x', K * f x' ≤ ∫ x', G x' := by
    refine integral_mono_ae (hfint.const_mul K) hGint ?_
    filter_upwards [hne] with x' hx'
    simp only [hf, hG]
    by_cases h0 : Cc x' = 0
    · simp [h0]
    · have hd := core_supp H h0
      have hpos : 0 < ‖y - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx'))
      have hle : ‖y - x'‖ ≤ D + δ := by
        rw [← dist_eq_norm]; linarith [dist_triangle y x x', dist_comm x' x]
      have hK0 : besselK0 (p * (D + δ)) ≤ besselK0 (p * ‖y - x'‖) :=
        LTFixedRank.besselK0_antitoneOn (mem_Ioi.2 (by positivity))
          (mem_Ioi.2 (by positivity)) (by gcongr)
      have hfx : 0 ≤ (ξ₀ x').re * (Cc x' / m) := mul_nonneg (hnn x') (hf0 x')
      rw [LTFixedRank.freeKernel]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK0 (by positivity)) hfx
  rw [integral_const_mul] at hKG
  have hf_half : 1 / 2 ≤ ∫ x', f x' := by
    have hI := hmean z₀ (mem_ball_self (by positivity))
    rw [integral_siteMeasure_complex hYm hd0] at hI
    have hint1 : Integrable fun x' => (dens Y x' : ℂ) * ξ₀ x' := by
      refine Integrable.mono' ((integrable_dens H hν2 hg).const_mul C)
        ((Complex.measurable_ofReal.comp hdm).mul (hξm z₀)).aestronglyMeasurable
        (Eventually.of_forall fun x' => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 x'), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound z₀ hz₀mem x') (hd0 x')
    have hre : (∫ x', (dens Y x' : ℂ) * ξ₀ x').re = ∫ x', dens Y x' * (ξ₀ x').re := by
      have h := integral_re hint1
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      congr 1; funext x'
      rw [Complex.re_ofReal_mul]
    have hσint : Integrable fun x' => (ξ₀ x').re * (σ x' / m) := by
      refine Integrable.mono' (((OneSiteGaps.integrable_tail H).div_const m).const_mul C)
        (hrem.mul (H.tail_meas.div_const m)).aestronglyMeasurable
        (Eventually.of_forall fun x' => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (H.tail_nonneg x') hmpos.le)]
      exact mul_le_mul_of_nonneg_right (hb0 x') (div_nonneg (H.tail_nonneg x') hmpos.le)
    have hsplit : ∫ x', dens Y x' * (ξ₀ x').re =
        (∫ x', f x') + ∫ x', (ξ₀ x').re * (σ x' / m) := by
      rw [← integral_add hfint hσint]
      congr 1; funext x'
      simp only [hf]; rw [hY, dens_eq]; ring
    have hσle : ∫ x', (ξ₀ x').re * (σ x' / m) ≤ C * (mass σ / m) := by
      calc ∫ x', (ξ₀ x').re * (σ x' / m) ≤ ∫ x', C * (σ x' / m) :=
            integral_mono hσint (((OneSiteGaps.integrable_tail H).div_const m).const_mul C)
              fun x' => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb0 x'))
                (div_nonneg (H.tail_nonneg x') hmpos.le)
        _ = C * (mass σ / m) := by rw [integral_const_mul, integral_div]; rfl
    have hreI : 1 - Real.exp (-(c / g)) ≤ (∫ x', (dens Y x' : ℂ) * ξ₀ x').re := by
      have h1 := Complex.abs_re_le_norm ((∫ x', (dens Y x' : ℂ) * ξ₀ x') - 1)
      rw [Complex.sub_re, Complex.one_re] at h1
      have h2 := abs_le.1 (h1.trans hI)
      linarith [h2.1]
    have hec : Real.exp (-(c / g)) ≤ 1 / 4 := by
      have h1 := OneSiteBasic.exp_neg_inv_le (show 0 < g / c by positivity)
      rw [one_div_div] at h1
      calc Real.exp (-(c / g)) ≤ g / c := h1
        _ ≤ 1 / 4 := by rw [div_le_iff₀ hc]; linarith
    have hmσ := mass_tail_div_le H hν2 hg
    have hCσ : C * (mass σ / m) ≤ 1 / 4 := by
      have h16 : 16 * C * g ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hgC; linarith
      calc C * (mass σ / m) ≤ C * (4 * g) := by gcongr
        _ ≤ 1 / 4 := by nlinarith
    linarith
  have hpt : p ≤ Real.exp (1 / 10) * t := by
    have h := (abs_le.1 H.pole_near).2
    have h2 := Real.exp_le_exp.2 h
    rw [Real.exp_log (div_pos hp0 ht), div_le_iff₀ ht] at h2
    exact h2
  have hβg : -β / g ≤ -10 := by
    rw [div_le_iff₀ hg]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)] at hgβ; linarith
  have hpδ : p * δ ≤ 1 := by
    rw [hδ, mul_div_assoc', div_le_one ht]
    calc p * Real.exp (-β / g) ≤ Real.exp (1 / 10) * t * Real.exp (-10) := by
          gcongr
      _ = Real.exp (1 / 10 + -10) * t := by rw [Real.exp_add]; ring
      _ ≤ 1 * t := by gcongr; exact Real.exp_le_one_iff.2 (by norm_num)
      _ = t := one_mul t
  have hKlow : Real.exp (-3) / 50 * Lfun (p * D) ≤ K := by
    have hD0 : 0 ≤ D := dist_nonneg
    have hz : 0 < p * (D + δ) := by positivity
    have h1 := LTFixedRank.exp_ell_le_besselK0 hz
    have hell := LTFixedRank.ell_ge_one (p * (D + δ))
    have h2 : Lfun (p * (D + δ)) ≤
        Real.exp (-(p * (D + δ))) * ell (p * (D + δ)) / √(1 + p * (D + δ)) := by
      rw [Lfun]; gcongr; exact le_mul_of_one_le_right (Real.exp_pos _).le hell
    have h3 : Real.exp (-(p * δ)) * Lfun (p * D) ≤ √2 * Lfun (p * D + p * δ) :=
      Lfun_le_add (by positivity) (by positivity) (by nlinarith)
    have h4 : Real.exp (-1) ≤ Real.exp (-(p * δ)) := Real.exp_le_exp.2 (by linarith)
    have hLD := Lfun_nonneg (p * D)
    have hs2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hπ := Real.pi_lt_d2
    have h5 : Real.exp (-1) * Lfun (p * D) ≤ 3 / 2 * Lfun (p * (D + δ)) := by
      rw [show p * (D + δ) = p * D + p * δ by ring]
      calc Real.exp (-1) * Lfun (p * D) ≤ Real.exp (-(p * δ)) * Lfun (p * D) := by gcongr
        _ ≤ √2 * Lfun (p * D + p * δ) := h3
        _ ≤ 3 / 2 * Lfun (p * D + p * δ) := by gcongr; exact Lfun_nonneg _
    have h6 : Real.exp (-2) / 3 * Lfun (p * (D + δ)) ≤ besselK0 (p * (D + δ)) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have h7 : Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have h8 : (1 : ℝ) / 7 ≤ (2 * Real.pi)⁻¹ := by
      rw [inv_eq_one_div]; gcongr; linarith
    have hK0 := LTFixedRank.besselK0_nonneg (p * (D + δ))
    calc Real.exp (-3) / 50 * Lfun (p * D)
        = Real.exp (-2) / 50 * (Real.exp (-1) * Lfun (p * D)) := by rw [h7]; ring
      _ ≤ Real.exp (-2) / 50 * (3 / 2 * Lfun (p * (D + δ))) := by gcongr
      _ ≤ 1 / 7 * (Real.exp (-2) / 3 * Lfun (p * (D + δ))) := by
          have := Lfun_nonneg (p * (D + δ)); have := Real.exp_pos (-2); nlinarith
      _ ≤ (2 * Real.pi)⁻¹ * besselK0 (p * (D + δ)) := by
          have := Lfun_nonneg (p * (D + δ))
          gcongr
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _)
  calc Real.exp (-3) / 100 * Lfun (p * D) = Real.exp (-3) / 50 * Lfun (p * D) * (1 / 2) := by
        ring
    _ ≤ K * (1 / 2) := by gcongr
    _ ≤ K * ∫ x', f x' := by gcongr
    _ ≤ ∫ x', G x' := hKG
    _ ≤ ∫ x', F x' := hFG

/-! ### Potentials of sources dominated by the site density -/

lemma enorm_potC_le (k : ℂ) (f : Plane → ℂ) (w : Plane) :
    ‖potC k f w‖ₑ ≤ ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x' => ?_)
  rw [eNorm_mul, ← ofReal_norm]
  gcongr
  exact norm_greenC_le k _

lemma integrable_greenC_mul {k : ℂ} {f : Plane → ℂ} (hf : Measurable f) {w : Plane}
    (h : ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞) :
    Integrable fun x' => greenC k (w - x') * f x' := by
  refine ⟨(((measurable_greenC k).comp (measurable_const.sub measurable_id)).mul
    hf).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x' => ?_) h⟩
  rw [eNorm_mul, ← ofReal_norm]
  gcongr
  exact norm_greenC_le k _

/-- A bound `M` for `∫ kerD_k(w − x') |f(x')| dx'` on the unit disc about `y` bounds `|∇u(y)|`,
`u = G_k f`. -/
lemma norm_fderiv_potC_le {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} (hf : Measurable f)
    {y : Plane} {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ w ∈ ball y 1, ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞)
    (hD : ∀ w ∈ ball y 1,
      ∫⁻ x', ENNReal.ofReal (kerD k (w - x')) * ‖f x'‖ₑ ≤ ENNReal.ofReal M) :
    ‖fderiv ℝ (potC k f) y‖ ≤ M := by
  refine norm_fderiv_le_of_lip' ℝ hM ?_
  filter_upwards [ball_mem_nhds y one_pos] with w hw
  by_cases hwy : w = y
  · simp [hwy]
  have hh : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hwy)
  set h := ‖w - y‖ with hh_def
  set e : Plane := h⁻¹ • (w - y) with he_def
  have he : ‖e‖ ≤ 1 := by
    rw [he_def, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_cancel₀ hh.ne']
  have hwe : y + h • e = w := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
  have hh1 : h < 1 := by rw [mem_ball, dist_eq_norm] at hw; exact hw
  have h1 := integrable_greenC_mul hf (hint y (mem_ball_self one_pos))
  have h2 : Integrable fun x' => greenC k (y + h • e - x') * f x' := by
    rw [hwe]; exact integrable_greenC_mul hf (hint w hw)
  have key := enorm_potC_sub_le hk hf y e he hh.le h1 h2
  rw [hwe] at key
  have hbound : ∫⁻ s in Ioc 0 h, ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal h := by
    calc _ ≤ ∫⁻ s in Ioc 0 h, ENNReal.ofReal M := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => hD _ ?_
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hs.1.le]
          calc s * ‖e‖ ≤ h * 1 := mul_le_mul hs.2 he (norm_nonneg _) hh.le
            _ < 1 := by linarith
      _ = ENNReal.ofReal M * ENNReal.ofReal h := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  have h3 := key.trans hbound
  rw [← ENNReal.ofReal_mul hM, ← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-! ### Units of a site -/

lemma exp_two_le : Real.exp 2 ≤ 63 / 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := by gcongr
  rw [h2]; linarith [show (2.7182818286 : ℝ) ^ 2 ≤ 63 / 8 by norm_num]

lemma exp_four_le : Real.exp 4 ≤ 55 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := by gcongr
  rw [h2]; linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 55 by norm_num]

lemma exp_eight_le : Real.exp 8 ≤ 3000 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 8 ≤ 2.7182818286 ^ 8 := by gcongr
  rw [h2]; linarith [show (2.7182818286 : ℝ) ^ 8 ≤ 3000 by norm_num]

/-- On `|z − log p| < 1/2`, with `|log t| ≤ 1`, `k = e^z` has `Re k ≥ 1/9` and `|k| ≤ 8`. -/
lemma momentum_bounds (H : SiteHyp g ν β t x Cc σ) (hp : 0 < pole (Cc + σ))
    (hlogt : |Real.log t| ≤ 1) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 2)) :
    1 / 9 ≤ (Complex.exp z).re ∧ ‖Complex.exp z‖ ≤ 8 := by
  have ht := H.t_pos
  have hpn := abs_le.1 H.pole_near
  have hl := abs_le.1 hlogt
  have hlogp : Real.log (pole (Cc + σ)) = Real.log (pole (Cc + σ) / t) + Real.log t := by
    rw [Real.log_div hp.ne' ht.ne']; ring
  rw [mem_ball, dist_eq_norm] at hz
  have hre : |z.re - Real.log (pole (Cc + σ))| < 1 / 2 := by
    have := Complex.abs_re_le_norm (z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have him : |z.im| < 1 / 2 := by
    have := Complex.abs_im_le_norm (z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith
  have hre1 := abs_lt.1 hre
  have hzre1 : z.re ≤ 2 := by linarith
  have hzre2 : -2 ≤ z.re := by linarith
  have he2 := exp_two_le
  have hcos : 7 / 8 ≤ Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have h2 : z.im ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    linarith
  constructor
  · rw [Complex.exp_re]
    have h1 : Real.exp (-2) ≤ Real.exp z.re := Real.exp_le_exp.2 hzre2
    have h2 : 8 / 63 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    nlinarith [Real.exp_pos z.re]
  · rw [Complex.norm_exp]
    calc Real.exp z.re ≤ Real.exp 2 := Real.exp_le_exp.2 hzre1
      _ ≤ 8 := by linarith

/-- For small `g`: `e^{-1} ≤ t ≤ e` and the core radius `e^{-β/g}/t` is at most `1/2`. -/
lemma site_units (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hgβ : g ≤ β / 10)
    (hlogt : |Real.log t| ≤ 1) :
    Real.exp (-1) ≤ t ∧ t ≤ Real.exp 1 ∧ Real.exp (-β / g) / t ≤ 1 / 2 := by
  have ht := H.t_pos
  have hl := abs_le.1 hlogt
  have ht1 : Real.exp (-1) ≤ t := by
    rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hl.1
  have ht2 : t ≤ Real.exp 1 := by
    rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hl.2
  refine ⟨ht1, ht2, ?_⟩
  have hβg : -β / g ≤ -10 := by
    rw [div_le_iff₀ hg]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)] at hgβ; linarith
  rw [div_le_iff₀ ht]
  have h1 : Real.exp (-β / g) ≤ Real.exp (-10) := Real.exp_le_exp.2 hβg
  have h2 : Real.exp (-10) = Real.exp (-1) * Real.exp (-9) := by
    rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (-9) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (9 : ℝ); linarith
  rw [h2] at h1
  nlinarith [Real.exp_pos (-1), Real.exp_pos (-9)]

/-- The potential of the site density through a decaying kernel, at distance `≥ 2` of `x`. -/
lemma lintegral_site_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    (hB2 : ∀ y, σ y / mass (Cc + σ) ≤
      Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)))
    (ht1 : Real.exp (-1) ≤ t) (ht2 : t ≤ Real.exp 1) (hδ : Real.exp (-β / g) / t ≤ 1 / 2)
    {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 0 < a) (ha8 : a ≤ 8) (hA : 0 ≤ A)
    {w : Plane} (hw : 2 ≤ dist w x) :
    ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (dens (Cc + σ) x') ≤
      ENNReal.ofReal (300 * A * Lfun (a * dist w x)) := by
  set m := mass (Cc + σ) with hm_def
  have hm := mass_pos H hν hg
  have ht := H.t_pos
  have hL := Lfun_nonneg (a * dist w x)
  have he2 : Real.exp 1 ^ 2 ≤ 8 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [exp_two_le]
  have ht2' : t ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
  set b := 10 ^ 4 * t with hb_def
  have hb1 : 3333 ≤ b := by
    have h1 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith [Real.exp_one_lt_d9]
    rw [hb_def]; nlinarith
  have hpt : ∀ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (dens (Cc + σ) x') ≤
      ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Cc x' / m) +
        ENNReal.ofReal 8 * (ENNReal.ofReal (κ ‖w - x'‖) *
          ENNReal.ofReal (Real.exp (-(b * dist x' x)))) := by
    intro x'
    have h1 : ENNReal.ofReal (dens (Cc + σ) x') ≤ ENNReal.ofReal (Cc x' / m) +
        ENNReal.ofReal 8 * ENNReal.ofReal (Real.exp (-(b * dist x' x))) := by
      rw [dens_eq, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      refine (hB2 x').trans ?_
      have he : Real.exp (-(1 / (2 * g))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 < 1 / (2 * g) := by positivity
        linarith)
      have hE := Real.exp_pos (-(b * dist x' x))
      calc Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist x' x))
          ≤ 1 * 8 * Real.exp (-(b * dist x' x)) := by
            rw [hb_def]; gcongr
        _ = 8 * Real.exp (-(b * dist x' x)) := by ring
    calc ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (dens (Cc + σ) x')
        ≤ ENNReal.ofReal (κ ‖w - x'‖) * (ENNReal.ofReal (Cc x' / m) +
            ENNReal.ofReal 8 * ENNReal.ofReal (Real.exp (-(b * dist x' x)))) := by gcongr
      _ = _ := by ring
  have hmeasA : Measurable fun x' : Plane =>
      ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Cc x' / m) :=
    (ENNReal.measurable_ofReal.comp (hκ.measurable.comp
      (measurable_const.sub measurable_id).norm)).mul
      (ENNReal.measurable_ofReal.comp (H.core_meas.div_const m))
  have hcore : ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Cc x' / m) ≤
      ENNReal.ofReal (√2 * Real.exp (a / 2) * A * Lfun (a * dist w x)) := by
    refine lintegral_core_le hκ ha hA hw (by positivity) hδ (H.core_meas.div_const m)
      (fun x' hx' => core_supp H (fun h0 => hx' (by rw [h0, zero_div]))) ?_
    have hCi := OneSiteBasic.integrable_core H hν hg
    rw [← ofReal_integral_eq_lintegral_ofReal (hCi.div_const m)
      (Eventually.of_forall fun x' => div_nonneg (H.core_nonneg x') hm.le)]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, div_le_one hm]
    have h1 : m = mass Cc + mass σ :=
      integral_add hCi (OneSiteGaps.integrable_tail H)
    have h2 : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
    change mass Cc ≤ m
    linarith
  have htail := lintegral_tail_le hκ ha hA hw (b := b) (by linarith) (by linarith)
  have hs2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hea : Real.exp (a / 2) ≤ 55 :=
    (Real.exp_le_exp.2 (by linarith)).trans exp_four_le
  calc ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (dens (Cc + σ) x')
      ≤ ∫⁻ x', (ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Cc x' / m) +
          ENNReal.ofReal 8 * (ENNReal.ofReal (κ ‖w - x'‖) *
            ENNReal.ofReal (Real.exp (-(b * dist x' x))))) := lintegral_mono hpt
    _ = (∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Cc x' / m)) +
          ENNReal.ofReal 8 * ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) *
            ENNReal.ofReal (Real.exp (-(b * dist x' x))) := by
        rw [lintegral_add_left hmeasA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (√2 * Real.exp (a / 2) * A * Lfun (a * dist w x)) +
          ENNReal.ofReal 8 * ENNReal.ofReal (25 * A * Lfun (a * dist w x)) := by
        gcongr
    _ = ENNReal.ofReal (√2 * Real.exp (a / 2) * A * Lfun (a * dist w x) +
          8 * (25 * A * Lfun (a * dist w x))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ ENNReal.ofReal (300 * A * Lfun (a * dist w x)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hAL : 0 ≤ A * Lfun (a * dist w x) := mul_nonneg hA hL
        have h1 : √2 * Real.exp (a / 2) ≤ 3 / 2 * 55 := by gcongr
        nlinarith

/-- Sources `ξ μ_Y` with `|ξ| ≤ C`: `∫ κ(|w − x'|)|ξ μ_Y|(x') dx' ≤ 300 C A L(a|w − x|)`. -/
lemma lintegral_src_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    (hB2 : ∀ y, σ y / mass (Cc + σ) ≤
      Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)))
    (ht1 : Real.exp (-1) ≤ t) (ht2 : t ≤ Real.exp 1) (hδ : Real.exp (-β / g) / t ≤ 1 / 2)
    {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 0 < a) (ha8 : a ≤ 8) (hA : 0 ≤ A)
    {C : ℝ} (hC : 0 ≤ C) {ξ : Plane → ℂ} (hξ : ∀ y, ‖ξ y‖ ≤ C) {w : Plane} (hw : 2 ≤ dist w x) :
    ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ‖ξ x' * dens (Cc + σ) x'‖ₑ ≤
      ENNReal.ofReal (300 * C * A * Lfun (a * dist w x)) := by
  have hd := dens_nonneg H hν hg
  calc ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ‖ξ x' * dens (Cc + σ) x'‖ₑ
      ≤ ∫⁻ x', ENNReal.ofReal C * (ENNReal.ofReal (κ ‖w - x'‖) *
          ENNReal.ofReal (dens (Cc + σ) x')) := by
        refine lintegral_mono fun x' => ?_
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (hd x')]
        calc ENNReal.ofReal (κ ‖w - x'‖) * (ENNReal.ofReal ‖ξ x'‖ *
              ENNReal.ofReal (dens (Cc + σ) x'))
            ≤ ENNReal.ofReal (κ ‖w - x'‖) * (ENNReal.ofReal C *
              ENNReal.ofReal (dens (Cc + σ) x')) := by
              gcongr; exact hξ x'
          _ = _ := by ring
    _ = ENNReal.ofReal C * ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) *
          ENNReal.ofReal (dens (Cc + σ) x') :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (300 * A * Lfun (a * dist w x)) := by
        gcongr
        exact lintegral_site_le H hν hg hB2 ht1 ht2 hδ hκ ha ha8 hA hw
    _ = ENNReal.ofReal (300 * C * A * Lfun (a * dist w x)) := by
        rw [← ENNReal.ofReal_mul hC]; ring_nf

/-! ### (F1) -/

/-- (F1) for a coordinate `ξ` bounded by `C`: at distance `D ≥ 5` of `x`, the field and its
gradient are at most `10⁹ C L((Re k) D)`, `k = e^z`. -/
theorem field_le_far_aux (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (β C : ℝ) (hβ : 0 < β)
    (hC : 0 < C) (ν : ℝ) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      |Real.log t| ≤ 1 → ∀ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) →
      ∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2), ∀ y : Plane, 5 ≤ dist y x →
        ‖potC (Complex.exp z) (fun y' => ξ z y' * dens (Cc + σ) y') y‖ ≤
          10 ^ 9 * C * Lfun ((Complex.exp z).re * dist y x) ∧
        ‖fderiv ℝ (potC (Complex.exp z) (fun y' => ξ z y' * dens (Cc + σ) y')) y‖ ≤
          10 ^ 9 * C * Lfun ((Complex.exp z).re * dist y x) := by
  have hβ10 : 0 < β / 10 := by positivity
  filter_upwards [OneSiteBasic.tail_div_mass_bound β hβ ν hν hν2, Ioc_mem_nhdsGT hβ10]
    with g hB2 ⟨hg, hgβ⟩
  intro t x Cc σ H hlogt ξ hξm hbound z hz y hy
  specialize hB2 t x Cc σ H
  obtain ⟨ht1, ht2, hδ⟩ := site_units H hg hgβ hlogt
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hz2 : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 2) :=
    ball_subset_ball (by linarith) hz
  have hzρ : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ :=
    ball_subset_ball (by linarith) hz
  obtain ⟨ha9, hk8⟩ := momentum_bounds H hp hlogt hz2
  set k := Complex.exp z with hk
  set a := k.re with ha_def
  have ha : 0 < a := by linarith
  have ha8 : a ≤ 8 := (Complex.re_le_norm k).trans hk8
  set f : Plane → ℂ := fun y' => ξ z y' * dens (Cc + σ) y' with hf
  have hdm : Measurable (dens (Cc + σ)) :=
    OneSiteGaps.measurable_dens (H.core_meas.add H.tail_meas)
  have hfm : Measurable f := (hξm z).mul (Complex.measurable_ofReal.comp hdm)
  have hξz : ∀ y', ‖ξ z y'‖ ≤ C := hbound z hzρ
  have hκ0 := decayKernel_K0 ha
  have hκ1 := decayKernel_K1 ha (norm_nonneg k)
  have ha1 : 1 / a ≤ 9 := by rw [div_le_iff₀ ha]; linarith
  have hA0 : 2 * (1 + 1 / a) ≤ 20 := by linarith
  have hA1 : ‖k‖ * (1 + 1 / a) ≤ 80 := by
    have h1 : 0 ≤ 1 + 1 / a := by positivity
    nlinarith [norm_nonneg k]
  have hsrc0 : ∀ w : Plane, 2 ≤ dist w x →
      ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ ≤
        ENNReal.ofReal (300 * C * (2 * (1 + 1 / a)) * Lfun (a * dist w x)) := fun w hw =>
    lintegral_src_le H hν2 hg hB2 ht1 ht2 hδ hκ0 ha ha8 (by positivity) hC.le hξz hw
  have hsrc1 : ∀ w : Plane, 2 ≤ dist w x →
      ∫⁻ x', ENNReal.ofReal (kerD k (w - x')) * ‖f x'‖ₑ ≤
        ENNReal.ofReal (300 * C * (‖k‖ * (1 + 1 / a)) * Lfun (a * dist w x)) := fun w hw =>
    lintegral_src_le H hν2 hg hB2 ht1 ht2 hδ hκ1 ha ha8 (by positivity) hC.le hξz hw
  have hL := Lfun_nonneg (a * dist y x)
  constructor
  · have h1 := (enorm_potC_le k f y).trans (hsrc0 y (by linarith))
    rw [← ofReal_norm] at h1
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1).trans ?_
    calc 300 * C * (2 * (1 + 1 / a)) * Lfun (a * dist y x)
        ≤ 300 * C * 20 * Lfun (a * dist y x) := by gcongr
      _ ≤ 10 ^ 9 * C * Lfun (a * dist y x) := by nlinarith
  · have hea : Real.exp a ≤ 3000 := (Real.exp_le_exp.2 ha8).trans exp_eight_le
    have hs2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    set M := 300 * C * 80 * (√2 * Real.exp a * Lfun (a * dist y x)) with hM
    have hM0 : 0 ≤ M := by positivity
    refine (norm_fderiv_potC_le (k := k) ha hfm hM0 ?_ ?_).trans ?_
    · intro w hw
      have hdw : 4 ≤ dist w x := by
        have := dist_triangle y w x; rw [mem_ball] at hw; linarith [dist_comm w y]
      exact (hsrc0 w (by linarith)).trans_lt ENNReal.ofReal_lt_top
    · intro w hw
      have hdw : dist y x - 1 ≤ dist w x := by
        have := dist_triangle y w x; rw [mem_ball] at hw; linarith [dist_comm w y]
      refine (hsrc1 w (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : Lfun (a * dist w x) ≤ Lfun (a * dist y x - a) :=
        Lfun_anti (by nlinarith) (by nlinarith)
      have h2 : Lfun (a * dist y x - a) ≤ √2 * Real.exp a * Lfun (a * dist y x) :=
        Lfun_sub_le ha.le (by nlinarith)
      have h3 := Lfun_nonneg (a * dist w x)
      calc 300 * C * (‖k‖ * (1 + 1 / a)) * Lfun (a * dist w x)
          ≤ 300 * C * 80 * Lfun (a * dist w x) := by gcongr
        _ ≤ M := by rw [hM]; gcongr; exact h1.trans h2
    · rw [hM]
      calc 300 * C * 80 * (√2 * Real.exp a * Lfun (a * dist y x))
          ≤ 300 * C * 80 * (3 / 2 * 3000 * Lfun (a * dist y x)) := by gcongr
        _ ≤ 10 ^ 9 * C * Lfun (a * dist y x) := by nlinarith

end OneSiteFields

end LTSmallExp.Comparison
