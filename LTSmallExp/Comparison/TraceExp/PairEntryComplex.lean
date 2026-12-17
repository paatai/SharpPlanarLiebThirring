import LTSmallExp.Comparison.TraceExp.PairEntrySite
import LTSmallExp.Foundations.Resolvent

/-!
# Complex bounds for the entries of the active coupling matrix (paper, lines 1734–1745)

Helper lemmas for (PE3) in `PairEntry.lean`: at a complex band parameter `z` in both half site
disks, the momentum `k = Re e^z` is comparable to the nominal momenta, the entry is bounded by
`C² ∬ μ_i K₀(k|y − w|) μ_j`, and the pairing of a neutral function of one site with the field of
the other is small.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP besselK0C)

namespace PairEntry

variable {g β ρ c C : ℝ}

/-- `K₀(v) ≤ 3 L(v)` for `v ≥ 1/2`. -/
lemma besselK0_le_three_Lfun {v : ℝ} (hv : 1 / 2 ≤ v) : besselK0 v ≤ 3 * Lfun v := by
  have hv0 : 0 < v := by linarith
  have h1 := LTFixedRank.besselK0_le_exp_sqrt hv0
  have h2 : Real.sqrt (Real.pi / (2 * v)) * Real.sqrt (1 + v) ≤ 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_lt_mul_of_pos_right Real.pi_lt_d2 hv0]
  have h3 : Real.sqrt (Real.pi / (2 * v)) ≤ 3 / Real.sqrt (1 + v) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by linarith))]; exact h2
  calc besselK0 v ≤ Real.exp (-v) * Real.sqrt (Real.pi / (2 * v)) := h1
    _ ≤ Real.exp (-v) * (3 / Real.sqrt (1 + v)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 3 * Lfun v := by rw [Lfun]; ring

/-- `e^{−2v} ≤ L(v)` for `v ≥ 0`. -/
lemma exp_neg_two_mul_le_Lfun {v : ℝ} (hv : 0 ≤ v) : Real.exp (-(2 * v)) ≤ Lfun v := by
  have hs : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  rw [Lfun, le_div_iff₀ hs]
  have h1 : Real.sqrt (1 + v) ≤ Real.exp v := by
    rw [← Real.sqrt_sq (Real.exp_pos v).le]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.exp_nat_mul]
    push_cast
    linarith [Real.add_one_le_exp (2 * v)]
  calc Real.exp (-(2 * v)) * Real.sqrt (1 + v) ≤ Real.exp (-(2 * v)) * Real.exp v :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-v) := by rw [← Real.exp_add]; ring_nf

/-- On the half site disk (`ρ ≤ 1`) the momentum `k = Re e^z` satisfies `7t/16 ≤ k ≤ 2t` and
`|e^z| ≤ 2k`. -/
lemma mom_range_complex {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (hρ1 : ρ ≤ 1) {z : ℂ} (hz : z ∈ siteDisk Y (ρ / 2)) :
    7 / 16 * t ≤ (Complex.exp z).re ∧ (Complex.exp z).re ≤ 2 * t ∧
      ‖Complex.exp z‖ ≤ 2 * (Complex.exp z).re := by
  have hz' : z ∈ siteDisk Y (1 / 2) := ball_subset_ball (by linarith) hz
  obtain ⟨h1, h2⟩ := exp_re_mem_of_mem_siteDisk hD.t_pos hD.pole_pos hD.pole_near hz'
  have him : |z.im| < 1 / 2 := by
    have := hz'
    rw [siteDisk, mem_ball, Complex.dist_eq] at this
    calc |z.im| = |(z - ((Real.log (pole Y) : ℝ) : ℂ)).im| := by simp
      _ ≤ ‖z - ((Real.log (pole Y) : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
      _ < 1 / 2 := this
  have hcos : 7 / 8 ≤ Real.cos z.im := by
    have h := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have : z.im ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
    linarith
  have hcos1 := Real.cos_le_one z.im
  have hE : Real.exp (3 / 5) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
  have hE' : 1 / 2 ≤ Real.exp (-(3 / 5)) := by
    have : Real.exp (-(3 / 5)) * Real.exp (3 / 5) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(3 / 5))]
  have ht := hD.t_pos
  have hx := Real.exp_pos z.re
  have hre : (Complex.exp z).re = Real.exp z.re * Real.cos z.im := Complex.exp_re z
  have hn : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
  have h1' : t / 2 ≤ Real.exp z.re := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    calc 7 / 16 * t = t / 2 * (7 / 8) := by ring
      _ ≤ Real.exp z.re * Real.cos z.im := mul_le_mul h1' hcos (by norm_num) hx.le
  · rw [hre]
    exact (mul_le_of_le_one_right hx.le hcos1).trans h2
  · rw [hre, hn]
    nlinarith

/-- The concentration scale of the site densities. -/
def densEps (g β : ℝ) : ℝ := 16 * (Real.exp (-β / g) + Real.exp (-(1 / (2 * g))))

lemma densEps_nonneg : 0 ≤ densEps g β := by unfold densEps; positivity

/-- The site density is concentrated at its center, with mass `1` (hypotheses of (PE1)). -/
lemma concSource_dens {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (hβg : Real.exp (-β / g) < 1 / 32) {k D : ℝ} (hk : t / 4 ≤ k) (hk2 : k ≤ 2 * t)
    (hkD : 1 / 2 ≤ k * D) : ConcSource k D (densEps g β) 1 1 x (dens Y) := by
  have hk0 : 0 ≤ k := le_trans (by linarith [hD.t_pos]) hk
  have habs : ∀ y, |dens Y y| = dens Y y := fun y => abs_of_nonneg (hD.nonneg y)
  obtain ⟨hmi, hmv⟩ := hD.integral_mul_momWt_le (by linarith) hk0 hk2
  have he1 : 2 * Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
  have hB0 := (Real.exp_pos (-β / g)).le
  have hT0 := (Real.exp_pos (-(1 / (2 * g)))).le
  refine ⟨hD.measurable, hD.integrable, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [habs, hD.integral_eq, le_refl]
  · rw [hD.integral_eq, sub_self, abs_zero]; exact densEps_nonneg
  · simpa only [habs] using hmi
  · simp only [habs]
    refine hmv.trans ?_
    unfold densEps
    nlinarith [mul_nonneg (sub_nonneg.2 he1) hB0]
  · intro y hy
    refine (hD.tail_bound hβg zero_le_one hk hk2 hkD (f := dens Y)
      (fun y => by rw [habs, one_mul]) y hy).trans ?_
    unfold densEps
    have : 0 ≤ k ^ 2 * Real.exp (-(2 * (k * D))) := by positivity
    nlinarith [mul_nonneg hB0 this]

/-- `|G_q(x)| ≤ (2π)⁻¹ K₀(Re q · |x|)`. -/
lemma norm_greenC_le (q : ℂ) (x : Plane) :
    ‖greenC q x‖ ≤ (2 * Real.pi)⁻¹ * besselK0 (q.re * ‖x‖) := by
  rw [greenC, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (Resolvent.norm_besselK0C_mul_le q ‖x‖) (by positivity)

/-- Kernel potentials of measurable functions are measurable. -/
lemma measurable_potential {k : ℝ} {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun y : Plane => ∫ w, besselK0 (k * dist y w) * f w := by
  have : Measurable (Function.uncurry fun (y w : Plane) => besselK0 (k * dist y w) * f w) :=
    (LTFixedRank.measurable_besselK0.comp (measurable_const.mul measurable_dist)).mul
      (hf.comp measurable_snd)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The entry is bounded by `C²` times the real coupling of the two site densities at the
momentum `k = Re e^z`. -/
lemma norm_pairEntry_le_coupling {ti tj : ℝ} {xi xj : Plane} {Yi Yj : Plane → ℝ}
    (hDi : SiteDens g β ti xi Yi) (hDj : SiteDens g β tj xj Yj)
    (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ c C) {z : ℂ}
    (hzi : z ∈ siteDisk Yi ρ) (hzj : z ∈ siteDisk Yj ρ) (hk : 0 < (Complex.exp z).re) :
    ‖pairEntry svi svj z‖ ≤ C ^ 2 * coupling (Complex.exp z).re (dens Yi) (dens Yj) := by
  set q := Complex.exp z with hq
  set k := q.re with hk_def
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (svi.bound z hzi 0)
  obtain ⟨B, hB⟩ := exists_potential_bound hDj.g_pos hk hDj.nonneg hDj.memLp
  set P : Plane → ℝ := fun y => ∫ w, besselK0 (k * dist y w) * dens Yj w with hP
  have hP0 : ∀ y, 0 ≤ P y := fun y =>
    integral_nonneg fun w => mul_nonneg (LTFixedRank.besselK0_nonneg _) (hDj.nonneg w)
  have hPm : Measurable P := measurable_potential hDj.measurable
  have hpt : ∀ y w, ‖greenC q (y - w) * svj.src z w‖ ≤
      (2 * Real.pi)⁻¹ * C * (besselK0 (k * dist y w) * dens Yj w) := by
    intro y w
    rw [norm_mul, SiteVector.src, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hDj.nonneg w)]
    have h1 := norm_greenC_le q (y - w)
    rw [← dist_eq_norm] at h1
    have h2 := svj.bound z hzj w
    calc ‖greenC q (y - w)‖ * (‖svj.ξ z w‖ * dens Yj w)
        ≤ ((2 * Real.pi)⁻¹ * besselK0 (k * dist y w)) * (C * dens Yj w) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (hDj.nonneg w))
            (mul_nonneg (norm_nonneg _) (hDj.nonneg w))
            (mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _))
      _ = _ := by ring
  have hpot : ∀ y, ‖potC q (svj.src z) y‖ ≤ (2 * Real.pi)⁻¹ * C * P y := by
    intro y
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ w, ‖greenC q (y - w) * svj.src z w‖
        ≤ ∫ w, (2 * Real.pi)⁻¹ * C * (besselK0 (k * dist y w) * dens Yj w) :=
          integral_mono_of_nonneg (Eventually.of_forall fun w => norm_nonneg _)
            ((hB y).1.const_mul _) (Eventually.of_forall fun w => hpt y w)
      _ = (2 * Real.pi)⁻¹ * C * P y := integral_const_mul _ _
  have hint : Integrable fun y => (C ^ 2 * (2 * Real.pi)⁻¹) * (dens Yi y * P y) := by
    refine (hDi.integrable.const_mul (C ^ 2 * (2 * Real.pi)⁻¹ * B)).mono'
      (measurable_const.mul (hDi.measurable.mul hPm)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h0 := hDi.nonneg y
    have hPB := (hB y).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hP0 y; positivity)]
    calc C ^ 2 * (2 * Real.pi)⁻¹ * (dens Yi y * P y)
        ≤ C ^ 2 * (2 * Real.pi)⁻¹ * (dens Yi y * B) := by gcongr
      _ = _ := by ring
  have hsrc : ∀ y, ‖svi.src z y‖ ≤ C * dens Yi y := fun y => by
    rw [SiteVector.src, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hDi.nonneg y)]
    exact mul_le_mul_of_nonneg_right (svi.bound z hzi y) (hDi.nonneg y)
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  calc ‖pairEntry svi svj z‖ = 2 * Real.pi * ‖∫ y, svi.src z y * potC q (svj.src z) y‖ := by
        rw [pairEntry, pairC, norm_mul, hn2]
    _ ≤ 2 * Real.pi * ∫ y, (C ^ 2 * (2 * Real.pi)⁻¹) * (dens Yi y * P y) := by
        gcongr
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun y => norm_nonneg _) hint (Eventually.of_forall fun y => ?_))
        dsimp only
        rw [norm_mul]
        calc ‖svi.src z y‖ * ‖potC q (svj.src z) y‖
            ≤ (C * dens Yi y) * ((2 * Real.pi)⁻¹ * C * P y) :=
              mul_le_mul (hsrc y) (hpot y) (norm_nonneg _)
                (mul_nonneg hC0 (hDi.nonneg y))
          _ = _ := by ring
    _ = C ^ 2 * coupling k (dens Yi) (dens Yj) := by
        rw [integral_const_mul]
        simp only [coupling, couplingK, hP]
        field_simp

/-- The entry bound of (PE3) for site densities, in explicit form. -/
theorem norm_pairEntry_le_aux : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (g β ρ c C ti tj : ℝ) (xi xj : Plane) (Yi Yj : Plane → ℝ)
      (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ c C) (z : ℂ),
      SiteDens g β ti xi Yi → SiteDens g β tj xj Yj → 0 < ρ → ρ ≤ 1 →
      Real.exp (-β / g) < 1 / 32 → densEps g β ≤ 1 →
      z ∈ siteDisk Yi (ρ / 2) → z ∈ siteDisk Yj (ρ / 2) →
      1 / 2 ≤ (Complex.exp z).re * dist xi xj →
      ‖pairEntry svi svj z‖ ≤
        C ^ 2 * (1 + 2 * C₁ * densEps g β) * besselK0 ((Complex.exp z).re * dist xi xj) := by
  obtain ⟨C₁, hC₁, hcoup⟩ := abs_coupling_sub_le
  refine ⟨C₁, hC₁, ?_⟩
  intro g β ρ c C ti tj xi xj Yi Yj svi svj z hDi hDj hρ hρ1 hβg hε hzi hzj hkD
  obtain ⟨hki, hki2, -⟩ := mom_range_complex hDi hρ1 hzi
  obtain ⟨hkj, hkj2, -⟩ := mom_range_complex hDj hρ1 hzj
  have hti := hDi.t_pos
  have htj := hDj.t_pos
  have hk : 0 < (Complex.exp z).re := lt_of_lt_of_le (by positivity) hki
  obtain ⟨B, hB⟩ := exists_potential_bound hDj.g_pos hk hDj.nonneg hDj.memLp
  have habs : ∀ w, |dens Yj w| = dens Yj w := fun w => abs_of_nonneg (hDj.nonneg w)
  have hcu := concSource_dens hDi hβg (by linarith) hki2 hkD
  have hcv := concSource_dens hDj hβg (by linarith) hkj2 hkD
  have h := hcoup _ (densEps g β) 1 1 1 B xi xj (dens Yi) (dens Yj) hk hkD hε hcu hcv
    (fun y => by simp only [habs]; exact (hB y).1) (fun y => by simp only [habs]; exact (hB y).2)
  rw [hDi.integral_eq, hDj.integral_eq, one_mul, one_mul] at h
  have h1 := norm_pairEntry_le_coupling hDi hDj svi svj (siteDisk_half_subset hρ hzi)
    (siteDisk_half_subset hρ hzj) hk
  have h2 : coupling (Complex.exp z).re (dens Yi) (dens Yj) ≤
      (1 + 2 * C₁ * densEps g β) * besselK0 ((Complex.exp z).re * dist xi xj) := by
    have := (abs_le.1 h).2
    linarith
  calc ‖pairEntry svi svj z‖ ≤ C ^ 2 * coupling (Complex.exp z).re (dens Yi) (dens Yj) := h1
    _ ≤ C ^ 2 * ((1 + 2 * C₁ * densEps g β) * besselK0 ((Complex.exp z).re * dist xi xj)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    _ = _ := by ring

/-! ### The neutral-receiving pairing -/

/-- Beyond `D/8` from the center the density is at most `16 e^{−1/(2g)} k² e^{−8kD}`. -/
lemma dens_far_le {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (hβg : Real.exp (-β / g) < 1 / 32) {k D : ℝ} (hk : t / 4 ≤ k) (hk2 : k ≤ 2 * t)
    (hkD : 1 / 2 ≤ k * D) (y : Plane) (hy : D / 8 ≤ dist y x) :
    dens Y y ≤ 16 * Real.exp (-(1 / (2 * g))) * k ^ 2 * Real.exp (-(8 * (k * D))) := by
  have ht := hD.t_pos
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by
    by_contra h
    nlinarith [not_lt.1 h]
  have htD : 1 / 4 ≤ t * D := by nlinarith
  have hy' : 1 / (32 * t) ≤ dist y x := by
    refine le_trans ?_ hy
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := hD.tail_le hβg y hy'
  have h2 : t ^ 2 ≤ 16 * k ^ 2 := by nlinarith
  have h3 : Real.exp (-(10 ^ 4 * t * dist y x)) ≤ Real.exp (-(8 * (k * D))) := by
    refine Real.exp_le_exp.2 ?_
    have : 8 * (k * D) ≤ 10 ^ 4 * t * dist y x := by nlinarith
    linarith
  calc dens Y y ≤ Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := h1
    _ ≤ Real.exp (-(1 / (2 * g))) * (16 * k ^ 2) * Real.exp (-(8 * (k * D))) := by gcongr
    _ = _ := by ring

/-- Integrability with respect to the site measure `μ = dens · dy`. -/
lemma integrable_siteMeasure_iff' {Y : Plane → ℝ} (hm : Measurable (dens Y))
    (hd : ∀ y, 0 ≤ dens Y y) {f : Plane → ℝ} :
    Integrable f (siteMeasure Y) ↔ Integrable fun y => dens Y y * f y := by
  have hm' : Measurable fun y => (dens Y y).toNNReal := hm.real_toNNReal
  have := integrable_withDensity_iff_integrable_smul hm' (μ := volume) (g := f)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hd _)] at this
  exact this

section Recv

variable {t : ℝ} {x : Plane} {Y : Plane → ℝ} {h : Plane → ℂ}

/-- The hypothesis `‖h‖_{L²(μ)} ≤ 1`, written with the density. -/
lemma recv_l2 (hD : SiteDens g β t x Y)
    (hi : Integrable (fun y => ‖h y‖ ^ 2) (siteMeasure Y))
    (h1 : ∫ y, ‖h y‖ ^ 2 ∂siteMeasure Y ≤ 1) :
    Integrable (fun y => dens Y y * ‖h y‖ ^ 2) ∧ ∫ y, dens Y y * ‖h y‖ ^ 2 ≤ 1 := by
  refine ⟨(integrable_siteMeasure_iff' hD.measurable hD.nonneg).1 hi, ?_⟩
  rw [← integral_siteMeasure_real hD.measurable hD.nonneg]; exact h1

/-- `∫ |h| dμ ≤ 1` when `‖h‖_{L²(μ)} ≤ 1` (`μ` is a probability measure). -/
lemma recv_norm_le (hD : SiteDens g β t x Y) (hm : Measurable h)
    (hf2 : Integrable fun y => dens Y y * ‖h y‖ ^ 2) (hv : ∫ y, dens Y y * ‖h y‖ ^ 2 ≤ 1) :
    Integrable (fun y => dens Y y * ‖h y‖) ∧ ∫ y, dens Y y * ‖h y‖ ≤ 1 := by
  have hw1 : Integrable fun y => dens Y y * (1 : ℝ) ^ 2 := by simpa using hD.integrable
  obtain ⟨hI, hV⟩ := integral_mul_le_amgm (μ := volume) one_pos (fun y => norm_nonneg (h y))
    (fun _ => zero_le_one) hD.nonneg hm.norm measurable_const hD.measurable hf2 hw1
  refine ⟨by simpa using hI, ?_⟩
  calc ∫ y, dens Y y * ‖h y‖ = ∫ y, dens Y y * ‖h y‖ * 1 := by simp
    _ ≤ _ := hV
    _ ≤ (2 * 1)⁻¹ * 1 + 1 / 2 * 1 := by gcongr; simp [hD.integral_eq]
    _ = 1 := by norm_num

/-- The first absolute moment of `h μ` about the center, with the weight `kδ e^{kδ}`,
`δ = |y − x|`, `k ≤ 2t`: by the arithmetic–geometric mean inequality it is at most
`2e e^{−β/g} + e^{−1/(4g)}` when `‖h‖_{L²(μ)} ≤ 1`. -/
lemma recv_mom_le (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) ≤ 1 / 2) {k : ℝ}
    (hk : 0 ≤ k) (hk2 : k ≤ 2 * t) (hm : Measurable h)
    (hf2 : Integrable fun y => dens Y y * ‖h y‖ ^ 2) (hv : ∫ y, dens Y y * ‖h y‖ ^ 2 ≤ 1) :
    Integrable (fun y => dens Y y * ‖h y‖ * momWt k x y) ∧
      ∫ y, dens Y y * ‖h y‖ * momWt k x y ≤
        2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (4 * g))) := by
  have hg := hD.g_pos
  set ε₂ := 2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (4 * g))) with hε₂_def
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨hmi2, hmv2⟩ := hD.integral_mul_momWt_sq_le hβg hk hk2
  have hm2 : (2 * Real.exp 1 * Real.exp (-β / g)) ^ 2 + Real.exp (-(1 / (2 * g))) ≤ ε₂ ^ 2 := by
    have e : Real.exp (-(1 / (2 * g))) = Real.exp (-(1 / (4 * g))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
    rw [e, hε₂_def]
    have : 0 ≤ 2 * Real.exp 1 * Real.exp (-β / g) * Real.exp (-(1 / (4 * g))) := by positivity
    nlinarith
  obtain ⟨hI, hV⟩ := integral_mul_le_amgm (μ := volume) (inv_pos.2 hε₂)
    (fun y => norm_nonneg (h y)) (momWt_nonneg hk x) hD.nonneg hm.norm (measurable_momWt k x)
    hD.measurable hf2 hmi2
  refine ⟨hI, hV.trans ?_⟩
  calc (2 * ε₂⁻¹)⁻¹ * (∫ y, dens Y y * ‖h y‖ ^ 2) + ε₂⁻¹ / 2 * ∫ y, dens Y y * momWt k x y ^ 2
      ≤ (2 * ε₂⁻¹)⁻¹ * 1 + ε₂⁻¹ / 2 * ε₂ ^ 2 := by gcongr; exact hmv2.trans hm2
    _ = ε₂ := by field_simp; ring

/-- Measurability of `y ↦ |K₀(q|y − w|)|`. -/
lemma measurable_norm_besselK0C_dist (q : ℂ) (w : Plane) :
    Measurable fun y : Plane => ‖besselK0C (q * (dist y w : ℂ))‖ :=
  (Resolvent.measurable_besselK0C.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_id.dist measurable_const)))).norm

/-- Measurability of `w ↦ |K₀(q|y − w|)|`. -/
lemma measurable_norm_besselK0C_dist' (q : ℂ) (y : Plane) :
    Measurable fun w : Plane => ‖besselK0C (q * (dist y w : ℂ))‖ :=
  (Resolvent.measurable_besselK0C.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_const.dist measurable_id)))).norm

/-- The tail of `h μ` beyond `D/8`, against the kernel: by the arithmetic–geometric mean
inequality and `∫ K₀² = π/k²` (paper, line 1745). -/
lemma recv_tail_le (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) < 1 / 32) {q : ℂ} {D : ℝ}
    (hk : t / 4 ≤ q.re) (hk2 : q.re ≤ 2 * t) (hkD : 1 / 2 ≤ q.re * D) (hm : Measurable h)
    (hf2 : Integrable fun y => dens Y y * ‖h y‖ ^ 2) (hv : ∫ y, dens Y y * ‖h y‖ ^ 2 ≤ 1)
    (w : Plane) :
    IntegrableOn (fun y => dens Y y * ‖h y‖ * ‖besselK0C (q * (dist y w : ℂ))‖)
        (ball x (D / 8))ᶜ ∧
      ∫ y in (ball x (D / 8))ᶜ, dens Y y * ‖h y‖ * ‖besselK0C (q * (dist y w : ℂ))‖ ≤
        (1 / 2 + 8 * Real.pi) * Real.exp (-(1 / (4 * g))) * Real.exp (-(2 * (q.re * D))) := by
  set k := q.re with hk_def
  have ht := hD.t_pos
  have hg := hD.g_pos
  have hk0 : 0 < k := by linarith
  set S := (ball x (D / 8))ᶜ with hS
  set T := 16 * Real.exp (-(1 / (2 * g))) * k ^ 2 * Real.exp (-(8 * (k * D))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hfar : ∀ y ∈ S, dens Y y ≤ T := fun y hy =>
    dens_far_le hD hβg hk hk2 hkD y (not_lt.1 fun h' => hy (mem_ball.2 h'))
  set wf : Plane → ℝ := fun y => ‖besselK0C (q * (dist y w : ℂ))‖ with hwf
  have hwm : Measurable wf := measurable_norm_besselK0C_dist q w
  have hwK : ∀ y, wf y ≤ besselK0 (k * ‖y - w‖) := fun y => by
    rw [← dist_eq_norm]; exact Resolvent.norm_besselK0C_mul_le q (dist y w)
  obtain ⟨hKi, hKv⟩ := integral_besselK0_norm_sub_sq hk0 w
  have hdomS : Integrable (fun y => T * besselK0 (k * ‖y - w‖) ^ 2) (volume.restrict S) :=
    (hKi.const_mul T).restrict
  have hptS : ∀ᵐ y ∂volume.restrict S, dens Y y * wf y ^ 2 ≤ T * besselK0 (k * ‖y - w‖) ^ 2 := by
    rw [ae_restrict_iff' measurableSet_ball.compl]
    refine Eventually.of_forall fun y hy => ?_
    exact mul_le_mul (hfar y hy) (pow_le_pow_left₀ (norm_nonneg _) (hwK y) 2) (sq_nonneg _) hT0
  have hw2 : Integrable (fun y => dens Y y * wf y ^ 2) (volume.restrict S) :=
    hdomS.mono' (hD.measurable.mul (hwm.pow_const 2)).aestronglyMeasurable
      (hptS.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.nonneg y) (sq_nonneg _))]; exact hy)
  set η := Real.exp (1 / (4 * g)) * Real.exp (2 * (k * D)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨hI, hV⟩ := integral_mul_le_amgm (μ := volume.restrict S) hη
    (fun y => norm_nonneg (h y)) (fun y => norm_nonneg _) hD.nonneg hm.norm hwm hD.measurable
    hf2.restrict hw2
  refine ⟨hI, hV.trans ?_⟩
  have hA : ∫ y in S, dens Y y * ‖h y‖ ^ 2 ≤ 1 :=
    (setIntegral_le_integral hf2 (Eventually.of_forall fun y =>
      mul_nonneg (hD.nonneg y) (sq_nonneg _))).trans hv
  have hB : ∫ y in S, dens Y y * wf y ^ 2 ≤ T * (Real.pi / k ^ 2) := by
    calc ∫ y in S, dens Y y * wf y ^ 2 ≤ ∫ y in S, T * besselK0 (k * ‖y - w‖) ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun y =>
            mul_nonneg (hD.nonneg y) (sq_nonneg _)) hdomS hptS
      _ ≤ ∫ y, T * besselK0 (k * ‖y - w‖) ^ 2 :=
          setIntegral_le_integral (hKi.const_mul T) (Eventually.of_forall fun y =>
            mul_nonneg hT0 (sq_nonneg _))
      _ = T * (Real.pi / k ^ 2) := by rw [integral_const_mul, hKv]
  have hηinv : (2 * η)⁻¹ = Real.exp (-(1 / (4 * g))) * Real.exp (-(2 * (k * D))) / 2 := by
    rw [hη_def, mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]; ring
  have hηT : η / 2 * (T * (Real.pi / k ^ 2)) =
      8 * Real.pi * (Real.exp (-(1 / (4 * g))) * Real.exp (-(6 * (k * D)))) := by
    rw [hη_def, hT]
    have e1 : Real.exp (1 / (4 * g)) * Real.exp (-(1 / (2 * g))) = Real.exp (-(1 / (4 * g))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : Real.exp (2 * (k * D)) * Real.exp (-(8 * (k * D))) = Real.exp (-(6 * (k * D))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hk2ne : k ^ 2 ≠ 0 := by positivity
    calc Real.exp (1 / (4 * g)) * Real.exp (2 * (k * D)) / 2 *
          (16 * Real.exp (-(1 / (2 * g))) * k ^ 2 * Real.exp (-(8 * (k * D))) *
            (Real.pi / k ^ 2))
        = 8 * Real.pi * ((Real.exp (1 / (4 * g)) * Real.exp (-(1 / (2 * g)))) *
            (Real.exp (2 * (k * D)) * Real.exp (-(8 * (k * D))))) * (k ^ 2 / k ^ 2) := by ring
      _ = _ := by rw [e1, e2, div_self hk2ne, mul_one]
  have h6 : Real.exp (-(6 * (k * D))) ≤ Real.exp (-(2 * (k * D))) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc (2 * η)⁻¹ * (∫ y in S, dens Y y * ‖h y‖ ^ 2) + η / 2 * ∫ y in S, dens Y y * wf y ^ 2
      ≤ (2 * η)⁻¹ * 1 + η / 2 * (T * (Real.pi / k ^ 2)) := by gcongr
    _ = Real.exp (-(1 / (4 * g))) * Real.exp (-(2 * (k * D))) / 2 +
          8 * Real.pi * (Real.exp (-(1 / (4 * g))) * Real.exp (-(6 * (k * D)))) := by
        rw [hηinv, hηT, mul_one]
    _ ≤ Real.exp (-(1 / (4 * g))) * Real.exp (-(2 * (k * D))) / 2 +
          8 * Real.pi * (Real.exp (-(1 / (4 * g))) * Real.exp (-(2 * (k * D)))) := by gcongr
    _ = _ := by ring

end Recv

/-- The tail of the source of a site vector beyond `D/8`, against the kernel. -/
lemma src_tail_le {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ)
    (hβg : Real.exp (-β / g) < 1 / 32) {D : ℝ} (hk : t / 4 ≤ (Complex.exp z).re)
    (hk2 : (Complex.exp z).re ≤ 2 * t) (hkD : 1 / 2 ≤ (Complex.exp z).re * D) (y : Plane) :
    ∫ w in (ball x (D / 8))ᶜ, ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ * ‖sv.src z w‖ ≤
      32 * Real.pi * C * Real.exp (-(1 / (2 * g))) *
        Real.exp (-(2 * ((Complex.exp z).re * D))) := by
  set q := Complex.exp z with hq
  set k := q.re with hk_def
  have ht := hD.t_pos
  have hk0 : 0 < k := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (sv.bound z hz 0)
  set T := 16 * Real.exp (-(1 / (2 * g))) * k ^ 2 * Real.exp (-(8 * (k * D))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hKi := integrable_besselK0_norm_sub hk0 y
  have hKv := integral_besselK0_norm_sub hk0 y
  have hpt : ∀ᵐ w ∂volume.restrict (ball x (D / 8))ᶜ,
      ‖besselK0C (q * (dist y w : ℂ))‖ * ‖sv.src z w‖ ≤ C * T * besselK0 (k * ‖w - y‖) := by
    rw [ae_restrict_iff' measurableSet_ball.compl]
    refine Eventually.of_forall fun w hw => ?_
    have h1 : ‖besselK0C (q * (dist y w : ℂ))‖ ≤ besselK0 (k * ‖w - y‖) :=
      (Resolvent.norm_besselK0C_mul_le q (dist y w)).trans_eq (by rw [dist_comm, dist_eq_norm])
    have h2 : ‖sv.src z w‖ ≤ C * T := by
      rw [SiteVector.src, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hD.nonneg w)]
      exact mul_le_mul (sv.bound z hz w)
        (dens_far_le hD hβg hk hk2 hkD w (not_lt.1 fun h' => hw (mem_ball.2 h')))
        (hD.nonneg w) hC0
    calc ‖besselK0C (q * (dist y w : ℂ))‖ * ‖sv.src z w‖
        ≤ besselK0 (k * ‖w - y‖) * (C * T) :=
          mul_le_mul h1 h2 (norm_nonneg _) (LTFixedRank.besselK0_nonneg _)
      _ = _ := by ring
  have hkD0 : 0 ≤ k * D := by linarith
  have h8 : Real.exp (-(8 * (k * D))) ≤ Real.exp (-(2 * (k * D))) :=
    Real.exp_le_exp.2 (by linarith)
  have hk2ne : k ^ 2 ≠ 0 := by positivity
  calc ∫ w in (ball x (D / 8))ᶜ, ‖besselK0C (q * (dist y w : ℂ))‖ * ‖sv.src z w‖
      ≤ ∫ w in (ball x (D / 8))ᶜ, C * T * besselK0 (k * ‖w - y‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hKi.const_mul _).restrict hpt
    _ ≤ ∫ w, C * T * besselK0 (k * ‖w - y‖) :=
        setIntegral_le_integral (hKi.const_mul _) (Eventually.of_forall fun w =>
          mul_nonneg (mul_nonneg hC0 hT0) (LTFixedRank.besselK0_nonneg _))
    _ = C * T * (2 * Real.pi / k ^ 2) := by rw [integral_const_mul, hKv]
    _ = 32 * Real.pi * C * Real.exp (-(1 / (2 * g))) * Real.exp (-(8 * (k * D))) *
          (k ^ 2 / k ^ 2) := by rw [hT]; ring
    _ = 32 * Real.pi * C * Real.exp (-(1 / (2 * g))) * Real.exp (-(8 * (k * D))) := by
        rw [div_self hk2ne, mul_one]
    _ ≤ _ := by gcongr

/-- The potential `G_q s = (2π)⁻¹ ∫ K₀(q|· − w|) s(w) dw`. -/
lemma potC_eq (q : ℂ) (s : Plane → ℂ) (y : Plane) :
    potC q s y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ w, besselK0C (q * (dist y w : ℂ)) * s w := by
  rw [potC, ← integral_const_mul]
  congr 1; funext w
  rw [greenC, dist_eq_norm]; ring

/-- `∫ h G_q s dμ = (2π)⁻¹ ∬ (h μ)(y) K₀(q|y − w|) s(w)`. -/
lemma integral_mul_potC_eq {Y : Plane → ℝ} (hm : Measurable (dens Y)) (hd : ∀ y, 0 ≤ dens Y y)
    (h : Plane → ℂ) (q : ℂ) (s : Plane → ℂ) :
    ∫ y, h y * potC q s y ∂siteMeasure Y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y, ((dens Y y : ℂ) * h y) * ∫ w, besselK0C (q * (dist y w : ℂ)) * s w := by
  rw [integral_siteMeasure_complex hm hd, ← integral_const_mul]
  congr 1; funext y
  rw [potC_eq]; ring

/-- The bookkeeping of the bilinear estimate for a receiving function of total variation at
most `1` and moment at most `6ε`, and a source of total variation at most `C` and moment at
most `6Cε`. -/
lemma bilinear_alg {E nU mU nV mV τ τ' Kd C ε : ℝ} (hE : 0 ≤ E) (hmU0 : 0 ≤ mU)
    (hnV0 : 0 ≤ nV) (hmV0 : 0 ≤ mV) (hKd : 0 ≤ Kd) (hC : 0 ≤ C) (hε6 : 6 * ε ≤ 1)
    (hnU : nU ≤ 1) (hmU : mU ≤ 6 * ε) (hnV : nV ≤ C) (hmV : mV ≤ C * (6 * ε)) (hτ0 : 0 ≤ τ)
    (hτ'0 : 0 ≤ τ') :
    E * (mU * (nV + mV) + (nU + mU) * mV) + nU * τ' + nV * τ +
        16 * Kd * (nU * mV + nV * mU) ≤
      E * (C * (24 * ε)) + τ' + C * τ + 16 * Kd * (C * (12 * ε)) := by
  have hε0 : 0 ≤ 6 * ε := hmU0.trans hmU
  have hmV1 : mV ≤ C := hmV.trans (mul_le_of_le_one_right hC hε6)
  have h1 : mU * (nV + mV) ≤ (6 * ε) * (C + C) :=
    mul_le_mul hmU (add_le_add hnV hmV1) (add_nonneg hnV0 hmV0) hε0
  have h2 : (nU + mU) * mV ≤ (1 + 1) * (C * (6 * ε)) :=
    mul_le_mul (add_le_add hnU (hmU.trans hε6)) hmV hmV0 (by norm_num)
  have h3 : E * (mU * (nV + mV) + (nU + mU) * mV) ≤ E * (C * (24 * ε)) := by
    have : mU * (nV + mV) + (nU + mU) * mV ≤ C * (24 * ε) := by linarith
    exact mul_le_mul_of_nonneg_left this hE
  have h4 : nU * τ' ≤ τ' := mul_le_of_le_one_left hτ'0 hnU
  have h5 : nV * τ ≤ C * τ := mul_le_mul_of_nonneg_right hnV hτ0
  have h6 : nU * mV + nV * mU ≤ C * (12 * ε) := by
    have a1 : nU * mV ≤ 1 * (C * (6 * ε)) := mul_le_mul hnU hmV hmV0 zero_le_one
    have a2 : nV * mU ≤ C * (6 * ε) := mul_le_mul hnV hmU hmU0 hC
    linarith
  have h7 : 16 * Kd * (nU * mV + nV * mU) ≤ 16 * Kd * (C * (12 * ε)) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  linarith

/-- The pairing of a neutral receiving function of site `j` with the source of site `i`
against the kernel: the bilinear estimate with vanishing main term. -/
lemma neutral_bil {CK : ℝ} (hCK : 0 < CK)
    (hK : ∀ (q : ℂ) (D ρ δ : ℝ), 0 < q.re → ‖q‖ ≤ 2 * q.re → 1 / 2 ≤ q.re * D →
      |ρ - D| ≤ δ → δ ≤ D / 4 →
      ‖besselK0C (q * ρ) - besselK0C (q * D)‖ ≤
        CK * besselK0 (q.re * D) * (q.re * δ * Real.exp (q.re * δ)))
    {ti tj : ℝ} {xi xj : Plane} {Yi Yj : Plane → ℝ} (hDi : SiteDens g β ti xi Yi)
    (hDj : SiteDens g β tj xj Yj) (sv : SiteVector g Yi ρ c C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hβg : Real.exp (-β / g) < 1 / 32)
    (hε6 : 6 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) ≤ 1) {z : ℂ}
    (hzi : z ∈ siteDisk Yi (ρ / 2)) (hzj : z ∈ siteDisk Yj (ρ / 2))
    (hkD : 1 / 2 ≤ (Complex.exp z).re * dist xj xi) {h : Plane → ℂ} (hm : Measurable h)
    (hneu : IsNeutral Yj h) (hf2 : Integrable fun y => dens Yj y * ‖h y‖ ^ 2)
    (hv : ∫ y, dens Yj y * ‖h y‖ ^ 2 ≤ 1) :
    ‖∫ y, ((dens Yj y : ℂ) * h y) *
        ∫ w, besselK0C (Complex.exp z * (dist y w : ℂ)) * sv.src z w‖ ≤
      CK * besselK0 ((Complex.exp z).re * dist xj xi) *
          (C * (24 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))))) +
        32 * Real.pi * C * Real.exp (-(1 / (2 * g))) *
          Real.exp (-(2 * ((Complex.exp z).re * dist xj xi))) +
        C * ((1 / 2 + 8 * Real.pi) * Real.exp (-(1 / (4 * g))) *
          Real.exp (-(2 * ((Complex.exp z).re * dist xj xi)))) +
        16 * ‖besselK0C (Complex.exp z * (dist xj xi : ℂ))‖ *
          (C * (12 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))))) := by
  have hzi' := siteDisk_half_subset hρ hzi
  obtain ⟨hki, hki2, hqn⟩ := mom_range_complex hDi hρ1 hzi
  obtain ⟨hkj, hkj2, -⟩ := mom_range_complex hDj hρ1 hzj
  have hti := hDi.t_pos
  have htj := hDj.t_pos
  have hg := hDi.g_pos
  have hk : 0 < (Complex.exp z).re := lt_of_lt_of_le (by positivity) hki
  have hki4 : ti / 4 ≤ (Complex.exp z).re := by linarith
  have hkj4 : tj / 4 ≤ (Complex.exp z).re := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (sv.bound z hzi' 0)
  have hB0 := (Real.exp_pos (-β / g)).le
  have hQ0 := (Real.exp_pos (-(1 / (4 * g)))).le
  have he1 : 2 * Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  have hhalf : Real.exp (-(1 / (2 * g))) ≤ Real.exp (-(1 / (4 * g))) := Real.exp_le_exp.2 (by
    have : 1 / (4 * g) ≤ 1 / (2 * g) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith)
  obtain ⟨hnUi, hnUv⟩ := recv_norm_le hDj hm hf2 hv
  obtain ⟨hmUi, hmUv⟩ := recv_mom_le hDj (by linarith) hk.le hkj2 hm hf2 hv
  have hnormU : ∀ y, ‖(dens Yj y : ℂ) * h y‖ = dens Yj y * ‖h y‖ := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hDj.nonneg y)]
  have hnormV : ∀ w, ‖sv.src z w‖ ≤ C * dens Yi w := fun w => by
    rw [SiteVector.src, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hDi.nonneg w)]
    exact mul_le_mul_of_nonneg_right (sv.bound z hzi' w) (hDi.nonneg w)
  have hUm : Measurable fun y => (dens Yj y : ℂ) * h y :=
    (Complex.measurable_ofReal.comp hDj.measurable).mul hm
  have hVm : Measurable (sv.src z) :=
    (sv.measurable z).mul (Complex.measurable_ofReal.comp hDi.measurable)
  have h𝒦 : Measurable fun ρ : ℝ => besselK0C (Complex.exp z * (ρ : ℂ)) :=
    Resolvent.measurable_besselK0C.comp (measurable_const.mul Complex.measurable_ofReal)
  have hUi : Integrable fun y => (dens Yj y : ℂ) * h y :=
    hnUi.mono' hUm.aestronglyMeasurable (Eventually.of_forall fun y => (hnormU y).le)
  have hVi : Integrable (sv.src z) :=
    (hDi.integrable.const_mul C).mono' hVm.aestronglyMeasurable (Eventually.of_forall hnormV)
  have hUmom : Integrable fun y => ‖(dens Yj y : ℂ) * h y‖ * momWt (Complex.exp z).re xj y := by
    simp_rw [hnormU]; exact hmUi
  obtain ⟨hmVi, hmVv⟩ := hDi.integral_mul_momWt_le (by linarith) hk.le hki2
  have hptV : ∀ w, ‖sv.src z w‖ * momWt (Complex.exp z).re xi w ≤
      C * (dens Yi w * momWt (Complex.exp z).re xi w) := fun w => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hnormV w) (momWt_nonneg hk.le xi w)
  have hVmom : Integrable fun w => ‖sv.src z w‖ * momWt (Complex.exp z).re xi w :=
    (hmVi.const_mul C).mono' (hVm.norm.mul (measurable_momWt _ xi)).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (momWt_nonneg hk.le xi w))]
        exact hptV w)
  obtain ⟨Bi, hBi⟩ := exists_potential_bound hg hk hDi.nonneg hDi.memLp
  have hpt𝒦 : ∀ y w, ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ * ‖sv.src z w‖ ≤
      C * (besselK0 ((Complex.exp z).re * dist y w) * dens Yi w) := fun y w => by
    calc _ ≤ besselK0 ((Complex.exp z).re * dist y w) * (C * dens Yi w) :=
          mul_le_mul (Resolvent.norm_besselK0C_mul_le _ (dist y w)) (hnormV w) (norm_nonneg _)
            (LTFixedRank.besselK0_nonneg _)
      _ = _ := by ring
  have hpot : ∀ y, Integrable fun w =>
      ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ * ‖sv.src z w‖ := fun y =>
    ((hBi y).1.const_mul C).mono'
      ((measurable_norm_besselK0C_dist' _ y).mul hVm.norm).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hpt𝒦 y w)
  have hpotB : ∀ y, ∫ w, ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ * ‖sv.src z w‖ ≤
      C * Bi := fun y =>
    (integral_mono_of_nonneg (Eventually.of_forall fun w =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((hBi y).1.const_mul C)
      (Eventually.of_forall (hpt𝒦 y))).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hBi y).2 hC0)
  have hτ : ∀ w, IntegrableOn (fun y => ‖(dens Yj y : ℂ) * h y‖ *
        ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖) (ball xj (dist xj xi / 8))ᶜ ∧
      ∫ y in (ball xj (dist xj xi / 8))ᶜ, ‖(dens Yj y : ℂ) * h y‖ *
        ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ ≤
        (1 / 2 + 8 * Real.pi) * Real.exp (-(1 / (4 * g))) *
          Real.exp (-(2 * ((Complex.exp z).re * dist xj xi))) := by
    intro w
    simp_rw [hnormU]
    exact recv_tail_le hDj hβg hkj4 hkj2 hkD hm hf2 hv w
  have hτ' : ∀ y, ∫ w in (ball xi (dist xj xi / 8))ᶜ,
      ‖besselK0C (Complex.exp z * (dist y w : ℂ))‖ * ‖sv.src z w‖ ≤
        32 * Real.pi * C * Real.exp (-(1 / (2 * g))) *
          Real.exp (-(2 * ((Complex.exp z).re * dist xj xi))) :=
    fun y => src_tail_le hDi sv hzi' hβg hki4 hki2 hkD y
  have hnear : ∀ ρ' δ, |ρ' - dist xj xi| ≤ δ → δ ≤ dist xj xi / 4 →
      ‖besselK0C (Complex.exp z * (ρ' : ℂ)) - besselK0C (Complex.exp z * (dist xj xi : ℂ))‖ ≤
        CK * besselK0 ((Complex.exp z).re * dist xj xi) *
          ((Complex.exp z).re * δ * Real.exp ((Complex.exp z).re * δ)) :=
    fun ρ' δ h1 h2 => hK _ (dist xj xi) ρ' δ hk hqn hkD h1 h2
  have hbil := norm_coupling_sub_le (𝕜 := ℂ) (u := fun y => (dens Yj y : ℂ) * h y)
    (v := sv.src z) (𝒦 := fun ρ : ℝ => besselK0C (Complex.exp z * (ρ : ℂ))) (c := xj) (c' := xi)
    hk hkD (mul_nonneg hCK.le (LTFixedRank.besselK0_nonneg _)) hUm hVm h𝒦 hUi hVi hUmom hVmom
    hnear hpot hpotB hτ hτ'
  beta_reduce at hbil
  have hUint : ∫ y, (dens Yj y : ℂ) * h y = 0 := by
    rw [← integral_siteMeasure_complex hDj.measurable hDj.nonneg]; exact hneu
  rw [hUint, zero_mul, zero_mul, sub_zero] at hbil
  refine hbil.trans ?_
  have hnU : ∫ y, ‖(dens Yj y : ℂ) * h y‖ ≤ 1 := by simp_rw [hnormU]; exact hnUv
  have hmU : ∫ y, ‖(dens Yj y : ℂ) * h y‖ * momWt (Complex.exp z).re xj y ≤
      6 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) := by
    simp_rw [hnormU]
    refine hmUv.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 he1) hB0]
  have hnV : ∫ w, ‖sv.src z w‖ ≤ C := by
    calc ∫ w, ‖sv.src z w‖ ≤ ∫ w, C * dens Yi w :=
          integral_mono hVi.norm (hDi.integrable.const_mul C) hnormV
      _ = C := by rw [integral_const_mul, hDi.integral_eq, mul_one]
  have hmV : ∫ w, ‖sv.src z w‖ * momWt (Complex.exp z).re xi w ≤
      C * (6 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g))))) := by
    calc _ ≤ ∫ w, C * (dens Yi w * momWt (Complex.exp z).re xi w) :=
          integral_mono hVmom (hmVi.const_mul C) hptV
      _ = C * ∫ w, dens Yi w * momWt (Complex.exp z).re xi w := integral_const_mul _ _
      _ ≤ C * (2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (2 * g)))) :=
          mul_le_mul_of_nonneg_left hmVv hC0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.2 he1) hB0]) hC0
  exact bilinear_alg (mul_nonneg hCK.le (LTFixedRank.besselK0_nonneg _))
    (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (momWt_nonneg hk.le xj y))
    (integral_nonneg fun w => norm_nonneg _)
    (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (momWt_nonneg hk.le xi w))
    (norm_nonneg _) hC0 hε6 hnU hmU hnV hmV (by positivity) (by positivity)

/-- The neutral-receiving bound of (PE3) for site densities, in explicit form:
`‖∫ h u_i(z) dμ_j‖ ≤ A C (e^{−β/g} + e^{−1/(4g)}) L(Re e^z · D)`. -/
theorem norm_neutral_le_aux : ∃ A : ℝ, 0 < A ∧
    ∀ (g β ρ c C ti tj : ℝ) (xi xj : Plane) (Yi Yj : Plane → ℝ) (sv : SiteVector g Yi ρ c C)
      (z : ℂ) (h : Plane → ℂ),
      SiteDens g β ti xi Yi → SiteDens g β tj xj Yj → 0 < ρ → ρ ≤ 1 →
      Real.exp (-β / g) < 1 / 32 → 6 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) ≤ 1 →
      z ∈ siteDisk Yi (ρ / 2) → z ∈ siteDisk Yj (ρ / 2) →
      1 / 2 ≤ (Complex.exp z).re * dist xi xj →
      Measurable h → IsNeutral Yj h → Integrable (fun y => ‖h y‖ ^ 2) (siteMeasure Yj) →
      ∫ y, ‖h y‖ ^ 2 ∂siteMeasure Yj ≤ 1 →
      ‖∫ y, h y * sv.field z y ∂siteMeasure Yj‖ ≤
        A * C * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) *
          Lfun ((Complex.exp z).re * dist xi xj) := by
  obtain ⟨CK, hCK, hK⟩ := norm_besselK0C_sub_le
  refine ⟨72 * CK + 40 * Real.pi + 1153 / 2, by positivity, ?_⟩
  intro g β ρ c C ti tj xi xj Yi Yj sv z h hDi hDj hρ hρ1 hβg hε6 hzi hzj hkD hm hneu hi h1
  have hkD' : 1 / 2 ≤ (Complex.exp z).re * dist xj xi := by rw [dist_comm]; exact hkD
  obtain ⟨hf2, hv⟩ := recv_l2 hDj hi h1
  have hbil := neutral_bil hCK hK hDi hDj sv hρ hρ1 hβg hε6 hzi hzj hkD' hm hneu hf2 hv
  rw [dist_comm xj xi] at hbil
  have hid : ∫ y, h y * sv.field z y ∂siteMeasure Yj = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y, ((dens Yj y : ℂ) * h y) *
        ∫ w, besselK0C (Complex.exp z * (dist y w : ℂ)) * sv.src z w :=
    integral_mul_potC_eq hDj.measurable hDj.nonneg h (Complex.exp z) (sv.src z)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (sv.bound z (siteDisk_half_subset hρ hzi) 0)
  have hg := hDi.g_pos
  have hB0 := (Real.exp_pos (-β / g)).le
  have hQ0 := (Real.exp_pos (-(1 / (4 * g)))).le
  have hK3 := besselK0_le_three_Lfun hkD
  have hKc3 : ‖besselK0C (Complex.exp z * (dist xi xj : ℂ))‖ ≤
      3 * Lfun ((Complex.exp z).re * dist xi xj) :=
    (Resolvent.norm_besselK0C_mul_le _ _).trans hK3
  have he2 := exp_neg_two_mul_le_Lfun (by linarith : 0 ≤ (Complex.exp z).re * dist xi xj)
  have heh : Real.exp (-(1 / (2 * g))) ≤ Real.exp (-β / g) + Real.exp (-(1 / (4 * g))) := by
    have : Real.exp (-(1 / (2 * g))) ≤ Real.exp (-(1 / (4 * g))) := Real.exp_le_exp.2 (by
      have : 1 / (4 * g) ≤ 1 / (2 * g) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith)
    linarith
  have heq : Real.exp (-(1 / (4 * g))) ≤ Real.exp (-β / g) + Real.exp (-(1 / (4 * g))) := by
    linarith
  have hπ : ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hπ1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [hid, norm_mul, hπ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  refine (mul_le_mul_of_nonneg_right hπ1 (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine hbil.trans ?_
  calc _ ≤ CK * (3 * Lfun ((Complex.exp z).re * dist xi xj)) *
          (C * (24 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))))) +
        32 * Real.pi * C * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) *
          Lfun ((Complex.exp z).re * dist xi xj) +
        C * ((1 / 2 + 8 * Real.pi) * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) *
          Lfun ((Complex.exp z).re * dist xi xj)) +
        16 * (3 * Lfun ((Complex.exp z).re * dist xi xj)) *
          (C * (12 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))))) := by
        gcongr
    _ = _ := by ring

end PairEntry

end LTSmallExp.Comparison
