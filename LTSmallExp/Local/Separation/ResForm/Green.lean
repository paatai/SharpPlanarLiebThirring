import LTSmallExp.Foundations.Resolvent
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The free Green function at complex momenta

For `Re k > 0`, `G_k(v) = K₀(k|v|)/(2π)` (`greenC`) is the kernel of `(-Δ + k²)⁻¹`; the Herglotz
step continues `t = k²` into the upper half-plane (paper, lines 908–910). This file collects the
pointwise facts used there.

* `greenC_ofReal`, `greenC_conj`: `G_u` is the real free kernel and `G_{k̄} = conj G_k`;
* `norm_greenC_le`: `|G_k| ≤ G_{Re k}`;
* `norm_dgreenC_le`, `norm_greenC_taylor_le`: on the disc `|k' - k| < Re k / 2`, the derivative
  `∂_k G_k` (`dgreenC`) and the Taylor remainder `G_{k'} - G_k - (k' - k) ∂_k G_k` are bounded by
  multiples of `G_{Re k / 2}` and `|k' - k|² G_{Re k / 2}` (Schwarz lemma for `κ ↦ K₀(κ r)`,
  bounded by `K₀(Re k r / 2)` on the disc);
* `sub_sq_mul_integral_greenC`: the resolvent identity `G_k - G_{k'} = (k'² - k²) G_k * G_{k'}`;
* `lintegral_freeKernel_mul_freeKernel_le`: `G_u * G_u ≤ 4/(3u²) G_{u/2}`.
-/

open MeasureTheory Metric Filter Topology ComplexConjugate Set
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (besselK0 besselK0C freeKernel besselK0_antitoneOn besselK0C_ofReal)
open LTSmallExp.Resolvent (measurable_besselK0C norm_besselK0C_mul_le besselK0_nonneg
  hasDerivAt_besselK0C_mul)

/-- The free Green function `G_k(v) = K₀(k|v|)/(2π)` at a complex momentum `k`. -/
def greenC (k : ℂ) (v : Plane) : ℂ := besselK0C (k * (‖v‖ : ℂ)) / (2 * Real.pi)

/-- The derivative `∂_k G_k(v) = |v| K₀'(k|v|)/(2π)`. -/
def dgreenC (k : ℂ) (v : Plane) : ℂ :=
  (‖v‖ : ℂ) * deriv besselK0C (k * (‖v‖ : ℂ)) / (2 * Real.pi)

theorem besselK0C_conj (w : ℂ) : besselK0C (conj w) = conj (besselK0C w) := by
  simp only [LTFixedRank.besselK0C]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

theorem greenC_conj (k : ℂ) (v : Plane) : greenC (conj k) v = conj (greenC k v) := by
  simp only [greenC, map_div₀, ← besselK0C_conj, map_mul, Complex.conj_ofReal, map_ofNat]

theorem greenC_ofReal (u : ℝ) (v : Plane) : greenC u v = freeKernel u v := by
  rw [greenC, ← Complex.ofReal_mul, besselK0C_ofReal, LTFixedRank.freeKernel]
  push_cast
  ring

theorem greenC_neg (k : ℂ) (v : Plane) : greenC k (-v) = greenC k v := by
  simp only [greenC, norm_neg]

theorem greenC_sub_comm (k : ℂ) (x y : Plane) : greenC k (x - y) = greenC k (y - x) := by
  rw [← neg_sub, greenC_neg]

theorem norm_two_pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem norm_greenC_le (k : ℂ) (v : Plane) : ‖greenC k v‖ ≤ freeKernel k.re v := by
  rw [greenC, norm_div, norm_two_pi, LTFixedRank.freeKernel, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_besselK0C_mul_le k ‖v‖) (by positivity)

theorem measurable_greenC (k : ℂ) : Measurable (greenC k) :=
  (measurable_besselK0C.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp measurable_norm))).div_const _

theorem measurable_dgreenC (k : ℂ) : Measurable (dgreenC k) :=
  ((Complex.measurable_ofReal.comp measurable_norm).mul ((measurable_deriv besselK0C).comp
    (measurable_const.mul (Complex.measurable_ofReal.comp measurable_norm)))).div_const _

theorem freeKernel_anti {u u' : ℝ} (hu : 0 < u) (huu' : u ≤ u') (v : Plane) :
    freeKernel u' v ≤ freeKernel u v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [LTFixedRank.freeKernel]
  · have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
    unfold LTFixedRank.freeKernel
    refine mul_le_mul_of_nonneg_left (besselK0_antitoneOn (mem_Ioi.2 (mul_pos hu hr))
      (mem_Ioi.2 (mul_pos (hu.trans_le huu') hr)) (mul_le_mul_of_nonneg_right huu' hr.le))
      (by positivity)

/-! ### Taylor bounds in the momentum -/

theorem re_gt_of_mem_ball {k κ : ℂ} (hκ : κ ∈ ball k (k.re / 2)) : k.re / 2 < κ.re := by
  have h1 := Complex.abs_re_le_norm (κ - k)
  rw [Complex.sub_re] at h1
  rw [mem_ball, dist_eq_norm] at hκ
  linarith [(abs_lt.1 (h1.trans_lt hκ)).1]

theorem norm_besselK0C_mul_le_of_mem_ball {k κ : ℂ} (hk : 0 < k.re) (hκ : κ ∈ ball k (k.re / 2))
    {r : ℝ} (hr : 0 ≤ r) : ‖besselK0C (κ * r)‖ ≤ besselK0 (k.re / 2 * r) := by
  have hre := re_gt_of_mem_ball hκ
  refine (norm_besselK0C_mul_le κ r).trans ?_
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · exact besselK0_antitoneOn (mem_Ioi.2 (by positivity))
      (mem_Ioi.2 (mul_pos (by linarith) hr)) (mul_le_mul_of_nonneg_right hre.le hr.le)

theorem differentiableOn_besselK0C_mul {k : ℂ} (hk : 0 < k.re) {r : ℝ} (hr : 0 ≤ r) :
    DifferentiableOn ℂ (fun κ : ℂ ↦ besselK0C (κ * r)) (ball k (k.re / 2)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Complex.ofReal_zero, mul_zero]
    exact differentiableOn_const _
  · intro κ hκ
    have hre : 0 < κ.re := by linarith [re_gt_of_mem_ball hκ]
    exact (hasDerivAt_besselK0C_mul hre hr).differentiableAt.differentiableWithinAt

theorem deriv_besselK0C_mul {k : ℂ} (hk : 0 < k.re) {r : ℝ} (hr : 0 ≤ r) :
    deriv (fun κ : ℂ ↦ besselK0C (κ * r)) k = r * deriv besselK0C (k * r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · exact (hasDerivAt_besselK0C_mul hk hr).deriv

/-- Schwarz lemma for `F(κ) = K₀(κ r)` on the disc `|κ - k| < Re k / 2`, where
`|F| ≤ M = K₀(Re k r / 2)`: `|F'(k)| ≤ 4M / Re k` and
`|F(k') - F(k) - (k' - k) F'(k)| ≤ 16 M |k' - k|² / (Re k)²`. -/
theorem besselK0C_mul_schwarz {k : ℂ} (hk : 0 < k.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖deriv (fun κ : ℂ ↦ besselK0C (κ * r)) k‖ ≤ 4 / k.re * besselK0 (k.re / 2 * r) ∧
      ∀ k' ∈ ball k (k.re / 2),
        ‖besselK0C (k' * r) - besselK0C (k * r) -
            (k' - k) * deriv (fun κ : ℂ ↦ besselK0C (κ * r)) k‖ ≤
          16 / k.re ^ 2 * besselK0 (k.re / 2 * r) * ‖k' - k‖ ^ 2 := by
  set F : ℂ → ℂ := fun κ ↦ besselK0C (κ * r)
  set ρ := k.re / 2 with hρ
  set M := besselK0 (k.re / 2 * r)
  have hρ0 : 0 < ρ := by positivity
  have hM0 : 0 ≤ M := besselK0_nonneg _
  have hF : DifferentiableOn ℂ F (ball k ρ) := differentiableOn_besselK0C_mul hk hr
  have hFM : ∀ κ ∈ ball k ρ, ‖F κ‖ ≤ M := fun κ hκ ↦ norm_besselK0C_mul_le_of_mem_ball hk hκ hr
  have hk0 : k ∈ ball k ρ := mem_ball_self hρ0
  have hmaps1 : MapsTo F (ball k ρ) (closedBall (F k) (2 * M)) := fun κ hκ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (F κ) (F k), hFM κ hκ, hFM k hk0]
  set g := dslope F k
  have hg : DifferentiableOn ℂ g (ball k ρ) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds k hρ0)).2 hF
  have hgb : ∀ κ ∈ ball k ρ, ‖g κ‖ ≤ 2 * M / ρ := fun κ hκ ↦
    Complex.norm_dslope_le_div_of_mapsTo_ball hF hmaps1 hκ
  have hgk : g k = deriv F k := dslope_same F k
  refine ⟨?_, fun k' hk' ↦ ?_⟩
  · rw [← hgk]
    refine (hgb k hk0).trans (le_of_eq ?_)
    rw [hρ]; field_simp; ring
  · have hmaps2 : MapsTo g (ball k ρ) (closedBall (g k) (2 * (2 * M / ρ))) := fun κ hκ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (g κ) (g k), hgb κ hκ, hgb k hk0]
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmaps2 hk'
    have e : F k' - F k - (k' - k) * deriv F k = (k' - k) * (g k' - g k) := by
      have := sub_smul_dslope F k k'
      rw [smul_eq_mul] at this
      rw [← hgk, mul_sub, this]
    change ‖F k' - F k - (k' - k) * deriv F k‖ ≤ _
    rw [e, norm_mul, ← dist_eq_norm (g k'), dist_eq_norm k' k] at *
    calc ‖k' - k‖ * dist (g k') (g k) ≤ ‖k' - k‖ * (2 * (2 * M / ρ) / ρ * ‖k' - k‖) :=
          mul_le_mul_of_nonneg_left hsch (norm_nonneg _)
      _ = 16 / k.re ^ 2 * M * ‖k' - k‖ ^ 2 := by rw [hρ]; field_simp; ring

theorem dgreenC_eq {k : ℂ} (hk : 0 < k.re) (v : Plane) :
    dgreenC k v = deriv (fun κ : ℂ ↦ besselK0C (κ * (‖v‖ : ℂ))) k / (2 * Real.pi) := by
  rw [dgreenC, deriv_besselK0C_mul hk (norm_nonneg v)]

theorem norm_dgreenC_le {k : ℂ} (hk : 0 < k.re) (v : Plane) :
    ‖dgreenC k v‖ ≤ 4 / k.re * freeKernel (k.re / 2) v := by
  rw [dgreenC_eq hk, norm_div, norm_two_pi, LTFixedRank.freeKernel]
  have h := (besselK0C_mul_schwarz hk (norm_nonneg v)).1
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 4 / k.re * besselK0 (k.re / 2 * ‖v‖) := h
    _ = _ := by field_simp

theorem norm_greenC_taylor_le {k k' : ℂ} (hk : 0 < k.re) (hk' : k' ∈ ball k (k.re / 2))
    (v : Plane) :
    ‖greenC k' v - greenC k v - (k' - k) * dgreenC k v‖ ≤
      16 / k.re ^ 2 * ‖k' - k‖ ^ 2 * freeKernel (k.re / 2) v := by
  have h := (besselK0C_mul_schwarz hk (norm_nonneg v)).2 k' hk'
  have e : greenC k' v - greenC k v - (k' - k) * dgreenC k v =
      (besselK0C (k' * ‖v‖) - besselK0C (k * ‖v‖) -
        (k' - k) * deriv (fun κ : ℂ ↦ besselK0C (κ * (‖v‖ : ℂ))) k) / (2 * Real.pi) := by
    rw [greenC, greenC, dgreenC_eq hk]
    ring
  rw [e, norm_div, norm_two_pi, LTFixedRank.freeKernel, div_le_iff₀ (by positivity)]
  calc _ ≤ 16 / k.re ^ 2 * besselK0 (k.re / 2 * ‖v‖) * ‖k' - k‖ ^ 2 := h
    _ = _ := by field_simp

/-! ### The resolvent identity -/

theorem integrable_greenC_mul_greenC {k k' : ℂ} (hk : 0 < k.re) (hk' : 0 < k'.re)
    (x y : Plane) : Integrable fun z ↦ greenC k (x - z) * greenC k' (z - y) := by
  have h := (integrable_besselK0C_mul_besselK0C hk hk' x y).div_const ((2 * (Real.pi : ℂ)) ^ 2)
  refine h.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [greenC]
  ring

theorem sub_sq_mul_integral_greenC {k k' : ℂ} (hk : 0 < k.re) (hk' : 0 < k'.re) {x y : Plane}
    (hxy : x ≠ y) :
    (k' ^ 2 - k ^ 2) * ∫ z, greenC k (x - z) * greenC k' (z - y) =
      greenC k (x - y) - greenC k' (x - y) := by
  have h := sub_sq_mul_integral_besselK0C_mul_besselK0C hk hk' hxy
  have e : ∫ z, greenC k (x - z) * greenC k' (z - y) =
      (∫ z : Plane, besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ))) /
        (2 * (Real.pi : ℂ)) ^ 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [greenC]
    ring
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 this.ne')
  rw [e, greenC, greenC, mul_div_assoc', h]
  field_simp

/-- `G_u * G_u ≤ 4/(3u²) G_{u/2}` off the diagonal. -/
theorem lintegral_freeKernel_mul_freeKernel_le {u : ℝ} (hu : 0 < u) {x y : Plane} (hxy : x ≠ y) :
    ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y)) ≤
      ENNReal.ofReal (4 / (3 * u ^ 2) * freeKernel (u / 2) (x - y)) := by
  have hu2 : 0 < u / 2 := by positivity
  have hsq : (u / 2) ^ 2 ≠ u ^ 2 := by
    intro h; nlinarith
  have hG := fun (s : ℝ) (v : Plane) ↦ LTFixedRank.freeKernel_nonneg s v
  have hint : Integrable fun z : Plane ↦ freeKernel (u / 2) (z - x) * freeKernel u (z - y) := by
    have h := (LTSmallExp.Resolvent.integrable_besselK0_mul_besselK0 hu2 hu x y).const_mul
      ((2 * Real.pi)⁻¹ ^ 2)
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [LTFixedRank.freeKernel]
    rw [norm_sub_rev x z]
    ring
  calc ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y))
      ≤ ∫⁻ z, ENNReal.ofReal (freeKernel (u / 2) (z - x) * freeKernel u (z - y)) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_mul (hG _ _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hG _ _))
        rw [← neg_sub, show freeKernel u (-(z - x)) = freeKernel u (z - x) by
          simp only [LTFixedRank.freeKernel, norm_neg]]
        exact freeKernel_anti hu2 (by linarith) _
    _ = ENNReal.ofReal (∫ z, freeKernel (u / 2) (z - x) * freeKernel u (z - y)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun z ↦ mul_nonneg (hG _ _) (hG _ _))).symm
    _ = ENNReal.ofReal ((freeKernel (u / 2) (x - y) - freeKernel u (x - y)) /
          (u ^ 2 - (u / 2) ^ 2)) := by
        rw [LTSmallExp.Resolvent.integral_freeKernel_mul_freeKernel hu2 hu hsq hxy]
    _ ≤ ENNReal.ofReal (4 / (3 * u ^ 2) * freeKernel (u / 2) (x - y)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hG u (x - y)
        have h2 : u ^ 2 - (u / 2) ^ 2 = 3 * u ^ 2 / 4 := by ring
        rw [h2, div_le_iff₀ (by positivity)]
        have h3 : 4 / (3 * u ^ 2) * freeKernel (u / 2) (x - y) * (3 * u ^ 2 / 4) =
            freeKernel (u / 2) (x - y) := by field_simp
        linarith

end LTSmallExp.Local.ResForm
