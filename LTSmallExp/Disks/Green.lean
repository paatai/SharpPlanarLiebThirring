import LTSmallExp.Trace.CircleMean
import LTSmallExp.Trace.DiscMean
import LTSmallExp.Foundations.SourcePot
import LTSmallExp.Variation.Far

/-!
# The Green function of `-Δ + k²` on a disk and the submean inequality

Let `k > 0`, write `G_k = (-Δ + k²)⁻¹`, with kernel `(2π)⁻¹ K₀(k|x|)` (`freeKernel`), and
`M_r u(x) = (2π)⁻¹ ∫_0^{2π} u(x + r e(θ)) dθ` for the circle mean (`circleMean`). The Green
function of `-Δ + k²` on the disk of radius `r` with pole at the center is
`Γ_r(|x - z|)`, where `Γ_r(t) = (2π)⁻¹ (K₀(kt) - I₀(kt) K₀(kr)/I₀(kr))` (`diskGreen`).

* `circleMean_besselK0_of_lt`: `M_ρ K₀(k|· - a|)(y) = I₀(k|y - a|) K₀(kρ)` for `|y - a| < ρ`;
  together with `Trace.circleMean_besselK0` (the case `|y - a| > ρ`) this gives the circle means
  of `G_k(· - z)`.
* `diskGreen_nonneg`, `diskGreen_le_log`: `0 ≤ Γ_r(t) ≤ (2π)⁻¹ log(r/t)` for `0 < t ≤ r`.
* `srcPot_eq_circleMean_add`: for `s ∈ L^q`, `q > 1`, and `r > 0`,
  `G_k s(x) = M_r(G_k s)(x)/I₀(kr) + ∫_{B(x,r)} Γ_r(|x - z|) s(z) dz`
  (Fubini's theorem and the circle means of `G_k(· - z)`; the circle `|x - z| = r` is null).
* The submean inequality (paper, lines 303–305, 382, 401–403): if `f_j = G_{k_j}(V f_j)` for
  `j < m`, with `k_j > 0`, `0 ≤ V ∈ L^q`, `q > 1`, and `f_j` continuous and bounded, then
  `F = (Σ_j f_j²)^{1/2}` satisfies, for every `x` and `r > 0`,
  `F(x) ≤ M_r F(x) + (2π)⁻¹ ∫_{B(x,r)} log(r/|x - z|) V(z) F(z) dz`
  (`sqrt_sum_sq_le_circleMean_add`), and the same with `M_r F(x)` replaced by the average
  `⨍_{B(x,r)} F` (`sqrt_sum_sq_le_average_add`).

For the submean inequality pair the representation of `f_j` with `e_j = f_j(x)/F(x)` and use
Cauchy–Schwarz, `I₀ ≥ 1` and the bounds on `Γ_r`; the disk version follows by averaging the
circle version over `ρ ∈ (0, r]` against `2ρ dρ/r²`, in polar coordinates.
-/

open MeasureTheory Metric Set Filter Real
open scoped Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel)

/-- The mean of `u` over the circle of radius `r` about `x`. -/
def circleMean (u : Plane → ℝ) (x : Plane) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (x + r • Trace.circlePt θ)

/-- The Green function of `-Δ + k²` on the disk of radius `r` with pole at the center, as a
function of the distance `t` to the pole: `(2π)⁻¹ (K₀(kt) - I₀(kt) K₀(kr)/I₀(kr))`. -/
def diskGreen (k r t : ℝ) : ℝ :=
  (2 * π)⁻¹ *
    (besselK0 (k * t) - Trace.besselI0 (k * t) * besselK0 (k * r) / Trace.besselI0 (k * r))

/-! ### Circle means of `K₀` -/

/-- For unit vectors `u`, `e`: `‖t u + ρ e‖ = ‖ρ u + t e‖`. -/
theorem norm_smul_add_smul_comm {u e : Plane} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (t ρ : ℝ) :
    ‖t • u + ρ • e‖ = ‖ρ • u + t • e‖ := by
  have h : ‖t • u + ρ • e‖ ^ 2 = ‖ρ • u + t • e‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul, hu, he,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_comm e u, mul_one, mul_one, sq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (t • u + ρ • e)), h, Real.sqrt_sq (norm_nonneg _)]

/-- **Circle means of `K₀` about a point inside the circle**: for `|y - a| < ρ` the mean of
`K₀(k|· - a|)` over the circle of radius `ρ` about `y` is `I₀(k|y - a|) K₀(kρ)`. -/
theorem circleMean_besselK0_of_lt {k : ℝ} (hk : 0 < k) {a y : Plane} {ρ : ℝ} (hρy : ‖y - a‖ < ρ) :
    circleMean (fun q => besselK0 (k * ‖q - a‖)) y ρ =
      Trace.besselI0 (k * ‖y - a‖) * besselK0 (k * ρ) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ‖y - a‖ := ⟨_, rfl⟩
  rw [← ht] at hρy ⊢
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have hρ : 0 < ρ := ht0.trans_lt hρy
  obtain ⟨u, hu, hyu⟩ : ∃ u : Plane, ‖u‖ = 1 ∧ y - a = t • u := by
    by_cases h : y - a = 0
    · refine ⟨Trace.circlePt 0, Trace.norm_circlePt 0, ?_⟩
      rw [ht, h, norm_zero, zero_smul]
    · refine ⟨t⁻¹ • (y - a), ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg ht0, ht,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
      · rw [smul_smul, ht, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have hdist : ‖a + ρ • u - a‖ = ρ := by
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hlt : t < ‖a + ρ • u - a‖ := by rw [hdist]; exact hρy
  have key := Trace.circleMean_besselK0 hk (a := a) (y := a + ρ • u) ht0 hlt
  rw [hdist] at key
  have hint : ∫ θ in (0 : ℝ)..(2 * π), besselK0 (k * ‖y + ρ • Trace.circlePt θ - a‖) =
      ∫ θ in (0 : ℝ)..(2 * π), besselK0 (k * ‖a + ρ • u + t • Trace.circlePt θ - a‖) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show y + ρ • Trace.circlePt θ - a = t • u + ρ • Trace.circlePt θ by rw [← hyu]; abel,
      show a + ρ • u + t • Trace.circlePt θ - a = ρ • u + t • Trace.circlePt θ by abel,
      norm_smul_add_smul_comm hu (Trace.norm_circlePt θ)]
  rw [circleMean]
  beta_reduce
  rw [hint, key]

/-! ### The disk Green function -/

theorem besselI0_monotoneOn : MonotoneOn Trace.besselI0 (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Trace.continuous_besselI0.continuousOn
    (fun x _ => (Trace.hasDerivAt_besselI0 x).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(Trace.hasDerivAt_besselI0 x).deriv]
  exact Trace.besselI1_nonneg (le_of_lt hx)

theorem measurable_diskGreen (k r : ℝ) : Measurable (diskGreen k r) := by
  unfold diskGreen
  have h1 : Measurable fun t : ℝ => besselK0 (k * t) :=
    LTFixedRank.measurable_besselK0.comp (measurable_const.mul measurable_id)
  have h2 : Measurable fun t : ℝ => Trace.besselI0 (k * t) :=
    Trace.continuous_besselI0.measurable.comp (measurable_const.mul measurable_id)
  exact measurable_const.mul (h1.sub ((h2.mul measurable_const).div_const _))

theorem diskGreen_self (k r : ℝ) : diskGreen k r r = 0 := by
  rw [diskGreen, mul_div_cancel_left₀ _ (Trace.besselI0_pos (k * r)).ne', sub_self, mul_zero]

/-- `Γ_r(t) ≥ 0` for `0 < t ≤ r`, since `K₀(kt)/I₀(kt) ≥ K₀(kr)/I₀(kr)`. -/
theorem diskGreen_nonneg {k r t : ℝ} (hk : 0 < k) (ht : 0 < t) (htr : t ≤ r) :
    0 ≤ diskGreen k r t := by
  have hkt : 0 < k * t := mul_pos hk ht
  have hkr : 0 < k * r := mul_pos hk (ht.trans_le htr)
  have hle : k * t ≤ k * r := mul_le_mul_of_nonneg_left htr hk.le
  have hK : besselK0 (k * r) ≤ besselK0 (k * t) := LTFixedRank.besselK0_antitoneOn hkt hkr hle
  have hI : Trace.besselI0 (k * t) ≤ Trace.besselI0 (k * r) :=
    besselI0_monotoneOn (mem_Ici.2 hkt.le) (mem_Ici.2 hkr.le) hle
  have hI0 := Trace.besselI0_pos (k * r)
  have hK0 := LTFixedRank.besselK0_nonneg (k * r)
  unfold diskGreen
  refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
  rw [div_le_iff₀ hI0]
  calc Trace.besselI0 (k * t) * besselK0 (k * r)
      ≤ Trace.besselI0 (k * r) * besselK0 (k * t) := mul_le_mul hI hK hK0 hI0.le
    _ = besselK0 (k * t) * Trace.besselI0 (k * r) := mul_comm _ _

/-- `Γ_r(t) ≤ (2π)⁻¹ log(r/t)` for `0 < t ≤ r`. With `c = K₀(kr)/I₀(kr)`, the function
`q(t) = -1 + kt K₁(kt) + c kt I₁(kt)` vanishes at `0` and has `q'(t) = -2π k² t Γ_r(t) ≤ 0`, and
`V(t) = (2π)⁻¹ log(r/t) - Γ_r(t)` has `t V'(t) = (2π)⁻¹ q(t) ≤ 0` and `V(r) = 0`. -/
theorem diskGreen_le_log {k r t : ℝ} (hk : 0 < k) (ht : 0 < t) (htr : t ≤ r) :
    diskGreen k r t ≤ (2 * π)⁻¹ * Real.log (r / t) := by
  have hr : 0 < r := ht.trans_le htr
  have hI0 := Trace.besselI0_pos (k * r)
  obtain ⟨c, hc⟩ : ∃ c, c = besselK0 (k * r) / Trace.besselI0 (k * r) := ⟨_, rfl⟩
  have hG : ∀ s, diskGreen k r s = (2 * π)⁻¹ * (besselK0 (k * s) - c * Trace.besselI0 (k * s)) :=
    fun s => by rw [diskGreen, hc]; ring
  have hlin : ∀ s : ℝ, HasDerivAt (fun s => k * s) k s := fun s => by
    simpa using (hasDerivAt_id s).const_mul k
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun s =>
      -1 + LTFixedRank.besselPInt (k * s) + c * ((k * s) * Trace.besselI1 (k * s)) := ⟨_, rfl⟩
  have hq0 : q 0 = 0 := by
    simp [hq, LTFixedRank.besselPInt_zero, Trace.besselI1_zero]
  have hqc : Continuous q := by
    rw [hq]
    exact (continuous_const.add (LTFixedRank.continuous_besselPInt.comp
      (continuous_const.mul continuous_id))).add (continuous_const.mul
        ((continuous_const.mul continuous_id).mul
          (Trace.continuous_besselI1.comp (continuous_const.mul continuous_id))))
  have hqd : ∀ s, 0 < s → HasDerivAt q (-(2 * π) * k ^ 2 * s * diskGreen k r s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => LTFixedRank.besselPInt (k * s))
        (-(k * s * besselK0 (k * s)) * k) s :=
      (LTFixedRank.hasDerivAt_besselPInt (mul_pos hk hs)).comp s (hlin s)
    have h2 : HasDerivAt (fun s => k * s * Trace.besselI1 (k * s))
        (k * s * Trace.besselI0 (k * s) * k) s :=
      (Trace.hasDerivAt_mul_besselI1 (k * s)).comp s (hlin s)
    rw [hq]
    refine ((h1.const_add (-1)).add (h2.const_mul c)).congr_deriv ?_
    rw [hG]
    field_simp
    ring
  have hq_anti : AntitoneOn q (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hqc.continuousOn
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hqd s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hqd s hs.1).deriv]
      have h1 := diskGreen_nonneg hk hs.1 hs.2.le
      have h2 : 0 ≤ 2 * π * k ^ 2 * s * diskGreen k r s := by
        have := hs.1.le
        positivity
      linarith
  have hqle : ∀ s ∈ Icc 0 r, q s ≤ 0 := fun s hs => by
    have h := hq_anti (left_mem_Icc.2 hr.le) hs hs.1
    rwa [hq0] at h
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun s => (2 * π)⁻¹ * Real.log (r / s) - diskGreen k r s :=
    ⟨_, rfl⟩
  have hVd : ∀ s, 0 < s → HasDerivAt V ((2 * π)⁻¹ * q s / s) s := by
    intro s hs
    have hks : 0 < k * s := mul_pos hk hs
    have hdiv : HasDerivAt (fun s => r / s) (-r / s ^ 2) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul r
    have hlog := hdiv.log (div_pos hr hs).ne'
    have hK : HasDerivAt (fun s => besselK0 (k * s)) (-LTFixedRank.besselK1 (k * s) * k) s :=
      (LTFixedRank.hasDerivAt_besselK0 hks).comp s (hlin s)
    have hI : HasDerivAt (fun s => Trace.besselI0 (k * s)) (Trace.besselI1 (k * s) * k) s :=
      (Trace.hasDerivAt_besselI0 (k * s)).comp s (hlin s)
    have hGd : HasDerivAt (diskGreen k r)
        ((2 * π)⁻¹ * (-LTFixedRank.besselK1 (k * s) * k - c * (Trace.besselI1 (k * s) * k))) s := by
      have h := ((hK.sub (hI.const_mul c)).const_mul (2 * π)⁻¹)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => hG s)
    rw [hV]
    refine ((hlog.const_mul (2 * π)⁻¹).sub hGd).congr_deriv ?_
    rw [hq]
    simp only
    rw [LTFixedRank.besselPInt_eq_mul_besselK1 hks]
    field_simp
    ring
  have hV_anti : AntitoneOn V (Ioc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 r)
      (fun s hs => (hVd s hs.1).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ioc] at hs
      exact (hVd s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hs
      rw [(hVd s hs.1).deriv]
      have h1 := hqle s ⟨hs.1.le, hs.2.le⟩
      have h2 : (2 * π)⁻¹ * q s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      exact div_nonpos_of_nonpos_of_nonneg h2 hs.1.le
  have h := hV_anti ⟨ht, htr⟩ ⟨hr, le_rfl⟩ htr
  simp only [hV, div_self hr.ne', Real.log_one, mul_zero, diskGreen_self, sub_zero] at h
  linarith

/-! ### The representation formula -/

/-- The circle mean of `G_k(· - z)` about `x` at radius `r` is `I₀(kr) G_k(x - z)` if
`r < |x - z|`. -/
theorem circleMean_freeKernel_of_lt {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) {x z : Plane}
    (h : r < ‖x - z‖) :
    circleMean (fun y => freeKernel k (y - z)) x r =
      Trace.besselI0 (k * r) * freeKernel k (x - z) := by
  have key := Trace.circleMean_besselK0 hk (a := z) (y := x) hr h
  simp only [circleMean, freeKernel]
  rw [intervalIntegral.integral_const_mul, key]
  ring

/-- The circle mean of `G_k(· - z)` about `x` at radius `r` is `(2π)⁻¹ I₀(k|x - z|) K₀(kr)` if
`|x - z| < r`. -/
theorem circleMean_freeKernel_of_gt {k r : ℝ} (hk : 0 < k) {x z : Plane} (h : ‖x - z‖ < r) :
    circleMean (fun y => freeKernel k (y - z)) x r =
      (2 * π)⁻¹ * (Trace.besselI0 (k * ‖x - z‖) * besselK0 (k * r)) := by
  have key := circleMean_besselK0_of_lt hk (a := z) (y := x) h
  simp only [circleMean, freeKernel] at key ⊢
  rw [intervalIntegral.integral_const_mul, key]

theorem measurable_freeKernel_circle (k r : ℝ) (x : Plane) :
    Measurable fun p : ℝ × Plane => freeKernel k (x + r • Trace.circlePt p.1 - p.2) := by
  have h : Continuous fun p : ℝ × Plane => x + r • Trace.circlePt p.1 - p.2 := by fun_prop
  exact (LTFixedRank.measurable_freeKernel k).comp h.measurable

/-- For `s ∈ L^q`, `q > 1`, the function `(θ, z) ↦ G_k(x + r e(θ) - z) s(z)` is integrable on
`(0, 2π] × ℝ²`: the inner integrals are bounded by Young's inequality. -/
theorem integrable_freeKernel_circle {k q r : ℝ} (hk : 0 < k) (hq : 1 < q) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal q)) (x : Plane) :
    Integrable (Function.uncurry fun θ z => freeKernel k (x + r • Trace.circlePt θ - z) * s z)
      ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun θ z => freeKernel k (x + r • Trace.circlePt θ - z) * s z)
      ((volume.restrict (Ioc 0 (2 * π))).prod volume) :=
    (measurable_freeKernel_circle k r x).aestronglyMeasurable.mul hs.aestronglyMeasurable.comp_snd
  have hmeas' := hmeas.norm.integral_prod_right'
  rw [integrable_prod_iff hmeas]
  simp only [Function.uncurry_apply_pair] at hmeas' ⊢
  refine ⟨Eventually.of_forall fun θ => integrable_freeKernel_mul_of_abs_le hk hq hs
    hs.aestronglyMeasurable (fun _ => le_rfl) (x + r • Trace.circlePt θ), ?_⟩
  refine Integrable.mono' (integrable_const ((∫ w, freeKernel k w ^ q.conjExponent) /
      q.conjExponent + (∫ y, |s y| ^ q) / q)) hmeas' (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _),
    ← integral_srcMajorant hk hq hs (x + r • Trace.circlePt θ)]
  refine integral_mono (integrable_freeKernel_mul_of_abs_le hk hq hs hs.aestronglyMeasurable
    (fun _ => le_rfl) _).norm (integrable_srcMajorant hk hq hs _) fun z => ?_
  rw [Real.norm_eq_abs]
  exact abs_freeKernel_mul_le hq _ _

/-- Fubini: `M_r(G_k s)(x) = ∫ M_r(G_k(· - z))(x) s(z) dz`. -/
theorem circleMean_srcPot {k q r : ℝ} (hk : 0 < k) (hq : 1 < q) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal q)) (x : Plane) :
    circleMean (srcPot k s) x r = ∫ z, circleMean (fun y => freeKernel k (y - z)) x r * s z := by
  unfold circleMean srcPot
  rw [intervalIntegral_integral_swap (integrable_freeKernel_circle hk hq hs x),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [intervalIntegral.integral_mul_const]
  ring

theorem integrable_circleMean_freeKernel_mul {k q r : ℝ} (hk : 0 < k) (hq : 1 < q)
    {s : Plane → ℝ} (hs : MemLp s (ENNReal.ofReal q)) (x : Plane) :
    Integrable fun z => circleMean (fun y => freeKernel k (y - z)) x r * s z := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have h := (integrable_freeKernel_circle hk hq hs x (r := r)).integral_prod_right
  refine (h.const_mul (2 * π)⁻¹).congr (Eventually.of_forall fun z => ?_)
  simp only [circleMean, Function.uncurry_apply_pair]
  rw [intervalIntegral.integral_of_le h2π, uIoc_of_le h2π, integral_mul_const]
  ring

/-- **Representation by the disk Green function**: for a source `s ∈ L^q`, `q > 1`, the potential
`ψ = G_k s` satisfies, for every `x` and `r > 0`,
`ψ(x) = M_r ψ(x)/I₀(kr) + ∫_{B(x,r)} Γ_r(|x - z|) s(z) dz`. -/
theorem srcPot_eq_circleMean_add {k q r : ℝ} (hk : 0 < k) (hq : 1 < q) (hr : 0 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal q)) (x : Plane) :
    srcPot k s x = circleMean (srcPot k s) x r / Trace.besselI0 (k * r) +
      ∫ z in Metric.ball x r, diskGreen k r (dist x z) * s z := by
  have hI := (Trace.besselI0_pos (k * r)).ne'
  have hA := integrable_circleMean_freeKernel_mul hk hq hs x (r := r)
  have hG : Integrable fun z => freeKernel k (x - z) * s z :=
    integrable_freeKernel_mul_of_abs_le hk hq hs hs.aestronglyMeasurable (fun _ => le_rfl) x
  have hsph : ∀ᵐ z : Plane, z ∉ sphere x r :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume x r)
  have hae : (fun z => (ball x r).indicator (fun z => diskGreen k r (dist x z) * s z) z) =ᵐ[volume]
      fun z => freeKernel k (x - z) * s z -
        circleMean (fun y => freeKernel k (y - z)) x r * s z / Trace.besselI0 (k * r) := by
    filter_upwards [hsph] with z hz
    rw [mem_sphere, dist_eq_norm, norm_sub_rev] at hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [indicator_of_mem (mem_ball'.2 (by rw [dist_eq_norm]; exact h)),
        circleMean_freeKernel_of_gt hk h, diskGreen, freeKernel, dist_eq_norm]
      ring
    · rw [indicator_of_notMem (fun h' => by rw [mem_ball', dist_eq_norm] at h'; linarith),
        circleMean_freeKernel_of_lt hk hr.le h]
      field_simp
      ring
  rw [show srcPot k s x = ∫ z, freeKernel k (x - z) * s z from rfl, circleMean_srcPot hk hq hs x,
    ← integral_indicator measurableSet_ball, integral_congr_ae hae,
    integral_sub hG (hA.div_const _), integral_div]
  ring

/-! ### The submean inequality -/

theorem log_div_dist_nonneg {x z : Plane} {r : ℝ} (hz : z ∈ ball x r) :
    0 ≤ Real.log (r / dist x z) := by
  rcases eq_or_ne (dist x z) 0 with h | h
  · rw [h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div (lt_of_le_of_ne dist_nonneg (Ne.symm h))).2
      (mem_ball'.1 hz).le)

/-- `log(r/t) ≤ K₀(t) + 1 + |log r|` for `t, r > 0`. -/
theorem log_div_le_besselK0 {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Real.log (r / t) ≤ besselK0 t + 1 + |Real.log r| := by
  have h1 := LTFixedRank.log_inv_sub_one_le_besselK0 ht
  have h2 := le_abs_self (Real.log r)
  rw [Real.log_div hr.ne' ht.ne']
  rw [Real.log_inv] at h1
  linarith

/-- For `0 ≤ V ∈ L^q`, `q > 1`, and bounded `G`, the function `z ↦ log(r/|x - z|) V(z) G(z)` is
integrable on `B(x, r)`: it is dominated by `(K₀(|x - z|) + 1 + |log r|) M V(z)`. -/
theorem integrableOn_log_mul {q r M : ℝ} (hq : 1 < q) (hr : 0 < r) {V G : Plane → ℝ}
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hG : AEStronglyMeasurable G volume)
    (hGM : ∀ z, |G z| ≤ M) (x : Plane) :
    IntegrableOn (fun z => Real.log (r / dist x z) * (V z * G z)) (ball x r) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGM x)
  have hK : Integrable fun z => freeKernel 1 (x - z) * (M * V z) :=
    integrable_freeKernel_mul_of_abs_le one_pos hq (hVq.const_mul M)
      (hVq.aestronglyMeasurable.const_mul M) (fun _ => le_rfl) x
  have hB : IntegrableOn (fun z => (1 + |Real.log r|) * (M * V z)) (ball x r) :=
    ((integrableOn_ball_of_memLp hq.le hVq x r).const_mul M).const_mul _
  have hdom : IntegrableOn (fun z => 2 * π * (freeKernel 1 (x - z) * (M * V z)) +
      (1 + |Real.log r|) * (M * V z)) (ball x r) :=
    (hK.integrableOn.const_mul (2 * π)).add hB
  have hdist : Measurable fun z : Plane => dist x z :=
    (continuous_const.dist continuous_id).measurable
  have hlogm : Measurable fun z : Plane => Real.log (r / dist x z) :=
    Real.measurable_log.comp (measurable_const.div hdist)
  refine hdom.mono'
    ((hlogm.aestronglyMeasurable.mul (hVq.aestronglyMeasurable.mul hG)).restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_div_dist_nonneg hz), abs_mul,
    abs_of_nonneg (hV0 z)]
  have hVG : V z * |G z| ≤ M * V z := by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hGM z) (hV0 z)
  have hMV : 0 ≤ M * V z := mul_nonneg hM (hV0 z)
  rcases eq_or_ne (dist x z) 0 with h | h
  · rw [h, div_zero, Real.log_zero, zero_mul]
    exact add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (LTFixedRank.freeKernel_nonneg 1 (x - z)) hMV))
      (mul_nonneg (by positivity) hMV)
  · have hd : 0 < dist x z := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    have hlog := log_div_le_besselK0 hd hr
    have hfk : besselK0 (dist x z) = 2 * π * freeKernel 1 (x - z) := by
      rw [freeKernel, one_mul, ← dist_eq_norm]
      field_simp
    have hb : 0 ≤ besselK0 (dist x z) + 1 + |Real.log r| := by
      have := LTFixedRank.besselK0_nonneg (dist x z)
      positivity
    calc Real.log (r / dist x z) * (V z * |G z|)
        ≤ (besselK0 (dist x z) + 1 + |Real.log r|) * (M * V z) :=
          mul_le_mul hlog hVG (mul_nonneg (hV0 z) (abs_nonneg _)) hb
      _ = _ := by rw [hfk]; ring

/-- Cauchy–Schwarz for the unit vector `e`: `Σ_j |e_j| |a_j| ≤ (Σ_j a_j²)^{1/2}`. -/
theorem sum_abs_mul_abs_le {m : ℕ} {e : Fin m → ℝ} (he : ∑ j, e j ^ 2 = 1) (a : Fin m → ℝ) :
    ∑ j, |e j| * |a j| ≤ √(∑ j, a j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |e j|) (fun j => |a j|)
  simp only [sq_abs] at h
  rwa [he, Real.sqrt_one, one_mul] at h

/-- **The submean inequality on circles** (paper, lines 303–305, 382): if `f_j = G_{k_j}(V f_j)`
with `k_j > 0`, `0 ≤ V ∈ L^q`, `q > 1`, and `f_j` continuous and bounded, then
`F = (Σ_j f_j²)^{1/2}` satisfies, for `r > 0`,
`F(x) ≤ M_r F(x) + (2π)⁻¹ ∫_{B(x,r)} log(r/|x - z|) V(z) F(z) dz`. -/
theorem sqrt_sum_sq_le_circleMean_add {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q : ℝ}
    {f : Fin m → Plane → ℝ} (hk : ∀ j, 0 < k j) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hfb : ∀ j, ∃ M, ∀ y, |f j y| ≤ M)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z)) (x : Plane) {r : ℝ}
    (hr : 0 < r) :
    √(∑ j, f j x ^ 2) ≤ circleMean (fun y => √(∑ j, f j y ^ 2)) x r +
      (2 * π)⁻¹ * ∫ z in Metric.ball x r, Real.log (r / dist x z) * (V z * √(∑ j, f j z ^ 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  suffices h : F x ≤ circleMean F x r +
      (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) by
    simpa only [hF] using h
  choose Mj hMj using hfb
  obtain ⟨M, hM⟩ : ∃ M, ∀ j y, |f j y| ≤ M :=
    ⟨∑ j, |Mj j|, fun j y => (hMj j y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (Mj i)) (Finset.mem_univ j)))⟩
  have hFc : Continuous F := by
    rw [hF]; exact (continuous_finsetSum _ fun j _ => (hfc j).pow 2).sqrt
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFsq : ∀ y, F y ^ 2 = ∑ j, f j y ^ 2 := fun y => by
    rw [hF]; exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hFM : ∀ y, |F y| ≤ √(∑ _j : Fin m, M ^ 2) := fun y => by
    rw [abs_of_nonneg (hF0 y), hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM j y) 2
  have h0 : ∀ᵐ z : Plane, z ≠ x := by rw [ae_iff]; simp
  have hcirc : ∀ g : Plane → ℝ, Continuous g →
      IntervalIntegrable (fun θ => g (x + r • Trace.circlePt θ)) volume 0 (2 * π) := fun g hg =>
    (hg.comp (by fun_prop : Continuous fun θ => x + r • Trace.circlePt θ)).intervalIntegrable _ _
  -- the trivial case
  by_cases hFx : F x = 0
  · have h1 : 0 ≤ circleMean F x r := mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hF0 _)
    have h2 : 0 ≤ ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) :=
      setIntegral_nonneg measurableSet_ball fun z hz =>
        mul_nonneg (log_div_dist_nonneg hz) (mul_nonneg (hV0 z) (hF0 z))
    rw [hFx]
    have : 0 ≤ (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) :=
      mul_nonneg (by positivity) h2
    linarith
  have hFpos : 0 < F x := lt_of_le_of_ne (hF0 x) (Ne.symm hFx)
  -- the representation of each `f_j`
  have hsrc : ∀ j, MemLp (fun z => V z * f j z) (ENNReal.ofReal q) := fun j =>
    hVq.of_le_mul (c := M) (hVm.aestronglyMeasurable.mul (hfc j).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM j z) (abs_nonneg _))
  have hrep : ∀ j, f j x = circleMean (f j) x r / Trace.besselI0 (k j * r) +
      ∫ z in ball x r, diskGreen (k j) r (dist x z) * (V z * f j z) := by
    intro j
    have h := srcPot_eq_circleMean_add (hk j) hq hr (hsrc j) x
    have hfj : srcPot (k j) (fun z => V z * f j z) = f j := funext fun y => (hf j y).symm
    rwa [hfj] at h
  have hlogF : IntegrableOn (fun z => Real.log (r / dist x z) * (V z * F z)) (ball x r) :=
    integrableOn_log_mul hq hr hV0 hVq hFc.aestronglyMeasurable hFM x
  have hgreen : ∀ j, IntegrableOn (fun z => diskGreen (k j) r (dist x z) * (V z * f j z))
      (ball x r) := by
    intro j
    refine (((integrableOn_log_mul hq hr hV0 hVq (hfc j).aestronglyMeasurable (hM j) x).const_mul
      (2 * π)⁻¹)).mono ((((measurable_diskGreen (k j) r).comp
        (continuous_const.dist continuous_id).measurable).aestronglyMeasurable.mul
          (hVm.aestronglyMeasurable.mul (hfc j).aestronglyMeasurable)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hzx
    have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    have hdr : dist x z ≤ r := (mem_ball'.1 hz).le
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (diskGreen_nonneg (hk j) hd hdr),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), abs_of_nonneg (log_div_dist_nonneg hz)]
    calc diskGreen (k j) r (dist x z) * (|V z| * |f j z|)
        ≤ ((2 * π)⁻¹ * Real.log (r / dist x z)) * (|V z| * |f j z|) :=
          mul_le_mul_of_nonneg_right (diskGreen_le_log (hk j) hd hdr) (by positivity)
      _ = _ := by ring
  -- the unit vector `e = f(x)/F(x)`
  obtain ⟨e, he⟩ : ∃ e : Fin m → ℝ, e = fun j => f j x / F x := ⟨_, rfl⟩
  have he2 : ∑ j, e j ^ 2 = 1 := by
    have : ∑ j, e j ^ 2 = (∑ j, f j x ^ 2) / F x ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [he]
      ring
    rw [this, ← hFsq x, div_self (pow_pos hFpos 2).ne']
  have hFe : F x = ∑ j, e j * f j x := by
    have : ∑ j, e j * f j x = (∑ j, f j x ^ 2) / F x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [he]
      ring
    rw [this, ← hFsq x]
    field_simp
  -- the circle term
  obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, c = fun j => e j / Trace.besselI0 (k j * r) := ⟨_, rfl⟩
  have hlin : ∑ j, e j * (circleMean (f j) x r / Trace.besselI0 (k j * r)) =
      circleMean (fun y => ∑ j, c j * f j y) x r := by
    simp only [circleMean]
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcirc (f j) (hfc j)).const_mul (c j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hc]
    ring
  have hcs : ∀ y, ∑ j, c j * f j y ≤ F y := fun y => by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ c (fun j => f j y)
    have h2 : ∑ j, c j ^ 2 ≤ 1 := by
      rw [← he2]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hc, div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (Trace.one_le_besselI0 _))
    have h3 : √(∑ j, c j ^ 2) ≤ 1 := (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    calc ∑ j, c j * f j y ≤ √(∑ j, c j ^ 2) * √(∑ j, f j y ^ 2) := h1
      _ ≤ 1 * F y := by rw [hF]; exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = F y := one_mul _
  have hcle : circleMean (fun y => ∑ j, c j * f j y) x r ≤ circleMean F x r := by
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
      (hcirc _ (continuous_finsetSum _ fun j _ => continuous_const.mul (hfc j)))
      (hcirc F hFc) fun θ _ => hcs _) (by positivity)
  -- the Green term
  have hglin : ∑ j, e j * ∫ z in ball x r, diskGreen (k j) r (dist x z) * (V z * f j z) =
      ∫ z in ball x r, ∑ j, e j * (diskGreen (k j) r (dist x z) * (V z * f j z)) := by
    rw [integral_finsetSum _ fun j _ => (hgreen j).const_mul (e j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hgle : ∫ z in ball x r, ∑ j, e j * (diskGreen (k j) r (dist x z) * (V z * f j z)) ≤
      ∫ z in ball x r, (2 * π)⁻¹ * (Real.log (r / dist x z) * (V z * F z)) := by
    refine setIntegral_mono_ae_restrict
      (integrable_finsetSum _ fun j _ => (hgreen j).const_mul (e j)) (hlogF.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hzx
    have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    have hdr : dist x z ≤ r := (mem_ball'.1 hz).le
    have hterm : ∀ j, e j * (diskGreen (k j) r (dist x z) * (V z * f j z)) ≤
        V z * ((2 * π)⁻¹ * Real.log (r / dist x z) * (|e j| * |f j z|)) := fun j => by
      have g0 := diskGreen_nonneg (hk j) hd hdr
      have g1 := diskGreen_le_log (hk j) hd hdr
      calc e j * (diskGreen (k j) r (dist x z) * (V z * f j z))
          = V z * (diskGreen (k j) r (dist x z) * (e j * f j z)) := by ring
        _ ≤ V z * (diskGreen (k j) r (dist x z) * (|e j| * |f j z|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ g0) (hV0 z)
          rw [← abs_mul]
          exact le_abs_self _
        _ ≤ V z * ((2 * π)⁻¹ * Real.log (r / dist x z) * (|e j| * |f j z|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1 (by positivity)) (hV0 z)
    have hcs2 : ∑ j, |e j| * |f j z| ≤ F z := by
      rw [hF]; exact sum_abs_mul_abs_le he2 fun j => f j z
    have hL : 0 ≤ (2 * π)⁻¹ * Real.log (r / dist x z) :=
      mul_nonneg (by positivity) (log_div_dist_nonneg hz)
    calc ∑ j, e j * (diskGreen (k j) r (dist x z) * (V z * f j z))
        ≤ ∑ j, V z * ((2 * π)⁻¹ * Real.log (r / dist x z) * (|e j| * |f j z|)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = V z * ((2 * π)⁻¹ * Real.log (r / dist x z) * ∑ j, |e j| * |f j z|) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ V z * ((2 * π)⁻¹ * Real.log (r / dist x z) * F z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs2 hL) (hV0 z)
      _ = (2 * π)⁻¹ * (Real.log (r / dist x z) * (V z * F z)) := by ring
  calc F x = ∑ j, e j * f j x := hFe
    _ = ∑ j, e j * (circleMean (f j) x r / Trace.besselI0 (k j * r) +
          ∫ z in ball x r, diskGreen (k j) r (dist x z) * (V z * f j z)) :=
        Finset.sum_congr rfl fun j _ => by rw [← hrep j]
    _ = circleMean (fun y => ∑ j, c j * f j y) x r +
          ∫ z in ball x r, ∑ j, e j * (diskGreen (k j) r (dist x z) * (V z * f j z)) := by
        rw [← hlin, ← hglin, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    _ ≤ circleMean F x r + ∫ z in ball x r, (2 * π)⁻¹ * (Real.log (r / dist x z) * (V z * F z)) :=
        add_le_add hcle hgle
    _ = circleMean F x r + (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) := by
        rw [integral_const_mul]

/-- Polar coordinates on a disk: for continuous `F ≥ 0`,
`∫_{B(x,r)} F = ∫_0^r ρ ∫_0^{2π} F(x + ρ e(θ)) dθ dρ`. -/
theorem setIntegral_ball_eq_polar {F : Plane → ℝ} (hFc : Continuous F) (hF0 : ∀ y, 0 ≤ F y)
    (x : Plane) (r : ℝ) :
    ∫ y in ball x r, F y =
      ∫ ρ in Ioc 0 r, ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) := by
  have hcirc : Continuous fun p : ℝ × ℝ => F (x + p.1 • Trace.circlePt p.2) := by
    have := Trace.continuous_circlePt
    fun_prop
  have hg : Continuous fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => F (x + ρ • Trace.circlePt θ)) hcirc 0 (2 * π))
  have hg0 : ∀ ρ ∈ Ioc (0 : ℝ) r,
      0 ≤ ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) := fun ρ hρ =>
    mul_nonneg hρ.1.le (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hF0 _)
  have hball : (ball x r : Set Plane) =ᵐ[volume] closedBall x r := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere volume x r
  rw [setIntegral_congr_set hball]
  have hinner : ∀ ρ ∈ Ioc (0 : ℝ) r, ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal ρ * ENNReal.ofReal (F (x + ρ • Trace.circlePt θ)) =
      ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ)) := by
    intro ρ hρ
    have hc : Continuous fun θ => F (x + ρ • Trace.circlePt θ) := by
      have := Trace.continuous_circlePt
      fun_prop
    have hper : Function.Periodic (fun θ => F (x + ρ • Trace.circlePt θ)) (2 * π) :=
      fun θ => by simp only [Trace.DiscMean.circlePt_add_two_pi]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun θ => hF0 _),
      Trace.DiscMean.setIntegral_Ioo_neg_pi_pi hper, ← ENNReal.ofReal_mul hρ.1.le]
  have hL : ENNReal.ofReal (∫ y in closedBall x r, F y) = ENNReal.ofReal
      (∫ ρ in Ioc 0 r, ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal
        (hFc.continuousOn.integrableOn_compact (isCompact_closedBall x r))
        (Eventually.of_forall fun y => hF0 y),
      Trace.DiscMean.setLIntegral_closedBall_eq_polar hFc.measurable.ennreal_ofReal x r,
      setLIntegral_congr_fun measurableSet_Ioc hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc hg0)]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_closedBall fun y _ => hF0 y)
    (setIntegral_nonneg measurableSet_Ioc hg0)).1 hL

/-- **The submean inequality on disks** (paper, lines 401–403): under the hypotheses of
`sqrt_sum_sq_le_circleMean_add`, `F = (Σ_j f_j²)^{1/2}` satisfies, for `r > 0`,
`F(x) ≤ ⨍_{B(x,r)} F + (2π)⁻¹ ∫_{B(x,r)} log(r/|x - z|) V(z) F(z) dz`. -/
theorem sqrt_sum_sq_le_average_add {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q : ℝ}
    {f : Fin m → Plane → ℝ} (hk : ∀ j, 0 < k j) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hfb : ∀ j, ∃ M, ∀ y, |f j y| ≤ M)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z)) (x : Plane) {r : ℝ}
    (hr : 0 < r) :
    √(∑ j, f j x ^ 2) ≤ (⨍ y in Metric.ball x r, √(∑ j, f j y ^ 2)) +
      (2 * π)⁻¹ * ∫ z in Metric.ball x r, Real.log (r / dist x z) * (V z * √(∑ j, f j z ^ 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  suffices h : F x ≤ (⨍ y in ball x r, F y) +
      (2 * π)⁻¹ * ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) by
    simpa only [hF] using h
  obtain ⟨M, hM⟩ : ∃ M, ∀ j y, |f j y| ≤ M := by
    choose Mj hMj using hfb
    exact ⟨∑ j, |Mj j|, fun j y => (hMj j y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (Mj i)) (Finset.mem_univ j)))⟩
  have hFc : Continuous F := by
    rw [hF]; exact (continuous_finsetSum _ fun j _ => (hfc j).pow 2).sqrt
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFM : ∀ y, |F y| ≤ √(∑ _j : Fin m, M ^ 2) := fun y => by
    rw [abs_of_nonneg (hF0 y), hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM j y) 2
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z in ball x r, Real.log (r / dist x z) * (V z * F z) := ⟨_, rfl⟩
  rw [← hA]
  have hlogr := integrableOn_log_mul hq hr hV0 hVq hFc.aestronglyMeasurable hFM x
  -- the circle inequality on every circle of radius `ρ ∈ (0, r]`
  have hcirc : ∀ ρ ∈ Ioc (0 : ℝ) r, F x - (2 * π)⁻¹ * A ≤ circleMean F x ρ := by
    intro ρ hρ
    have h : F x ≤ circleMean F x ρ +
        (2 * π)⁻¹ * ∫ z in ball x ρ, Real.log (ρ / dist x z) * (V z * F z) := by
      simpa only [hF] using sqrt_sum_sq_le_circleMean_add hk hq hVm hV0 hVq hfc hfb hf x hρ.1
    have hsub : ball x ρ ⊆ ball x r := ball_subset_ball hρ.2
    have hmono : ∫ z in ball x ρ, Real.log (ρ / dist x z) * (V z * F z) ≤ A := by
      calc ∫ z in ball x ρ, Real.log (ρ / dist x z) * (V z * F z)
          ≤ ∫ z in ball x ρ, Real.log (r / dist x z) * (V z * F z) := by
            refine setIntegral_mono_on
              (integrableOn_log_mul hq hρ.1 hV0 hVq hFc.aestronglyMeasurable hFM x)
              (hlogr.mono_set hsub) measurableSet_ball fun z _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hV0 z) (hF0 z))
            rcases eq_or_ne (dist x z) 0 with h | h
            · rw [h, div_zero, div_zero]
            · have hd : 0 < dist x z := lt_of_le_of_ne dist_nonneg (Ne.symm h)
              exact Real.log_le_log (div_pos hρ.1 hd) (div_le_div_of_nonneg_right hρ.2 hd.le)
        _ ≤ A := by
            rw [hA]
            exact setIntegral_mono_set hlogr (ae_restrict_of_forall_mem measurableSet_ball
              fun z hz => mul_nonneg (log_div_dist_nonneg hz) (mul_nonneg (hV0 z) (hF0 z)))
              (Eventually.of_forall fun z hz => hsub hz)
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    linarith
  -- integrate against `ρ dρ` on `(0, r]`
  have hcont : Continuous fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) := by
    have hc : Continuous fun p : ℝ × ℝ => F (x + p.1 • Trace.circlePt p.2) := by
      have := Trace.continuous_circlePt
      fun_prop
    exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => F (x + ρ • Trace.circlePt θ)) hc 0 (2 * π))
  have hlow : ∫ ρ in Ioc 0 r, ρ * (2 * π * (F x - (2 * π)⁻¹ * A)) ≤
      ∫ ρ in Ioc 0 r, ρ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) := by
    refine setIntegral_mono_on
      ((continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun ρ hρ => ?_
    refine mul_le_mul_of_nonneg_left ?_ hρ.1.le
    have h := hcirc ρ hρ
    rw [circleMean] at h
    have h2π : (0 : ℝ) < 2 * π := by positivity
    calc 2 * π * (F x - (2 * π)⁻¹ * A)
        ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ)) :=
          mul_le_mul_of_nonneg_left h h2π.le
      _ = ∫ θ in (0 : ℝ)..(2 * π), F (x + ρ • Trace.circlePt θ) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul]
  have hval : ∫ ρ in Ioc 0 r, ρ * (2 * π * (F x - (2 * π)⁻¹ * A)) =
      π * r ^ 2 * (F x - (2 * π)⁻¹ * A) := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hr.le, integral_id]
    ring
  rw [hval, ← setIntegral_ball_eq_polar hFc hF0 x r] at hlow
  have hπr : 0 < π * r ^ 2 := by positivity
  have key : F x - (2 * π)⁻¹ * A ≤ (π * r ^ 2)⁻¹ * ∫ y in ball x r, F y :=
    (le_inv_mul_iff₀ hπr).2 hlow
  rw [setAverage_eq, LTFixedRank.volume_real_ball_plane' x hr, smul_eq_mul]
  linarith

end LTSmallExp.Disks
