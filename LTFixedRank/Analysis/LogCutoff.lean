import LTFixedRank.Analysis.Cutoff
import LTFixedRank.Bessel.Norms

/-!
# Logarithmic cutoffs in the plane

For `0 < a`, `e·a ≤ R` and `L = log(R/a)`, the function `φ(x) = η(log(|x|/a)/L)` is a test
function with `φ = 1` on `|x| ≤ a`, `φ = 0` on `|x| ≥ R`, `0 ≤ φ ≤ 1`, and

* `∫ |∇φ|² = (2π/L) ∫ η'² ≤ 2π(1+ε)/L`,
* `∫ (Δφ)² ≤ C/(a² L²)` (in fact `≤ C/(a² L³)`), since `Δφ = η''(t)/(L|x|)²` (`log |x|` is
  harmonic),
* `∫ φ² ≤ π R²`.

The profile `η` (`exists_profile`) has `η' = -ψ` with `ψ` a normalized smooth bump on `(0, 1)`
close to `1_{[0,1]}`, so that `∫ η'² ≤ 1 + ε`.

Main result: `exists_logCutoff`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Real Laplacian ContDiff

noncomputable section

namespace LTFixedRank

/-! ### The one-dimensional profile -/

/-- A smooth profile: `η = 1` on `(-∞, 0]`, `η = 0` on `[1, ∞)`, `0 ≤ η ≤ 1`, `∫ η'² ≤ 1 + ε`,
and `η'`, `η''` vanish off `(0, 1)`. -/
theorem exists_profile {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t ≤ 0, η t = 1) ∧ (∀ t, 1 ≤ t → η t = 0) ∧
      (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∫ t, deriv η t ^ 2) ≤ 1 + ε ∧
      (∀ t, t ∉ Ioo 0 1 → deriv η t = 0) ∧ (∀ t, t ∉ Ioo 0 1 → deriv (deriv η) t = 0) := by
  set δ : ℝ := ε / (1 + ε)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [div_lt_one (by linarith)]; linarith
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨(1 - δ) / 2, 1 / 2 - δ / 4, by linarith, by linarith⟩
  set ψ : ℝ → ℝ := b.normed volume
  have hψc : ContDiff ℝ ∞ ψ := b.contDiff_normed
  have hψcont : Continuous ψ := hψc.continuous
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => b.nonneg_normed t
  have hψint : ∫ t, ψ t = 1 := b.integral_normed
  have hsupp : ∀ t, t ∉ Ioo (0 : ℝ) 1 → t ∉ tsupport ψ := by
    intro t ht hts
    rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc] at hts
    apply ht
    simp only [mem_Icc] at hts
    have hr : b.rOut = 1 / 2 - δ / 4 := rfl
    rw [hr] at hts
    constructor <;> linarith [hts.1, hts.2]
  have hψzero : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (hsupp t ht)
  set η : ℝ → ℝ := fun t => 1 - ∫ s in (0 : ℝ)..t, ψ s
  have hderiv : ∀ t, HasDerivAt η (-ψ t) t := fun t => by
    simpa using ((hψcont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub 1
  have hdη : deriv η = fun t => -ψ t := funext fun t => (hderiv t).deriv
  refine ⟨η, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hderiv t).differentiableAt, hdη ▸ hψc.neg⟩
  · intro t ht
    have : ∫ s in (0 : ℝ)..t, ψ s = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le ht] at hs
      exact hψzero s fun h => by linarith [hs.2, h.1]
    simp [η, this]
  · intro t ht
    have : ∫ s in (0 : ℝ)..t, ψ s = 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← hψint]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => hψzero s fun h => ?_
      exact hs ⟨h.1, by linarith [h.2]⟩
    simp [η, this]
  · intro t
    rcases le_or_gt t 0 with ht | ht
    · have : ∫ s in (0 : ℝ)..t, ψ s = 0 := by
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le ht] at hs
        exact hψzero s fun h => by linarith [hs.2, h.1]
      simp [η, this]
    · have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, ψ s :=
        intervalIntegral.integral_nonneg ht.le fun s _ => hψ0 s
      have h1 : ∫ s in (0 : ℝ)..t, ψ s ≤ 1 := by
        rw [intervalIntegral.integral_of_le ht.le, ← hψint]
        exact setIntegral_le_integral (b.integrable_normed (μ := volume)) (Eventually.of_forall hψ0)
      simp only [η]; constructor <;> linarith
  · have hM : ∀ t, ψ t ≤ 1 / (1 - δ) := fun t => by
      have := b.normed_le_div_measure_closedBall_rIn (μ := volume) t
      rwa [measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by
        show (0 : ℝ) ≤ 2 * ((1 - δ) / 2); linarith),
        show 2 * ((1 - δ) / 2) = 1 - δ by ring] at this
    have hint2 : Integrable (fun t => ψ t ^ 2) := by
      refine (hψcont.pow 2).integrable_of_hasCompactSupport ?_
      exact (b.hasCompactSupport_normed (μ := volume)).comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    have hval : 1 / (1 - δ) = 1 + ε := by
      simp only [δ]; field_simp; ring
    rw [hdη]
    calc ∫ t, (-ψ t) ^ 2 = ∫ t, ψ t ^ 2 := by simp
      _ ≤ ∫ t, 1 / (1 - δ) * ψ t := by
          refine integral_mono hint2 ((b.integrable_normed (μ := volume)).const_mul _) fun t => ?_
          have := hM t; have := hψ0 t
          show ψ t ^ 2 ≤ 1 / (1 - δ) * ψ t
          nlinarith
      _ = 1 + ε := by rw [integral_const_mul, hψint, mul_one, hval]
  · intro t ht; rw [hdη]; simp [hψzero t ht]
  · intro t ht
    have : deriv (deriv η) t = -deriv ψ t := by rw [hdη]; exact deriv.neg
    rw [this, neg_eq_zero]
    by_contra h
    exact hsupp t ht (support_deriv_subset (Function.mem_support.2 h))

/-! ### Radial functions -/

theorem hasFDerivAt_norm_of_ne {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt (fun x : Plane => ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  have e : (fun y : Plane => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [e] at h
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq hzn.le, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

theorem hasFDerivAt_radial {g : ℝ → ℝ} {z : Plane} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g ‖z‖) :
    HasFDerivAt (fun x : Plane => g ‖x‖) ((deriv g ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z) z := by
  have := hg.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_norm_of_ne hz)
  rwa [smul_smul] at this

theorem norm_fderiv_radial {g : ℝ → ℝ} {z : Plane} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g ‖z‖) :
    ‖fderiv ℝ (fun x : Plane => g ‖x‖) z‖ = |deriv g ‖z‖| := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [(hasFDerivAt_radial hz hg).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_pos hzn]
  field_simp

/-- **Laplacian of a radial function** in the plane: `Δ (g ∘ |·|) = g'' + g'/r`. -/
theorem laplacian_radial {g : ℝ → ℝ} {y : Plane} (hy : y ≠ 0) (hg : ContDiffAt ℝ 2 g ‖y‖)
    {g2 : ℝ} (hg2 : HasDerivAt (deriv g) g2 ‖y‖) :
    Δ (fun x : Plane => g ‖x‖) y = g2 + deriv g ‖y‖ / ‖y‖ := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  set f : Plane → ℝ := fun x => g ‖x‖
  have hf2 : ContDiffAt ℝ 2 f y := hg.comp y (contDiffAt_norm ℝ hy)
  rw [laplacian_eq_sum_d2 hf2]
  have hd : ∀ᶠ z in 𝓝 y, z ≠ 0 ∧ DifferentiableAt ℝ g ‖z‖ := by
    have h1 : ∀ᶠ s in 𝓝 ‖y‖, DifferentiableAt ℝ g s :=
      (hg.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
    exact (isOpen_ne.eventually_mem hy).and ((continuous_norm.tendsto y).eventually h1)
  have hNy := hasFDerivAt_norm_of_ne hy
  have hk : HasFDerivAt (fun z : Plane => deriv g ‖z‖ * ‖z‖⁻¹)
      (deriv g ‖y‖ • (-(‖y‖ ^ 2)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) +
        ‖y‖⁻¹ • (g2 • (‖y‖⁻¹ • innerSL ℝ y))) y :=
    (hg2.comp_hasFDerivAt y hNy).mul ((hasDerivAt_inv hyn.ne').comp_hasFDerivAt y hNy)
  have key : ∀ v : Plane, d2 f v y =
      (g2 * ‖y‖⁻¹ - deriv g ‖y‖ * (‖y‖ ^ 2)⁻¹) * ‖y‖⁻¹ * ⟪y, v⟫ ^ 2 +
        deriv g ‖y‖ * ‖y‖⁻¹ * ⟪v, v⟫ := by
    intro v
    have hev : (fun z => fderiv ℝ f z v) =ᶠ[𝓝 y]
        fun z => deriv g ‖z‖ * ‖z‖⁻¹ * ⟪z, v⟫ := by
      filter_upwards [hd] with z hz
      rw [(hasFDerivAt_radial hz.1 hz.2).fderiv]
      simp [innerSL_apply_apply]
    have hm : HasFDerivAt (fun z : Plane => ⟪z, v⟫) (innerSL ℝ v) y := by
      have : (fun z : Plane => ⟪z, v⟫) = fun z => innerSL ℝ v z := by
        ext z; simp [real_inner_comm]
      rw [this]; exact (innerSL ℝ v).hasFDerivAt
    have hp : HasFDerivAt (fun z => deriv g ‖z‖ * ‖z‖⁻¹ * ⟪z, v⟫)
        ((deriv g ‖y‖ * ‖y‖⁻¹) • innerSL ℝ v + ⟪y, v⟫ • (deriv g ‖y‖ • (-(‖y‖ ^ 2)⁻¹ •
          (‖y‖⁻¹ • innerSL ℝ y)) + ‖y‖⁻¹ • (g2 • (‖y‖⁻¹ • innerSL ℝ y)))) y := hk.mul hm
    unfold d2
    rw [hev.fderiv_eq, hp.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v y]
    ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : ∑ i, ⟪y, pb i⟫ ^ 2 = ‖y‖ ^ 2 := pb.sum_sq_inner_left y
  have hs2 : ∑ i, ⟪pb i, pb i⟫ = (2 : ℝ) := by
    simp
  rw [hs1, hs2]
  field_simp
  ring

/-! ### The logarithmic cutoff -/

/-- The radial profile `r ↦ η((log r - log a)/L)`. -/
def logProfile (η : ℝ → ℝ) (a L : ℝ) (r : ℝ) : ℝ := η ((Real.log r - Real.log a) / L)

/-- The logarithmic cutoff `φ(x) = η(log(|x|/a)/L)`, with `φ(0) = 1`. -/
def logCutoff (η : ℝ → ℝ) (a L : ℝ) (x : Plane) : ℝ :=
  if x = 0 then 1 else logProfile η a L ‖x‖

section Profile

variable {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {a L : ℝ}

include hη in
theorem hasDerivAt_logProfile {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (logProfile η a L) (deriv η ((Real.log r - Real.log a) / L) * (r⁻¹ / L)) r := by
  have hl := ((Real.hasDerivAt_log hr).sub_const (Real.log a)).div_const L
  exact (hη.differentiable (by simp)).differentiableAt.hasDerivAt.comp r hl

include hη in
theorem deriv_logProfile {r : ℝ} (hr : r ≠ 0) :
    deriv (logProfile η a L) r = deriv η ((Real.log r - Real.log a) / L) * (r⁻¹ / L) :=
  (hasDerivAt_logProfile hη hr).deriv

include hη in
theorem contDiffAt_logProfile {r : ℝ} (hr : r ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (logProfile η a L) r := by
  have hl : ContDiffAt ℝ n (fun s => (Real.log s - Real.log a) / L) r :=
    ((Real.contDiffAt_log.2 hr).sub contDiffAt_const).div_const L
  exact (hη.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp r hl

include hη in
theorem hasDerivAt_deriv_logProfile {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (logProfile η a L))
      (deriv (deriv η) ((Real.log r - Real.log a) / L) * (r⁻¹ / L) * (r⁻¹ / L) +
        deriv η ((Real.log r - Real.log a) / L) * (-(r ^ 2)⁻¹ / L)) r := by
  have hev : deriv (logProfile η a L) =ᶠ[𝓝 r]
      fun s => deriv η ((Real.log s - Real.log a) / L) * (s⁻¹ / L) := by
    filter_upwards [isOpen_ne.eventually_mem hr] with s hs
    exact deriv_logProfile hη hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hl := ((Real.hasDerivAt_log hr).sub_const (Real.log a)).div_const L
  have h1 := ((hη.iterate_deriv 1).differentiable (by simp)).differentiableAt.hasDerivAt.comp r hl
  have h2 := (hasDerivAt_inv hr).div_const L
  exact h1.mul h2

end Profile

section Cutoff

variable {η : ℝ → ℝ} {a L : ℝ}

theorem logCutoff_eventually_eq {x : Plane} (hx : x ≠ 0) :
    logCutoff η a L =ᶠ[𝓝 x] fun z => logProfile η a L ‖z‖ := by
  filter_upwards [isOpen_ne.eventually_mem hx] with z hz
  simp [logCutoff, hz]

theorem logCutoff_eq_one (h0 : ∀ t ≤ 0, η t = 1) (ha : 0 < a) (hL : 0 < L) {x : Plane}
    (hx : ‖x‖ ≤ a) : logCutoff η a L x = 1 := by
  by_cases hx0 : x = 0
  · simp [logCutoff, hx0]
  · rw [logCutoff, if_neg hx0, logProfile]
    refine h0 _ (div_nonpos_of_nonpos_of_nonneg ?_ hL.le)
    have := Real.log_le_log (norm_pos_iff.2 hx0) hx
    linarith

theorem logCutoff_eventually_one (h0 : ∀ t ≤ 0, η t = 1) (ha : 0 < a) (hL : 0 < L) :
    logCutoff η a L =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [ball_mem_nhds (0 : Plane) ha] with z hz
  exact logCutoff_eq_one h0 ha hL (le_of_lt (by simpa using hz))

theorem logCutoff_eq_zero (h1 : ∀ t, 1 ≤ t → η t = 0) (ha : 0 < a) {R : ℝ} (hR : a ≤ R)
    (hL : L = Real.log (R / a)) (hLpos : 0 < L) {x : Plane} (hx : R ≤ ‖x‖) :
    logCutoff η a L x = 0 := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  rw [logCutoff, if_neg hx0, logProfile]
  refine h1 _ ?_
  rw [le_div_iff₀ hLpos, one_mul, hL, Real.log_div (by linarith) ha.ne']
  have := Real.log_le_log (by linarith) hx
  linarith

end Cutoff

/-- **Logarithmic cutoff.** For every `ε > 0` there is `C` such that for `0 < a`, `e·a ≤ R`
there is a test function `φ`, equal to `1` on `|x| ≤ a` and to `0` on `|x| ≥ R`, with values in
`[0, 1]`, `∫|∇φ|² ≤ 2π(1+ε)/log(R/a)`, `∫(Δφ)² ≤ C/(a² log(R/a)²)` and `∫φ² ≤ πR²`. -/
theorem exists_logCutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a R : ℝ, 0 < a → Real.exp 1 * a ≤ R →
      ∃ φ ∈ testFunctions, (∀ x, ‖x‖ ≤ a → φ x = 1) ∧ (∀ x, R ≤ ‖x‖ → φ x = 0) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ gradSq φ ≤ 2 * π * (1 + ε) / Real.log (R / a) ∧
        massSq (Δ φ) ≤ C / (a ^ 2 * Real.log (R / a) ^ 2) ∧ massSq φ ≤ π * R ^ 2 := by
  obtain ⟨η, hη, h0, h1, h01, hK1, hd0, hdd0⟩ := exists_profile hε
  set K₂ := ∫ t, deriv (deriv η) t ^ 2
  refine ⟨2 * π * K₂, fun a R ha hR => ?_⟩
  have hea : a ≤ R := le_trans (le_mul_of_one_le_left ha.le (by
    have := Real.add_one_le_exp 1; linarith)) hR
  set L := Real.log (R / a) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (div_pos (by linarith) ha), le_div_iff₀ ha]; exact hR
  have hL : 0 < L := by linarith
  set φ := logCutoff η a L
  have hev0 := logCutoff_eventually_one (L := L) h0 ha hL
  -- smoothness and support
  have hcd : ∀ x : Plane, ContDiffAt ℝ ∞ φ x := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact contDiffAt_const.congr_of_eventuallyEq hev0
    · have := (contDiffAt_logProfile (a := a) (L := L) hη (norm_ne_zero_iff.2 hx)
        (n := ⊤)).comp x (contDiffAt_norm ℝ hx)
      exact this.congr_of_eventuallyEq (logCutoff_eventually_eq hx)
  have hmem : φ ∈ testFunctions := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => hcd x, ?_⟩
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun x hx => ?_
    refine logCutoff_eq_zero h1 ha hea rfl hL ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    by_cases hx : x = 0
    · simp [φ, logCutoff, hx]
    · have e : φ x = logProfile η a L ‖x‖ := if_neg hx
      rw [e, logProfile]; exact h01 _
  refine ⟨φ, hmem, fun x hx => logCutoff_eq_one h0 ha hL hx,
    fun x hx => logCutoff_eq_zero h1 ha hea rfl hL hx, hφ01, ?_, ?_, ?_⟩
  · -- the Dirichlet energy
    set F : ℝ → ℝ := fun r => (deriv η ((Real.log r - Real.log a) / L) * (r⁻¹ / L)) ^ 2
    have hpt : ∀ x : Plane, ‖fderiv ℝ φ x‖ ^ 2 = F ‖x‖ := by
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [hev0.fderiv_eq]; simp [F]
      · have hxn := norm_ne_zero_iff.2 hx
        rw [(logCutoff_eventually_eq hx).fderiv_eq,
          norm_fderiv_radial hx ((hasDerivAt_logProfile hη hxn).differentiableAt),
          deriv_logProfile hη hxn, sq_abs]
    set G : ℝ → ℝ := fun u => deriv η ((u - Real.log a) / L) ^ 2 / L ^ 2
    have hsub : ∫ r in Ioi (0 : ℝ), r * F r = ∫ r in Ioi (0 : ℝ), r⁻¹ • G (Real.log r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
      simp only [F, G, smul_eq_mul]
      field_simp
    have hscale : ∫ u, deriv η ((u - Real.log a) / L) ^ 2 = L * ∫ s, deriv η s ^ 2 := by
      have e1 := integral_sub_right_eq_self (μ := volume) (fun u => deriv η (u / L) ^ 2) (Real.log a)
      rw [e1, Measure.integral_comp_div (fun s => deriv η s ^ 2) L, abs_of_pos hL, smul_eq_mul]
    have hgrad : gradSq φ = 2 * π * (∫ s, deriv η s ^ 2) / L := by
      have e : gradSq φ = ∫ x : Plane, F ‖x‖ := by
        simp only [gradSq, hpt]
      rw [e, integral_radial, hsub, integral_comp_log_Ioi_zero]
      simp only [G]
      rw [integral_div, hscale]
      field_simp
    rw [hgrad]
    gcongr
  · -- the Laplacian
    set H : ℝ → ℝ := fun r =>
      (deriv (deriv η) ((Real.log r - Real.log a) / L) * (r⁻¹ / L) ^ 2) ^ 2
    have hpt2 : ∀ x : Plane, Δ φ x ^ 2 = H ‖x‖ := by
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [(InnerProductSpace.laplacian_congr_nhds hev0).eq_of_nhds]; simp [H]
      · have hxn := norm_ne_zero_iff.2 hx
        rw [(InnerProductSpace.laplacian_congr_nhds (logCutoff_eventually_eq hx)).eq_of_nhds,
          laplacian_radial hx (contDiffAt_logProfile hη hxn)
            (hasDerivAt_deriv_logProfile hη hxn), deriv_logProfile hη hxn]
        simp only [H]
        congr 1
        field_simp
        ring
    set G₂ : ℝ → ℝ := fun u =>
      deriv (deriv η) ((u - Real.log a) / L) ^ 2 * (Real.exp u)⁻¹ ^ 2 / L ^ 4
    set m : ℝ → ℝ := fun u => deriv (deriv η) ((u - Real.log a) / L) ^ 2 * a⁻¹ ^ 2 / L ^ 4
    have hsub2 : ∫ r in Ioi (0 : ℝ), r * H r = ∫ r in Ioi (0 : ℝ), r⁻¹ • G₂ (Real.log r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : (0 : ℝ) < r := hr
      simp only [H, G₂, smul_eq_mul, Real.exp_log hr0]
      field_simp
    have hcont2 : Continuous (deriv (deriv η)) := by
      have := (hη.iterate_deriv 2).continuous
      simpa [Function.iterate_succ] using this
    have hzero : ∀ u, u ∉ Icc (Real.log a) (Real.log a + L) →
        deriv (deriv η) ((u - Real.log a) / L) = 0 := by
      intro u hu
      refine hdd0 _ fun h => hu ⟨?_, ?_⟩
      · have := h.1; rw [lt_div_iff₀ hL] at this; linarith
      · have := h.2; rw [div_lt_iff₀ hL] at this; linarith
    have hmint : Integrable m := by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := Real.log a) (b := Real.log a + L))
        fun u hu => ?_
      simp [m, hzero u hu]
    have hle : ∫ u, G₂ u ≤ ∫ u, m u := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun u => by positivity) hmint
        (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Icc (Real.log a) (Real.log a + L)
      · have hea : a ≤ Real.exp u := by
          rw [← Real.exp_log ha]; exact Real.exp_le_exp.2 hu.1
        have hinv : (Real.exp u)⁻¹ ≤ a⁻¹ := inv_anti₀ ha hea
        have hsq : (Real.exp u)⁻¹ ^ 2 ≤ a⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos u).le) hinv 2
        simp only [G₂, m]
        gcongr
      · simp [G₂, m, hzero u hu]
    have hmval : ∫ u, m u = a⁻¹ ^ 2 / L ^ 4 * (L * K₂) := by
      have e1 := integral_sub_right_eq_self (μ := volume) (fun u => deriv (deriv η) (u / L) ^ 2) (Real.log a)
      have hs : ∫ u, deriv (deriv η) ((u - Real.log a) / L) ^ 2 = L * K₂ := by
        rw [e1, Measure.integral_comp_div (fun s => deriv (deriv η) s ^ 2) L, abs_of_pos hL,
          smul_eq_mul]
      simp only [m]
      rw [integral_div, integral_mul_const, hs]
      ring
    have hK₂ : 0 ≤ K₂ := integral_nonneg fun t => sq_nonneg _
    have hmass : massSq (Δ φ) = 2 * π * ∫ u, G₂ u := by
      have e : massSq (Δ φ) = ∫ x : Plane, H ‖x‖ := by
        simp only [massSq, hpt2]
      rw [e, integral_radial, hsub2, integral_comp_log_Ioi_zero]
    rw [hmass]
    calc 2 * π * ∫ u, G₂ u ≤ 2 * π * (a⁻¹ ^ 2 / L ^ 4 * (L * K₂)) := by
          rw [← hmval]; gcongr
      _ = 2 * π * K₂ / (a ^ 2 * L ^ 2) / L := by field_simp
      _ ≤ 2 * π * K₂ / (a ^ 2 * L ^ 2) := by
          apply div_le_self (by positivity) hL1
  · -- the mass
    have := integral_le_of_bound (f := fun y => φ y ^ 2) zero_le_one
      (fun y => by have := hφ01 y; nlinarith) (x := 0) (ρ := R) (by linarith) fun y hy => by
        have : R ≤ ‖y‖ := by
          simp only [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
        have h := logCutoff_eq_zero (L := L) h1 ha hea rfl hL this
        simp [φ, h]
    simpa [massSq] using this

end LTFixedRank
