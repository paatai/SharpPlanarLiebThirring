import LTFixedRank.Shallow.Blocks.Exterior
import LTFixedRank.Shallow.Blocks.PoleMoments
import LTFixedRank.Shallow.Blocks.DiagDer
import LTFixedRank.Shallow.Blocks.Resolvent.InteriorAll

/-!
# The whole-plane resolvent estimate (paper, Section 5.4, l.580–603)

`whole_plane_resolvent`: `‖u R_u^𝒲 √Y_i - u R_u^0 √Y_i‖ = o(√γ)` uniformly on the window, with the
full background `𝒲 = C.bg n`.

* `resSqrt` is the operator `u R_u^𝒲 √Y` (`kernelOp_resSqrtKernel`); on `√Y ψ ∈ L²` it is
  `u R_u^𝒲(√Y ψ)`, and the operator norm is controlled on these `ψ` (`opNorm_le_of_trunc`).
* On `Ω`: Cauchy–Schwarz in `y` and the Hilbert–Schmidt bounds `exterior_hs` (for `W`) and the
  kernel change `bg_kernel` (from `W` to `𝒲`).
* On `Ωᶜ`: `ShallowCells.interior_bg` for `R^𝒲` and `free_interior_hs` for `R⁰`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace WholePlane

/-- The operator norm is controlled on the data with `√Y ψ ∈ L²`. -/
theorem opNorm_le_of_trunc {γ : ℝ} (T : L2 →L[ℝ] L2) {Y : Plane → ℝ} (hY : BSData γ Y) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ ψ : L2, MemLp (fun x => Real.sqrt (Y x) * ψ x) 2 → ‖T ψ‖ ≤ c * ‖ψ‖) :
    ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ψ => ?_
  have hconv := BSBackgroundEq.tendsto_trunc hY.1 ψ
  have h1 : Tendsto (fun n => ‖T (BSBackgroundEq.trunc hY.1 ψ n)‖) atTop (𝓝 ‖T ψ‖) :=
    ((T.continuous.tendsto ψ).comp hconv).norm
  have h2 : Tendsto (fun n => c * ‖BSBackgroundEq.trunc hY.1 ψ n‖) atTop (𝓝 (c * ‖ψ‖)) :=
    (hconv.norm).const_mul c
  exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
    h _ (BSBackgroundEq.memLp_sqrt_mul_trunc hY ψ n)

/-- Cauchy–Schwarz in `y` for the difference of the two operators. -/
theorem diff_sq_le {γ : ℝ} (hγ : 0 < γ) {V Y : Plane → ℝ} (hV : BSData γ V) (hV1 : Integrable V)
    (hY : BSData γ Y) (hYint : Integrable Y) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt V u)
    (ψ : L2) :
    ∀ᵐ x ∂volume, ‖((BSBackgroundEq.resSqrtOp V Y u ψ - freeResSqrt Y u ψ : L2) :
        Plane → ℝ) x‖ₑ ^ 2 ≤
      (∫⁻ y, ENNReal.ofReal (u ^ 2 * (resolventKernel V u x y - freeKernel u (x - y)) ^ 2 * Y y)) *
        ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hT1 := BSBackgroundEq.resSqrtOp_ae_eq hγ hV hV1 hY hu hgap ψ
  obtain ⟨hfk, -⟩ := freeResSqrt_bound hu hY.1 hY.2.1 hYint
  have hTf : (freeResSqrt Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (freeResKernel Y u) ψ :=
    kernelOp_ae_eq hfk ψ
  have hrows := BSBackgroundEq.ae_memLp_row hγ hV hV1 hY hu hgap
  have hψL := Lp.memLp ψ
  filter_upwards [Lp.coeFn_sub (BSBackgroundEq.resSqrtOp V Y u ψ) (freeResSqrt Y u ψ), hT1, hTf,
    hrows] with x hs h1 h2 hr
  set D : Plane → ℝ := fun y => u * (resolventKernel V u x y - freeKernel u (x - y)) *
    Real.sqrt (Y y)
  have hD : MemLp D 2 := by
    have hf := BSBackgroundEq.memLp_sqrt_mul_freeKernel hγ hY hu x
    have := (hr.const_mul u).sub (hf.const_mul u)
    refine this.ae_eq (Filter.Eventually.of_forall fun y => ?_)
    simp only [D, Pi.sub_apply]; ring
  have hval : ((BSBackgroundEq.resSqrtOp V Y u ψ - freeResSqrt Y u ψ : L2) : Plane → ℝ) x =
      ∫ y, D y * ψ y := by
    rw [hs, Pi.sub_apply, h1, h2, kernelApply, kernelApply, ← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [BSBackgroundEq.resSqrtKernel, freeResKernel, D]; ring
    · have := (hr.const_mul u).integrable_mul hψL
      exact this.congr (Filter.Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, BSBackgroundEq.resSqrtKernel]; ring)
    · have := ((BSBackgroundEq.memLp_sqrt_mul_freeKernel hγ hY hu x).const_mul u).integrable_mul hψL
      exact this.congr (Filter.Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, freeResKernel]; ring)
  rw [hval]
  have hcs := lintegral_mul_le_two (μ := volume) hD.aestronglyMeasurable.eNorm
    hψL.aestronglyMeasurable.eNorm
  have hD2 : ∫⁻ y, ‖D y‖ₑ ^ 2 =
      ∫⁻ y, ENNReal.ofReal (u ^ 2 * (resolventKernel V u x y - freeKernel u (x - y)) ^ 2 * Y y) := by
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    simp only [D, mul_pow, Real.sq_sqrt (hY.2.1 y)]
  have hψ2 : ∫⁻ y, ‖(ψ : Plane → ℝ) y‖ₑ ^ 2 = ENNReal.ofReal (‖ψ‖ ^ 2) :=
    DiscBound.lintegral_sq_eq ψ
  calc ‖∫ y, D y * ψ y‖ₑ ^ 2 ≤ (∫⁻ y, ‖D y‖ₑ * ‖(ψ : Plane → ℝ) y‖ₑ) ^ 2 := by
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        exact lintegral_congr fun y => eNorm_mul _ _
    _ ≤ ((∫⁻ y, ‖D y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖(ψ : Plane → ℝ) y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half, hD2, hψ2]

/-- Cauchy–Schwarz in `y` for the free operator. -/
theorem free_sq_le {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY : BSData γ Y) (hYint : Integrable Y)
    {u : ℝ} (hu : 0 < u) (ψ : L2) :
    ∀ᵐ x ∂volume, ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2 ≤
      (∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)) * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  obtain ⟨hfk, -⟩ := freeResSqrt_bound hu hY.1 hY.2.1 hYint
  have hTf : (freeResSqrt Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (freeResKernel Y u) ψ :=
    kernelOp_ae_eq hfk ψ
  have hψL := Lp.memLp ψ
  filter_upwards [hTf] with x h2
  set D : Plane → ℝ := fun y => u * freeKernel u (x - y) * Real.sqrt (Y y)
  have hD : MemLp D 2 := by
    have := (BSBackgroundEq.memLp_sqrt_mul_freeKernel hγ hY hu x).const_mul u
    refine this.ae_eq (Filter.Eventually.of_forall fun y => ?_)
    simp only [D]; ring
  rw [h2, kernelApply]
  have hcs := lintegral_mul_le_two (μ := volume) hD.aestronglyMeasurable.eNorm
    hψL.aestronglyMeasurable.eNorm
  have hD2 : ∫⁻ y, ‖D y‖ₑ ^ 2 = ∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y) := by
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    simp only [D, mul_pow, Real.sq_sqrt (hY.2.1 y)]
  calc ‖∫ y, freeResKernel Y u x y * (ψ : Plane → ℝ) y‖ₑ ^ 2
      ≤ (∫⁻ y, ‖D y‖ₑ * ‖(ψ : Plane → ℝ) y‖ₑ) ^ 2 := by
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        exact lintegral_congr fun y => eNorm_mul _ _
    _ ≤ ((∫⁻ y, ‖D y‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖(ψ : Plane → ℝ) y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half, hD2, DiscBound.lintegral_sq_eq ψ]

/-- `∬ u² G_u(x - y)² Y(y) = μ / (4π)`, as an upper bound. -/
theorem lintegral_free_sq_le {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYint : Integrable Y) {u : ℝ} (hu : 0 < u) (S : Set Plane) :
    ∫⁻ x in S, ∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y) ≤
      ENNReal.ofReal ((∫ y, Y y) / (4 * Real.pi)) := by
  have hm : Measurable (Function.uncurry fun x y =>
      ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (((measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)).pow_const 2)).mul
      (hYm.comp measurable_snd))
  calc ∫⁻ x in S, ∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (Y y / (4 * Real.pi)) := by
        refine lintegral_congr fun y => ?_
        obtain ⟨hint, hval⟩ := integral_freeKernel_sq hu y
        have e : (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)) =
            fun x => ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (freeKernel u (x - y) ^ 2) := by
          funext x
          rw [← ENNReal.ofReal_mul (by have := hY0 y; positivity)]; ring_nf
        have hmx : Measurable fun x => ENNReal.ofReal (freeKernel u (x - y) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_freeKernel u).comp (measurable_id.sub_const y)).pow_const 2)
        rw [e, lintegral_const_mul _ hmx,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun x => sq_nonneg _), hval,
          ← ENNReal.ofReal_mul (by have := hY0 y; positivity)]
        congr 1
        field_simp
    _ = ENNReal.ofReal ((∫ y, Y y) / (4 * Real.pi)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hYint.div_const _)
          (Filter.Eventually.of_forall fun y => by have := hY0 y; positivity), integral_div]

set_option maxHeartbeats 1000000 in
/-- The exterior part for a background `V` whose kernel is `ε₁ γ G`-close to that of `W` on `Ω²`. -/
theorem ext_part {V W Y : Plane → ℝ} {Ω : Set Plane} (hΩ : MeasurableSet Ω) (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYint : Integrable Y) {u c η : ℝ} (hu : 0 < u) (hc : 0 ≤ c)
    (hYΩ : ∀ y, Y y ≠ 0 → y ∈ Ω)
    (hker : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      |resolventKernel V u p.1 p.2 - resolventKernel W u p.1 p.2| ≤ c * freeKernel u (p.1 - p.2))
    (hext : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Ω.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
      (resolventKernel W u x y - freeKernel u (x - y)) ^ 2 * Y y) ≤ ENNReal.ofReal η) :
    ∫⁻ x in Ω, ∫⁻ y, ENNReal.ofReal (u ^ 2 * (resolventKernel V u x y - freeKernel u (x - y)) ^ 2 *
      Y y) ≤ ENNReal.ofReal (2 * c ^ 2 * ((∫ y, Y y) / (4 * Real.pi))) + 2 * ENNReal.ofReal η := by
  obtain ⟨f, hf⟩ : ∃ f : Plane → Plane → ℝ≥0∞, f = fun x y =>
      ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Plane → Plane → ℝ≥0∞, g = fun x y =>
      2 * ENNReal.ofReal (Ω.indicator (fun _ => (1 : ℝ)) x *
        u ^ 2 * (resolventKernel W u x y - freeKernel u (x - y)) ^ 2 * Y y) := ⟨_, rfl⟩
  have hfm : Measurable (Function.uncurry f) := by
    rw [hf]
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (((measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)).pow_const 2)).mul
      (hYm.comp measurable_snd)))
  have hpt : ∀ᵐ x ∂volume, x ∈ Ω → ∀ᵐ y ∂volume,
      ENNReal.ofReal (u ^ 2 * (resolventKernel V u x y - freeKernel u (x - y)) ^ 2 * Y y) ≤
        f x y + g x y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hker] with x hx hxΩ
    filter_upwards [hx] with y hy
    by_cases hY : Y y = 0
    · simp [hY]
    have hyΩ := hYΩ y hY
    have h1 := hy hxΩ hyΩ
    set a := resolventKernel V u x y
    set b := resolventKernel W u x y
    set G := freeKernel u (x - y)
    have hY' := hY0 y
    have h2 : (a - G) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - G) ^ 2 := by nlinarith [sq_nonneg (a - 2 * b + G)]
    have h3 : (a - b) ^ 2 ≤ c ^ 2 * G ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
    rw [hf, hg]
    simp only [Set.indicator_of_mem hxΩ, one_mul]
    have hu2 : 0 ≤ u ^ 2 * Y y := by positivity
    have hP : 0 ≤ u ^ 2 * G ^ 2 * Y y := by positivity
    have hQ : 0 ≤ u ^ 2 * (b - G) ^ 2 * Y y := by positivity
    have hreal : u ^ 2 * (a - G) ^ 2 * Y y ≤
        2 * c ^ 2 * (u ^ 2 * G ^ 2 * Y y) + 2 * (u ^ 2 * (b - G) ^ 2 * Y y) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hu2, mul_le_mul_of_nonneg_left h3 hu2]
    calc ENNReal.ofReal (u ^ 2 * (a - G) ^ 2 * Y y)
        ≤ ENNReal.ofReal (2 * c ^ 2 * (u ^ 2 * G ^ 2 * Y y) + 2 * (u ^ 2 * (b - G) ^ 2 * Y y)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · exact ENNReal.ofReal_mul (by positivity)
          · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc ∫⁻ x in Ω, ∫⁻ y, ENNReal.ofReal (u ^ 2 * (resolventKernel V u x y - freeKernel u (x - y)) ^ 2 *
        Y y)
      ≤ ∫⁻ x in Ω, ((∫⁻ y, f x y) + ∫⁻ y, g x y) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hΩ).2 ?_)
        filter_upwards [hpt] with x hx hxΩ
        have hfx : Measurable fun y => f x y := hfm.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_add_left hfx]
        exact lintegral_mono_ae (hx hxΩ)
    _ = (∫⁻ x in Ω, ∫⁻ y, f x y) + ∫⁻ x in Ω, ∫⁻ y, g x y := by
        have hmx : Measurable fun x => ∫⁻ y, f x y := hfm.lintegral_prod_right'
        exact lintegral_add_left hmx _
    _ ≤ ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal ((∫ y, Y y) / (4 * Real.pi)) +
          2 * ENNReal.ofReal η := by
        gcongr
        · rw [hf]
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_free_sq_le hYm hY0 hYint hu Ω
        · rw [hg]
          simp_rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hext
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

end WholePlane

open WholePlane in
set_option maxHeartbeats 1600000 in
/-- **The whole-plane resolvent estimate**: `‖u R_u^𝒲 √Y_i - u R_u^0 √Y_i‖ = o(√γ)`. -/
theorem whole_plane_resolvent {j : ℕ} {T : OptSeq j} {F : FinalStage T} (C : ShallowCells F) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖resSqrt (C.bg n) (C.Y n i) u - freeResSqrt (C.Y n i) u‖ ≤ ε * Real.sqrt (T.γ n) := by
  intro ε hε
  set δ := ε ^ 2 / 11
  have hδ : 0 < δ := by positivity
  have hext := exterior_hs C (pole_moment_of C C.Y_meas C.Y_int C.Y_lp C.pole_alt) δ hδ
  have hker := C.bg_kernel (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  have hint := C.interior_bg δ hδ
  have hfree := free_interior_hs C δ hδ
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, (∫ y, C.Y n i y) < 8 * Real.pi * T.γ n :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
      have hγ := T.γ_pos n
      have h4 : 0 < 4 * Real.pi * T.γ n := by positivity
      have := (abs_lt.1 hn).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ h4, LTFixedRank.mass, Measure.restrict_univ] at this
      linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n h => h.le
  obtain ⟨hhpos, -⟩ := gamma_log_h_tendsto F
  filter_upwards [C.eventually_bg_data, hext, hker, hint, hfree, hmass, hγ1, hhpos] with n hD1
    hextn hkern hintn hfreen hmn hγn hhn
  intro u hu i
  have hγ := T.γ_pos n
  have hu0 : 0 < u := InteriorAll.window_pos hhn hu
  obtain ⟨hVd, hV1, hVgap, hYd, -, -⟩ := hD1 u hu
  obtain ⟨hYb, hYint⟩ := hYd i
  set Y := C.Y n i
  set Ω := F.Ω n
  have hΩ : MeasurableSet Ω := F.Ω_meas n
  have hYΩ : ∀ y, Y y ≠ 0 → y ∈ Ω := fun y hy => by
    have h := C.Y_eq n i
    by_contra hyΩ
    apply hy
    simp only [Y, h]
    exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
      (fun hmem => hyΩ hmem.2) _
  have hlink : resSqrt (C.bg n) Y u = BSBackgroundEq.resSqrtOp (C.bg n) Y u :=
    kernelOp_resSqrtKernel hγ hVd hV1 hYb hu0 hVgap
  rw [hlink]
  have hμ : (∫ y, Y y) ≤ 8 * Real.pi * T.γ n := (hmn i).le
  refine opNorm_le_of_trunc _ hYb (by positivity) fun ψ hψ => ?_
  set D := BSBackgroundEq.resSqrtOp (C.bg n) Y u - freeResSqrt Y u
  -- the exterior
  have hΩpart : ∫⁻ x in Ω, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2 ≤ ENNReal.ofReal (7 * δ * T.γ n * ‖ψ‖ ^ 2) := by
    have h1 := diff_sq_le hγ hVd hV1 hYb hYint hu0 hVgap ψ
    have hE := ext_part hΩ hYb.1 hYb.2.1 hYint hu0 (by positivity) hYΩ (hkern u hu) (hextn u hu i)
    calc ∫⁻ x in Ω, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2
        ≤ ∫⁻ x in Ω, (∫⁻ y, ENNReal.ofReal (u ^ 2 *
            (resolventKernel (C.bg n) u x y - freeKernel u (x - y)) ^ 2 * Y y)) *
              ENNReal.ofReal (‖ψ‖ ^ 2) := lintegral_mono_ae (ae_restrict_of_ae h1)
      _ = (∫⁻ x in Ω, ∫⁻ y, ENNReal.ofReal (u ^ 2 *
            (resolventKernel (C.bg n) u x y - freeKernel u (x - y)) ^ 2 * Y y)) *
              ENNReal.ofReal (‖ψ‖ ^ 2) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ (ENNReal.ofReal (2 * (Real.sqrt δ * T.γ n) ^ 2 * ((∫ y, Y y) / (4 * Real.pi))) +
            2 * ENNReal.ofReal (δ * T.γ n)) * ENNReal.ofReal (‖ψ‖ ^ 2) :=
          mul_le_mul' hE le_rfl
      _ ≤ ENNReal.ofReal (7 * δ * T.γ n * ‖ψ‖ ^ 2) := by
        have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (δ * T.γ n) = ENNReal.ofReal (2 * (δ * T.γ n)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        have hμ0 : 0 ≤ ∫ y, Y y := integral_nonneg hYb.2.1
        have hA0 : 0 ≤ 2 * (Real.sqrt δ * T.γ n) ^ 2 * ((∫ y, Y y) / (4 * Real.pi)) := by
          positivity
        rw [e2, ← ENNReal.ofReal_add hA0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
        have hb : 2 * (Real.sqrt δ * T.γ n) ^ 2 * ((∫ y, Y y) / (4 * Real.pi)) ≤ 5 * δ * T.γ n := by
          rw [mul_pow, hsq]
          have hpi : 0 < 4 * Real.pi := by positivity
          rw [mul_div_assoc', div_le_iff₀ hpi]
          have h2 : T.γ n ^ 2 ≤ T.γ n := by nlinarith
          have h3 := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * (δ * T.γ n ^ 2))
          have h4 : 2 * (δ * T.γ n ^ 2) * (8 * Real.pi * T.γ n) ≤ 5 * δ * T.γ n * (4 * Real.pi) := by
            have h5 : T.γ n ^ 2 * T.γ n ≤ T.γ n := by nlinarith
            nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 16 * δ * Real.pi)]
          nlinarith
        nlinarith [sq_nonneg ‖ψ‖]
  -- the cut
  have hT1 : (BSBackgroundEq.resSqrtOp (C.bg n) Y u ψ : Plane → ℝ) =ᵐ[volume]
      fun x => u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x := by
    rw [BSBackgroundEq.resSqrtOp_eq_of_memLp hγ hVd hYb hu0 hVgap ψ hψ]
    filter_upwards [Lp.coeFn_smul u (resolvent (C.bg n) u (hψ.toLp _))] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hcpart : ∫⁻ x in Ωᶜ, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * δ * T.γ n * ‖ψ‖ ^ 2) := by
    have hf := free_sq_le hγ hYb hYint hu0 ψ
    have hb1 := hintn u hu i ψ hψ
    have hb2 : ∫⁻ x in Ωᶜ, ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (δ * T.γ n * ‖ψ‖ ^ 2) := by
      calc ∫⁻ x in Ωᶜ, ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2
          ≤ ∫⁻ x in Ωᶜ, (∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)) *
              ENNReal.ofReal (‖ψ‖ ^ 2) := lintegral_mono_ae (ae_restrict_of_ae hf)
        _ = (∫⁻ x in Ωᶜ, ∫⁻ y, ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2 * Y y)) *
              ENNReal.ofReal (‖ψ‖ ^ 2) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (δ * T.γ n) * ENNReal.ofReal (‖ψ‖ ^ 2) := by
            gcongr
            refine le_trans (le_of_eq ?_) (hfreen u hu i)
            rw [← lintegral_indicator hΩ.compl]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ Ωᶜ
            · rw [Set.indicator_of_mem hx]
              refine lintegral_congr fun y => ?_
              rw [Set.indicator_of_mem hx, one_mul]
            · rw [Set.indicator_of_notMem hx]
              simp [Set.indicator_of_notMem hx]
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
    have hpt : ∀ᵐ x ∂volume, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2 ≤
        2 * ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 +
          2 * ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (BSBackgroundEq.resSqrtOp (C.bg n) Y u ψ)
        (freeResSqrt Y u ψ), hT1] with x hs h1
      have hD : (D ψ : Plane → ℝ) x = u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x -
          (freeResSqrt Y u ψ : Plane → ℝ) x := by
        simp only [D, ContinuousLinearMap.sub_apply]; rw [hs, Pi.sub_apply, h1]
      rw [hD]
      set a := u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x
      set b := (freeResSqrt Y u ψ : Plane → ℝ) x
      have hsq : ∀ t : ℝ, ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := fun t => by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      have e2 : ∀ t : ℝ, 0 ≤ t → (2 : ℝ≥0∞) * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t ht => by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [hsq, hsq, hsq, e2 _ (sq_nonneg _), e2 _ (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
    have hm1 : AEMeasurable (fun x => 2 * ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2)
        (volume.restrict Ωᶜ) :=
      (((Lp.aestronglyMeasurable _).const_mul u).eNorm.pow_const 2).const_mul 2 |>.restrict
    calc ∫⁻ x in Ωᶜ, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2
        ≤ ∫⁻ x in Ωᶜ, (2 * ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 +
            2 * ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2) :=
          lintegral_mono_ae (ae_restrict_of_ae hpt)
      _ = 2 * (∫⁻ x in Ωᶜ, ‖u * (resolvent (C.bg n) u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2) +
            2 * ∫⁻ x in Ωᶜ, ‖(freeResSqrt Y u ψ : Plane → ℝ) x‖ₑ ^ 2 := by
          rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * ENNReal.ofReal (δ * T.γ n * ‖ψ‖ ^ 2) + 2 * ENNReal.ofReal (δ * T.γ n * ‖ψ‖ ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (4 * δ * T.γ n * ‖ψ‖ ^ 2) := by
          have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (δ * T.γ n * ‖ψ‖ ^ 2) =
              ENNReal.ofReal (2 * (δ * T.γ n * ‖ψ‖ ^ 2)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          rw [e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- conclusion
  have htot : ENNReal.ofReal (‖D ψ‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2 * T.γ n * ‖ψ‖ ^ 2) := by
    rw [← DiscBound.lintegral_sq_eq, ← lintegral_add_compl _ hΩ]
    calc (∫⁻ x in Ω, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2) + ∫⁻ x in Ωᶜ, ‖(D ψ : Plane → ℝ) x‖ₑ ^ 2
        ≤ ENNReal.ofReal (7 * δ * T.γ n * ‖ψ‖ ^ 2) + ENNReal.ofReal (4 * δ * T.γ n * ‖ψ‖ ^ 2) :=
          add_le_add hΩpart hcpart
      _ = ENNReal.ofReal (ε ^ 2 * T.γ n * ‖ψ‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [δ]; ring
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htot
  have h3 : (ε * Real.sqrt (T.γ n) * ‖ψ‖) ^ 2 = ε ^ 2 * T.γ n * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
  rw [← h3] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

end LTFixedRank
