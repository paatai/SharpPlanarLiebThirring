import LTFixedRank.Cut.NextExterior.Dilation
import LTFixedRank.Spectral.Resolvent.Translate
import LTFixedRank.Screen.Component

/-!
# Changes of units for the single-component formulas (interfaces)

Used by `screen_of_stage_seq` (`Cut/NextExterior/ScreenStage.lean`). The component formulas of
Section 3.1 (`component_screen`, `component_scatter`, `depth_bounds`) are stated in the slowest
native units of a component, centred at the component centre: the potential is
`rescale s x₀ V` at momentum `u/s`. `screenout` is applied in the units of the testing momentum.
These lemmas pass the formulas from the rescaled potential back to `V` at momentum `u`, centred
at `x₀`.

Routes. All conjugate by the unitary `U f(y) = s⁻¹ f(x₀ + y/s)` of `L²`, the composition of the
translation (`Spectral/Resolvent/Translate.lean`, `trL2`, `bsInv_shift`, `inner_bsInv_shift`)
with the dilation (`Cut/NextExterior/Dilation.lean`, `dilL2`, `bsInv_rescale`,
`inner_bsInv_rescale`), as in `resolventKernel_rescale_at`.
* `responseDepth_rescale`: `sqrtL2 (rescale s x₀ V)` is the image of `sqrtL2 V` under the unitary,
  and `bsInv` is conjugated (`inner_bsInv_rescale`, `inner_bsInv_shift`).
* `pointBound_of_rescale`: the kernel identity `resolventKernel_rescale_at`, then the
  quasi-measure-preserving change of variables `p ↦ (s • (p.1 - x₀), s • (p.2 - x₀))` on
  `Plane × Plane` (`Dilation.qmp_prod_inv_smul` composed with the translation) to transport the
  `∀ᵐ`; `u/s * ‖s • (x - x₀)‖ = u * ‖x - x₀‖`.
* `scatterBound_of_rescale`: given `f` for `V`, test the hypothesis with
  `f' = rescale s x₀ f` (so `∫ G_{u/s}(y - z) f'(z) dz = ∫ G_u(x₀ + y/s - z) f(z) dz`, by
  `Dilation.freeKernel_div` and `lintegral_inv_smul`), radius `s R`, the same `M`; the scattered
  field transforms by `resolventKernel_rescale_at` and Fubini (a.e. in `x`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace ScreenStage

variable {γ : ℝ} {V : Plane → ℝ}

namespace Transfer

variable {s : ℝ}

theorem lintegral_affine (hs : 0 < s) (x₀ : Plane) (g : Plane → ℝ≥0∞) :
    ∫⁻ z, g (x₀ + s⁻¹ • z) = ENNReal.ofReal (s ^ 2) * ∫⁻ z, g z := by
  rw [Dilation.lintegral_inv_smul hs (fun z => g (x₀ + z)), lintegral_add_left_eq_self g x₀]

theorem qmp_aff (hs : 0 < s) (x₀ : Plane) :
    QuasiMeasurePreserving (fun z : Plane => s • (z - x₀)) volume volume :=
  (Measure.quasiMeasurePreserving_smul volume hs.ne').comp
    (measurePreserving_sub_right volume x₀).quasiMeasurePreserving

theorem qmp_prod_aff (hs : 0 < s) (x₀ : Plane) :
    QuasiMeasurePreserving (Prod.map (fun z : Plane => s • (z - x₀)) (fun z : Plane => s • (z - x₀)))
      (volume.prod volume) (volume.prod volume) :=
  (qmp_aff hs x₀).prodMap (qmp_aff hs x₀)

theorem aff_inv (hs : 0 < s) (x₀ x : Plane) : x₀ + s⁻¹ • (s • (x - x₀)) = x := by
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel]

theorem norm_aff (hs : 0 < s) (x₀ x : Plane) : ‖s • (x - x₀)‖ = s * ‖x - x₀‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]

theorem le_norm_aff_iff (hs : 0 < s) {x₀ x : Plane} {S : ℝ} :
    S ≤ ‖s • (x - x₀)‖ ↔ S / s ≤ ‖x - x₀‖ := by
  rw [norm_aff hs, div_le_iff₀ hs, mul_comm]

theorem mul_norm_aff (hs : 0 < s) (u : ℝ) (x₀ x : Plane) :
    u / s * ‖s • (x - x₀)‖ = u * ‖x - x₀‖ := by
  rw [norm_aff hs]; field_simp

theorem mul_norm_aff_sub (hs : 0 < s) (u : ℝ) (x₀ x y : Plane) :
    u / s * ‖s • (x - x₀) - s • (y - x₀)‖ = u * ‖x - y‖ := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  field_simp

theorem sqrtL2_rescale (hs : 0 < s) (x₀ : Plane) (hV1 : Integrable V) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) :
    sqrtL2 (rescale s x₀ V) = Dilation.dilL2 hs (Translate.trL2 x₀ (sqrtL2 V)) := by
  have hsq : MemLp (fun x => Real.sqrt (V x)) 2 := by
    refine (memLp_two_iff_integrable_sq hVm.sqrt.aestronglyMeasurable).2 ?_
    exact hV1.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hV0 x)).symm)
  have hfun : (fun x => Real.sqrt (rescale s x₀ V x)) =
      Dilation.dilF s (fun z => Real.sqrt (V (x₀ + z))) := by
    funext z
    simp only [Dilation.dilF, rescale]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.2 hs).le]
  have hsq' : MemLp (fun x => Real.sqrt (rescale s x₀ V x)) 2 := by
    rw [hfun]; exact Dilation.memLp_dilF hs (hsq.comp_measurePreserving (Translate.mp_add x₀))
  unfold sqrtL2 toL2Fun
  simp only [hsq', hsq, ↓reduceDIte]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp hsq', Dilation.coeFn_dilL2 hs (Translate.trL2 x₀ (hsq.toLp _)),
    Dilation.dilF_ae_congr hs (Translate.coeFn_trL2 x₀ (hsq.toLp _)),
    Dilation.dilF_ae_congr hs
      ((Translate.mp_add x₀).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hsq))]
    with z h1 h2 h3 h4
  rw [h1, h2, h3, congrFun hfun z]
  exact h4.symm

end Transfer

open Transfer

/-- The response depth does not depend on the units. -/
theorem responseDepth_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (hγ : 0 < γ)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hV1 : Integrable V) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {k : ℝ} (hk : 0 < k) :
    responseDepth (rescale s x₀ V) (k / s) = responseDepth V k := by
  have heq : rescale s x₀ V = rescale s 0 (Cells.shiftPot x₀ V) := by
    funext x; simp [rescale, Cells.shiftPot]
  unfold responseDepth
  rw [sqrtL2_rescale hs x₀ hV1 hVm hV0, heq,
    Dilation.bsInv_rescale hs hγ (Translate.measurable_shiftPot hVm)
      (Translate.shiftPot_nonneg hV0) (Translate.memLp_shiftPot hVp) hk,
    Dilation.conjU_apply, Dilation.dilL2_inv_dilL2, Translate.bsInv_shift hγ hVm hV0 hVp hk,
    Translate.conjT_apply, Translate.trL2_neg_trL2, (Dilation.dilL2 hs).inner_map_map,
    (Translate.trL2 x₀).inner_map_map]

/-- The point-source formula `(rep1)` of one component, from the component's own units back to
`V` at momentum `u`, centred at `x₀`. -/
theorem pointBound_of_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (hγ : 0 < γ)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hV1 : Integrable V) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt V u) {S τ ε : ℝ}
    (h : ∀ᵐ p ∂(volume.prod volume), S ≤ ‖p.1‖ → S ≤ ‖p.2‖ →
      |2 * Real.pi * resolventKernel (rescale s x₀ V) (u / s) p.1 p.2 -
          besselK0 (u / s * ‖p.1 - p.2‖) +
          besselK0 (u / s * ‖p.1‖) * besselK0 (u / s * ‖p.2‖) / τ| ≤
        ε * besselK0 (u / s * ‖p.1‖) * besselK0 (u / s * ‖p.2‖) / τ) :
    ∀ᵐ p ∂(volume.prod volume), S / s ≤ ‖p.1 - x₀‖ → S / s ≤ ‖p.2 - x₀‖ →
      |2 * Real.pi * resolventKernel V u p.1 p.2 - besselK0 (u * ‖p.1 - p.2‖) +
          besselK0 (u * ‖p.1 - x₀‖) * besselK0 (u * ‖p.2 - x₀‖) / τ| ≤
        ε * besselK0 (u * ‖p.1 - x₀‖) * besselK0 (u * ‖p.2 - x₀‖) / τ := by
  have hK := Translate.resolventKernel_rescale_at hs x₀ hγ hVp hV1 hVm hV0 hu hgap
  filter_upwards [(qmp_prod_aff hs x₀).ae h, (qmp_prod_aff hs x₀).ae hK] with p hp hpK hp1 hp2
  simp only [Prod.map_fst, Prod.map_snd] at hp hpK
  rw [aff_inv hs, aff_inv hs] at hpK
  have := hp ((le_norm_aff_iff hs).2 hp1) ((le_norm_aff_iff hs).2 hp2)
  rwa [hpK, mul_norm_aff_sub hs, mul_norm_aff hs, mul_norm_aff hs] at this

/-- The scattering formula of one component, from the component's own units back to `V` at
momentum `u`, centred at `x₀` (radii divided by `s`; the factor `B` is arbitrary, in applications
`ε + C √τ S/R`, which is scale invariant). -/
theorem scatterBound_of_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (hγ : 0 < γ)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) (hV1 : Integrable V) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt V u) {S R τ B : ℝ}
    (h : ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f → (∀ z, f z ≠ 0 → R ≤ ‖z‖) →
      ∀ M : ℝ, (∀ x, ‖x‖ < R → |∫ z, freeKernel (u / s) (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S ≤ ‖x‖ →
        |scattered (rescale s x₀ V) (u / s) (fun y => ∫ z, freeKernel (u / s) (y - z) * f z) x +
            besselK0 (u / s * ‖x‖) * (∫ z, freeKernel (u / s) (0 - z) * f z) / τ| ≤
          B * besselK0 (u / s * ‖x‖) * M / τ) :
    ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f → (∀ z, f z ≠ 0 → R / s ≤ ‖z - x₀‖) →
      ∀ M : ℝ, (∀ x, ‖x - x₀‖ < R / s → |∫ z, freeKernel u (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S / s ≤ ‖x - x₀‖ →
        |scattered V u (fun y => ∫ z, freeKernel u (y - z) * f z) x +
            besselK0 (u * ‖x - x₀‖) * (∫ z, freeKernel u (x₀ - z) * f z) / τ| ≤
          B * besselK0 (u * ‖x - x₀‖) * M / τ := by
  intro f hf hfc hfs M hM
  obtain ⟨g, hg⟩ : ∃ g : Plane → ℝ, g = fun y => ∫ z, freeKernel u (y - z) * f z := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : Plane → ℝ, f' = rescale s x₀ f := ⟨_, rfl⟩
  have hconv : (fun y => ∫ z, freeKernel (u / s) (y - z) * f' z) = fun y => g (x₀ + s⁻¹ • y) := by
    funext y
    obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun w => freeKernel u (x₀ + s⁻¹ • y - w) * f w :=
      ⟨_, rfl⟩
    calc ∫ z, freeKernel (u / s) (y - z) * f' z = ∫ z, s⁻¹ ^ 2 * F (x₀ + s⁻¹ • z) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [hF, hf', rescale, Dilation.freeKernel_div hs, add_sub_add_left_eq_sub]
          ring
      _ = g (x₀ + s⁻¹ • y) := by
          rw [integral_const_mul, Cells.integral_comp_affine hs x₀, ← mul_assoc,
            show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp, one_mul, hF, hg]
  have h0 : ∫ z, freeKernel (u / s) (0 - z) * f' z = g x₀ := by
    have := congrFun hconv 0
    simpa only [smul_zero, add_zero] using this
  have hf'1 : Integrable f' := by
    have : rescale s x₀ f = rescale s 0 (Cells.shiftPot x₀ f) := by
      funext x; simp [rescale, Cells.shiftPot]
    rw [hf', this]
    exact Dilation.integrable_rescale hs (Translate.integrable_shiftPot hf)
  have hf'c : HasCompactSupport f' := by
    have h1 := (hfc.comp_homeomorph
      ((Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')).trans (Homeomorph.addLeft x₀))).mul_left
      (f := fun _ : Plane => s⁻¹ ^ 2)
    rw [hf']
    convert h1 using 1
    funext x
    rfl
  have hf's : ∀ z, f' z ≠ 0 → R ≤ ‖z‖ := by
    intro z hz
    have hz' : f (x₀ + s⁻¹ • z) ≠ 0 := by
      intro h0; apply hz; simp [hf', rescale, h0]
    have := hfs _ hz'
    rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
      div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.2 hs)] at this
  have hM' : ∀ x, ‖x‖ < R → |∫ z, freeKernel (u / s) (x - z) * f' z| ≤ M := by
    intro x hx
    rw [congrFun hconv x, hg]
    refine hM _ ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
      div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hx (inv_pos.2 hs)
  have hK := Translate.resolventKernel_rescale_at hs x₀ hγ hVp hV1 hVm hV0 hu hgap
  have hsc : ∀ᵐ x ∂volume, scattered (rescale s x₀ V) (u / s) (fun y => g (x₀ + s⁻¹ • y)) x =
      scattered V u g (x₀ + s⁻¹ • x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK] with x hx
    unfold scattered
    obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ,
        F = fun w => resolventKernel V u (x₀ + s⁻¹ • x) w * V w * g w := ⟨_, rfl⟩
    calc ∫ z, resolventKernel (rescale s x₀ V) (u / s) x z * rescale s x₀ V z * g (x₀ + s⁻¹ • z)
        = ∫ z, s⁻¹ ^ 2 * F (x₀ + s⁻¹ • z) := by
          refine integral_congr_ae ?_
          filter_upwards [hx] with z hz
          rw [hz, hF]; simp only [rescale]; ring
      _ = ∫ w, F w := by
          rw [integral_const_mul, Cells.integral_comp_affine hs x₀, ← mul_assoc,
            show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp, one_mul]
      _ = _ := by rw [hF]
  have hmain := h f' hf'1 hf'c hf's M hM'
  rw [hconv, h0] at hmain
  filter_upwards [(qmp_aff hs x₀).ae hmain, (qmp_aff hs x₀).ae hsc] with x hx hxs hSx
  rw [aff_inv hs] at hxs
  have := hx ((le_norm_aff_iff hs).2 hSx)
  rw [hxs, mul_norm_aff hs] at this
  rw [hg] at this
  exact this

/-- The rank-one Hilbert–Schmidt integral of a cell does not depend on the units (the reference
radius scales with the coordinates). -/
theorem hsInt_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (W : Plane → ℝ) (u ρ : ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale s x₀ W x * rescale s x₀ W y *
      (freeKernel (u / s) (x - y) - freeKernelAt (u / s) (s * ρ)) ^ 2) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y * (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) := by
  have hfk : freeKernelAt (u / s) (s * ρ) = freeKernelAt u ρ := by
    unfold freeKernelAt; congr 2; field_simp
  obtain ⟨G, hG⟩ : ∃ G : Plane → Plane → ℝ,
      G = fun a b => W a * W b * (freeKernel u (a - b) - freeKernelAt u ρ) ^ 2 := ⟨_, rfl⟩
  have hpt : ∀ x y, ENNReal.ofReal (rescale s x₀ W x * rescale s x₀ W y *
      (freeKernel (u / s) (x - y) - freeKernelAt (u / s) (s * ρ)) ^ 2) =
      ENNReal.ofReal ((s⁻¹ ^ 2) ^ 2) * ENNReal.ofReal (G (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y)) := by
    intro x y
    rw [← ENNReal.ofReal_mul (by positivity), hfk, hG]
    simp only [rescale, Dilation.freeKernel_div hs, add_sub_add_left_eq_sub]
    ring_nf
  simp_rw [hpt]
  have hc : ENNReal.ofReal ((s⁻¹ ^ 2) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [lintegral_const_mul' _ _ hc]
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (G (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y)) =
      ENNReal.ofReal (s ^ 2) * ∫⁻ y, ENNReal.ofReal (G (x₀ + s⁻¹ • x) y) := fun x =>
    lintegral_affine hs x₀ (fun y => ENNReal.ofReal (G (x₀ + s⁻¹ • x) y))
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine hs x₀ (fun x => ∫⁻ y, ENNReal.ofReal (G x y)), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show (s⁻¹ ^ 2) ^ 2 * s ^ 2 * s ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul, hG]

end ScreenStage

end LTFixedRank
