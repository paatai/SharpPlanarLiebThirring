import LTSmallExp.Selection.Stability.Kernel
import LTSmallExp.Variation.Sources

/-!
# Stability of neutral norms

If `C` is close to a potential `F` in the sense that `Δ = |C - F|` has small Birman–Schwinger
norm and small mass at the momentum `k₀ = 1/(2ρ)` of their common disk `B(x₀, ρ)`, then the
neutral norms of `C` are controlled by those of `F`:
`‖P B_C(k) P‖ ≤ (‖P B_F(k) P‖^{1/2} + E^{1/2})²` for every `k > 0`, where
`E = 2 P(1)⁻¹ (‖B_Δ(k₀)‖ + ‖B_F(k₀)‖ ∫Δ / ∫F)` (`neutralNorm_le_of_close`).

Proof. Let `f ⊥ √C` and `m = min(C, F)`. Write `√m f = √F h₀` with `‖h₀‖ ≤ ‖f‖` and let
`h = h₀ - s √F`, `s = ⟨√F, h₀⟩ / ∫F`, the projection of `h₀` onto the neutral space of `F`. Then
`√C f = √F h + χ` with `χ = (√C - √m) f + s F`, a function of mean zero living in `B(x₀, ρ)`.
The form of `√F h` is `⟨h, B_F(k) h⟩ ≤ ‖P B_F(k) P‖ ‖f‖²`. By the neutrality estimate the form of
`χ` is at most `P(1)⁻¹ Q_{k₀}(|χ|)`, and `|χ| ≤ (√C - √m)|f| + |s| F` with
`0 ≤ √C - √m ≤ √Δ` and `|s| ∫F = |∫ (√C - √m) f| ≤ (∫Δ)^{1/2} ‖f‖`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Selection.Stability

open LTFixedRank (bsMul bsKernel freeKernel besselK0 besselP L2)
open LTFixedRank.DropLemma (absL2 absL2_ae norm_absL2)

variable {γ : ℝ}

/-! ### Auxiliary facts -/

theorem gform_congr {φ ψ : Plane → ℝ} (h : φ =ᵐ[volume] ψ) (k : ℝ) : gform k φ = gform k ψ := by
  unfold gform
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), φ z.1 = ψ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), φ z.2 = ψ z.2 :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]

theorem src_add {X φ ψ : Plane → ℝ} {u v : L2} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x)
    (hψ : ψ =ᵐ[volume] fun x => Real.sqrt (X x) * v x) :
    φ + ψ =ᵐ[volume] fun x => Real.sqrt (X x) * (u + v : L2) x := by
  filter_upwards [hφ, hψ, Lp.coeFn_add u v] with x h1 h2 h3
  rw [Pi.add_apply, h1, h2, h3, Pi.add_apply]
  ring

theorem src_sub {X φ ψ : Plane → ℝ} {u v : L2} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x)
    (hψ : ψ =ᵐ[volume] fun x => Real.sqrt (X x) * v x) :
    φ - ψ =ᵐ[volume] fun x => Real.sqrt (X x) * (u - v : L2) x := by
  filter_upwards [hφ, hψ, Lp.coeFn_sub u v] with x h1 h2 h3
  rw [Pi.sub_apply, h1, h2, h3, Pi.sub_apply]
  ring

theorem integrable_mul_of_memLp {a b : Plane → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => a x * b x) := by
  have ha2 := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).1 ha
  have hb2 := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).1 hb
  refine Integrable.mono' ((ha2.add hb2).div_const 2)
    (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have e1 := sq_abs (a x)
  have e2 := sq_abs (b x)
  have := sq_nonneg (|a x| - |b x|)
  simp only [Pi.add_apply]
  nlinarith

theorem sqrt_sub_sqrt_min_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a - Real.sqrt (min a b) ≤ Real.sqrt |a - b| := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, sub_self]
    exact Real.sqrt_nonneg _
  · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.2 hab)]
    have h1 : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
    have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a - b := by
      have e1 := Real.sq_sqrt ha
      have e2 := Real.sq_sqrt hb
      nlinarith [Real.sqrt_nonneg b, mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg b)]
    calc Real.sqrt a - Real.sqrt b = Real.sqrt ((Real.sqrt a - Real.sqrt b) ^ 2) :=
          (Real.sqrt_sq (sub_nonneg.2 h1)).symm
      _ ≤ Real.sqrt (a - b) := Real.sqrt_le_sqrt hsq

/-! ### The neutrality estimate -/

/-- If `χ = √X w` is integrable with mean zero and vanishes outside `B(x₀, ρ)`, then
`Q_k(χ) ≤ P(1)⁻¹ Q_{1/(2ρ)}(|χ|)` for every `k > 0`. -/
theorem gform_le_of_neutral (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {w : L2}
    {χ : Plane → ℝ} (hχ : χ =ᵐ[volume] fun x => Real.sqrt (X x) * w x) (hχi : Integrable χ)
    (hχ0 : ∫ x, χ x = 0) {x₀ : Plane} {ρ : ℝ} (hρ : 0 < ρ)
    (hχs : ∀ y, χ y ≠ 0 → dist y x₀ < ρ) {k : ℝ} (hk : 0 < k) :
    gform k χ ≤ (besselP 1)⁻¹ * gform (1 / (2 * ρ)) (fun y => |χ y|) := by
  set c₀ := (2 * Real.pi)⁻¹ * besselK0 (k * (2 * ρ)) with hc₀
  have hk₀ : 0 < 1 / (2 * ρ) := by positivity
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  have habs : (fun y => |χ y|) =ᵐ[volume] fun x => Real.sqrt (X x) * (absL2 w) x := by
    filter_upwards [hχ, absL2_ae w] with x h1 h2
    rw [h1, h2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hI := integrable_gform hγ hX hk hχ
  have hI₀ := integrable_gform hγ hX hk₀ habs
  have hIc : Integrable (fun z : Plane × Plane => χ z.1 * (c₀ * χ z.2)) (volume.prod volume) :=
    hχi.mul_prod (hχi.const_mul c₀)
  have hc0 : ∫ z : Plane × Plane, χ z.1 * (c₀ * χ z.2) ∂(volume.prod volume) = 0 := by
    rw [integral_prod_mul (f := χ) (g := fun y => c₀ * χ y), hχ0, zero_mul]
  have e : (fun z : Plane × Plane => χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2)) =
      fun z => χ z.1 * (freeKernel k (z.1 - z.2) * χ z.2) - χ z.1 * (c₀ * χ z.2) := by
    funext z; ring
  have hgk : gform k χ =
      ∫ z : Plane × Plane, χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2)
        ∂(volume.prod volume) := by
    rw [e, integral_sub hI hIc, hc0, sub_zero, gform]
  rw [hgk, gform, ← integral_const_mul]
  refine integral_mono_ae (e ▸ hI.sub hIc) (hI₀.const_mul _) ?_
  filter_upwards [ae_ne_diag] with z hz
  have hG₀ := freeKernel_nonneg' (1 / (2 * ρ)) (z.1 - z.2)
  have hR : 0 ≤ (besselP 1)⁻¹ * (|χ z.1| * (freeKernel (1 / (2 * ρ)) (z.1 - z.2) * |χ z.2|)) :=
    mul_nonneg (inv_nonneg.2 hP1.le) (mul_nonneg (abs_nonneg _) (mul_nonneg hG₀ (abs_nonneg _)))
  by_cases h1 : χ z.1 = 0
  · have e0 : χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2) = 0 := by rw [h1, zero_mul]
    rw [e0]; exact hR
  by_cases h2 : χ z.2 = 0
  · have e0 : χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2) = 0 := by
      rw [h2, mul_zero, mul_zero]
    rw [e0]; exact hR
  have hd1 := hχs _ h1
  have hd2 := hχs _ h2
  have hz0 : z.1 - z.2 ≠ 0 := sub_ne_zero.2 hz
  have hzρ : ‖z.1 - z.2‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z.1 z.2 x₀]
  have hK := abs_freeKernel_sub_le hk hρ hz0 hzρ
  calc χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2)
      ≤ |χ z.1 * ((freeKernel k (z.1 - z.2) - c₀) * χ z.2)| := le_abs_self _
    _ = |χ z.1| * (|freeKernel k (z.1 - z.2) - c₀| * |χ z.2|) := by rw [abs_mul, abs_mul]
    _ ≤ |χ z.1| * ((besselP 1)⁻¹ * freeKernel (1 / (2 * ρ)) (z.1 - z.2) * |χ z.2|) := by
        gcongr
    _ = (besselP 1)⁻¹ * (|χ z.1| * (freeKernel (1 / (2 * ρ)) (z.1 - z.2) * |χ z.2|)) := by ring

/-! ### Perturbation of neutral norms -/

/-- The perturbation term `E = 2 P(1)⁻¹ (‖B_Δ(k₀)‖ + ‖B_F(k₀)‖ ∫Δ / ∫F)`, `Δ = |C - F|`. -/
def pert (C F : Plane → ℝ) (k₀ : ℝ) : ℝ :=
  2 / besselP 1 * (‖bsMul (fun y => |C y - F y|) k₀‖ +
    ‖bsMul F k₀‖ * (∫ y, |C y - F y|) / mass F)

theorem pert_nonneg (C F : Plane → ℝ) (k₀ : ℝ) (hF : ∀ y, 0 ≤ F y) : 0 ≤ pert C F k₀ := by
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  unfold pert
  refine mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (div_nonneg
    (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (mass_nonneg hF)))

/-- The form of `B_C(k)` on the neutral space of `C`. -/
theorem inner_bsMul_le_of_close (hγ : 0 < γ) {C F : Plane → ℝ} (hC : IsPot γ C)
    (hF : IsPot γ F) (hCi : Integrable C) (hFi : Integrable F) (hmF : 0 < mass F) {x₀ : Plane}
    {ρ : ℝ} (hρ : 0 < ρ) (hCs : ∀ y, C y ≠ 0 → dist y x₀ < ρ)
    (hFs : ∀ y, F y ≠ 0 → dist y x₀ < ρ) {k : ℝ} (hk : 0 < k) {f : L2} (hf : f ∈ neutral C) :
    ⟪f, bsMul C k f⟫_ℝ ≤
      (Real.sqrt (neutralNorm F k) + Real.sqrt (pert C F (1 / (2 * ρ)))) ^ 2 * ‖f‖ ^ 2 := by
  set k₀ := 1 / (2 * ρ) with hk₀_def
  have hk₀ : 0 < k₀ := by positivity
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  set Z : Plane → ℝ := fun y => C y + F y with hZ_def
  set Δ : Plane → ℝ := fun y => |C y - F y| with hΔ_def
  set m : Plane → ℝ := fun y => min (C y) (F y) with hm_def
  have hZ : IsPot γ Z := hC.add hF
  have hΔ : IsPot γ Δ :=
    ⟨(hC.measurable.sub hF.measurable).abs, fun _ => abs_nonneg _, (hC.memLp.sub hF.memLp).abs⟩
  have hmm : Measurable m := hC.measurable.min hF.measurable
  have hm0 : ∀ y, 0 ≤ m y := fun y => le_min (hC.nonneg y) (hF.nonneg y)
  have hmC : ∀ y, m y ≤ C y := fun y => min_le_left _ _
  have hmFle : ∀ y, m y ≤ F y := fun y => min_le_right _ _
  have hΔi : Integrable Δ := (hCi.sub hFi).abs
  have hmi : Integrable m := hFi.mono' hmm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hm0 y)]; exact hmFle y)
  have hsCZ : ∀ y, Real.sqrt (C y) ≤ Real.sqrt (Z y) := fun y =>
    Real.sqrt_le_sqrt (by simp only [hZ_def]; linarith [hF.nonneg y])
  have hsFZ : ∀ y, Real.sqrt (F y) ≤ Real.sqrt (Z y) := fun y =>
    Real.sqrt_le_sqrt (by simp only [hZ_def]; linarith [hC.nonneg y])
  have hd0 : ∀ y, 0 ≤ Real.sqrt (C y) - Real.sqrt (m y) := fun y =>
    sub_nonneg.2 (Real.sqrt_le_sqrt (hmC y))
  have hdΔ : ∀ y, Real.sqrt (C y) - Real.sqrt (m y) ≤ Real.sqrt (Δ y) := fun y =>
    sqrt_sub_sqrt_min_le (hC.nonneg y) (hF.nonneg y)
  have hdC : ∀ y, Real.sqrt (C y) - Real.sqrt (m y) ≤ Real.sqrt (C y) := fun y => by
    linarith [Real.sqrt_nonneg (m y)]
  have hfm : AEStronglyMeasurable (f : Plane → ℝ) volume := Lp.aestronglyMeasurable f
  -- the square roots in `L²`
  have hCL := memLp_sqrt_of_integrable hC.measurable.aestronglyMeasurable hC.nonneg hCi
  have hmL := memLp_sqrt_of_integrable hmm.aestronglyMeasurable hm0 hmi
  have hFL := memLp_sqrt_of_integrable hF.measurable.aestronglyMeasurable hF.nonneg hFi
  have hΔL := memLp_sqrt_of_integrable hΔ.measurable.aestronglyMeasurable hΔ.nonneg hΔi
  have hfL : MemLp (f : Plane → ℝ) 2 volume := Lp.memLp f
  -- `∫ √C f = 0`
  have hCf : ∫ x, Real.sqrt (C x) * f x = 0 := by
    have h := mem_neutral_iff.1 hf
    rw [LTSmallExp.Sources.inner_eq_integral_mul] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg hCi] with x hx
    rw [hx]
  -- `√m f = √F h₀`
  obtain ⟨h₀, hh₀, hh₀n⟩ := exists_src (φ := fun x => Real.sqrt (m x) * f x) hF.measurable
    (hmm.sqrt.aestronglyMeasurable.mul hfm) f zero_le_one (Eventually.of_forall fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmFle x)) (abs_nonneg _))
  rw [one_mul] at hh₀n
  set sF := sqrtL2 F with hsF_def
  have hsF : (sF : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (F x) :=
    sqrtL2_ae_eq hF.measurable.aestronglyMeasurable hF.nonneg hFi
  have hsFn : ‖sF‖ ^ 2 = mass F := norm_sqrtL2_sq hF.measurable.aestronglyMeasurable hF.nonneg hFi
  set s := ⟪sF, h₀⟫_ℝ / mass F with hs_def
  have hsm : s * mass F = ∫ x, Real.sqrt (m x) * f x := by
    rw [hs_def, div_mul_cancel₀ _ hmF.ne', LTSmallExp.Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsF, hh₀] with x h1 h2
    rw [h1, h2]
  set h := h₀ - s • sF with hh_def
  have hhN : ⟪sF, h⟫_ℝ = 0 := by
    rw [hh_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hsFn,
      hs_def, div_mul_cancel₀ _ hmF.ne', sub_self]
  have hh_mem : h ∈ neutral F := mem_neutral_iff.2 hhN
  have hhn : ‖h‖ ≤ ‖f‖ := by
    have e : ‖h₀‖ ^ 2 = ‖h‖ ^ 2 + s ^ 2 * mass F := by
      have e0 : h₀ = h + s • sF := by rw [hh_def, sub_add_cancel]
      rw [e0, norm_add_sq_real, real_inner_smul_right, real_inner_comm, hhN, norm_smul,
        mul_pow, hsFn, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : ‖h‖ ^ 2 ≤ ‖h₀‖ ^ 2 := by
      rw [e]; nlinarith [sq_nonneg s, hmF]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).trans hh₀n
  have hh_fun : (h : Plane → ℝ) =ᵐ[volume] fun x => h₀ x - s * Real.sqrt (F x) := by
    filter_upwards [Lp.coeFn_sub h₀ (s • sF), Lp.coeFn_smul s sF, hsF] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
  -- the neutral remainder
  set χ : Plane → ℝ := fun x => (Real.sqrt (C x) - Real.sqrt (m x)) * f x + s * F x with hχ_def
  have hdecomp : (fun x => Real.sqrt (C x) * f x) =ᵐ[volume]
      (fun x => Real.sqrt (F x) * h x) + χ := by
    filter_upwards [hh_fun, hh₀] with x h1 h2
    simp only [Pi.add_apply, hχ_def, h1]
    have e2 : Real.sqrt (F x) * h₀ x = Real.sqrt (m x) * f x := h2.symm
    have e3 : Real.sqrt (F x) * Real.sqrt (F x) = F x := Real.mul_self_sqrt (hF.nonneg x)
    linear_combination -e2 + s * e3
  have hdL : MemLp (fun x => Real.sqrt (C x) - Real.sqrt (m x)) 2 volume := hCL.sub hmL
  have hχi : Integrable χ :=
    (integrable_mul_of_memLp hdL hfL).add (hFi.const_mul s)
  have hχ0 : ∫ x, χ x = 0 := by
    have hI1 : Integrable fun x => Real.sqrt (C x) * f x := integrable_mul_of_memLp hCL hfL
    have hI2 : Integrable fun x => Real.sqrt (m x) * f x := integrable_mul_of_memLp hmL hfL
    have e : ∀ x, χ x = (Real.sqrt (C x) * f x - Real.sqrt (m x) * f x) + s * F x := fun x => by
      simp only [hχ_def]; ring
    have hI12 : Integrable (fun x => Real.sqrt (C x) * f x - Real.sqrt (m x) * f x) :=
      hI1.sub hI2
    simp_rw [e]
    rw [integral_add hI12 (hFi.const_mul s), integral_sub hI1 hI2,
      integral_const_mul, hCf, ← hsm]
    simp only [mass]
    ring
  have hχs : ∀ y, χ y ≠ 0 → dist y x₀ < ρ := by
    intro y hy
    by_cases hFy : F y = 0
    · have hmy : m y = 0 := by simp only [hm_def, hFy]; exact min_eq_right (hC.nonneg y)
      have hCy : C y ≠ 0 := by
        intro hCy
        apply hy
        simp only [hχ_def, hCy, hmy, hFy, Real.sqrt_zero, sub_zero, zero_mul, mul_zero, add_zero]
      exact hCs y hCy
    · exact hFs y hFy
  -- representations in `√Z L²`
  obtain ⟨u, hu, -⟩ := exists_src (φ := fun x => Real.sqrt (C x) * f x) hZ.measurable
    (hC.measurable.sqrt.aestronglyMeasurable.mul hfm) f zero_le_one (Eventually.of_forall fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hsCZ x) (abs_nonneg _))
  obtain ⟨h', hh', -⟩ := exists_src (φ := fun x => Real.sqrt (F x) * h x) hZ.measurable
    (hF.measurable.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)) h zero_le_one
    (Eventually.of_forall fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hsFZ x) (abs_nonneg _))
  have hχZ : χ =ᵐ[volume] fun x => Real.sqrt (Z x) * (u - h' : L2) x := by
    have h1 := src_sub hu hh'
    filter_upwards [h1, hdecomp] with x hx1 hx2
    rw [← hx1]
    simp only [Pi.add_apply] at hx2
    simp only [Pi.sub_apply, hx2]
    ring
  -- the form of `√F h`
  have hQ1 : gform k (fun x => Real.sqrt (F x) * h x) ≤ neutralNorm F k * ‖f‖ ^ 2 := by
    rw [gform_eq_inner hγ hF hk (u := h) (Eventually.of_forall fun _ => rfl)]
    have hPh : neutralProj F h = h := Submodule.starProjection_eq_self_iff.2 hh_mem
    have e : ⟪h, bsMul F k h⟫_ℝ = ⟪h, (neutralProj F ∘L bsMul F k ∘L neutralProj F) h⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply, hPh]
      have h2 : ⟪neutralProj F h, bsMul F k h⟫_ℝ = ⟪h, neutralProj F (bsMul F k h)⟫_ℝ :=
        Submodule.inner_starProjection_left_eq_right (neutral F) h (bsMul F k h)
      rw [← h2, hPh]
    rw [e]
    calc ⟪h, (neutralProj F ∘L bsMul F k ∘L neutralProj F) h⟫_ℝ
        ≤ ‖h‖ * ‖(neutralProj F ∘L bsMul F k ∘L neutralProj F) h‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * (neutralNorm F k * ‖h‖) := by
          gcongr
          exact (neutralProj F ∘L bsMul F k ∘L neutralProj F).le_opNorm h
      _ = neutralNorm F k * ‖h‖ ^ 2 := by ring
      _ ≤ neutralNorm F k * ‖f‖ ^ 2 := by
          gcongr
          exact neutralNorm_nonneg F k
  -- the form of `χ`
  set ψ₁ : Plane → ℝ := fun x => (Real.sqrt (C x) - Real.sqrt (m x)) * |f x| with hψ₁_def
  set ψ₂ : Plane → ℝ := fun x => |s| * F x with hψ₂_def
  obtain ⟨v₁, hv₁, -⟩ := exists_src (φ := ψ₁) hZ.measurable
    ((hC.measurable.sqrt.sub hmm.sqrt).aestronglyMeasurable.mul hfm.norm) f zero_le_one
    (Eventually.of_forall fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (hd0 x), abs_abs]
      exact mul_le_mul_of_nonneg_right ((hdC x).trans (hsCZ x)) (abs_nonneg _))
  obtain ⟨v₂, hv₂, -⟩ := exists_src (φ := ψ₂) hZ.measurable
    (hF.measurable.aestronglyMeasurable.const_mul |s|) sF (abs_nonneg s) (by
      filter_upwards [hsF] with x hx
      rw [hx, abs_mul, abs_abs, abs_of_nonneg (hF.nonneg x), abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
      calc F x = Real.sqrt (F x) * Real.sqrt (F x) := (Real.mul_self_sqrt (hF.nonneg x)).symm
        _ ≤ Real.sqrt (Z x) * Real.sqrt (F x) :=
          mul_le_mul_of_nonneg_right (hsFZ x) (Real.sqrt_nonneg _))
  have hχabs : (fun y => |χ y|) =ᵐ[volume] fun x => Real.sqrt (Z x) * (absL2 (u - h')) x := by
    filter_upwards [hχZ, absL2_ae (u - h')] with x h1 h2
    rw [h1, h2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hQχ₀ : gform k₀ (fun y => |χ y|) ≤ gform k₀ (ψ₁ + ψ₂) := by
    refine gform_mono hγ hZ hk₀ hχabs (src_add hv₁ hv₂) (Eventually.of_forall fun x => ?_)
    rw [abs_abs]
    simp only [Pi.add_apply, hψ₁_def, hψ₂_def, hχ_def]
    calc |(Real.sqrt (C x) - Real.sqrt (m x)) * f x + s * F x|
        ≤ |(Real.sqrt (C x) - Real.sqrt (m x)) * f x| + |s * F x| := abs_add_le _ _
      _ = (Real.sqrt (C x) - Real.sqrt (m x)) * |f x| + |s| * F x := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd0 x), abs_of_nonneg (hF.nonneg x)]
  -- `ψ₁` is a source of `Δ`, `ψ₂` one of `F`
  obtain ⟨w₁, hw₁, hw₁n⟩ := exists_src (φ := ψ₁) hΔ.measurable
    ((hC.measurable.sqrt.sub hmm.sqrt).aestronglyMeasurable.mul hfm.norm) f zero_le_one
    (Eventually.of_forall fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (hd0 x), abs_abs]
      exact mul_le_mul_of_nonneg_right (hdΔ x) (abs_nonneg _))
  rw [one_mul] at hw₁n
  have hψ₁Q : gform k₀ ψ₁ ≤ ‖bsMul Δ k₀‖ * ‖f‖ ^ 2 := by
    refine (gform_le_norm hγ hΔ hk₀ hw₁).trans ?_
    gcongr
  have hψ₂F : ψ₂ =ᵐ[volume] fun x => Real.sqrt (F x) * ((|s| • sF : L2) x) := by
    filter_upwards [Lp.coeFn_smul |s| sF, hsF] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, hψ₂_def]
    simp only
    rw [mul_left_comm, Real.mul_self_sqrt (hF.nonneg x)]
  have hψ₂Q : gform k₀ ψ₂ ≤ ‖bsMul F k₀‖ * (s ^ 2 * mass F) := by
    refine (gform_le_norm hγ hF hk₀ hψ₂F).trans (le_of_eq ?_)
    rw [norm_smul, mul_pow, hsFn, Real.norm_eq_abs, abs_abs, sq_abs]
  -- `|s| ∫F ≤ (∫Δ)^{1/2} ‖f‖`
  have hs_le : |s| * mass F ≤ Real.sqrt (mass Δ) * ‖f‖ := by
    have hI1 : Integrable fun x => Real.sqrt (C x) * f x := integrable_mul_of_memLp hCL hfL
    have hI2 : Integrable fun x => Real.sqrt (m x) * f x := integrable_mul_of_memLp hmL hfL
    have e : s * mass F = -∫ x, (Real.sqrt (C x) - Real.sqrt (m x)) * f x := by
      have e1 : (fun x => (Real.sqrt (C x) - Real.sqrt (m x)) * f x) =
          fun x => Real.sqrt (C x) * f x - Real.sqrt (m x) * f x := by funext x; ring
      rw [e1, integral_sub hI1 hI2, hCf, hsm]
      ring
    have hsΔ := sqrtL2_ae_eq hΔ.measurable.aestronglyMeasurable hΔ.nonneg hΔi
    have hnΔ := norm_sqrtL2_sq hΔ.measurable.aestronglyMeasurable hΔ.nonneg hΔi
    have hin : ⟪sqrtL2 Δ, absL2 f⟫_ℝ = ∫ x, Real.sqrt (Δ x) * |f x| := by
      rw [LTSmallExp.Sources.inner_eq_integral_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsΔ, absL2_ae f] with x h1 h2
      rw [h1, h2]
    have hΔf : Integrable fun x => Real.sqrt (Δ x) * |f x| :=
      integrable_mul_of_memLp hΔL hfL.abs
    calc |s| * mass F = |s * mass F| := by rw [abs_mul, abs_of_pos hmF]
      _ = |∫ x, (Real.sqrt (C x) - Real.sqrt (m x)) * f x| := by rw [e, abs_neg]
      _ ≤ ∫ x, |(Real.sqrt (C x) - Real.sqrt (m x)) * f x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, Real.sqrt (Δ x) * |f x| := by
          refine integral_mono (integrable_mul_of_memLp hdL hfL).abs hΔf fun x => ?_
          rw [abs_mul, abs_of_nonneg (hd0 x)]
          exact mul_le_mul_of_nonneg_right (hdΔ x) (abs_nonneg _)
      _ = ⟪sqrtL2 Δ, absL2 f⟫_ℝ := hin.symm
      _ ≤ ‖sqrtL2 Δ‖ * ‖absL2 f‖ := real_inner_le_norm _ _
      _ = Real.sqrt (mass Δ) * ‖f‖ := by
          rw [norm_absL2, ← hnΔ, Real.sqrt_sq (norm_nonneg _)]
  have hψ₂Q' : gform k₀ ψ₂ ≤ ‖bsMul F k₀‖ * mass Δ / mass F * ‖f‖ ^ 2 := by
    refine hψ₂Q.trans ?_
    have h1 : s ^ 2 * mass F = (|s| * mass F) ^ 2 / mass F := by
      rw [mul_pow, sq_abs]; field_simp
    have h2 : (|s| * mass F) ^ 2 ≤ mass Δ * ‖f‖ ^ 2 := by
      calc (|s| * mass F) ^ 2 ≤ (Real.sqrt (mass Δ) * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) hmF.le) hs_le 2
        _ = mass Δ * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (mass_nonneg hΔ.nonneg)]
    rw [h1]
    calc ‖bsMul F k₀‖ * ((|s| * mass F) ^ 2 / mass F)
        ≤ ‖bsMul F k₀‖ * (mass Δ * ‖f‖ ^ 2 / mass F) := by gcongr
      _ = ‖bsMul F k₀‖ * mass Δ / mass F * ‖f‖ ^ 2 := by ring
  have hψ₁0 : 0 ≤ gform k₀ ψ₁ := gform_nonneg hγ hΔ hk₀ hw₁
  have hψ₂0 : 0 ≤ gform k₀ ψ₂ := gform_nonneg hγ hF hk₀ hψ₂F
  have hQχ₁ : gform k₀ (fun y => |χ y|) ≤
      2 * (‖bsMul Δ k₀‖ + ‖bsMul F k₀‖ * mass Δ / mass F) * ‖f‖ ^ 2 := by
    refine hQχ₀.trans ((gform_add_le hγ hZ hk₀ hv₁ hv₂).trans ?_)
    have hsq : (Real.sqrt (gform k₀ ψ₁) + Real.sqrt (gform k₀ ψ₂)) ^ 2 ≤
        2 * (gform k₀ ψ₁ + gform k₀ ψ₂) := by
      have e1 := Real.sq_sqrt hψ₁0
      have e2 := Real.sq_sqrt hψ₂0
      nlinarith [sq_nonneg (Real.sqrt (gform k₀ ψ₁) - Real.sqrt (gform k₀ ψ₂))]
    refine hsq.trans ?_
    nlinarith [hψ₁Q, hψ₂Q']
  have hQχ : gform k χ ≤ pert C F k₀ * ‖f‖ ^ 2 := by
    refine (gform_le_of_neutral hγ hZ hχZ hχi hχ0 hρ hχs hk).trans ?_
    have e : pert C F k₀ = (besselP 1)⁻¹ * (2 * (‖bsMul Δ k₀‖ + ‖bsMul F k₀‖ * mass Δ / mass F)) := by
      simp only [pert, mass, hΔ_def]
      ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQχ₁ (inv_nonneg.2 hP1.le)
  -- assemble
  have hQ1' := gform_nonneg hγ hF hk (u := h) (φ := fun x => Real.sqrt (F x) * h x)
    (Eventually.of_forall fun _ => rfl)
  have hQχ' := gform_nonneg hγ hZ hk hχZ
  rw [← gform_eq_inner hγ hC hk (u := f) (φ := fun x => Real.sqrt (C x) * f x)
    (Eventually.of_forall fun _ => rfl), gform_congr hdecomp k]
  refine (gform_add_le hγ hZ hk hh' hχZ).trans ?_
  have hN0 := neutralNorm_nonneg F k
  have hE0 := pert_nonneg C F k₀ hF.nonneg
  have hr1 : Real.sqrt (gform k (fun x => Real.sqrt (F x) * h x)) ≤
      Real.sqrt (neutralNorm F k) * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hN0]
    exact Real.sqrt_le_sqrt hQ1
  have hr2 : Real.sqrt (gform k χ) ≤ Real.sqrt (pert C F k₀) * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hE0]
    exact Real.sqrt_le_sqrt hQχ
  calc (Real.sqrt (gform k (fun x => Real.sqrt (F x) * h x)) + Real.sqrt (gform k χ)) ^ 2
      ≤ (Real.sqrt (neutralNorm F k) * ‖f‖ + Real.sqrt (pert C F k₀) * ‖f‖) ^ 2 := by
        gcongr
    _ = (Real.sqrt (neutralNorm F k) + Real.sqrt (pert C F k₀)) ^ 2 * ‖f‖ ^ 2 := by ring

/-- Perturbation of neutral norms: `‖P B_C(k) P‖ ≤ (‖P B_F(k) P‖^{1/2} + E^{1/2})²`. -/
theorem neutralNorm_le_of_close (hγ : 0 < γ) {C F : Plane → ℝ} (hC : IsPot γ C)
    (hF : IsPot γ F) (hCi : Integrable C) (hFi : Integrable F) (hmF : 0 < mass F) {x₀ : Plane}
    {ρ : ℝ} (hρ : 0 < ρ) (hCs : ∀ y, C y ≠ 0 → dist y x₀ < ρ)
    (hFs : ∀ y, F y ≠ 0 → dist y x₀ < ρ) {k : ℝ} (hk : 0 < k) :
    neutralNorm C k ≤
      (Real.sqrt (neutralNorm F k) + Real.sqrt (pert C F (1 / (2 * ρ)))) ^ 2 := by
  have hpos : (neutralProj C ∘L bsMul C k ∘L neutralProj C).IsPositive :=
    (LTFixedRank.Cells.bsMul_isPositive' hγ hC.measurable hC.nonneg hC.memLp hk).conj_starProjection
      (neutral C)
  refine LTFixedRank.DropLemma.norm_le_of_inner_le hpos (sq_nonneg _) fun x => ?_
  have hPx : neutralProj C x ∈ neutral C := Submodule.starProjection_apply_mem _ x
  have e : ⟪x, (neutralProj C ∘L bsMul C k ∘L neutralProj C) x⟫_ℝ =
      ⟪neutralProj C x, bsMul C k (neutralProj C x)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply]
    exact (Submodule.inner_starProjection_left_eq_right (neutral C) x
      (bsMul C k (neutralProj C x))).symm
  rw [e]
  refine (inner_bsMul_le_of_close hγ hC hF hCi hFi hmF hρ hCs hFs hk hPx).trans ?_
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (norm_neutralProj_le C))

end LTSmallExp.Selection.Stability
