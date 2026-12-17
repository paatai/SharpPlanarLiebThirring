import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Screen.Joining
import LTFixedRank.Optimizer.Existence.Basic

/-!
# The screened inequality for an eigenfunction on an exterior

For an eigenfunction `e` of `-Δ - V` at `-κ²` and a split `V = V 𝟙_{Ωᶜ} + V 𝟙_Ω`, the weak
equation gives `e = Γ_κ^{W₀}(V 𝟙_Ω e)` with `W₀ = V 𝟙_{Ωᶜ}` (no eigenvalue `-κ²` of `W₀`). The
upper half of `(screenout)` on `Ω` then gives `|e| ≤ ∫_Ω G_κ(x - y) V |e|` on `Ω`.
-/

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

private theorem inner_L2_eq_sc (g v : L2) : ⟪g, v⟫_ℝ = ∫ x, g x * v x := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; ext x
  rw [real_inner_eq_re_inner, RCLike.inner_apply]; simp [mul_comm]

private theorem memLp_mul_of_bdd_sc {f W : Plane → ℝ} (hf : MemLp f 2) (hWm : Measurable W)
    {M : ℝ} (hM : ∀ᵐ x ∂volume, |W x| ≤ M) : MemLp (fun x => W x * f x) 2 := by
  refine (hf.const_mul M).of_le (hWm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hM] with x hx
  rw [norm_mul, norm_mul, Real.norm_eq_abs]
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  rw [Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem eigen_screened {γ κ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, V x ≤ M) (hVi : Integrable V) {e : H1} (hκ : 0 < κ)
    (he : IsEigenfunction V κ e) {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    (hgap : NoEigenAt (Ωᶜ.indicator V) κ)
    (hscr : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      0 ≤ resolventKernel (Ωᶜ.indicator V) κ p.1 p.2 ∧
      2 * π * resolventKernel (Ωᶜ.indicator V) κ p.1 p.2 ≤ besselK0 (κ * ‖p.1 - p.2‖)) :
    ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |toL2 e x| ≤
      ∫⁻ y in Ω, ENNReal.ofReal (freeKernel κ (x - y) * V y * |toL2 e y|) := by
  obtain ⟨hVm, hV0, hVp⟩ := hV
  set W₀ := Ωᶜ.indicator V
  set V₁ := Ω.indicator V
  set f : Plane → ℝ := (toL2 e : Plane → ℝ)
  have hW₀m : Measurable W₀ := hVm.indicator hΩ.compl
  have hV₁m : Measurable V₁ := hVm.indicator hΩ
  have hW₀0 : ∀ x, 0 ≤ W₀ x := fun x => Set.indicator_nonneg (fun y _ => hV0 y) x
  have hV₁0 : ∀ x, 0 ≤ V₁ x := fun x => Set.indicator_nonneg (fun y _ => hV0 y) x
  have hW₀le : ∀ x, W₀ x ≤ V x := fun x => Set.indicator_le_self' (fun y _ => hV0 y) x
  have hV₁le : ∀ x, V₁ x ≤ V x := fun x => Set.indicator_le_self' (fun y _ => hV0 y) x
  have hW₀p : MemLp W₀ (ENNReal.ofReal (1 + γ)) := hVp.indicator hΩ.compl.nullMeasurableSet
  have hW₀i : Integrable W₀ := hVi.indicator hΩ.compl
  have hf2 : MemLp f 2 := Lp.memLp _
  have hgm : MemLp (fun x => V₁ x * f x) 2 := memLp_mul_of_bdd_sc hf2 hV₁m
    (by filter_upwards [hM] with x hx; rw [abs_of_nonneg (hV₁0 x)]; exact (hV₁le x).trans hx)
  set g : L2 := hgm.toLp _
  have hweak : ∀ v : H1, innerU κ e v - formV W₀ e v = ⟪g, toL2 v⟫_ℝ := by
    intro v
    have h1 := he v
    rw [innerU_apply, formV_apply (formBounded_of_memLp hγ hW₀m hW₀p), inner_L2_eq_sc g (toL2 v)]
    rw [formV_apply (formBounded_of_memLp hγ hVm hVp)] at h1
    have hv2 : MemLp (toL2 v : Plane → ℝ) 2 := Lp.memLp _
    have hfv : Integrable (fun x => f x * toL2 v x) := hf2.integrable_mul hv2
    have i1 : Integrable fun x => V x * (f x * toL2 v x) :=
      hfv.bdd_mul hVm.aestronglyMeasurable
        (by filter_upwards [hM] with x hx; rwa [Real.norm_of_nonneg (hV0 x)])
    have i2 : Integrable fun x => W₀ x * (f x * toL2 v x) :=
      hfv.bdd_mul hW₀m.aestronglyMeasurable
        (by filter_upwards [hM] with x hx; rw [Real.norm_of_nonneg (hW₀0 x)]
            exact (hW₀le x).trans hx)
    have e1 : (fun x => (g : Plane → ℝ) x * toL2 v x) =ᵐ[volume]
        fun x => V₁ x * (f x * toL2 v x) := by
      filter_upwards [hgm.coeFn_toLp] with x hx; rw [hx]; ring
    have hVW : (fun x => V x * f x * toL2 v x) = fun x => V x * (f x * toL2 v x) := by
      ext x; ring
    have hWW : (fun x => W₀ x * f x * toL2 v x) = fun x => W₀ x * (f x * toL2 v x) := by
      ext x; ring
    rw [hVW] at h1
    rw [hWW, integral_congr_ae e1]
    have hsplit : (fun x => V₁ x * (f x * toL2 v x)) =
        fun x => V x * (f x * toL2 v x) - W₀ x * (f x * toL2 v x) := by
      ext x
      have : V x = W₀ x + V₁ x := by
        simp only [W₀, V₁]
        rw [add_comm, Set.indicator_self_add_compl_apply]
      rw [this]; ring
    rw [hsplit, integral_sub i1 i2]
    change ⟪grad e, grad v⟫_ℝ + κ ^ 2 * ⟪(toL2 e : L2), toL2 v⟫_ℝ - _ = _
    linarith
  have hres := resolvent_eq_of_weak hγ hW₀p hW₀m hW₀0 hκ hgap hweak
  obtain ⟨hk, hkop⟩ := kernelOp_resolventKernel hγ hW₀p hW₀i hW₀m hW₀0 hκ hgap
  set Γ := resolventKernel W₀ κ
  have hrep : ∀ᵐ x ∂volume, f x = ∫ y, Γ x y * (V₁ y * f y) := by
    filter_upwards [kernelOp_ae_eq hk g] with x hx
    change (toL2 e : Plane → ℝ) x = _
    rw [hres, ← hkop, hx, kernelApply]
    refine integral_congr_ae ?_
    filter_upwards [hgm.coeFn_toLp] with y hy
    rw [hy]
  filter_upwards [hrep, Measure.ae_ae_of_ae_prod hscr] with x hx hxs hxΩ
  rw [hx]
  calc ENNReal.ofReal |∫ y, Γ x y * (V₁ y * f y)|
      = ‖∫ y, Γ x y * (V₁ y * f y)‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ y, ‖Γ x y * (V₁ y * f y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, Ω.indicator (fun y => ENNReal.ofReal (|Γ x y| * V y * |f y|)) y := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Ω
        · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal_abs]
          simp only [V₁, Set.indicator_of_mem hy, abs_mul, abs_of_nonneg (hV0 y)]
          ring_nf
        · simp [V₁, Set.indicator_of_notMem hy]
    _ = ∫⁻ y in Ω, ENNReal.ofReal (|Γ x y| * V y * |f y|) := lintegral_indicator hΩ _
    _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (freeKernel κ (x - y) * V y * |f y|) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hΩ).2 ?_)
        filter_upwards [hxs] with y hy hyΩ
        obtain ⟨h0, h1⟩ := hy hxΩ hyΩ
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg h0]
        have : Γ x y ≤ freeKernel κ (x - y) := by
          rw [freeKernel]
          have hp : 0 < 2 * π := by positivity
          rw [le_inv_mul_iff₀ hp]
          exact h1
        have := hV0 y
        gcongr

end LTFixedRank
