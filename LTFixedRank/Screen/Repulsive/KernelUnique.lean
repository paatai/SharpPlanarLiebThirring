import LTFixedRank.Analysis.Kernels

/-!
# A bounded kernel is determined a.e. by its operator

`ae_eq_of_kernelOp_eq`: if two bounded kernels define the same operator on `L²(μ)`, they agree
`μ × μ`-a.e. The integrals over rectangles of finite measure agree (pairing with indicators),
hence over all measurable subsets of `s × s` for each set `s` of finite measure (π–λ), and the
squares `s_N × s_N` of the spanning sets cover `α × α`.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank
namespace Repulsive

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {k k' : α → α → ℝ}

theorem integral_rect_eq_inner (hk : IsBoundedKernel μ k) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) :
    ∫ z in A ×ˢ B, Function.uncurry k z ∂(μ.prod μ) =
      ⟪indicatorConstLp 2 hA hμA (1 : ℝ), kernelOp μ k (indicatorConstLp 2 hB hμB (1 : ℝ))⟫_ℝ := by
  set fA := indicatorConstLp 2 hA hμA (1 : ℝ)
  set fB := indicatorConstLp 2 hB hμB (1 : ℝ)
  have hF := integrable_kernel_prod hk fA fB
  rw [inner_kernelOp hk, ← integral_indicator (hA.prod hB)]
  calc ∫ z, (A ×ˢ B).indicator (Function.uncurry k) z ∂(μ.prod μ)
      = ∫ z, fA z.1 * (k z.1 z.2 * fB z.2) ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        have h1 : (fun z : α × α => fA z.1) =ᵐ[μ.prod μ]
            fun z => A.indicator (fun _ => (1 : ℝ)) z.1 :=
          Measure.quasiMeasurePreserving_fst.ae_eq_comp (indicatorConstLp_coeFn (p := 2))
        have h2 : (fun z : α × α => fB z.2) =ᵐ[μ.prod μ]
            fun z => B.indicator (fun _ => (1 : ℝ)) z.2 :=
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (indicatorConstLp_coeFn (p := 2))
        filter_upwards [h1, h2] with z hz1 hz2
        rw [hz1, hz2]
        by_cases ha : z.1 ∈ A <;> by_cases hb : z.2 ∈ B <;>
          simp [ha, hb, Set.indicator, Set.mem_prod, Function.uncurry]
    _ = ∫ x, ∫ y, fA x * (k x y * fB y) ∂μ ∂μ := integral_prod _ hF
    _ = ∫ x, fA x * ∫ y, k x y * fB y ∂μ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => integral_const_mul _ _)

theorem integrableOn_square (hk : IsBoundedKernel μ k) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : IntegrableOn (Function.uncurry k) (s ×ˢ s) (μ.prod μ) := by
  set f := indicatorConstLp 2 hs hμs (1 : ℝ)
  have hF := integrable_kernel_prod hk f f
  rw [← integrable_indicator_iff (hs.prod hs)]
  refine hF.congr ?_
  have h1 : (fun z : α × α => f z.1) =ᵐ[μ.prod μ] fun z => s.indicator (fun _ => (1 : ℝ)) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (indicatorConstLp_coeFn (p := 2))
  have h2 : (fun z : α × α => f z.2) =ᵐ[μ.prod μ] fun z => s.indicator (fun _ => (1 : ℝ)) z.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (indicatorConstLp_coeFn (p := 2))
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  by_cases ha : z.1 ∈ s <;> by_cases hb : z.2 ∈ s <;>
    simp [ha, hb, Set.indicator, Set.mem_prod, Function.uncurry]

/-- Two bounded kernels with the same operator agree a.e. on `α × α`. -/
theorem ae_eq_of_kernelOp_eq (hk : IsBoundedKernel μ k) (hk' : IsBoundedKernel μ k')
    (h : kernelOp μ k = kernelOp μ k') :
    Function.uncurry k =ᵐ[μ.prod μ] Function.uncurry k' := by
  have hrect : ∀ A B : Set α, MeasurableSet A → MeasurableSet B → μ A ≠ ∞ → μ B ≠ ∞ →
      ∫ z in A ×ˢ B, Function.uncurry k z ∂(μ.prod μ) =
        ∫ z in A ×ˢ B, Function.uncurry k' z ∂(μ.prod μ) := by
    intro A B hA hB hμA hμB
    rw [integral_rect_eq_inner hk hA hB hμA hμB, integral_rect_eq_inner hk' hA hB hμA hμB, h]
  have hsq : ∀ N, ∀ᵐ z ∂(μ.prod μ), z ∈ spanningSets μ N ×ˢ spanningSets μ N →
      Function.uncurry k z = Function.uncurry k' z := by
    intro N
    set s := spanningSets μ N
    have hs : MeasurableSet s := measurableSet_spanningSets μ N
    have hμs : μ s ≠ ∞ := (measure_spanningSets_lt_top μ N).ne
    set ν := (μ.prod μ).restrict (s ×ˢ s)
    have hd : Integrable (fun z => Function.uncurry k z - Function.uncurry k' z) ν := (integrableOn_square hk hs hμs).sub (integrableOn_square hk' hs hμs)
    have hzero : ∀ E, MeasurableSet E → ∫ z in E, (Function.uncurry k z - Function.uncurry k' z) ∂ν = 0 := by
      intro E hE
      induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
        isPiSystem_prod with
      | empty => simp
      | basic t ht =>
        obtain ⟨A, hA, B, hB, rfl⟩ := ht
        rw [Measure.restrict_restrict (hA.prod hB), Set.prod_inter_prod, integral_sub
          ((integrableOn_square hk hs hμs).mono_set (Set.prod_mono inter_subset_right
            inter_subset_right)) ((integrableOn_square hk' hs hμs).mono_set (Set.prod_mono
              inter_subset_right inter_subset_right)), sub_eq_zero]
        exact hrect _ _ (hA.inter hs) (hB.inter hs)
          (ne_top_of_le_ne_top hμs (measure_mono inter_subset_right))
          (ne_top_of_le_ne_top hμs (measure_mono inter_subset_right))
      | compl t htm iht =>
        have huniv : ∫ z, (Function.uncurry k z - Function.uncurry k' z) ∂ν = 0 := by
          have := hrect s s hs hs hμs hμs
          rw [integral_sub (integrableOn_square hk hs hμs) (integrableOn_square hk' hs hμs),
            sub_eq_zero]
          exact this
        have := integral_add_compl htm hd
        rw [iht, zero_add, huniv] at this
        exact this
      | iUnion f hdisj hfm ihf =>
        rw [integral_iUnion hfm hdisj hd.integrableOn]
        simp [ihf]
    have := hd.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ => hzero E hE
    rw [Filter.EventuallyEq, ae_restrict_iff' (hs.prod hs)] at this
    filter_upwards [this] with z hz hzs
    exact sub_eq_zero.1 (hz hzs)
  filter_upwards [ae_all_iff.2 hsq] with z hz
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial :
    z.1 ∈ ⋃ N, spanningSets μ N)
  obtain ⟨N', hN'⟩ := Set.mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial :
    z.2 ∈ ⋃ N, spanningSets μ N)
  exact hz (max N N') ⟨monotone_spanningSets μ (le_max_left _ _) hN,
    monotone_spanningSets μ (le_max_right _ _) hN'⟩

end Repulsive
end LTFixedRank
