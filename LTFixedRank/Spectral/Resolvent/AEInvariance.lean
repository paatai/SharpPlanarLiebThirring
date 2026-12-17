import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Selection.Cells.BsMul
import LTFixedRank.Optimizer.Existence.Basic

/-!
# The resolvent objects depend only on the a.e. class of the potential

For `V =ᵐ W` (no further hypotheses): `FormBounded V ↔ FormBounded W`, `formV V = formV W`,
`kSq V j = kSq W j` (`kSq_congr_ae`), `NoEigenAt V u ↔ NoEigenAt W u`,
`resolvent V u = resolvent W u`, `resolventKernel V u = resolventKernel W u` (pointwise, since the
kernel is chosen from the resolvent alone), `sqrtWG V u = sqrtWG W u`, `bsMul V u = bsMul W u`
(`Cells.bsMul_congr_ae`), `bsInv V u = bsInv W u`, and `bsBg` in both the background and
the cell.

Typical use: an a.e. bound `T ≤ M` is turned into an everywhere bound by replacing `T` with
`min T M`, which changes none of these objects.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {V W : Plane → ℝ}

private theorem form_integrand_ae (h : V =ᵐ[volume] W) (f g : H1) :
    (fun x => V x * toL2 f x * toL2 g x) =ᵐ[volume] fun x => W x * toL2 f x * toL2 g x := by
  filter_upwards [h] with x hx
  rw [hx]

theorem formBounded_congr_ae (h : V =ᵐ[volume] W) : FormBounded V ↔ FormBounded W := by
  have key : ∀ {V W : Plane → ℝ}, V =ᵐ[volume] W → FormBounded V → FormBounded W := by
    intro V W h hV
    refine ⟨fun f g => (hV.1 f g).congr (form_integrand_ae h f g), ?_⟩
    obtain ⟨C, hC⟩ := hV.2
    refine ⟨C, fun f g => ?_⟩
    rw [← integral_congr_ae (form_integrand_ae h f g)]
    exact hC f g
  exact ⟨key h, key h.symm⟩

theorem formV_congr_ae (h : V =ᵐ[volume] W) : formV V = formV W := by
  by_cases hV : FormBounded V
  · have hW := (formBounded_congr_ae h).1 hV
    ext f g
    rw [formV_apply hV, formV_apply hW]
    exact integral_congr_ae (form_integrand_ae h f g)
  · have hW : ¬ FormBounded W := fun hW => hV ((formBounded_congr_ae h).2 hW)
    simp [formV, hV, hW]

theorem noEigenAt_congr_ae (h : V =ᵐ[volume] W) (u : ℝ) : NoEigenAt V u ↔ NoEigenAt W u := by
  simp only [NoEigenAt, kSq_congr_ae h]

theorem resolvent_congr_ae (h : V =ᵐ[volume] W) (u : ℝ) : resolvent V u = resolvent W u := by
  unfold resolvent
  rw [formV_congr_ae h]

theorem resolventKernel_congr_ae (h : V =ᵐ[volume] W) (u : ℝ) :
    resolventKernel V u = resolventKernel W u := by
  unfold resolventKernel
  rw [resolvent_congr_ae h]

/-- The a.e. form of `resolventKernel_congr_ae` on `Plane × Plane`. -/
theorem resolventKernel_ae_eq_of_ae_eq (h : V =ᵐ[volume] W) (u : ℝ) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel V u p.1 p.2 = resolventKernel W u p.1 p.2 :=
  Filter.Eventually.of_forall fun p => by rw [resolventKernel_congr_ae h]

theorem sqrtWG_congr_ae (h : V =ᵐ[volume] W) (u : ℝ) : sqrtWG V u = sqrtWG W u := by
  funext x
  have hfun : (fun z => Real.sqrt (V z) * freeKernel u (x - z)) =ᵐ[volume]
      fun z => Real.sqrt (W z) * freeKernel u (x - z) := by
    filter_upwards [h] with z hz
    rw [hz]
  unfold sqrtWG
  by_cases hV : MemLp (fun z => Real.sqrt (V z) * freeKernel u (x - z)) 2
  · have hW := (memLp_congr_ae hfun).1 hV
    rw [dite_eq_left_of_eq_true (eq_true hV), dite_eq_left_of_eq_true (eq_true hW)]
    exact (MemLp.toLp_eq_toLp_iff hV hW).2 hfun
  · have hW : ¬ MemLp (fun z => Real.sqrt (W z) * freeKernel u (x - z)) 2 :=
      fun hW => hV ((memLp_congr_ae hfun).2 hW)
    rw [dite_eq_right_of_eq_false (eq_false hV), dite_eq_right_of_eq_false (eq_false hW)]

theorem bsInv_congr_ae (h : V =ᵐ[volume] W) (u : ℝ) : bsInv V u = bsInv W u := by
  simp only [bsInv, Cells.bsMul_congr_ae h u]

theorem bsBg_congr_ae {Y Y' : Plane → ℝ} (h : V =ᵐ[volume] W) (hY : Y =ᵐ[volume] Y') (u : ℝ) :
    bsBg V Y u = bsBg W Y' u := by
  unfold bsBg
  rw [resolventKernel_congr_ae h]
  refine kernelOp_congr ?_
  have h1 : ∀ᵐ z : Plane × Plane ∂(volume.prod volume), Y z.1 = Y' z.1 :=
    (Measure.quasiMeasurePreserving_fst).ae_eq_comp hY
  have h2 : ∀ᵐ z : Plane × Plane ∂(volume.prod volume), Y z.2 = Y' z.2 :=
    (Measure.quasiMeasurePreserving_snd).ae_eq_comp hY
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Function.uncurry, hz1, hz2]

end LTFixedRank
