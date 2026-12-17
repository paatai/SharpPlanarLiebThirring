import LTFixedRank.Selection.Cells.Rescale

/-!
# Removing a piece in the additive representation

Paper, Section 2.1: "removal of the shell in the additive representation lowers the count
eigenvalues by `O((γ/b)^{1/p})`". For `Y = Y₁ + Y₂` the additive operators satisfy
`R^{1/2} Y R^{1/2} = R^{1/2} Y₁ R^{1/2} + R^{1/2} Y₂ R^{1/2}`, so by Weyl
`λ_n(B_Y(u)) ≤ λ_n(B_{Y₁}(u)) + ‖B_{Y₂}(u)‖`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Cells

variable {γ : ℝ} {Y₁ Y₂ : Plane → ℝ} {u : ℝ}

theorem formV_add (hγ : 0 < γ) (h1m : Measurable Y₁) (h1p : MemLp Y₁ (ENNReal.ofReal (1 + γ)))
    (h2m : Measurable Y₂) (h2p : MemLp Y₂ (ENNReal.ofReal (1 + γ))) (f : H1) :
    formV (fun x => Y₁ x + Y₂ x) f f = formV Y₁ f f + formV Y₂ f f := by
  have hb1 := formBounded_of_memLp hγ h1m h1p
  have hb2 := formBounded_of_memLp hγ h2m h2p
  have hb : FormBounded (fun x => Y₁ x + Y₂ x) := formBounded_of_memLp hγ (h1m.add h2m) (h1p.add h2p)
  rw [formV_apply hb, formV_apply hb1, formV_apply hb2, ← integral_add (hb1.1 f f) (hb2.1 f f)]
  congr 1; ext x; ring

/-- **Shell removal.** `λ_n(B_{Y₁+Y₂}(u)) ≤ λ_n(B_{Y₁}(u)) + ‖B_{Y₂}(u)‖`. -/
theorem eig_bsMul_add_le (hγ : 0 < γ) (h1m : Measurable Y₁) (h10 : ∀ x, 0 ≤ Y₁ x)
    (h1p : MemLp Y₁ (ENNReal.ofReal (1 + γ))) (h2m : Measurable Y₂) (h20 : ∀ x, 0 ≤ Y₂ x)
    (h2p : MemLp Y₂ (ENNReal.ofReal (1 + γ))) (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    eig (bsMul (fun x => Y₁ x + Y₂ x) u) n ≤ eig (bsMul Y₁ u) n + ‖bsMul Y₂ u‖ := by
  have hYm : Measurable fun x => Y₁ x + Y₂ x := h1m.add h2m
  have hY0 : ∀ x, 0 ≤ Y₁ x + Y₂ x := fun x => add_nonneg (h10 x) (h20 x)
  have hYp : MemLp (fun x => Y₁ x + Y₂ x) (ENNReal.ofReal (1 + γ)) := h1p.add h2p
  have hnorm0 : 0 ≤ ‖bsMul Y₂ u‖ := norm_nonneg _
  by_cases hz1 : Y₁ =ᵐ[volume] 0
  · have : (fun x => Y₁ x + Y₂ x) =ᵐ[volume] Y₂ := hz1.mono fun x hx => by simp [hx]
    rw [bsMul_congr_ae this, bsMul_eq_zero_of_ae hz1, eig_zero_op, zero_add]
    exact eig_le_norm _ _
  by_cases hz2 : Y₂ =ᵐ[volume] 0
  · have : (fun x => Y₁ x + Y₂ x) =ᵐ[volume] Y₁ := hz2.mono fun x hx => by simp [hx]
    rw [bsMul_congr_ae this]
    linarith
  have hA1 : Admissible γ Y₁ := ⟨h1m, h10, h1p, hz1⟩
  have hA2 : Admissible γ Y₂ := ⟨h2m, h20, h2p, hz2⟩
  have hA : Admissible γ (fun x => Y₁ x + Y₂ x) := ⟨hYm, hY0, hYp, fun h => hz1 (h.mono
    fun x hx => by
      have h0 : Y₁ x + Y₂ x = 0 := hx
      show Y₁ x = 0
      linarith [h10 x, h20 x])⟩
  rw [eig_bsMul_eq_formEig hγ hA hu hn, eig_bsMul_eq_formEig hγ hA1 hu hn,
    formEig_eq_eig hu.ne', formEig_eq_eig hu.ne']
  have hc := eig_bsMul_nonneg hγ h2m h20 h2p hu 1
  have hkey : ∀ f : H1u u, ⟪bsAdd (fun x => Y₁ x + Y₂ x) u f, f⟫ ≤
      ⟪bsAdd Y₁ u f, f⟫ + eig (bsMul Y₂ u) 1 * ‖f‖ ^ 2 := by
    intro f
    rw [bsAdd_spec, bsAdd_spec, formV_add hγ h1m h1p h2m h2p, add_le_add_iff_left,
      ← bsAdd_spec]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    refine inner_le_of_rayleigh_le hf ((rayleigh_le_eig_one _ hf).trans (le_of_eq ?_))
    rw [← formEig_eq_eig hu.ne', ← eig_bsMul_eq_formEig hγ hA2 hu le_rfl]
  refine (eig_le_eig_add hc hkey n).trans ?_
  have := eig_le_norm (bsMul Y₂ u) 1
  linarith

end Cells

end LTFixedRank
