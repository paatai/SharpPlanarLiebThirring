import LTSmallExp.Comparison.TraceExp.Defs

/-!
# Section 10: elementary facts shared by the trace expansion

The band rectangle is open and invariant under conjugation, and its upper half is measurable;
`ψ(z) = ⟨v(z̄), v(z)⟩` is analytic on a conjugation invariant open set on which `v` is (the inner
product is conjugate linear in its first argument); `⟨u, Aᴴu⟩ = conj ⟨u, Au⟩` and
`⟨u, (Im A) u⟩ = Im ⟨u, Au⟩`.
-/

open Matrix Complex Set

noncomputable section

namespace LTSmallExp.Comparison

/-! ### The rectangles -/

/-- The band rectangle is open. -/
theorem isOpen_bandRect (d : ℝ) : IsOpen (bandRect d) :=
  (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

/-- The band rectangle is invariant under conjugation. -/
theorem conj_mem_bandRect {d : ℝ} {z : ℂ} (hz : z ∈ bandRect d) :
    starRingEnd ℂ z ∈ bandRect d := by
  obtain ⟨h1, h2⟩ := hz
  exact ⟨by simpa using h1, by simpa using h2⟩

theorem measurableSet_upperRect (d : ℝ) : MeasurableSet (upperRect d) := by
  have h1 : Measurable fun z : ℂ => |z.re| := by fun_prop
  have h2 : Measurable fun z : ℂ => z.im := by fun_prop
  show MeasurableSet ({z : ℂ | |z.re| < 7 / 10 * d} ∩
    ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 7 / 10 * d}))
  exact (measurableSet_lt h1 measurable_const).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))

/-! ### `⟨v(z̄), v(z)⟩` -/

section InnerConj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of `z ↦ ⟨v(z̄), v(z)⟩` at `z`, from the derivatives of `v` at `z̄` and `z`. -/
theorem hasDerivAt_inner_conj {v : ℂ → E} {z : ℂ} {D₁ D₂ : E}
    (h₁ : HasDerivAt v D₁ (starRingEnd ℂ z)) (h₂ : HasDerivAt v D₂ z) :
    HasDerivAt (fun z => inner ℂ (v (starRingEnd ℂ z)) (v z))
      (inner ℂ (v (starRingEnd ℂ z)) D₂ + inner ℂ D₁ (v z)) z := by
  have hc : HasFDerivAt (fun z : ℂ => starRingEnd ℂ z) (conjCLE.toContinuousLinearMap) z :=
    conjCLE.hasFDerivAt
  have h₁' := (h₁.hasFDerivAt.restrictScalars ℝ).comp z hc
  have h₂' := h₂.hasFDerivAt.restrictScalars ℝ
  have := h₁'.inner ℂ h₂'
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ this ?_
  ext
  simp [inner_smul_left, inner_smul_right]
  ring

/-- `ψ(z) = ⟨v(z̄), v(z)⟩` is analytic on a conjugation invariant open set on which `v` is. -/
theorem differentiableOn_inner_conj {v : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, starRingEnd ℂ z ∈ U) (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z => inner ℂ (v (starRingEnd ℂ z)) (v z)) U := by
  intro z hz
  have h₂ := (hv.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h₁ := (hv.differentiableAt (hU.mem_nhds (hUc z hz))).hasDerivAt
  exact (hasDerivAt_inner_conj h₁ h₂).differentiableAt.differentiableWithinAt

end InnerConj

/-! ### Quadratic forms of matrices -/

section Quadratic

variable {N : ℕ}

/-- `⟨u, Aᴴu⟩ = conj ⟨u, Au⟩`. -/
theorem star_dotProduct_conjTranspose_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ (Aᴴ *ᵥ u) = starRingEnd ℂ (star u ⬝ᵥ (A *ᵥ u)) := by
  rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rfl

/-- `⟨u, (Im A) u⟩ = Im ⟨u, Au⟩`. -/
theorem star_dotProduct_imPart_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ (imPart A *ᵥ u) = ((star u ⬝ᵥ (A *ᵥ u)).im : ℂ) := by
  unfold imPart
  rw [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
    star_dotProduct_conjTranspose_mulVec, sub_conj, smul_eq_mul]
  push_cast
  field_simp

end Quadratic

end LTSmallExp.Comparison
