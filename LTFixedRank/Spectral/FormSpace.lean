import LTFixedRank.Spectral.CompactMinMax

/-!
# A normed space re-equipped with a coercive inner product

For a bounded symmetric bilinear form `A` on a real normed space `E` with `A x x ≥ c ‖x‖²`
(`c > 0`), `FormSpace A` is a type synonym of `E` whose inner product is `A`. Its topology is
the topology of `E` (definitionally), so compactness and continuity transfer along the identity
`FormSpace.equiv A : FormSpace A ≃L[ℝ] E`; it is complete when `E` is.

`FormSpace.rep A b` is the Riesz representative of a bounded bilinear form `b` on `E` for the
inner product `A`: `⟪rep A b x, y⟫ = b x y`. With it, max–min values of `b` relative to `A`
are the eigenvalues `eig (rep A b) j` of `CompactMinMax`.
-/

open scoped RealInnerProductSpace
open Filter Topology

noncomputable section

namespace LTFixedRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded symmetric coercive bilinear form. -/
structure CoerciveForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : E →L[ℝ] E →L[ℝ] ℝ
  symm : ∀ x y, form x y = form y x
  coercive : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ form x x

/-- `E` with the inner product `A`. -/
def FormSpace (_A : CoerciveForm E) : Type _ := E

namespace FormSpace

variable (A : CoerciveForm E)

instance : AddCommGroup (FormSpace A) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (FormSpace A) := inferInstanceAs (Module ℝ E)
instance : TopologicalSpace (FormSpace A) := inferInstanceAs (TopologicalSpace E)
instance : IsTopologicalAddGroup (FormSpace A) := inferInstanceAs (IsTopologicalAddGroup E)
instance : ContinuousConstSMul ℝ (FormSpace A) := inferInstanceAs (ContinuousConstSMul ℝ E)

/-- The identity, as a linear equivalence. -/
def linearEquiv : FormSpace A ≃ₗ[ℝ] E := LinearEquiv.refl ℝ E

/-- The inner product core given by `A`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (FormSpace A) where
  inner x y := A.form (linearEquiv A x) (linearEquiv A y)
  conj_inner_symm x y := by simp [A.symm]
  re_inner_nonneg x := by
    obtain ⟨c, hc, h⟩ := A.coercive
    have := h (linearEquiv A x)
    simp only [RCLike.re_to_real]
    nlinarith [sq_nonneg ‖linearEquiv A x‖]
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := by
    obtain ⟨c, hc, h⟩ := A.coercive
    have h1 := h (linearEquiv A x)
    have h2 : A.form (linearEquiv A x) (linearEquiv A x) = 0 := hx
    have : ‖linearEquiv A x‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact (linearEquiv A).injective (by simpa using this)

theorem continuousAt_inner :
    ContinuousAt (fun v : FormSpace A => (core A).inner v v) 0 := by
  have : Continuous fun v : E => A.form v v := A.form.continuous₂.comp
    (continuous_id.prodMk continuous_id)
  exact this.continuousAt

theorem isVonNBounded_ball :
    Bornology.IsVonNBounded ℝ {v : FormSpace A | RCLike.re ((core A).inner v v) < 1} := by
  obtain ⟨c, hc, h⟩ := A.coercive
  have hb := NormedSpace.isVonNBounded_ball ℝ E (1 / Real.sqrt c + 1)
  refine hb.subset fun (v : E) hv => ?_
  have hv' : A.form v v < 1 := hv
  have h1 := h v
  show v ∈ Metric.ball (0 : E) _
  rw [Metric.mem_ball, dist_zero_right]
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have : ‖v‖ * Real.sqrt c < 1 := by
    have h2 : (‖v‖ * Real.sqrt c) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt hc.le]; nlinarith
    nlinarith [mul_nonneg (norm_nonneg v) hs.le]
  have : ‖v‖ < 1 / Real.sqrt c := by rw [lt_div_iff₀ hs]; exact this
  linarith

instance : NormedAddCommGroup (FormSpace A) :=
  (core A).toNormedAddCommGroupOfTopology (continuousAt_inner A) (isVonNBounded_ball A)

instance : InnerProductSpace ℝ (FormSpace A) :=
  InnerProductSpace.ofCoreOfTopology (core A) (continuousAt_inner A) (isVonNBounded_ball A)

/-- The identity `FormSpace A ≃L[ℝ] E` (the two topologies agree). -/
def equiv : FormSpace A ≃L[ℝ] E where
  toLinearEquiv := linearEquiv A
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

theorem inner_def (x y : FormSpace A) : ⟪x, y⟫ = A.form (equiv A x) (equiv A y) := rfl

theorem norm_sq (x : FormSpace A) : ‖x‖ ^ 2 = A.form (equiv A x) (equiv A x) := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

theorem norm_le : ∃ K : NNReal, ∀ y : E, ‖y‖ ≤ K * ‖(equiv A).symm y‖ := by
  obtain ⟨c, hc, h⟩ := A.coercive
  refine ⟨Real.toNNReal (1 / Real.sqrt c), fun y => ?_⟩
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : c * ‖y‖ ^ 2 ≤ ‖(equiv A).symm y‖ ^ 2 := by rw [norm_sq]; exact h y
  have h2 : (Real.sqrt c * ‖y‖) ^ 2 ≤ ‖(equiv A).symm y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]; exact h1
  have h3 : Real.sqrt c * ‖y‖ ≤ ‖(equiv A).symm y‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2
  rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ hs]
  linarith

instance [CompleteSpace E] : CompleteSpace (FormSpace A) := by
  obtain ⟨K, hK⟩ := norm_le A
  have hU : IsUniformEmbedding ((equiv A).symm : E →L[ℝ] FormSpace A) :=
    ContinuousLinearMap.isUniformEmbedding_of_bound _ hK
  exact (completeSpace_congr (e := (equiv A).symm.toLinearEquiv.toEquiv) hU).1 inferInstance

theorem isCompactOperator_iff (T : FormSpace A →L[ℝ] FormSpace A) :
    IsCompactOperator T ↔
      IsCompactOperator ((equiv A : FormSpace A →L[ℝ] E) ∘L T ∘L ((equiv A).symm : E →L[ℝ] _)) :=
  Iff.rfl

/-- The Riesz representative of a bounded bilinear form `b` on `E` for the inner product `A`. -/
def rep [CompleteSpace E] (b : E →L[ℝ] E →L[ℝ] ℝ) : FormSpace A →L[ℝ] FormSpace A :=
  InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ)
    (b.bilinearComp (equiv A : FormSpace A →L[ℝ] E) (equiv A : FormSpace A →L[ℝ] E))

theorem inner_rep [CompleteSpace E] (b : E →L[ℝ] E →L[ℝ] ℝ) (x y : FormSpace A) :
    ⟪rep A b x, y⟫ = b (equiv A x) (equiv A y) :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ x y

end FormSpace

end LTFixedRank
