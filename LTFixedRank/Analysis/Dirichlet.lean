import LTFixedRank.Analysis.FormDomain
import LTFixedRank.Analysis.Dilation

/-!
# The Dirichlet form on a disc

* `testIn x₀ R`: test functions with `tsupport ⊆ B(x₀, R)`; `H10 x₀ R ≤ H1`: their closure,
  i.e. `H¹₀(B(x₀, R))`, on which the Dirichlet form is `f ↦ ‖∇f‖²`.
* `massSq_le_of_tsupport`, `poincare_H10`: the Poincaré inequality `‖f‖₂² ≤ 4R² ‖∇f‖₂²`.
* `dirichletEig x₀ R`: the first Dirichlet eigenvalue `λ_D = inf ‖∇f‖² / ‖f‖²` over
  `H¹₀(B(x₀, R))` (computed over test functions, `dirichletEig_mul_le` extends it to `H10`);
  `dirichletEig_pos`: `λ_D ≥ 1/(4R²) > 0`; `dirichletEig_translate`: it does not depend on `x₀`;
  `dirichletEig_scale`: `λ_D(R) = λ_D(1)/R²`.
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- Test functions supported in the open disc `B(x₀, R)`. -/
def testIn (x₀ : Plane) (R : ℝ) : Submodule ℝ testFunctions where
  carrier := {φ | tsupport (φ : Plane → ℝ) ⊆ ball x₀ R}
  add_mem' {φ ψ} hφ hψ := by
    refine (tsupport_add (φ : Plane → ℝ) ψ).trans ?_
    exact Set.union_subset hφ hψ
  zero_mem' := by simp
  smul_mem' c φ hφ := by
    refine (tsupport_smul_subset_right (fun _ => c) (φ : Plane → ℝ)).trans ?_
    exact hφ

theorem mem_testIn {x₀ : Plane} {R : ℝ} {φ : testFunctions} :
    φ ∈ testIn x₀ R ↔ tsupport (φ : Plane → ℝ) ⊆ ball x₀ R := Iff.rfl

/-- `H¹₀(B(x₀, R))`: the closure in `H¹` of the test functions supported in `B(x₀, R)`. -/
def H10 (x₀ : Plane) (R : ℝ) : Submodule ℝ H1 := ((testIn x₀ R).map ofTest).topologicalClosure

theorem ofTest_mem_H10 {x₀ : Plane} {R : ℝ} {φ : testFunctions} (hφ : φ ∈ testIn x₀ R) :
    ofTest φ ∈ H10 x₀ R :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hφ)

/-- A closed condition holding on the test functions of the disc holds on `H10`. -/
theorem H10_induction {x₀ : Plane} {R : ℝ} {p : H1 → Prop} (hp : IsClosed {f | p f})
    (h : ∀ φ ∈ testIn x₀ R, p (ofTest φ)) {f : H1} (hf : f ∈ H10 x₀ R) : p f := by
  have hsub : (((testIn x₀ R).map ofTest : Submodule ℝ H1) : Set H1) ⊆ {f | p f} := by
    rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ
  have := closure_minimal hsub hp
  have hf' : f ∈ closure (((testIn x₀ R).map ofTest : Submodule ℝ H1) : Set H1) := by
    rw [← Submodule.topologicalClosure_coe]; exact hf
  exact this hf'

/-! ### Poincaré inequality -/

/-- The coordinate direction `e₀`. -/
abbrev e₀ : Plane := EuclideanSpace.single 0 1

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- **Poincaré inequality** for test functions supported in `B(x₀, R)`:
`∫ φ² ≤ 4R² ∫ |∇φ|²`. -/
theorem massSq_le_of_tsupport {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) {x₀ : Plane} {R : ℝ}
    (hs : tsupport φ ⊆ ball x₀ R) : massSq φ ≤ 4 * R ^ 2 * gradSq φ := by
  set L : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2) with hL
  set g : Plane → ℝ := fun x => L (x - x₀) with hg
  have hgd : ∀ x, HasFDerivAt g (L.comp (ContinuousLinearMap.id ℝ Plane)) x := fun x =>
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  have hgc : Continuous g := by fun_prop
  have hgv : ∀ x, fderiv ℝ g x e₀ = 1 := fun x => by
    rw [(hgd x).fderiv]; simp [hL, EuclideanSpace.proj, e₀]
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by decide)
  set P : Plane → ℝ := fun x => φ x ^ 2
  have hPd : ∀ x, fderiv ℝ P x e₀ = 2 * φ x * fderiv ℝ φ x e₀ := fun x => by
    rw [((hd x).hasFDerivAt.pow 2).fderiv]; simp
  have hPc : Continuous P := hφ.1.continuous.pow 2
  have hPs : HasCompactSupport P := hφ.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hφ' : Continuous fun x => fderiv ℝ φ x e₀ :=
    (hφ.1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hPs' : HasCompactSupport fun x => fderiv ℝ P x e₀ := hPs.fderiv_apply (𝕜 := ℝ) e₀
  have hPd' : Continuous fun x => fderiv ℝ P x e₀ := by
    simp only [hPd]; exact (continuous_const.mul hφ.1.continuous).mul hφ'
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e₀)
    (f := P) (g := g)
    ((hPd'.mul hgc).integrable_of_hasCompactSupport hPs'.mul_right)
    (((hPc.mul (continuous_const : Continuous fun _ : Plane => (1 : ℝ))).congr
      (fun x => by simp [hgv])).integrable_of_hasCompactSupport hPs.mul_right)
    ((hPc.mul hgc).integrable_of_hasCompactSupport hPs.mul_right)
    (fun x _ => (hd x).pow 2) (fun x _ => (hgd x).differentiableAt)
  simp only [hgv, mul_one, hPd] at hibp
  -- `massSq φ = -∫ 2 φ ∂₀φ g`
  have hX := integral_abs_pow_mul_le hφ 0
  simp only [zero_add, pow_one, mul_one] at hX
  set X := ∫ x, |φ x| * ‖fderiv ℝ φ x‖
  have hbound : massSq φ ≤ 2 * R * X := by
    have hint1 : Integrable fun x => 2 * φ x * fderiv ℝ φ x e₀ * g x :=
      (((continuous_const.mul hφ.1.continuous).mul hφ').mul hgc).integrable_of_hasCompactSupport
        ((hφ.2.mul_left (f := fun _ => (2 : ℝ))).mul_right.mul_right)
    have hint2 : Integrable fun x => 2 * R * (|φ x| * ‖fderiv ℝ φ x‖) :=
      ((hφ.1.continuous.abs.mul (hφ.1.continuous_fderiv (by decide)).norm).integrable_of_hasCompactSupport
        (hφ.2.abs.mul_right)).const_mul _
    calc massSq φ = -∫ x, 2 * φ x * fderiv ℝ φ x e₀ * g x := hibp
      _ ≤ ∫ x, |2 * φ x * fderiv ℝ φ x e₀ * g x| :=
          (neg_le_abs _).trans abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * R * (|φ x| * ‖fderiv ℝ φ x‖) := by
          refine integral_mono hint1.abs hint2 fun x => ?_
          by_cases hx : x ∈ tsupport φ
          · have h1 : |fderiv ℝ φ x e₀| ≤ ‖fderiv ℝ φ x‖ := by
              have := (fderiv ℝ φ x).le_opNorm e₀
              rwa [norm_e₀, mul_one, Real.norm_eq_abs] at this
            have h2 : |g x| ≤ R := by
              have h3 : |g x| ≤ ‖x - x₀‖ := by
                have := PiLp.norm_apply_le (x - x₀) 0
                rw [Real.norm_eq_abs] at this
                simpa [hg, hL, EuclideanSpace.proj] using this
              have h4 : ‖x - x₀‖ < R := by rw [← dist_eq_norm]; exact hs hx
              exact h3.trans h4.le
            rw [abs_mul, abs_mul, abs_mul, abs_two]
            have := abs_nonneg (φ x)
            have := abs_nonneg (fderiv ℝ φ x e₀)
            have := abs_nonneg (g x)
            calc 2 * |φ x| * |fderiv ℝ φ x e₀| * |g x| ≤ 2 * |φ x| * ‖fderiv ℝ φ x‖ * R := by
                  gcongr
              _ = _ := by ring
          · rw [image_eq_zero_of_notMem_tsupport hx]
            simp
      _ = 2 * R * X := integral_const_mul _ _
  have hM := massSq_nonneg φ
  have hG := gradSq_nonneg φ
  have hX0 : 0 ≤ X := integral_nonneg fun x => by positivity
  rcases hM.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : massSq φ ^ 2 ≤ 4 * R ^ 2 * (massSq φ * gradSq φ) := by
      calc massSq φ ^ 2 ≤ (2 * R * X) ^ 2 := pow_le_pow_left₀ hM hbound 2
        _ = 4 * R ^ 2 * X ^ 2 := by ring
        _ ≤ 4 * R ^ 2 * (massSq φ * gradSq φ) := by gcongr; simpa [massSq] using hX
    nlinarith

/-- **Poincaré inequality on `H¹₀(B(x₀, R))`**: `‖f‖₂² ≤ 4R² ‖∇f‖₂²`. -/
theorem poincare_H10 {x₀ : Plane} {R : ℝ} {f : H1} (hf : f ∈ H10 x₀ R) :
    ‖toL2 f‖ ^ 2 ≤ 4 * R ^ 2 * ‖grad f‖ ^ 2 := by
  refine H10_induction (p := fun f => ‖toL2 f‖ ^ 2 ≤ 4 * R ^ 2 * ‖grad f‖ ^ 2)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun φ hφ => ?_) hf
  simp only [norm_toL2_ofTest_sq, norm_grad_ofTest_sq]
  exact massSq_le_of_tsupport φ.2 hφ

/-! ### The first Dirichlet eigenvalue -/

/-- Nonzero test functions supported in `B(x₀, R)`. -/
abbrev TestIn (x₀ : Plane) (R : ℝ) : Type := {φ : testFunctions // φ ∈ testIn x₀ R ∧ φ ≠ 0}

/-- The first Dirichlet eigenvalue of `B(x₀, R)`: `inf ‖∇φ‖² / ‖φ‖²`. -/
def dirichletEig (x₀ : Plane) (R : ℝ) : ℝ :=
  ⨅ φ : TestIn x₀ R, gradSq φ.1 / massSq φ.1

/-- A bump function supported in `B(x₀, R)`. -/
def discBump (x₀ : Plane) {R : ℝ} (hR : 0 < R) : ContDiffBump x₀ :=
  ⟨R / 4, R / 2, by positivity, by linarith⟩

theorem discBump_mem (x₀ : Plane) {R : ℝ} (hR : 0 < R) :
    (⇑(discBump x₀ hR) : Plane → ℝ) ∈ testFunctions :=
  ⟨(discBump x₀ hR).contDiff, (discBump x₀ hR).hasCompactSupport⟩

theorem nonempty_TestIn (x₀ : Plane) {R : ℝ} (hR : 0 < R) : Nonempty (TestIn x₀ R) := by
  refine ⟨⟨⟨_, discBump_mem x₀ hR⟩, ?_, ?_⟩⟩
  · show tsupport _ ⊆ _
    rw [ContDiffBump.tsupport_eq]
    exact closedBall_subset_ball (by simp [discBump]; linarith)
  · intro h
    have := congrArg (fun φ : testFunctions => (φ : Plane → ℝ) x₀) h
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at this
    rw [(discBump x₀ hR).one_of_mem_closedBall (by simp [discBump]; positivity)] at this
    exact one_ne_zero this

theorem bddBelow_dirichlet (x₀ : Plane) (R : ℝ) :
    BddBelow (Set.range fun φ : TestIn x₀ R => gradSq φ.1 / massSq φ.1) :=
  ⟨0, by rintro _ ⟨φ, rfl⟩; exact div_nonneg (gradSq_nonneg _) (massSq_nonneg _)⟩

theorem dirichletEig_le {x₀ : Plane} {R : ℝ} (φ : TestIn x₀ R) :
    dirichletEig x₀ R ≤ gradSq φ.1 / massSq φ.1 :=
  ciInf_le (bddBelow_dirichlet x₀ R) φ

theorem le_dirichletEig {x₀ : Plane} {R : ℝ} (hR : 0 < R) {c : ℝ}
    (h : ∀ φ : TestIn x₀ R, c ≤ gradSq φ.1 / massSq φ.1) : c ≤ dirichletEig x₀ R :=
  haveI := nonempty_TestIn x₀ hR
  le_ciInf h

theorem dirichletEig_mul_massSq_le {x₀ : Plane} {R : ℝ} {φ : testFunctions}
    (hφ : φ ∈ testIn x₀ R) : dirichletEig x₀ R * massSq φ ≤ gradSq φ := by
  by_cases h0 : φ = 0
  · subst h0; simp [massSq, gradSq]
  have hpos := massSq_pos_of_mem φ.2 (fun h => h0 (Subtype.ext h))
  have := dirichletEig_le ⟨φ, hφ, h0⟩
  rwa [le_div_iff₀ hpos] at this

/-- `λ_D ‖f‖² ≤ ‖∇f‖²` on `H¹₀(B(x₀, R))`. -/
theorem dirichletEig_mul_le {x₀ : Plane} {R : ℝ} {f : H1} (hf : f ∈ H10 x₀ R) :
    dirichletEig x₀ R * ‖toL2 f‖ ^ 2 ≤ ‖grad f‖ ^ 2 := by
  refine H10_induction (p := fun f => dirichletEig x₀ R * ‖toL2 f‖ ^ 2 ≤ ‖grad f‖ ^ 2)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun φ hφ => ?_) hf
  simp only [norm_toL2_ofTest_sq, norm_grad_ofTest_sq]
  exact dirichletEig_mul_massSq_le hφ

/-- `λ_D(R) ≥ 1/(4R²)`. -/
theorem dirichletEig_ge {x₀ : Plane} {R : ℝ} (hR : 0 < R) :
    1 / (4 * R ^ 2) ≤ dirichletEig x₀ R := by
  refine le_dirichletEig hR fun φ => ?_
  have hpos := massSq_pos_of_mem φ.1.2 (fun h => φ.2.2 (Subtype.ext h))
  have hP := massSq_le_of_tsupport φ.1.2 φ.2.1
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith

theorem dirichletEig_pos {x₀ : Plane} {R : ℝ} (hR : 0 < R) : 0 < dirichletEig x₀ R :=
  lt_of_lt_of_le (by positivity) (dirichletEig_ge hR)

/-! ### Translation and scaling -/

theorem comp_add_mem {a : Plane} {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) :
    (fun x => φ (x + a)) ∈ testFunctions :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight a)⟩

theorem massSq_comp_add (a : Plane) (φ : Plane → ℝ) : massSq (fun x => φ (x + a)) = massSq φ :=
  integral_add_right_eq_self (fun x => φ x ^ 2) a

theorem gradSq_comp_add (a : Plane) (φ : Plane → ℝ) : gradSq (fun x => φ (x + a)) = gradSq φ := by
  simp only [gradSq, fderiv_comp_add_right]
  exact integral_add_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) a

theorem tsupport_comp_add_subset {a : Plane} {φ : Plane → ℝ} {x₀ : Plane} {R : ℝ}
    (hs : tsupport φ ⊆ ball x₀ R) : tsupport (fun x => φ (x + a)) ⊆ ball (x₀ - a) R := by
  have : tsupport (fun x => φ (x + a)) = (fun x => x + a) ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ (Homeomorph.addRight a)
  rw [this]
  intro x hx
  have := hs hx
  rw [mem_ball, dist_eq_norm] at this ⊢
  have e : x - (x₀ - a) = x + a - x₀ := by abel
  rw [e]; exact this

theorem dirichletEig_translate_le (x₀ a : Plane) {R : ℝ} (hR : 0 < R) :
    dirichletEig (x₀ - a) R ≤ dirichletEig x₀ R := by
  refine le_dirichletEig hR fun φ => ?_
  have hmem := comp_add_mem (a := a) φ.1.2
  have hne : (⟨_, hmem⟩ : testFunctions) ≠ 0 := by
    intro h
    apply φ.2.2
    ext x
    have := congrFun (congrArg Subtype.val h) (x - a)
    simpa using this
  have := dirichletEig_le (x₀ := x₀ - a) (R := R)
    ⟨⟨_, hmem⟩, tsupport_comp_add_subset φ.2.1, hne⟩
  simpa [massSq_comp_add, gradSq_comp_add] using this

/-- `λ_D(B(x₀, R))` does not depend on the centre. -/
theorem dirichletEig_translate (x₀ : Plane) {R : ℝ} (hR : 0 < R) :
    dirichletEig x₀ R = dirichletEig 0 R := by
  refine le_antisymm ?_ ?_
  · simpa using dirichletEig_translate_le 0 (-x₀) hR
  · simpa using dirichletEig_translate_le x₀ x₀ hR

theorem tsupport_comp_smul_subset {s : ℝ} (hs : 0 < s) {φ : Plane → ℝ} {R : ℝ}
    (hφ : tsupport φ ⊆ ball 0 R) : tsupport (fun x => φ (s • x)) ⊆ ball 0 (R / s) := by
  have : tsupport (fun x => φ (s • x)) = (fun x => s • x) ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ (Homeomorph.smulOfNeZero s hs.ne')
  rw [this]
  intro x hx
  have := hφ hx
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at this
  rw [mem_ball_zero_iff, lt_div_iff₀ hs, mul_comm]
  exact this

theorem dirichletEig_scale_le {s : ℝ} (hs : 0 < s) {R : ℝ} (hR : 0 < R) :
    s ^ 2 * dirichletEig 0 R ≤ dirichletEig 0 (R / s) := by
  refine le_dirichletEig (div_pos hR hs) fun φ => ?_
  set ψ : Plane → ℝ := fun x => (φ.1 : Plane → ℝ) (s⁻¹ • x)
  have hψ : ψ ∈ testFunctions := comp_smul_mem (inv_ne_zero hs.ne') φ.1.2
  have hψs : tsupport ψ ⊆ ball 0 R := by
    have := tsupport_comp_smul_subset (inv_pos.2 hs) φ.2.1
    simpa [div_inv_eq_mul, div_mul_cancel₀ R hs.ne'] using this
  have hψne : (⟨ψ, hψ⟩ : testFunctions) ≠ 0 := by
    intro h
    apply φ.2.2
    ext x
    have := congrFun (congrArg Subtype.val h) (s • x)
    simpa [ψ, smul_smul, inv_mul_cancel₀ hs.ne'] using this
  have h := dirichletEig_le (x₀ := 0) (R := R) ⟨⟨ψ, hψ⟩, hψs, hψne⟩
  have hG : gradSq ψ = gradSq φ.1 := gradTerm_comp_smul (inv_pos.2 hs) _
  have hM : massSq ψ = (s⁻¹ ^ 2)⁻¹ * massSq φ.1 := massSq_dilate (inv_pos.2 hs) _
  simp only at h
  rw [hG, hM, inv_pow, inv_inv] at h
  have hpos := massSq_pos_of_mem φ.1.2 (fun h => φ.2.2 (Subtype.ext h))
  rw [le_div_iff₀ hpos]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- **Scaling of the first Dirichlet eigenvalue**: `λ_D(R) = λ_D(1)/R²`. -/
theorem dirichletEig_scale (x₀ : Plane) {R : ℝ} (hR : 0 < R) :
    dirichletEig x₀ R = dirichletEig 0 1 / R ^ 2 := by
  rw [dirichletEig_translate x₀ hR, eq_div_iff (by positivity)]
  refine le_antisymm ?_ ?_
  · have h := dirichletEig_scale_le hR hR
    rw [div_self hR.ne'] at h
    linarith
  · have h := dirichletEig_scale_le (inv_pos.2 hR) one_pos
    rw [one_div, inv_inv] at h
    have h2 : dirichletEig 0 1 ≤ R ^ 2 * dirichletEig 0 R := by
      have := mul_le_mul_of_nonneg_left h (sq_nonneg R)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul] at this
    linarith

end LTFixedRank
