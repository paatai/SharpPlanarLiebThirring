import LTFixedRank.Basic.Price
import LTFixedRank.Bessel.K0
import LTFixedRank.Analysis.Kernels
import LTFixedRank.Spectral.AbstractBS
import LTFixedRank.Spectral.FreeResolvent
import LTFixedRank.Analysis.Young
import LTFixedRank.Analysis.FormDomain

/-!
# The Birman–Schwinger operator and eigenvalue counting (interfaces)

* `bsKernel Y u x y = √Y(x) G_u(x - y) √Y(y)` and `bsMul Y u`, the integral operator with this
  kernel on `L²(ℝ²)` (the paper's `B_Y(u) = √Y R_u⁰ √Y`).
* `negCount V u`: the largest dimension of a subspace of test functions on which
  `q_V(f) + u² ‖f‖² < 0`, i.e. the number of eigenvalues of `-Δ - V` below `-u²`.

Interface statements (proofs owned by milestone I07):
* `bsMul_isPositive`, `bsMul_isCompact`: `B_Y(u)` is a compact positive operator for `Y ∈ Lᵖ`.
* `le_negCount_iff`: `n ≤ negCount V u ↔ u² < k_n²`.
* `bs_count`, `bs_count_lt`: `u² ≤ k_n² ↔ 1 ≤ eig (B_V(u)) n` and the strict version
  (`k_n² > u² ↔ eig > 1`), linking the Challenge `kSq` to Birman–Schwinger eigenvalues.
* `eig_bsMul_mono`, `eig_bsMul_antitone_momentum`: monotone in `Y`, decreasing in `u`.
* `norm_bsMul_le`: `‖B_Y(u)‖ ≤ ‖G_u‖_Q ‖Y‖_p`.

Additive representation on `H¹` (the paper's `R_u^{1/2} Y R_u^{1/2}`):
* `H1u u`: `H¹` with the inner product `innerU u` (`u ≠ 0`; `innerU 1` at `u = 0`), a
  `FormSpace`, with `toH1 u : H1u u ≃L[ℝ] H1` the identity;
* `bsAdd Y u : H1u u →L[ℝ] H1u u`, the representative of `formV Y` for `innerU u`:
  `⟪bsAdd Y u f, g⟫ = formV Y f g` (`bsAdd_spec`); its ordered eigenvalues
  `eig (bsAdd Y u) n` are the max–min values `formEig Y u n` of `formV Y f f / innerU u f f`
  (`formEig_eq_eig`);
* `eig_bsMul_eq_formEig`: `B_Y(u)` and the additive operator have the same ordered eigenvalues.

The background (inertia) version is in `Spectral/Resolvent.lean`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The Birman–Schwinger kernel `√Y(x) G_u(x - y) √Y(y)`. -/
def bsKernel (Y : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)

/-- The Birman–Schwinger operator `B_Y(u) = √Y (-Δ + u²)⁻¹ √Y` on `L²(ℝ²)`. -/
def bsMul (Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume (bsKernel Y u)

/-- The number of eigenvalues of `-Δ - V` strictly below `-u²` (with multiplicity), as the
largest dimension of a space of test functions on which `q_V + u² ‖·‖² < 0`. -/
def negCount (V : Plane → ℝ) (u : ℝ) : ℕ∞ :=
  ⨆ (F : Submodule ℝ (Plane → ℝ)) (_ : F ≤ testFunctions) (_ : FiniteDimensional ℝ F)
    (_ : ∀ f ∈ F, f ≠ 0 → energy V f + u ^ 2 * massSq f < 0), (Module.finrank ℝ F : ℕ∞)

/-- The `u`-inner product as a coercive form (`innerU 1` at `u = 0`). -/
def innerUForm (u : ℝ) : CoerciveForm H1 where
  form := innerU (if u = 0 then 1 else u)
  symm := innerU_comm _
  coercive := ⟨min 1 ((if u = 0 then 1 else u) ^ 2),
    lt_min one_pos (by split_ifs with h <;> positivity),
    innerU_self_ge _⟩

/-- `H¹` with the inner product `innerU u`. -/
abbrev H1u (u : ℝ) : Type := FormSpace (innerUForm u)

/-- The identity `H1u u ≃L[ℝ] H1`. -/
def toH1 (u : ℝ) : H1u u ≃L[ℝ] H1 := FormSpace.equiv (innerUForm u)

theorem inner_H1u {u : ℝ} (hu : u ≠ 0) (f g : H1u u) :
    ⟪f, g⟫_ℝ = innerU u (toH1 u f) (toH1 u g) := by
  rw [FormSpace.inner_def]
  simp only [innerUForm, hu, ite_false]
  rfl

/-- The additive Birman–Schwinger operator `R_u^{1/2} Y R_u^{1/2}` on `H1u u`:
`⟪bsAdd Y u f, g⟫ = formV Y f g`. -/
def bsAdd (Y : Plane → ℝ) (u : ℝ) : H1u u →L[ℝ] H1u u :=
  FormSpace.rep (innerUForm u) (formV Y)

/-- The max–min values of `formV Y f f / innerU u f f` over `n`-dimensional subspaces of `H¹`
(ordered eigenvalues of `bsAdd Y u`). -/
def formEig (Y : Plane → ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  ⨆ F : {F : Submodule ℝ H1 // Module.finrank ℝ F = n},
    ⨅ f : {f : H1 // f ∈ F.1 ∧ f ≠ 0}, formV Y f.1 f.1 / innerU u f.1 f.1

variable {γ : ℝ} {V Y Y' : Plane → ℝ} {u v : ℝ}

theorem bsAdd_spec (f g : H1u u) : ⟪bsAdd Y u f, g⟫_ℝ = formV Y (toH1 u f) (toH1 u g) :=
  FormSpace.inner_rep _ _ f g

theorem formEig_eq_eig (hu : u ≠ 0) (n : ℕ) : formEig Y u n = eig (bsAdd Y u) n := by
  rw [bsAdd, eig_rep, relEig, formEig]
  simp only [innerUForm, hu, ite_false]

/-! ### Multiplication by `√Y` and the factorization `bsAdd = S† S` -/

/-- Hypotheses making multiplication by `√Y` a bounded map `H¹ → L²`. -/
def SqrtMulOK (Y : Plane → ℝ) : Prop := Measurable Y ∧ (∀ x, 0 ≤ Y x) ∧ FormBounded Y

/-- Potentials for the Birman–Schwinger operators: measurable, `≥ 0`, in `Lᵖ` (possibly `0`). -/
def BSData (γ : ℝ) (Y : Plane → ℝ) : Prop :=
  Measurable Y ∧ (∀ x, 0 ≤ Y x) ∧ MemLp Y (ENNReal.ofReal (1 + γ))

theorem Admissible.bsData (hY : Admissible γ Y) : BSData γ Y := ⟨hY.1, hY.2.1, hY.2.2.1⟩

theorem BSData.sqrtMulOK (hγ : 0 < γ) (hY : BSData γ Y) : SqrtMulOK Y :=
  ⟨hY.1, hY.2.1, formBounded_of_memLp hγ hY.1 hY.2.2⟩

theorem Admissible.sqrtMulOK (hγ : 0 < γ) (hY : Admissible γ Y) : SqrtMulOK Y :=
  hY.bsData.sqrtMulOK hγ

theorem memLp_sqrtMul (hY : SqrtMulOK Y) (f : H1) :
    MemLp (fun x => Real.sqrt (Y x) * toL2 f x) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (hY.1.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))).2 ?_
  refine (hY.2.2.1 f f).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [mul_pow, Real.sq_sqrt (hY.2.1 x)]
  ring

/-- Multiplication by `√Y`, as a linear map `H¹ → L²`. -/
def sqrtMulLM (hY : SqrtMulOK Y) : H1 →ₗ[ℝ] L2 where
  toFun f := (memLp_sqrtMul hY f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have h := Lp.coeFn_add (toL2 f) (toL2 g)
    rw [← map_add] at h
    filter_upwards [h] with x hx
    simp only [Pi.add_apply, hx]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have h := Lp.coeFn_smul c (toL2 f)
    rw [← map_smul] at h
    filter_upwards [h] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]
    ring

theorem inner_sqrtMulLM (hY : SqrtMulOK Y) (f g : H1) :
    ⟪sqrtMulLM hY f, sqrtMulLM hY g⟫_ℝ = formV Y f g := by
  rw [L2.inner_def, formV_apply hY.2.2]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtMul hY f), MemLp.coeFn_toLp (memLp_sqrtMul hY g)]
    with x hf hg
  change ⟪((memLp_sqrtMul hY f).toLp _ : Plane → ℝ) x, ((memLp_sqrtMul hY g).toLp _ : Plane → ℝ) x⟫_ℝ
    = _
  rw [hf, hg]
  simp only [RCLike.inner_apply, conj_trivial]
  have := Real.mul_self_sqrt (hY.2.1 x)
  linear_combination (toL2 f x * toL2 g x) * this

/-- The form-boundedness constant of `Y`, made nonnegative. -/
def formConst (hY : SqrtMulOK Y) : ℝ := max hY.2.2.2.choose 0

theorem norm_sqrtMulLM_le (hY : SqrtMulOK Y) (f : H1) :
    ‖sqrtMulLM hY f‖ ≤ Real.sqrt (formConst hY) * ‖f‖ := by
  have h1 : ‖sqrtMulLM hY f‖ ^ 2 ≤ formConst hY * ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sqrtMulLM, formV_apply hY.2.2]
    have h2 := hY.2.2.2.choose_spec f f
    have h3 := le_abs_self (∫ x, Y x * toL2 f x * toL2 f x)
    have h4 : hY.2.2.2.choose ≤ formConst hY := le_max_left _ _
    nlinarith [sq_nonneg ‖f‖]
  have h0 : (0 : ℝ) ≤ formConst hY := le_max_right _ _
  calc ‖sqrtMulLM hY f‖ = Real.sqrt (‖sqrtMulLM hY f‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (formConst hY * ‖f‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (formConst hY) * ‖f‖ := by
      rw [Real.sqrt_mul h0, Real.sqrt_sq (norm_nonneg f)]

/-- Multiplication by `√Y` as a bounded operator `H¹ → L²` (`0` unless `SqrtMulOK Y`). -/
def sqrtMul (Y : Plane → ℝ) : H1 →L[ℝ] L2 :=
  open Classical in
  if hY : SqrtMulOK Y then
    (sqrtMulLM hY).mkContinuousOfExistsBound ⟨_, norm_sqrtMulLM_le hY⟩
  else 0

theorem inner_sqrtMul (hY : SqrtMulOK Y) (f g : H1) :
    ⟪sqrtMul Y f, sqrtMul Y g⟫_ℝ = formV Y f g := by
  simp only [sqrtMul, hY, dite_true]
  exact inner_sqrtMulLM hY f g

/-- `S_Y = √Y · : H1u u → L²`. -/
def bsSqrt (Y : Plane → ℝ) (u : ℝ) : H1u u →L[ℝ] L2 :=
  sqrtMul Y ∘L (toH1 u : H1u u →L[ℝ] H1)

/-- `bsAdd Y u = S_Y† S_Y`. -/
theorem adjoint_bsSqrt_comp (hY : SqrtMulOK Y) :
    ContinuousLinearMap.adjoint (bsSqrt Y u) ∘L bsSqrt Y u = bsAdd Y u := by
  refine ContinuousLinearMap.ext fun f => ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, bsAdd_spec]
  exact inner_sqrtMul hY _ _

theorem sqrtMul_apply (hY : SqrtMulOK Y) (f : H1) :
    sqrtMul Y f = (memLp_sqrtMul hY f).toLp _ := by
  simp only [sqrtMul, hY, dite_true]
  rfl

/-- `S_Y† φ` is the `H¹` solution of `(-Δ + u²) h = √Y φ`, i.e. `G_u * (√Y φ)`. -/
theorem adjoint_bsSqrt_apply (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) (φ : L2) :
    ∃ h : H1, ContinuousLinearMap.adjoint (bsSqrt Y u) φ = (toH1 u).symm h ∧
      (toL2 h : Plane → ℝ) =ᵐ[volume]
        (fun x ↦ ∫ y, freeKernel u (x - y) * (Real.sqrt (Y y) * φ y)) := by
  obtain ⟨h, hh, hinner⟩ := exists_H1_freeKernel_conv_sqrt hγ hY.1 hY.2.1 hY.2.2 hu
    (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
  refine ⟨h, ext_inner_right ℝ fun x => ?_, hh⟩
  have hOK := hY.sqrtMulOK hγ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_H1u hu.ne',
    ContinuousLinearEquiv.apply_symm_apply, hinner, bsSqrt, ContinuousLinearMap.comp_apply,
    sqrtMul_apply hOK, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtMul hOK (toH1 u x))] with a ha
  simp only [ContinuousLinearEquiv.coe_coe] at ha ⊢
  rw [ha]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `B_Y(u) = S_Y S_Y†`: `S_Y† φ = G_u * (√Y φ)` (free resolvent kernel). -/
theorem bsMul_eq_comp_adjoint (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) :
    bsMul Y u = bsSqrt Y u ∘L ContinuousLinearMap.adjoint (bsSqrt Y u) := by
  have hOK := hY.sqrtMulOK hγ
  refine kernelOp_eq_of_ae_eq _ fun φ => ?_
  obtain ⟨h, hadj, hh⟩ := adjoint_bsSqrt_apply hγ hY hu φ
  rw [ContinuousLinearMap.comp_apply, hadj, bsSqrt, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [sqrtMul_apply hOK]
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtMul hOK h), hh] with x hx hhx
  rw [hx, hhx, kernelApply, ← integral_const_mul]
  congr 1
  funext y
  simp only [bsKernel]
  ring

/-- `√Y · : H¹ → L²` is compact for `Y ∈ Lᵖ` (Rellich type), since `S_Y S_Y† = B_Y(u)` is. -/
theorem isCompactOperator_bsSqrt (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) :
    IsCompactOperator (bsSqrt Y u) := by
  have hB : IsCompactOperator (bsSqrt Y u ∘L ContinuousLinearMap.adjoint (bsSqrt Y u)) := by
    rw [← bsMul_eq_comp_adjoint hγ hY hu]
    exact isCompactOperator_bs hγ hY.1 hY.2.1 hY.2.2 hu
  simpa using isCompactOperator_adjoint (isCompactOperator_adjoint_of_comp_adjoint hB)

theorem bsAdd_isPositive (hY : SqrtMulOK Y) : (bsAdd Y u).IsPositive := by
  rw [← adjoint_bsSqrt_comp hY]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem bsAdd_isCompact (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) :
    IsCompactOperator (bsAdd Y u) := by
  rw [← adjoint_bsSqrt_comp (hY.sqrtMulOK hγ)]
  exact isCompactOperator_adjoint_comp_self (isCompactOperator_bsSqrt hγ hY hu)

theorem eig_bsMul_eq_eig_bsAdd (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) (n : ℕ) :
    eig (bsMul Y u) n = eig (bsAdd Y u) n := by
  rw [bsMul_eq_comp_adjoint hγ hY hu, ← eig_adjoint_comp_self, adjoint_bsSqrt_comp (hY.sqrtMulOK hγ)]

theorem inner_bsAdd_self (f : H1u u) : ⟪bsAdd Y u f, f⟫_ℝ = formV Y (toH1 u f) (toH1 u f) :=
  bsAdd_spec f f

theorem norm_sq_H1u (hu : u ≠ 0) (f : H1u u) : ‖f‖ ^ 2 = innerU u (toH1 u f) (toH1 u f) := by
  rw [← real_inner_self_eq_norm_sq, inner_H1u hu]

theorem formV_self_nonneg (hY : SqrtMulOK Y) (f : H1) : 0 ≤ formV Y f f := by
  rw [← inner_sqrtMul hY, real_inner_self_eq_norm_sq]; positivity

theorem formV_self_mono {Y' : Plane → ℝ} (hY : SqrtMulOK Y) (hY' : SqrtMulOK Y')
    (hle : ∀ x, Y' x ≤ Y x) (f : H1) : formV Y' f f ≤ formV Y f f := by
  rw [formV_apply hY'.2.2, formV_apply hY.2.2]
  refine integral_mono (hY'.2.2.1 f f) (hY.2.2.1 f f) fun x => ?_
  have := hle x
  have h2 := mul_self_nonneg (toL2 f x)
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right this h2

/-- The eigenvalues of `bsAdd Y u` decrease in `u`. -/
theorem eig_bsAdd_antitone (hY : SqrtMulOK Y) (hu : 0 < u) (huv : u ≤ v) (n : ℕ) :
    eig (bsAdd Y v) n ≤ eig (bsAdd Y u) n := by
  rw [bsAdd, bsAdd, eig_rep, eig_rep]
  refine relEig_anti _ (formV_self_nonneg hY) (fun f => ?_) n
  simp only [innerUForm, hu.ne', (hu.trans_le huv).ne', ite_false, innerU_self]
  have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.le huv 2
  nlinarith [sq_nonneg ‖toL2 f‖]

theorem eig_bsMul_eq_formEig (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) {n : ℕ}
    (hn : 1 ≤ n) : eig (bsMul Y u) n = formEig Y u n := by
  rw [eig_bsMul_eq_eig_bsAdd hγ hY.bsData hu, formEig_eq_eig hu.ne']

theorem bsMul_isPositive (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) :
    (bsMul Y u).IsPositive := by
  rw [bsMul_eq_comp_adjoint hγ hY.bsData hu]
  simpa using ContinuousLinearMap.isPositive_adjoint_comp_self
    (ContinuousLinearMap.adjoint (bsSqrt Y u))

theorem bsMul_isCompact (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) :
    IsCompactOperator (bsMul Y u) := by
  rw [bsMul_eq_comp_adjoint hγ hY.bsData hu]
  exact isCompactOperator_comp_adjoint (isCompactOperator_bsSqrt hγ hY.bsData hu)

/-! ### Min–max on `H¹` versus eigenvalues of `bsAdd` -/

theorem toL2_norm_sq_pos {f : H1} (hf : f ≠ 0) : 0 < ‖toL2 f‖ ^ 2 := by
  have : toL2 f ≠ 0 := by
    intro h; exact hf (toL2_injective (h.trans (map_zero toL2).symm))
  positivity

theorem ofReal_lt_ratio_iff {s : ℝ} (hs : 0 ≤ s) {f : H1} (hf : f ≠ 0) :
    ENNReal.ofReal s < ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2)) ↔
      s * ‖toL2 f‖ ^ 2 < formV V f f - ‖grad f‖ ^ 2 := by
  have hm := toL2_norm_sq_pos hf
  rw [ENNReal.ofReal_lt_ofReal_iff', ← neg_div, lt_div_iff₀ hm, energyH1]
  constructor
  · exact fun h => by linarith [h.1]
  · intro h
    refine ⟨by linarith, div_pos (by nlinarith) hm⟩

theorem ofReal_le_ratio_iff {s : ℝ} (hs : 0 < s) {f : H1} (hf : f ≠ 0) :
    ENNReal.ofReal s ≤ ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2)) ↔
      s * ‖toL2 f‖ ^ 2 ≤ formV V f f - ‖grad f‖ ^ 2 := by
  have hm := toL2_norm_sq_pos hf
  rw [ENNReal.ofReal_le_ofReal_iff', ← neg_div, le_div_iff₀ hm, energyH1]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · exact fun h => Or.inl (by linarith)

theorem le_kSqH1_of {n : ℕ} (F : Submodule ℝ H1) (hF : Module.finrank ℝ F = n) {c : ℝ≥0∞}
    (h : ∀ f ∈ F, f ≠ 0 → c ≤ ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2))) :
    c ≤ kSqH1 V n :=
  le_iSup₂_of_le F hF (le_iInf₂ fun f hf => le_iInf fun h0 => h f hf h0)

theorem exists_of_lt_kSqH1 {n : ℕ} {c : ℝ≥0∞} (h : c < kSqH1 V n) :
    ∃ F : Submodule ℝ H1, Module.finrank ℝ F = n ∧
      ∀ f ∈ F, f ≠ 0 → c < ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2)) := by
  obtain ⟨F, hF⟩ := lt_iSup_iff.1 h
  obtain ⟨hFn, hF'⟩ := lt_iSup_iff.1 hF
  exact ⟨F, hFn, fun f hf h0 => hF'.trans_le ((iInf₂_le f hf).trans (iInf_le _ h0))⟩

/-- A subspace of `H1u u` as a subspace of `H1`. -/
def toH1Sub (u : ℝ) (W : Submodule ℝ (H1u u)) : Submodule ℝ H1 :=
  W.map ((toH1 u).toLinearEquiv : H1u u →ₗ[ℝ] H1)

/-- A subspace of `H1` as a subspace of `H1u u`. -/
def ofH1Sub (u : ℝ) (F : Submodule ℝ H1) : Submodule ℝ (H1u u) :=
  F.map ((toH1 u).symm.toLinearEquiv : H1 →ₗ[ℝ] H1u u)

theorem finrank_toH1Sub (W : Submodule ℝ (H1u u)) :
    Module.finrank ℝ (toH1Sub u W) = Module.finrank ℝ W :=
  LinearEquiv.finrank_map_eq _ _

theorem finrank_ofH1Sub (F : Submodule ℝ H1) :
    Module.finrank ℝ (ofH1Sub u F) = Module.finrank ℝ F :=
  LinearEquiv.finrank_map_eq _ _

theorem mem_toH1Sub {W : Submodule ℝ (H1u u)} {f : H1} (hf : f ∈ toH1Sub u W) :
    ∃ x ∈ W, toH1 u x = f := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hf
  exact ⟨x, hx, rfl⟩

theorem toH1_mem_of_mem_ofH1Sub {F : Submodule ℝ H1} {x : H1u u} (hx : x ∈ ofH1Sub u F) :
    toH1 u x ∈ F := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  simpa using hy

theorem toH1_ne_zero {x : H1u u} (hx : x ≠ 0) : toH1 u x ≠ 0 :=
  (toH1 u).toLinearEquiv.map_ne_zero_iff.2 hx

/-- `negCount` counts the min–max values strictly above `u²`. -/
theorem le_negCount_iff (hγ : 0 < γ) (hV : Admissible γ V) (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ negCount V u ↔ ENNReal.ofReal (u ^ 2) < kSq V n := by
  constructor
  · intro h
    have hlt : ((n - 1 : ℕ) : ℕ∞) < negCount V u :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : n - 1 < n)) h
    obtain ⟨F, hF⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hFt, hF⟩ := lt_iSup_iff.1 hF
    obtain ⟨hFd, hF⟩ := lt_iSup_iff.1 hF
    obtain ⟨hcond, hF⟩ := lt_iSup_iff.1 hF
    have hFn : n ≤ Module.finrank ℝ F := by
      have : n - 1 < Module.finrank ℝ F := by exact_mod_cast hF
      omega
    obtain ⟨G, hGF, hGn⟩ := exists_le_finrank_eq' F hFn
    have hGt : G ≤ testFunctions := hGF.trans hFt
    have hGd : FiniteDimensional ℝ G := Module.finite_of_finrank_pos (by omega)
    let L : G →ₗ[ℝ] H1 := ofTest ∘ₗ Submodule.inclusion hGt
    have hL : ∀ g : G, L g = ofTest ⟨g, hGt g.2⟩ := fun _ => rfl
    let φ : H1 → ℝ := fun x => energyH1 V x + u ^ 2 * ‖toL2 x‖ ^ 2
    have hφc : Continuous φ := by
      refine Continuous.add ?_ (continuous_const.mul ((toL2.continuous.norm).pow 2))
      exact ((grad.continuous.norm).pow 2).sub
        ((formV V).continuous₂.comp (continuous_id.prodMk continuous_id))
    have hφh : ∀ (c : ℝ) x, φ (c • x) = c ^ 2 * φ x := by
      intro c x
      have : (formV V (c • x)) (c • x) = c ^ 2 * formV V x x := by
        rw [(formV V).map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]; ring
      show energyH1 V (c • x) + u ^ 2 * ‖toL2 (c • x)‖ ^ 2 =
        c ^ 2 * (energyH1 V x + u ^ 2 * ‖toL2 x‖ ^ 2)
      rw [energyH1, energyH1, this, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
      ring
    have hφL : ∀ g : G, φ (L g) = energy V g + u ^ 2 * massSq g := fun g => by
      simp only [φ, hL, energyH1_ofTest hγ hV, norm_toL2_ofTest_sq]
    have hneg : ∀ x ∈ LinearMap.range L, x ≠ 0 → φ x < 0 := by
      rintro x ⟨g, rfl⟩ hx
      have hg : (g : Plane → ℝ) ≠ 0 := fun h => hx (by
        have : g = 0 := Subtype.ext h
        rw [this, map_zero])
      rw [hφL]
      exact hcond g (hGF g.2) hg
    obtain ⟨δ, hδ, hgap⟩ := exists_gap (LinearMap.range L) hφc hφh hneg
    have hle : ENNReal.ofReal (u ^ 2 + δ) ≤ kSq V n := by
      refine le_iSup_of_le G (le_iSup_of_le hGt (le_iSup_of_le hGn ?_))
      refine le_iInf fun f => le_iInf fun hf => le_iInf fun h0 => ENNReal.ofReal_le_ofReal ?_
      have hm := massSq_pos_of_mem (hGt hf) h0
      have h1 := hgap (L ⟨f, hf⟩) (LinearMap.mem_range_self L _)
      rw [hφL] at h1
      rw [← neg_div, le_div_iff₀ hm]
      have h3 : massSq f ≤ ‖L ⟨f, hf⟩‖ ^ 2 := by
        rw [← norm_toL2_ofTest_sq ⟨f, hGt hf⟩, hL]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_toL2_le _) 2
      simp only at h1
      nlinarith
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)) hle
  · intro h
    obtain ⟨F, hF⟩ := lt_iSup_iff.1 h
    obtain ⟨hFt, hF⟩ := lt_iSup_iff.1 hF
    obtain ⟨hFn, hF⟩ := lt_iSup_iff.1 hF
    have hFd : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
    have hcond : ∀ f ∈ F, f ≠ 0 → energy V f + u ^ 2 * massSq f < 0 := by
      intro f hf h0
      have h1 := hF.trans_le ((iInf₂_le f hf).trans (iInf_le _ h0))
      have hm := massSq_pos_of_mem (hFt hf) h0
      rw [ENNReal.ofReal_lt_ofReal_iff', ← neg_div, lt_div_iff₀ hm] at h1
      linarith [h1.1]
    rw [← hFn]
    exact le_iSup_of_le F (le_iSup_of_le hFt (le_iSup_of_le hFd (le_iSup_of_le hcond le_rfl)))

/-- Birman–Schwinger principle: `k_n ≥ u` iff the `n`-th eigenvalue of `B_V(u)` is `≥ 1`
(equality at a crossing). -/
theorem bs_count (hγ : 0 < γ) (hV : Admissible γ V) (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (u ^ 2) ≤ kSq V n ↔ 1 ≤ eig (bsMul V u) n := by
  rw [kSq_eq_H1 hγ hV, eig_bsMul_eq_eig_bsAdd hγ hV.bsData hu]
  have hT := bsAdd_isPositive (u := u) (hV.sqrtMulOK hγ)
  have hc := bsAdd_isCompact hγ hV.bsData hu
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    set e := eig (bsAdd V u) n
    have he0 : 0 ≤ e := eig_nonneg hT n
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + e) / 2 := ⟨_, rfl⟩
    have ht0 : 0 < t := by linarith
    have hte : e < t := by linarith
    have ht1 : t < 1 := by linarith
    have hlt' : ENNReal.ofReal (t * u ^ 2) < kSqH1 V n :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by nlinarith [sq_pos_of_pos hu])) h
    obtain ⟨F, hFn, hFf⟩ := exists_of_lt_kSqH1 hlt'
    have hWn : Module.finrank ℝ (ofH1Sub u F) = n := (finrank_ofH1Sub F).trans hFn
    have : t ≤ e := by
      refine le_trans ?_ (minRayleigh_le_eig _ hWn)
      refine le_minRayleigh (exists_ne_zero_of_finrank hWn hn) fun x hx h0 =>
        le_rayleigh_of_le_inner h0 ?_
      rw [inner_bsAdd_self, norm_sq_H1u hu.ne', innerU_self]
      have h1 := (ofReal_lt_ratio_iff (by positivity) (toH1_ne_zero h0)).1
        (hFf _ (toH1_mem_of_mem_ofH1Sub hx) (toH1_ne_zero h0))
      nlinarith [sq_nonneg ‖grad (toH1 u x)‖]
    linarith
  · intro h
    obtain ⟨W, hWn, hW⟩ := (le_eig_iff hT hc hn one_pos).1 h
    refine le_kSqH1_of (toH1Sub u W) ((finrank_toH1Sub W).trans hWn) fun f hf h0 => ?_
    refine (ofReal_le_ratio_iff (by positivity) h0).2 ?_
    obtain ⟨x, hx, rfl⟩ := mem_toH1Sub hf
    have := hW x hx
    rw [one_mul, inner_bsAdd_self, norm_sq_H1u hu.ne', innerU_self] at this
    linarith

/-- Birman–Schwinger principle, strict version. -/
theorem bs_count_lt (hγ : 0 < γ) (hV : Admissible γ V) (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (u ^ 2) < kSq V n ↔ 1 < eig (bsMul V u) n := by
  rw [kSq_eq_H1 hγ hV, eig_bsMul_eq_eig_bsAdd hγ hV.bsData hu]
  have hT := bsAdd_isPositive (u := u) (hV.sqrtMulOK hγ)
  have hc := bsAdd_isCompact hγ hV.bsData hu
  constructor
  · intro h
    obtain ⟨F, hFn, hFf⟩ := exists_of_lt_kSqH1 h
    have hWn : Module.finrank ℝ (ofH1Sub u F) = n := (finrank_ofH1Sub F).trans hFn
    refine (one_lt_eig_iff hT hc hn zero_le_one).2 ⟨_, hWn, fun x hx h0 => ?_⟩
    rw [one_mul, inner_bsAdd_self, norm_sq_H1u hu.ne', innerU_self]
    have h1 := (ofReal_lt_ratio_iff (by positivity) (toH1_ne_zero h0)).1
      (hFf _ (toH1_mem_of_mem_ofH1Sub hx) (toH1_ne_zero h0))
    linarith
  · intro h
    set e := eig (bsAdd V u) n
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + e) / 2 := ⟨_, rfl⟩
    have ht1 : 1 < t := by linarith
    have hte : t ≤ e := by linarith
    obtain ⟨W, hWn, hW⟩ := (le_eig_iff hT hc hn (by positivity : (0 : ℝ) < t)).1 hte
    have hle : ENNReal.ofReal (t * u ^ 2) ≤ kSqH1 V n := by
      refine le_kSqH1_of (toH1Sub u W) ((finrank_toH1Sub W).trans hWn) fun f hf h0 => ?_
      refine (ofReal_le_ratio_iff (by positivity) h0).2 ?_
      obtain ⟨x, hx, rfl⟩ := mem_toH1Sub hf
      have := hW x hx
      rw [inner_bsAdd_self, norm_sq_H1u hu.ne', innerU_self] at this
      nlinarith [sq_nonneg ‖grad (toH1 u x)‖]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by nlinarith [sq_pos_of_pos hu])) hle

/-- The eigenvalues of `B_Y(u)` are monotone in `Y` (additive representation
`R^{1/2} Y R^{1/2}`). -/
theorem eig_bsMul_mono (hγ : 0 < γ) (hY : Admissible γ Y) (hY' : MemLp Y' (ENNReal.ofReal (1 + γ)))
    (hY'0 : ∀ x, 0 ≤ Y' x) (hle : ∀ x, Y' x ≤ Y x) (hu : 0 < u) (n : ℕ) :
    eig (bsMul Y' u) n ≤ eig (bsMul Y u) n := by
  -- a measurable modification of `Y'` squeezed between `0` and `Y`
  set g := hY'.aestronglyMeasurable.mk Y'
  have hgm : Measurable g := hY'.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set Y'' : Plane → ℝ := fun x => max 0 (min (g x) (Y x))
  have hY''m : Measurable Y'' := measurable_const.max (hgm.min hY.1)
  have hae : Y' =ᵐ[volume] Y'' := by
    filter_upwards [hY'.aestronglyMeasurable.ae_eq_mk] with x hx
    have hg : g x = Y' x := hx.symm
    simp only [Y'', hg, min_eq_left (hle x), max_eq_right (hY'0 x)]
  have hY''0 : ∀ x, 0 ≤ Y'' x := fun x => le_max_left _ _
  have hY''le : ∀ x, Y'' x ≤ Y x := fun x => max_le (hY.2.1 x) (min_le_right _ _)
  have hY''p : MemLp Y'' (ENNReal.ofReal (1 + γ)) := hY.2.2.1.mono hY''m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hY''0 x), abs_of_nonneg (hY.2.1 x)]
      exact hY''le x)
  have hD : BSData γ Y'' := ⟨hY''m, hY''0, hY''p⟩
  have hker : bsMul Y' u = bsMul Y'' u := by
    refine kernelOp_congr ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae hae
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae hae
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Function.uncurry, bsKernel, hp1, hp2]
  rw [hker, eig_bsMul_eq_eig_bsAdd hγ hD hu, eig_bsMul_eq_eig_bsAdd hγ hY.bsData hu]
  refine eig_mono (fun f => ?_) n
  rw [inner_bsAdd_self, inner_bsAdd_self]
  exact formV_self_mono (hY.sqrtMulOK hγ) (hD.sqrtMulOK hγ) hY''le _

/-- The eigenvalues of `B_Y(u)` decrease in the momentum `u`. -/
theorem eig_bsMul_antitone_momentum (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u)
    (huv : u ≤ v) (n : ℕ) : eig (bsMul Y v) n ≤ eig (bsMul Y u) n := by
  rw [eig_bsMul_eq_eig_bsAdd hγ hY.bsData hu, eig_bsMul_eq_eig_bsAdd hγ hY.bsData (hu.trans_le huv)]
  exact eig_bsAdd_antitone (hY.sqrtMulOK hγ) hu huv n

/-- `‖B_Y(u)‖ ≤ ‖G_u‖_Q ‖Y‖_p` (three-function Young inequality). -/
theorem norm_bsMul_le (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) :
    ‖bsMul Y u‖ ≤ (∫ x, freeKernel u x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * lpNorm γ Y := by
  have hYi : Integrable fun x ↦ Y x ^ Exps.p γ := by
    have := hY.2.2.1.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)] at this
    refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hY.2.1 x), Exps.p]
  rw [bsMul, lpNorm, potInt, setIntegral_univ]
  exact norm_kernelOp_conv_le hγ hY.1 hY.2.1 hYi (measurable_freeKernel u) (freeKernel_nonneg u)
    (integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le)

end LTFixedRank
