import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Spectral.Resolvent.Extensions.Strip
import LTFixedRank.Shallow.Blocks.DiagDer
import LTFixedRank.Shallow.FieldRep

/-!
# Strip bounds for the Birman–Schwinger blocks (paper, Section 5.4)

For a background `W` and cells `Y_i`, `A_{ik}(t) = √Y_i R_{e^t}^W √Y_k` (as the kernel operator of
`√Y_i(x) Γ_{e^t}(x,y) √Y_k(y)`, the field-rep `topBlock`). With `u = e^{t₀}`, `B_i = R_u √Y_i`,
`a = B_i g`, `b = B_k h` and `c = e^{2t} - u²`, the exact spectral-parameter identity

`⟪g, A(t) h⟫ = ⟪g, A(t₀) h⟫ - c ⟪a, b⟫ + c² ⟪a, R_{e^t} b⟫`   (`entry_shift`)

holds near `t₀` (from `Γ_v = Γ_u - c Γ_v Γ_u` at kernel level and the symmetry of `Γ`). Hence
`d/dt = -2u²⟪a,b⟫` and `d²/dt² = -4u²⟪a,b⟫ + 8u⁴⟪a, R_u b⟫` at `t₀` (`entry_derivs`), and with
`u ‖R_u √Y_i‖ ≤ K` and `u² ‖R_u‖ ≤ C₀`:
`|A'| + |A''| ≤ (6 + 8 C₀) K² ‖g‖ ‖h‖` (`entry_strip_bound`); for the shallow cells
`K² = O(γ)` (`blocks_strip`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

section Abstract

variable {W : Plane → ℝ} {u : ℝ}

/-- The resolvent is symmetric. -/
theorem resolvent_inner_symm (hspec : SolvesWeak W u (resolvent W u)) (f g : L2) :
    ⟪resolvent W u f, g⟫_ℝ = ⟪f, resolvent W u g⟫_ℝ := by
  obtain ⟨wf, hwf, hf⟩ := hspec f
  obtain ⟨wg, hwg, hg⟩ := hspec g
  rw [← hwf, ← hwg, real_inner_comm, ← hf wg, ← hg wf, innerU_comm, formV_comm]

theorem adjoint_resolvent (hspec : SolvesWeak W u (resolvent W u)) :
    ContinuousLinearMap.adjoint (resolvent W u) = resolvent W u := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact resolvent_inner_symm hspec

/-- The kernel of the resolvent is symmetric a.e. -/
theorem resolventKernel_symm_of_spec (hspec : SolvesWeak W u (resolvent W u))
    (hk : IsBoundedKernel volume (resolventKernel W u) ∧
      kernelOp volume (resolventKernel W u) = resolvent W u) :
    ∀ᵐ p ∂(volume.prod volume), resolventKernel W u p.2 p.1 = resolventKernel W u p.1 p.2 := by
  have h : kernelOp volume (fun x y => resolventKernel W u y x) =
      kernelOp volume (resolventKernel W u) := by
    rw [← adjoint_kernelOp hk.1, hk.2, adjoint_resolvent hspec]
  exact ae_eq_of_kernelOp_eq hk.1.swap hk.1 h

theorem IsBoundedKernel.congr_ae {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (h : ∀ᵐ p ∂(volume.prod volume), k' p.1 p.2 = k p.1 p.2) : IsBoundedKernel volume k' := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  refine ⟨hk.aestronglyMeasurable.congr ?_, C, KernelBound.mono_ae hC ?_⟩
  · filter_upwards [h] with p hp; exact hp.symm
  · filter_upwards [h] with p hp; rw [hp]

lemma mulL2_const_apply (c : ℝ) (f : L2) :
    mulL2 (fun _ => c) measurable_const (fun _ => le_refl |c|) f = c • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 measurable_const (fun _ => le_refl |c|) f, Lp.coeFn_smul c f]
    with x h1 h2
  rw [h1, h2]; rfl

/-- `iteratedDeriv` commutes with a continuous linear map at a point of `C^∞` regularity. -/
theorem iteratedDeriv_clm_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) (m : ℕ) :
    iteratedDeriv m (fun t => L (f t)) x = L (iteratedDeriv m f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have := L.iteratedFDeriv_comp_left hf (i := m) (by exact_mod_cast le_top)
  change iteratedFDeriv ℝ m (L ∘ f) x (fun _ => 1) = _
  rw [this]
  rfl

/-- `‖D‖ ≤ M` from `|⟪g, D h⟫| ≤ M ‖g‖ ‖h‖`. -/
theorem opNorm_le_of_inner_le {D : L2 →L[ℝ] L2} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ g h : L2, |⟪g, D h⟫_ℝ| ≤ M * ‖g‖ * ‖h‖) : ‖D‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f => ?_
  have h1 := h (D f) f
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg (D f)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

theorem kernelOp_sub' {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (hk' : IsBoundedKernel volume k') :
    kernelOp volume (fun x y => k x y - k' x y) = kernelOp volume k - kernelOp volume k' := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  obtain ⟨C', hC'⟩ := hk'.exists_bound
  refine kernelOp_eq_of_ae_eq _ fun f => ?_
  filter_upwards [Lp.coeFn_sub (kernelOp volume k f) (kernelOp volume k' f), kernelOp_ae_eq hk f,
    kernelOp_ae_eq hk' f, ae_integrable_kernel hk.aestronglyMeasurable hC (Lp.memLp f),
    ae_integrable_kernel hk'.aestronglyMeasurable hC' (Lp.memLp f)] with x h1 h2 h3 h4 h5
  rw [ContinuousLinearMap.sub_apply, h1, Pi.sub_apply, h2, h3]
  simp only [kernelApply, sub_mul]
  exact (integral_sub h4 h5).symm

/-- The kernel of `R_v √Y`. -/
def rsKernel (W Y : Plane → ℝ) (v : ℝ) (x y : Plane) : ℝ :=
  resolventKernel W v x y * Real.sqrt (Y y)

/-- The kernel of `√Y_i R_v √Y_k`. -/
def blockKernel (W Yi Yk : Plane → ℝ) (v : ℝ) (x y : Plane) : ℝ :=
  Real.sqrt (Yi x) * resolventKernel W v x y * Real.sqrt (Yk y)

end Abstract

section Shift

variable {γ : ℝ} {W Yi Yk : Plane → ℝ} {u v c : ℝ}

/-- `R_u = R_v + c R_v R_u` from `R_v = R_u (1 + c R_u)⁻¹`. -/
theorem resolvent_shift_op {R Rv : L2 →L[ℝ] L2} (hc : ‖(-c) • R‖ < 1)
    (hRv : Rv = R ∘L ↑(Units.oneSub ((-c) • R) hc)⁻¹) : R = Rv + c • (Rv ∘L R) := by
  have e : (Rv ∘L ↑(Units.oneSub ((-c) • R) hc)) = R := by
    rw [hRv, ContinuousLinearMap.comp_assoc]
    change R * ((↑(Units.oneSub ((-c) • R) hc)⁻¹ : L2 →L[ℝ] L2) *
      ↑(Units.oneSub ((-c) • R) hc)) = R
    rw [Units.inv_mul, mul_one]
  ext1 f
  have := congrArg (fun F : L2 →L[ℝ] L2 => F f) e
  rw [← this]
  change Rv ((1 - (-c) • R) f) = Rv f + c • Rv (R f)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
    ContinuousLinearMap.smul_apply, map_smul, neg_smul, sub_neg_eq_add]

lemma hcb_const (c : ℝ) : ∀ _x : Plane, |(fun _ : Plane => c) _x| ≤ |c| := fun _ => le_refl _

/-- `kernelOp (Γ_v c k) = c R_v kernelOp k`. -/
theorem kernelOp_comp_const {Γ : Plane → Plane → ℝ} {Rv : L2 →L[ℝ] L2}
    (hk : IsBoundedKernel volume Γ ∧ kernelOp volume Γ = Rv) {k : Plane → Plane → ℝ}
    (hk' : IsBoundedKernel volume k) :
    kernelOp volume (compKernel Γ (fun _ => c) k) = c • (Rv ∘L kernelOp volume k) := by
  rw [kernelOp_compKernel hk.1 hk' measurable_const (hcb_const c), hk.2]
  ext1 f
  change Rv (mulL2 _ measurable_const (hcb_const c) (kernelOp volume k f)) = _
  rw [mulL2_const_apply, map_smul]
  rfl

/-- The kernel form `Γ_u = Γ_v + Γ_v c Γ_u` a.e. -/
theorem kernel_shift {Γu Γv : Plane → Plane → ℝ} {R Rv : L2 →L[ℝ] L2}
    (hku : IsBoundedKernel volume Γu ∧ kernelOp volume Γu = R)
    (hkv : IsBoundedKernel volume Γv ∧ kernelOp volume Γv = Rv) (hop : R = Rv + c • (Rv ∘L R)) :
    ∀ᵐ p ∂(volume.prod volume), Γu p.1 p.2 = Γv p.1 p.2 + compKernel Γv (fun _ => c) Γu p.1 p.2 := by
  have hcomp := hkv.1.comp hku.1 measurable_const (hcb_const c)
  have h := ae_eq_of_kernelOp_eq hku.1 (hkv.1.add hcomp) (by
    rw [kernelOp_add hkv.1 hcomp, kernelOp_comp_const hkv hku.1, hku.2, hkv.2]; exact hop)
  filter_upwards [h] with p hp
  exact hp

/-- `R_v √Y = R_u √Y - c R_v R_u √Y` at kernel level. -/
theorem rs_shift {Γu Γv : Plane → Plane → ℝ} {Rv : L2 →L[ℝ] L2}
    (hkv : IsBoundedKernel volume Γv ∧ kernelOp volume Γv = Rv)
    (hid : ∀ᵐ p ∂(volume.prod volume), Γu p.1 p.2 = Γv p.1 p.2 + compKernel Γv (fun _ => c) Γu p.1 p.2)
    {Y : Plane → ℝ} (hB : IsBoundedKernel volume (fun x y => Γu x y * Real.sqrt (Y y))) :
    IsBoundedKernel volume (fun x y => Γv x y * Real.sqrt (Y y)) ∧
      kernelOp volume (fun x y => Γv x y * Real.sqrt (Y y)) =
        kernelOp volume (fun x y => Γu x y * Real.sqrt (Y y)) -
          c • (Rv ∘L kernelOp volume (fun x y => Γu x y * Real.sqrt (Y y))) := by
  have hc2 := hkv.1.comp hB measurable_const (hcb_const c)
  have hae : ∀ᵐ p ∂(volume.prod volume), Γv p.1 p.2 * Real.sqrt (Y p.2) =
      Γu p.1 p.2 * Real.sqrt (Y p.2) -
        compKernel Γv (fun _ => c) (fun x y => Γu x y * Real.sqrt (Y y)) p.1 p.2 := by
    filter_upwards [hid] with p hp
    simp only [compKernel] at hp ⊢
    rw [hp, add_mul, ← integral_mul_const]
    have : (fun z => Γv p.1 z * c * Γu z p.2 * Real.sqrt (Y p.2)) =
        fun z => Γv p.1 z * c * (Γu z p.2 * Real.sqrt (Y p.2)) := funext fun z => by ring
    rw [this]; ring
  refine ⟨(hB.sub hc2).congr_ae hae, ?_⟩
  rw [kernelOp_congr (k' := fun x y => Γu x y * Real.sqrt (Y y) -
    compKernel Γv (fun _ => c) (fun x y => Γu x y * Real.sqrt (Y y)) x y) (by
      filter_upwards [hae] with p hp; exact hp), kernelOp_sub' hB hc2, kernelOp_comp_const hkv hB]

/-- With `Γ_v` symmetric, `√Y_i Γ_v` is the transposed kernel of `Γ_v √Y_i`. -/
theorem left_kernel_adjoint {Γv : Plane → Plane → ℝ}
    (hsym : ∀ᵐ p ∂(volume.prod volume), Γv p.2 p.1 = Γv p.1 p.2) {Y : Plane → ℝ}
    (hB : IsBoundedKernel volume (fun x y => Γv x y * Real.sqrt (Y y))) :
    IsBoundedKernel volume (fun x y => Real.sqrt (Y x) * Γv x y) ∧
      kernelOp volume (fun x y => Real.sqrt (Y x) * Γv x y) =
        ContinuousLinearMap.adjoint (kernelOp volume (fun x y => Γv x y * Real.sqrt (Y y))) := by
  have hLae : ∀ᵐ p ∂(volume.prod volume),
      Real.sqrt (Y p.1) * Γv p.1 p.2 = Γv p.2 p.1 * Real.sqrt (Y p.1) := by
    filter_upwards [hsym] with p hp
    rw [hp]; ring
  refine ⟨hB.swap.congr_ae hLae, ?_⟩
  rw [adjoint_kernelOp hB]
  exact kernelOp_congr (by filter_upwards [hLae] with p hp; exact hp)

/-- The block identity at kernel level: `A_v = A_u - (√Y_i Γ_v) c (Γ_u √Y_k)`. -/
theorem block_kernel_shift {Γu Γv : Plane → Plane → ℝ}
    (hid : ∀ᵐ p ∂(volume.prod volume), Γu p.1 p.2 = Γv p.1 p.2 + compKernel Γv (fun _ => c) Γu p.1 p.2)
    (hA : IsBoundedKernel volume (fun x y => Real.sqrt (Yi x) * Γu x y * Real.sqrt (Yk y)))
    (hL : IsBoundedKernel volume (fun x y => Real.sqrt (Yi x) * Γv x y))
    (hBk : IsBoundedKernel volume (fun x y => Γu x y * Real.sqrt (Yk y))) :
    kernelOp volume (fun x y => Real.sqrt (Yi x) * Γv x y * Real.sqrt (Yk y)) =
      kernelOp volume (fun x y => Real.sqrt (Yi x) * Γu x y * Real.sqrt (Yk y)) -
        c • (kernelOp volume (fun x y => Real.sqrt (Yi x) * Γv x y) ∘L
          kernelOp volume (fun x y => Γu x y * Real.sqrt (Yk y))) := by
  have hc3 := hL.comp hBk measurable_const (hcb_const c)
  have haeA : ∀ᵐ p ∂(volume.prod volume),
      Real.sqrt (Yi p.1) * Γv p.1 p.2 * Real.sqrt (Yk p.2) =
        Real.sqrt (Yi p.1) * Γu p.1 p.2 * Real.sqrt (Yk p.2) -
          compKernel (fun x y => Real.sqrt (Yi x) * Γv x y) (fun _ => c)
            (fun x y => Γu x y * Real.sqrt (Yk y)) p.1 p.2 := by
    filter_upwards [hid] with p hp
    simp only [compKernel] at hp ⊢
    rw [hp]
    have : (fun z => Real.sqrt (Yi p.1) * Γv p.1 z * c * (Γu z p.2 * Real.sqrt (Yk p.2))) =
        fun z => (Real.sqrt (Yi p.1) * Real.sqrt (Yk p.2)) * (Γv p.1 z * c * Γu z p.2) :=
      funext fun z => by ring
    rw [this, integral_const_mul]; ring
  rw [kernelOp_congr (k' := fun x y => Real.sqrt (Yi x) * Γu x y * Real.sqrt (Yk y) -
    compKernel (fun x y => Real.sqrt (Yi x) * Γv x y) (fun _ => c)
      (fun x y => Γu x y * Real.sqrt (Yk y)) x y) (by filter_upwards [haeA] with p hp; exact hp),
    kernelOp_sub' hA hc3, kernelOp_compKernel hL hBk measurable_const (hcb_const c)]
  congr 1
  ext1 f
  change kernelOp volume (fun x y => Real.sqrt (Yi x) * Γv x y)
    (mulL2 _ measurable_const (hcb_const c)
      (kernelOp volume (fun x y => Γu x y * Real.sqrt (Yk y)) f)) = _
  rw [mulL2_const_apply, map_smul]
  rfl

lemma adjoint_shift (A B R : L2 →L[ℝ] L2) (c : ℝ) (hR : ContinuousLinearMap.adjoint R = R) :
    ContinuousLinearMap.adjoint (A - c • (R ∘L B)) =
      ContinuousLinearMap.adjoint A - c • (ContinuousLinearMap.adjoint B ∘L R) := by
  rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smulₛₗ,
      ContinuousLinearMap.adjoint_comp, starRingEnd_apply, star_trivial, hR]

lemma shift_algebra (A P Q B : L2 →L[ℝ] L2) (c : ℝ) :
    A - c • ((P - c • (P ∘L Q)) ∘L B) = A - c • (P ∘L B) + c ^ 2 • (P ∘L Q ∘L B) := by
  ext1 f
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [sq, mul_smul, smul_sub]
  abel

/-- **The exact spectral-parameter identity** for the blocks: with `c = v² - u²`,
`A(v) = A(u) - c B_i† B_k + c² B_i† R_v B_k`, `B = R_u √Y`. -/
theorem block_shift (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u)
    (hBi : IsBoundedKernel volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yi y)))) (hBk : IsBoundedKernel volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yk y))))
    (hA : IsBoundedKernel volume ((fun x y => Real.sqrt (Yi x) * resolventKernel W u x y * Real.sqrt (Yk y)))) (hv : 0 < v)
    (hc : ‖(-(v ^ 2 - u ^ 2)) • resolvent W u‖ < 1) :
    kernelOp volume ((fun x y => Real.sqrt (Yi x) * resolventKernel W v x y * Real.sqrt (Yk y))) =
      kernelOp volume ((fun x y => Real.sqrt (Yi x) * resolventKernel W u x y * Real.sqrt (Yk y))) -
        (v ^ 2 - u ^ 2) • (ContinuousLinearMap.adjoint (kernelOp volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yi y)))) ∘L
          kernelOp volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yk y)))) +
        (v ^ 2 - u ^ 2) ^ 2 • (ContinuousLinearMap.adjoint (kernelOp volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yi y)))) ∘L
          resolvent W v ∘L kernelOp volume ((fun x y => resolventKernel W u x y * Real.sqrt (Yk y)))) := by
  have hspec : SolvesWeak W u (resolvent W u) := resolvent_spec hγ hW hWm hW0 hu hgap
  have hSv := solvesWeak_shift (v := v) hspec hc
  have hRv := resolvent_eq_of_solvesWeak hSv
  have hspecv : SolvesWeak W v (resolvent W v) := solvesWeak_resolvent hSv
  have hgapv : NoEigenAt W v := noEigenAt_of_solvesWeak hγ hWm hW0 hW hv hSv
  have hku := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  have hkv := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hv hgapv
  have hop := resolvent_shift_op hc hRv
  have hid := kernel_shift hku hkv hop
  obtain ⟨hBiv, hBiv'⟩ := rs_shift hkv hid hBi
  have hsymv : ∀ᵐ p ∂(volume.prod volume),
      resolventKernel W v p.2 p.1 = resolventKernel W v p.1 p.2 := resolventKernel_symm_of_spec hspecv hkv
  have hLA := left_kernel_adjoint (Γv := resolventKernel W v) (Y := Yi) hsymv hBiv
  have h := block_kernel_shift (Yi := Yi) (Yk := Yk) hid hA hLA.1 hBk
  have hadj : ContinuousLinearMap.adjoint
      (kernelOp volume (fun x y => resolventKernel W v x y * Real.sqrt (Yi y))) =
      ContinuousLinearMap.adjoint
        (kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Yi y))) -
        (v ^ 2 - u ^ 2) • (ContinuousLinearMap.adjoint
          (kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Yi y))) ∘L
            resolvent W v) := by
    exact (congrArg ContinuousLinearMap.adjoint hBiv').trans
      (adjoint_shift _ _ _ _ (adjoint_resolvent hspecv))
  exact h.trans ((congrArg (fun X => kernelOp volume
      (fun x y => Real.sqrt (Yi x) * resolventKernel W u x y * Real.sqrt (Yk y)) -
        (v ^ 2 - u ^ 2) • (X ∘L kernelOp volume
          (fun x y => resolventKernel W u x y * Real.sqrt (Yk y)))) (hLA.2.trans hadj)).trans
    (shift_algebra _ _ _ _ _))

end Shift

section Analytic

variable {γ : ℝ} {W Yi Yk : Plane → ℝ} {t₀ C₀ : ℝ}

lemma abs_exp_two_sub_one_le {s : ℝ} (hs : |s| ≤ 1 / 2) : |Real.exp (2 * s) - 1| ≤ 4 * |s| := by
  have h : |2 * s| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  calc |Real.exp (2 * s) - 1| ≤ 2 * |2 * s| := Real.abs_exp_sub_one_le h
    _ = 4 * |s| := by rw [abs_mul]; norm_num; ring

lemma exp_sq_sub (t t₀ : ℝ) :
    Real.exp t ^ 2 - Real.exp t₀ ^ 2 = Real.exp t₀ ^ 2 * (Real.exp (2 * (t - t₀)) - 1) := by
  rw [mul_sub, mul_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2 <;> push_cast <;> ring

/-- Smallness of the spectral shift on the disc `|t - t₀| < stripRadius C₀`. -/
lemma norm_shift_le_quarter {R : L2 →L[ℝ] L2} (hC₀ : 0 < C₀)
    (hR : Real.exp t₀ ^ 2 * ‖R‖ ≤ C₀) {t : ℝ} (ht : |t - t₀| < stripRadius C₀) :
    ‖(-(Real.exp t ^ 2 - Real.exp t₀ ^ 2)) • R‖ ≤ 1 / 4 := by
  have h12 : |t - t₀| ≤ 1 / 2 := ht.le.trans (min_le_left _ _)
  have h16 : |t - t₀| ≤ 1 / (16 * C₀) := ht.le.trans (min_le_right _ _)
  rw [norm_smul, norm_neg, Real.norm_eq_abs, exp_sq_sub, abs_mul,
    abs_of_pos (by positivity : 0 < Real.exp t₀ ^ 2)]
  have h1 := abs_exp_two_sub_one_le h12
  calc Real.exp t₀ ^ 2 * |Real.exp (2 * (t - t₀)) - 1| * ‖R‖
      = |Real.exp (2 * (t - t₀)) - 1| * (Real.exp t₀ ^ 2 * ‖R‖) := by ring
    _ ≤ (4 * |t - t₀|) * C₀ := by gcongr
    _ ≤ (4 * (1 / (16 * C₀))) * C₀ := by gcongr
    _ = 1 / 4 := by field_simp; ring

/-- The block family in the `t = log u` parameterization. -/
def blkA (W Yi Yk : Plane → ℝ) (t : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => Real.sqrt (Yi x) * resolventKernel W (Real.exp t) x y * Real.sqrt (Yk y)

/-- The explicit smooth form of the blocks near `t₀`. -/
def blkAForm (W Yi Yk : Plane → ℝ) (t₀ t : ℝ) : L2 →L[ℝ] L2 :=
  blkA W Yi Yk t₀ -
    (Real.exp t ^ 2 - Real.exp t₀ ^ 2) •
      (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))) +
    (Real.exp t ^ 2 - Real.exp t₀ ^ 2) ^ 2 •
      (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        (resolvent W (Real.exp t₀) ∘L
          Ring.inverse (1 + (Real.exp t ^ 2 - Real.exp t₀ ^ 2) • resolvent W (Real.exp t₀))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)))

/-- Hypotheses at the base momentum `u = e^{t₀}`. -/
structure BaseHyp (γ : ℝ) (W Yi Yk : Plane → ℝ) (t₀ C₀ K : ℝ) : Prop where
  memLp : MemLp W (ENNReal.ofReal (1 + γ))
  integrable : Integrable W
  meas : Measurable W
  nonneg : ∀ x, 0 ≤ W x
  gap : NoEigenAt W (Real.exp t₀)
  bi : IsBoundedKernel volume fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)
  bk : IsBoundedKernel volume fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)
  ba : IsBoundedKernel volume
    fun x y => Real.sqrt (Yi x) * resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)
  C₀_pos : 0 < C₀
  res : Real.exp t₀ ^ 2 * ‖resolvent W (Real.exp t₀)‖ ≤ C₀
  ki : Real.exp t₀ * ‖kernelOp volume
    (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))‖ ≤ K
  kk : Real.exp t₀ * ‖kernelOp volume
    (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))‖ ≤ K

lemma ring_inverse_shift {R : L2 →L[ℝ] L2} {c : ℝ} (hc : ‖(-c) • R‖ < 1) :
    Ring.inverse (1 + c • R) = ↑(Units.oneSub ((-c) • R) hc)⁻¹ := by
  rw [← Ring.inverse_unit]
  congr 1
  change 1 + c • R = 1 - (-c) • R
  ext1 f
  change f + c • R f = f - (-c) • R f
  rw [neg_smul, sub_neg_eq_add]

theorem blkA_eq_form (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) {t : ℝ}
    (ht : |t - t₀| < stripRadius C₀) : blkA W Yi Yk t = blkAForm W Yi Yk t₀ t := by
  have hc : ‖(-(Real.exp t ^ 2 - Real.exp t₀ ^ 2)) • resolvent W (Real.exp t₀)‖ < 1 :=
    (norm_shift_le_quarter H.C₀_pos H.res ht).trans_lt (by norm_num)
  have hbs := block_shift hγ H.memLp H.integrable H.meas H.nonneg (Real.exp_pos t₀) H.gap H.bi
    H.bk H.ba (Real.exp_pos t) hc
  have hspec : SolvesWeak W (Real.exp t₀) (resolvent W (Real.exp t₀)) :=
    resolvent_spec hγ H.memLp H.meas H.nonneg (Real.exp_pos t₀) H.gap
  have hRv : resolvent W (Real.exp t) = resolvent W (Real.exp t₀) ∘L
      Ring.inverse (1 + (Real.exp t ^ 2 - Real.exp t₀ ^ 2) • resolvent W (Real.exp t₀)) := by
    rw [ring_inverse_shift hc]
    exact resolvent_eq_of_solvesWeak (solvesWeak_shift (v := Real.exp t) hspec hc)
  exact hbs.trans (congrArg (fun X => kernelOp volume (fun x y => Real.sqrt (Yi x) *
      resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) -
    (Real.exp t ^ 2 - Real.exp t₀ ^ 2) •
      (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))) +
    (Real.exp t ^ 2 - Real.exp t₀ ^ 2) ^ 2 •
      (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L X ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))))
    hRv)

lemma oneSub_coe_eq {R : L2 →L[ℝ] L2} {c : ℝ} (hc : ‖(-c) • R‖ < 1) :
    ((Units.oneSub ((-c) • R) hc : (L2 →L[ℝ] L2)ˣ) : L2 →L[ℝ] L2) = 1 + c • R := by
  change 1 - (-c) • R = 1 + c • R
  ext1 f
  change f - (-c) • R f = f + c • R f
  rw [neg_smul, sub_neg_eq_add]

theorem contDiffAt_blkAForm {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) {t : ℝ}
    (ht : |t - t₀| < stripRadius C₀) : ContDiffAt ℝ ⊤ (blkAForm W Yi Yk t₀) t := by
  set R := resolvent W (Real.exp t₀)
  have hcd : ContDiff ℝ ⊤ fun s : ℝ => Real.exp s ^ 2 - Real.exp t₀ ^ 2 :=
    (Real.contDiff_exp.pow 2).sub contDiff_const
  have hc : ‖(-(Real.exp t ^ 2 - Real.exp t₀ ^ 2)) • R‖ < 1 :=
    (norm_shift_le_quarter H.C₀_pos H.res ht).trans_lt (by norm_num)
  have h1 : ContDiffAt ℝ ⊤ Ring.inverse (1 + (Real.exp t ^ 2 - Real.exp t₀ ^ 2) • R) := by
    have := contDiffAt_ringInverse ℝ (n := ⊤) (Units.oneSub _ hc)
    rwa [oneSub_coe_eq hc] at this
  have hinv : ContDiffAt ℝ ⊤
      (fun s : ℝ => Ring.inverse (1 + (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R)) t := by
    have hlin : ContDiffAt ℝ ⊤
        (fun s : ℝ => (1 : L2 →L[ℝ] L2) + (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R) t :=
      contDiffAt_const.add (hcd.contDiffAt.smul contDiffAt_const)
    exact h1.comp t hlin
  unfold blkAForm
  exact (contDiffAt_const.sub (hcd.contDiffAt.smul contDiffAt_const)).add
    ((hcd.contDiffAt.pow 2).smul (contDiffAt_const.clm_comp
      ((contDiffAt_const.clm_comp hinv).clm_comp contDiffAt_const)))

lemma isOpen_disc (t₀ ρ : ℝ) : IsOpen {s : ℝ | |s - t₀| < ρ} :=
  isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const

theorem blkA_eventuallyEq (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) {t : ℝ}
    (ht : |t - t₀| < stripRadius C₀) : blkA W Yi Yk =ᶠ[𝓝 t] blkAForm W Yi Yk t₀ := by
  filter_upwards [(isOpen_disc t₀ _).mem_nhds ht] with s hs
  exact blkA_eq_form hγ H hs

/-- **Smoothness** of the blocks near the base point. -/
theorem contDiffAt_blkA (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) {t : ℝ}
    (ht : |t - t₀| < stripRadius C₀) : ContDiffAt ℝ ⊤ (blkA W Yi Yk) t :=
  (contDiffAt_blkAForm H ht).congr_of_eventuallyEq (blkA_eventuallyEq hγ H ht)

lemma entry_algebra (A Bi Bk Rv : L2 →L[ℝ] L2) (c : ℝ) (g h : L2) :
    ⟪g, (A - c • (ContinuousLinearMap.adjoint Bi ∘L Bk) +
        c ^ 2 • (ContinuousLinearMap.adjoint Bi ∘L Rv ∘L Bk)) h⟫_ℝ =
      ⟪g, A h⟫_ℝ - c * ⟪Bi g, Bk h⟫_ℝ + c ^ 2 * ⟪Bi g, Rv (Bk h)⟫_ℝ := by
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- The block entries near the base point:
`⟪g, A(t) h⟫ = ⟪g, A(t₀) h⟫ - c ⟪a, b⟫ + c² ⟪a, R_{e^t} b⟫`, `a = B_i g`, `b = B_k h`. -/
theorem entry_eq (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) (g h : L2) {t : ℝ}
    (ht : |t - t₀| < stripRadius C₀) :
    ⟪g, blkA W Yi Yk t h⟫_ℝ = ⟪g, blkA W Yi Yk t₀ h⟫_ℝ -
      (Real.exp t ^ 2 - Real.exp t₀ ^ 2) *
        ⟪kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g,
          kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h⟫_ℝ +
      (Real.exp t ^ 2 - Real.exp t₀ ^ 2) ^ 2 *
        ⟪kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g,
          resolvent W (Real.exp t) (kernelOp volume
            (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h)⟫_ℝ := by
  have hc : ‖(-(Real.exp t ^ 2 - Real.exp t₀ ^ 2)) • resolvent W (Real.exp t₀)‖ < 1 :=
    (norm_shift_le_quarter H.C₀_pos H.res ht).trans_lt (by norm_num)
  have hbs := block_shift hγ H.memLp H.integrable H.meas H.nonneg (Real.exp_pos t₀) H.gap H.bi
    H.bk H.ba (Real.exp_pos t) hc
  exact (congrArg (fun X : L2 →L[ℝ] L2 => ⟪g, X h⟫_ℝ) hbs).trans (entry_algebra _ _ _ _ _ _ _)

lemma stripRadius_le_half (C₀ : ℝ) : stripRadius C₀ ≤ 1 / 2 := min_le_left _ _

lemma stripRadius_le_inv (C₀ : ℝ) : stripRadius C₀ ≤ 1 / (16 * C₀) := min_le_right _ _

/-- The holomorphic extension of a block entry around `t₀`. -/
def entryExt (W Yi Yk : Plane → ℝ) (t₀ : ℝ) (g h : L2) (τ : ℂ) : ℂ :=
  ((⟪g, blkA W Yi Yk t₀ h⟫_ℝ : ℝ) : ℂ) -
    ((Real.exp t₀ ^ 2 : ℝ) : ℂ) * (Complex.exp (2 * τ) - 1) *
      ((⟪kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g,
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h⟫_ℝ :
          ℝ) : ℂ) +
    ((Real.exp t₀ ^ 2 : ℝ) : ℂ) ^ 2 * (Complex.exp (2 * τ) - 1) ^ 2 *
      logEntry (resolvent W (Real.exp t₀)) (ContinuousLinearMap.id ℝ L2)
        (ContinuousLinearMap.id ℝ L2) (Real.exp t₀)
        (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g)
        (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h) τ

theorem entryExt_ofReal (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) (g h : L2) {τ : ℝ}
    (hτ : |τ| < stripRadius C₀) :
    entryExt W Yi Yk t₀ g h τ = ((⟪g, blkA W Yi Yk (t₀ + τ) h⟫_ℝ : ℝ) : ℂ) := by
  have hspec : SolvesWeak W (Real.exp t₀) (resolvent W (Real.exp t₀)) :=
    resolvent_spec hγ H.memLp H.meas H.nonneg (Real.exp_pos t₀) H.gap
  have hlog := logEntry_ofReal hγ H.memLp H.meas H.nonneg hspec (Real.exp_pos t₀) H.C₀_pos H.res
    (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2)
    (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g)
    (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h) hτ
  have he := entry_eq hγ H g h (t := t₀ + τ) (by rwa [add_sub_cancel_left])
  have hexp : Real.exp t₀ * Real.exp τ = Real.exp (t₀ + τ) := (Real.exp_add _ _).symm
  rw [hexp] at hlog
  have hc : Real.exp (t₀ + τ) ^ 2 - Real.exp t₀ ^ 2 = Real.exp t₀ ^ 2 * (Real.exp (2 * τ) - 1) := by
    rw [exp_sq_sub, add_sub_cancel_left]
  rw [he, hc]
  unfold entryExt
  rw [hlog]
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  push_cast
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  push_cast
  ring

theorem entryExt_differentiableOn {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) (g h : L2) :
    DifferentiableOn ℂ (entryExt W Yi Yk t₀ g h) (ball 0 (stripRadius C₀)) := by
  have hR : Real.exp t₀ ^ 2 * ‖resolvent W (Real.exp t₀)‖ ≤ C₀ := H.res
  have hL := logEntry_differentiableOn (L := ContinuousLinearMap.id ℝ L2)
    (Rr := ContinuousLinearMap.id ℝ L2) (Real.exp_pos t₀) H.C₀_pos hR
    (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y)) g)
    (kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)) h)
  have hw : Differentiable ℂ fun τ : ℂ => Complex.exp (2 * τ) - 1 :=
    ((differentiable_const _).mul differentiable_id).cexp.sub (differentiable_const _)
  unfold entryExt
  exact ((differentiableOn_const _).sub (((differentiable_const _).mul hw).mul
    (differentiable_const _)).differentiableOn).add
    (((differentiable_const _).mul (hw.pow 2)).differentiableOn.mul hL)

lemma BaseHyp.K_nonneg {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) : 0 ≤ K :=
  (by positivity : (0 : ℝ) ≤ Real.exp t₀ * _).trans H.ki

/-- The strip bound for the extended entries on the disc of radius `ρ = stripRadius C₀ / 2`. -/
theorem norm_entryExt_sub_le {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K) (g h : L2) {τ : ℂ}
    (hτ : ‖τ‖ ≤ stripRadius C₀ / 2) :
    ‖entryExt W Yi Yk t₀ g h τ - entryExt W Yi Yk t₀ g h 0‖ ≤
      5 * (stripRadius C₀ / 2) * K ^ 2 * ‖g‖ * ‖h‖ := by
  set u := Real.exp t₀
  set R := resolvent W u
  set a := kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Yi y)) g
  set b := kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Yk y)) h
  set ρ := stripRadius C₀ / 2
  have hρ1 : 0 < stripRadius C₀ := stripRadius_pos H.C₀_pos
  have hρ0 : 0 < ρ := by positivity
  have hC₀ := H.C₀_pos
  have hρC : ρ * C₀ ≤ 1 / 32 := by
    have := stripRadius_le_inv C₀
    calc ρ * C₀ ≤ (1 / (16 * C₀)) / 2 * C₀ := by
          simp only [ρ]; gcongr
      _ = 1 / 32 := by field_simp; ring
  have hτ1 : ‖τ‖ < stripRadius C₀ := by
    calc ‖τ‖ ≤ ρ := hτ
      _ < stripRadius C₀ := by simp only [ρ]; linarith
  have hτ2 : ‖τ‖ ≤ 1 / 2 := hτ1.le.trans (stripRadius_le_half C₀)
  have hu : 0 < u := Real.exp_pos t₀
  have hK := H.K_nonneg
  -- the pieces
  have hw : ‖Complex.exp (2 * τ) - 1‖ ≤ 4 * ρ := (norm_exp_two_sub_one_le hτ2).trans (by linarith)
  have ha : u * ‖a‖ ≤ K * ‖g‖ := by
    calc u * ‖a‖ ≤ u * (‖kernelOp volume
          (fun x y => resolventKernel W u x y * Real.sqrt (Yi y))‖ * ‖g‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = (u * ‖kernelOp volume
          (fun x y => resolventKernel W u x y * Real.sqrt (Yi y))‖) * ‖g‖ := by ring
      _ ≤ K * ‖g‖ := by gcongr; exact H.ki
  have hb : u * ‖b‖ ≤ K * ‖h‖ := by
    calc u * ‖b‖ ≤ u * (‖kernelOp volume
          (fun x y => resolventKernel W u x y * Real.sqrt (Yk y))‖ * ‖h‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = (u * ‖kernelOp volume
          (fun x y => resolventKernel W u x y * Real.sqrt (Yk y))‖) * ‖h‖ := by ring
      _ ≤ K * ‖h‖ := by gcongr; exact H.kk
  have hab : u ^ 2 * (‖a‖ * ‖b‖) ≤ K ^ 2 * ‖g‖ * ‖h‖ := by
    calc u ^ 2 * (‖a‖ * ‖b‖) = (u * ‖a‖) * (u * ‖b‖) := by ring
      _ ≤ (K * ‖g‖) * (K * ‖h‖) := by gcongr
      _ = _ := by ring
  have hP : |⟪a, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have hs : ‖R‖ * ‖((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ) - ((u ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    have h1 := norm_shiftParam_le (C₀ := C₀) hτ1 hu
    have hR : ‖R‖ ≤ C₀ / u ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [H.res]
    calc ‖R‖ * ‖((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ) - ((u ^ 2 : ℝ) : ℂ)‖
        ≤ C₀ / u ^ 2 * (u ^ 2 * (4 * ‖τ‖)) := by gcongr
      _ = 4 * (‖τ‖ * C₀) := by field_simp
      _ ≤ 4 * (ρ * C₀) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hL : ‖logEntry R (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2) u a b τ‖ ≤
      2 * (‖R‖ * (‖a‖ * ‖b‖)) := by
    have h1 := norm_stripEntry_le_proof R (ContinuousLinearMap.id ℝ L2)
      (R ∘L ContinuousLinearMap.id ℝ L2) (u ^ 2) a b (hs.trans_lt (by norm_num))
    have hid : ‖ContinuousLinearMap.id ℝ L2‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hRid : ‖R ∘L ContinuousLinearMap.id ℝ L2‖ ≤ ‖R‖ := by
      rw [ContinuousLinearMap.comp_id]
    unfold logEntry
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : ‖a‖ * ‖ContinuousLinearMap.id ℝ L2‖ * ‖R ∘L ContinuousLinearMap.id ℝ L2‖ * ‖b‖ ≤
        ‖a‖ * 1 * ‖R‖ * ‖b‖ := by gcongr
    have hpos : 0 ≤ ‖R‖ * (‖a‖ * ‖b‖) := by positivity
    nlinarith
  have hRab : u ^ 4 * (‖R‖ * (‖a‖ * ‖b‖)) ≤ C₀ * (K ^ 2 * ‖g‖ * ‖h‖) := by
    calc u ^ 4 * (‖R‖ * (‖a‖ * ‖b‖)) = (u ^ 2 * ‖R‖) * (u ^ 2 * (‖a‖ * ‖b‖)) := by ring
      _ ≤ C₀ * (K ^ 2 * ‖g‖ * ‖h‖) := by gcongr; exact H.res
  -- assemble
  have hdiff : entryExt W Yi Yk t₀ g h τ - entryExt W Yi Yk t₀ g h 0 =
      -(((u ^ 2 : ℝ) : ℂ) * (Complex.exp (2 * τ) - 1) * ((⟪a, b⟫_ℝ : ℝ) : ℂ)) +
        ((u ^ 2 : ℝ) : ℂ) ^ 2 * (Complex.exp (2 * τ) - 1) ^ 2 *
          logEntry R (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2) u a b τ := by
    unfold entryExt
    simp only [mul_zero, Complex.exp_zero, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
    ring
  rw [hdiff]
  have hu2 : ‖((u ^ 2 : ℝ) : ℂ)‖ = u ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖-(((u ^ 2 : ℝ) : ℂ) * (Complex.exp (2 * τ) - 1) * ((⟪a, b⟫_ℝ : ℝ) : ℂ)) +
        ((u ^ 2 : ℝ) : ℂ) ^ 2 * (Complex.exp (2 * τ) - 1) ^ 2 *
          logEntry R (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2) u a b τ‖
      ≤ u ^ 2 * (4 * ρ) * (‖a‖ * ‖b‖) + u ^ 4 * (4 * ρ) ^ 2 * (2 * (‖R‖ * (‖a‖ * ‖b‖))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg, norm_mul, norm_mul, hu2, Complex.norm_real, Real.norm_eq_abs]
          gcongr
        · rw [norm_mul, norm_mul, norm_pow, norm_pow, hu2]
          calc (u ^ 2) ^ 2 * ‖Complex.exp (2 * τ) - 1‖ ^ 2 *
                ‖logEntry R (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2) u a b τ‖
              ≤ (u ^ 2) ^ 2 * (4 * ρ) ^ 2 * (2 * (‖R‖ * (‖a‖ * ‖b‖))) := by gcongr
            _ = _ := by ring
    _ = 4 * ρ * (u ^ 2 * (‖a‖ * ‖b‖)) + 32 * ρ ^ 2 * (u ^ 4 * (‖R‖ * (‖a‖ * ‖b‖))) := by ring
    _ ≤ 4 * ρ * (K ^ 2 * ‖g‖ * ‖h‖) + 32 * ρ ^ 2 * (C₀ * (K ^ 2 * ‖g‖ * ‖h‖)) := by gcongr
    _ = (4 + 32 * (ρ * C₀)) * ρ * (K ^ 2 * ‖g‖ * ‖h‖) := by ring
    _ ≤ 5 * ρ * (K ^ 2 * ‖g‖ * ‖h‖) := by
        have : 0 ≤ K ^ 2 * ‖g‖ * ‖h‖ := by positivity
        have h5 : 4 + 32 * (ρ * C₀) ≤ 5 := by linarith
        gcongr
    _ = _ := by ring

/-- **Cauchy bounds in operator norm** at the base point: for `m ≥ 1`, with
`ρ = stripRadius C₀ / 2`, `‖∂_t^m A(t₀)‖ ≤ m! (5 ρ K²) / ρ^m`. -/
theorem norm_iteratedDeriv_blkA_le (hγ : 0 < γ) {K : ℝ} (H : BaseHyp γ W Yi Yk t₀ C₀ K)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖iteratedDeriv m (blkA W Yi Yk) t₀‖ ≤
      m.factorial * (5 * (stripRadius C₀ / 2) * K ^ 2) / (stripRadius C₀ / 2) ^ m := by
  set ρ := stripRadius C₀ / 2
  have hρ1 : 0 < stripRadius C₀ := stripRadius_pos H.C₀_pos
  have hρ0 : 0 < ρ := by positivity
  have hK := H.K_nonneg
  have hsm : ContDiffAt ℝ ⊤ (blkA W Yi Yk) t₀ := contDiffAt_blkA hγ H (by simpa using hρ1)
  refine opNorm_le_of_inner_le (by positivity) fun g h => ?_
  set Φ : (L2 →L[ℝ] L2) →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ L2 h)
  have h1 : ⟪g, iteratedDeriv m (blkA W Yi Yk) t₀ h⟫_ℝ =
      iteratedDeriv m (fun τ : ℝ => ⟪g, blkA W Yi Yk (t₀ + τ) h⟫_ℝ) 0 := by
    have e1 := iteratedDeriv_clm_comp Φ hsm m
    have e2 := iteratedDeriv_comp_const_add m (fun t => Φ (blkA W Yi Yk t)) t₀
    have e3 := congrFun e2 0
    simp only [add_zero] at e3
    exact (e1.symm.trans e3.symm)
  have htr := ofReal_iteratedDeriv_eq (entryExt_differentiableOn H g h)
    (fun τ hτ => entryExt_ofReal hγ H g h hτ) m 0 (by simpa using hρ1)
  rw [h1, ← Real.norm_eq_abs, ← Complex.norm_real, htr]
  -- Cauchy for the extension
  set F := entryExt W Yi Yk t₀ g h
  set G : ℂ → ℂ := fun τ => -F 0 + F τ
  have hG : iteratedDeriv m G 0 = iteratedDeriv m F 0 := iteratedDeriv_const_add (by omega) _
  rw [Complex.ofReal_zero, ← hG]
  have hdiff : DifferentiableOn ℂ G (ball 0 (stripRadius C₀)) :=
    (differentiableOn_const _).add (entryExt_differentiableOn H g h)
  have hcl : DiffContOnCl ℂ G (ball 0 ρ) := by
    refine (hdiff.mono ?_).diffContOnCl
    rw [closure_ball _ hρ0.ne']
    exact closedBall_subset_ball (by simp only [ρ]; linarith)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ0 hcl
    (C := 5 * ρ * K ^ 2 * ‖g‖ * ‖h‖) fun τ hτ => by
      rw [mem_sphere_iff_norm, sub_zero] at hτ
      simp only [G]
      rw [neg_add_eq_sub]
      exact norm_entryExt_sub_le H g h hτ.le
  refine hC.trans (le_of_eq ?_)
  ring

end Analytic

section Cells

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- `u ‖R_u √Y‖` from P16's `resSqrt` (`u R_u √Y` as a kernel operator). -/
theorem norm_rs_le_of_resSqrt {W Y : Plane → ℝ} {u M : ℝ} (hu : 0 < u)
    (hB : IsBoundedKernel volume fun x y => resolventKernel W u x y * Real.sqrt (Y y))
    (h : ‖resSqrt W Y u‖ ≤ M) :
    u * ‖kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Y y))‖ ≤ M := by
  have e : resSqrt W Y u = u • kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Y y)) := by
    unfold resSqrt
    rw [← kernelOp_smul u hB]
    congr 1; funext x y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hu] at h
  exact h

lemma topBlock_eq_blkA (C : ShallowCells F) (n : ℕ) (i k : Fin F.q) :
    C.topBlock n i k = blkA (C.bg n) (C.Y n i) (C.Y n k) := rfl

/-- **Strip bounds for the top blocks** (operator norm). If at every base point `t` of the window
(momentum `e^t ∈ I₊`) the background hypotheses hold with `u² ‖R_u‖ ≤ C₀` and
`u ‖R_u √Y_i‖ ≤ K √γ`, then with `ρ = stripRadius C₀ / 2` (depending only on `C₀`):
`t ↦ A_{ik}(t)` is `C^∞` at `t`, and `‖∂_t^m A_{ik}(t)‖ ≤ 5 ρ K² γ m! ρ^{-m}` for `m ≥ 1`. -/
theorem topBlock_strip (C : ShallowCells F) {C₀ K : ℝ}
    (hbase : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) →
      ∀ i k, BaseHyp (T.γ n) (C.bg n) (C.Y n i) (C.Y n k) t C₀ (K * Real.sqrt (T.γ n))) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) → ∀ i k,
      ContDiffAt ℝ ⊤ (C.topBlock n i k) t ∧
      ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (C.topBlock n i k) t‖ ≤
        5 * (stripRadius C₀ / 2) * K ^ 2 * T.γ n * m.factorial * (stripRadius C₀ / 2)⁻¹ ^ m := by
  filter_upwards [hbase] with n hn t ht i k
  have H := hn t ht i k
  have hγ := T.γ_pos n
  rw [topBlock_eq_blkA]
  refine ⟨contDiffAt_blkA hγ H (by simpa using stripRadius_pos H.C₀_pos), fun m hm => ?_⟩
  refine (norm_iteratedDeriv_blkA_le hγ H hm).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt hγ.le, inv_pow, div_eq_mul_inv]
  ring

/-- **`blocks_strip`** (entrywise first and second derivatives). -/
theorem blocks_strip (C : ShallowCells F) {C₀ K : ℝ}
    (hbase : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) →
      ∀ i k, BaseHyp (T.γ n) (C.bg n) (C.Y n i) (C.Y n k) t C₀ (K * Real.sqrt (T.γ n))) :
    ∃ C' : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) →
      ∀ i k, ∀ g h : L2,
        |deriv (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t| +
          |iteratedDeriv 2 (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t| ≤
            C' * T.γ n * ‖g‖ * ‖h‖ := by
  set ρ := stripRadius C₀ / 2
  refine ⟨5 * ρ * K ^ 2 * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2), ?_⟩
  filter_upwards [topBlock_strip C hbase] with n hn t ht i k g h
  obtain ⟨hsm, hb⟩ := hn t ht i k
  set Φ : (L2 →L[ℝ] L2) →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ L2 h)
  have hentry : ∀ m : ℕ, iteratedDeriv m (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t =
      ⟪g, iteratedDeriv m (C.topBlock n i k) t h⟫_ℝ := fun m =>
    iteratedDeriv_clm_comp Φ hsm m
  have hbd : ∀ m : ℕ, 1 ≤ m → |iteratedDeriv m (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t| ≤
      5 * ρ * K ^ 2 * T.γ n * m.factorial * ρ⁻¹ ^ m * ‖g‖ * ‖h‖ := by
    intro m hm
    rw [hentry]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖g‖ * ‖iteratedDeriv m (C.topBlock n i k) t h‖
        ≤ ‖g‖ * (‖iteratedDeriv m (C.topBlock n i k) t‖ * ‖h‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖g‖ * ((5 * ρ * K ^ 2 * T.γ n * m.factorial * ρ⁻¹ ^ m) * ‖h‖) := by
          gcongr; exact hb m hm
      _ = _ := by ring
  have h1 := hbd 1 le_rfl
  have h2 := hbd 2 (by norm_num)
  rw [iteratedDeriv_one] at h1
  calc |deriv (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t| +
        |iteratedDeriv 2 (fun s => ⟪g, C.topBlock n i k s h⟫_ℝ) t|
      ≤ 5 * ρ * K ^ 2 * T.γ n * (Nat.factorial 1) * ρ⁻¹ ^ 1 * ‖g‖ * ‖h‖ +
        5 * ρ * K ^ 2 * T.γ n * (Nat.factorial 2) * ρ⁻¹ ^ 2 * ‖g‖ * ‖h‖ := add_le_add h1 h2
    _ = _ := by simp [Nat.factorial]; ring

end Cells

end LTFixedRank
