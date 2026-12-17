import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Screen.Repulsive.Kernel
import LTFixedRank.Screen.Repulsive.KernelUnique

/-!
# The repulsive resolvent is the Neumann-series kernel

For a bounded repulsive potential `0 ≤ U ≤ M` with `-U` form-bounded, put `a = √(1 + M)` and
`v = M - U`, so that `-Δ + 1 + U = (-Δ + a²) - v` with `0 ≤ v ≤ M < a²`. Then

* `resolvent_neg_eq`: `resolvent (-U) 1 = kernelOp (kerR a v)`: the Neumann-series operator
  satisfies the weak equation of `(-Δ + 1 + U)⁻¹` on `H¹`, whose solutions are unique by
  coercivity (`U ≥ 0`);
* `resolventKernel_neg_ae_eq`: the kernel `Γ_1^{-U}` equals `kerR a v` a.e. on the plane squared.

Only the free (`W = 0`) cases of the resolvent interfaces are used.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank
namespace Repulsive

theorem kSq_zero_eq {j : ℕ} (hj : 1 ≤ j) : kSq 0 j = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le fun F => iSup_le fun _ => iSup_le fun hdim => ?_
  have hF : F ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨f, hfF, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  refine iInf_le_of_le f (iInf_le_of_le hfF (iInf_le_of_le hf0 ?_))
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  have he : 0 ≤ energy 0 f := by
    simp only [energy, Pi.zero_apply, zero_mul, integral_zero, sub_zero]
    exact integral_nonneg fun x => sq_nonneg _
  have hm : 0 ≤ massSq f := integral_nonneg fun x => sq_nonneg _
  have := div_nonneg he hm
  linarith

theorem noEigenAt_zero {a : ℝ} (ha : 0 < a) : NoEigenAt 0 a := by
  intro j hj
  rw [kSq_zero_eq hj]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne

theorem kernelOp_gR {a : ℝ} (ha : 0 < a) : kernelOp volume (gR a) = resolvent 0 a := by
  have h := kernelOp_resolventKernel (γ := 1) one_pos MemLp.zero (integrable_zero _ _ _)
    measurable_zero (fun _ => le_rfl) ha (noEigenAt_zero ha)
  rw [← h.2]
  exact kernelOp_congr (resolventKernel_zero ha).symm

theorem formV_zero (f g : H1) : formV 0 f g = 0 := by
  by_cases h : FormBounded (0 : Plane → ℝ)
  · rw [formV_apply h]; simp
  · simp [formV, h]

theorem inner_L2_eq (f g : L2) : ⟪f, g⟫_ℝ = ∫ z, f z * g z := by
  rw [L2.inner_def]; simp [mul_comm]

theorem integrable_L2_mul (f g : L2) : Integrable (fun z => f z * g z) :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

variable {U : Plane → ℝ} {M : ℝ}

/-- Uniqueness of weak solutions of `(-Δ + 1 + U) w = g` for `U ≥ 0`. -/
theorem weak_unique (hU0 : ∀ z, 0 ≤ U z) (hFB : FormBounded (-U)) {g : L2} {w w' : H1}
    (h1 : ∀ ψ : H1, innerU 1 w ψ - formV (-U) w ψ = ⟪g, toL2 ψ⟫_ℝ)
    (h2 : ∀ ψ : H1, innerU 1 w' ψ - formV (-U) w' ψ = ⟪g, toL2 ψ⟫_ℝ) : w = w' := by
  set d := w - w'
  have hd : innerU 1 d d - formV (-U) d d = 0 := by
    have e1 := h1 d
    have e2 := h2 d
    simp only [d, map_sub, sub_apply] at e1 e2 ⊢
    linarith
  have hneg : formV (-U) d d ≤ 0 := by
    rw [formV_apply hFB]
    refine integral_nonpos fun z => ?_
    simp only [Pi.neg_apply, Pi.zero_apply]
    nlinarith [hU0 z, mul_self_nonneg (toL2 d z)]
  rw [innerU_one, real_inner_self_eq_norm_sq] at hd
  have : ‖d‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

variable (hUm : Measurable U) (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M)
  (hFB : FormBounded (-U))
include hUm hU0 hUM

theorem shift_facts :
    0 ≤ M ∧ 0 < Real.sqrt (1 + M) ∧ Real.sqrt (1 + M) ^ 2 = 1 + M ∧
      M < Real.sqrt (1 + M) ^ 2 ∧ Measurable (fun z => M - U z) ∧ (∀ z, 0 ≤ M - U z) ∧
        ∀ z, M - U z ≤ M := by
  have hM : 0 ≤ M := (hU0 0).trans (hUM 0)
  have ha2 : Real.sqrt (1 + M) ^ 2 = 1 + M := Real.sq_sqrt (by linarith)
  refine ⟨hM, Real.sqrt_pos.2 (by linarith), ha2, by linarith, measurable_const.sub hUm,
    fun z => by linarith [hUM z], fun z => by linarith [hU0 z]⟩

include hFB in
/-- The Neumann-series operator solves the weak equation of `(-Δ + 1 + U)⁻¹`. -/
theorem weak_eq_kerR (g : L2) :
    ∃ w : H1, toL2 w = kernelOp volume (kerR (Real.sqrt (1 + M)) fun z => M - U z) g ∧
      ∀ ψ : H1, innerU 1 w ψ - formV (-U) w ψ = ⟪g, toL2 ψ⟫_ℝ := by
  obtain ⟨hM, ha, ha2, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  set a := Real.sqrt (1 + M)
  set v : Plane → ℝ := fun z => M - U z
  set T := kernelOp volume (kerR a v)
  have hkR := isBoundedKernel_kerR ha hM hMa hv hvM
  have hkG := isBoundedKernel_gR ha
  obtain ⟨CG, hCG⟩ := hkG.exists_bound
  have hTg : (T g : Plane → ℝ) =ᵐ[volume] kernelApply volume (kerR a v) g := kernelOp_ae_eq hkR g
  have hvwm : MemLp (fun z => v z * T g z) 2 := by
    refine (Lp.memLp (T g)).of_le_mul (c := M) (hv.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_of_nonneg (hv0 z)]; exact hvM z)
      (norm_nonneg _)
  set vw : L2 := hvwm.toLp _
  have heq : T g = resolvent 0 a (g + vw) := by
    rw [← kernelOp_gR ha]
    refine Lp.ext ?_
    have h1 := kernelOp_ae_eq hkG (g + vw)
    have h2 := kernelApply_kerR_ae_eq ha hM hMa hv hv0 hvM (Lp.memLp g)
    have h3 : kernelApply volume (gR a) (⇑(g + vw)) =
        kernelApply volume (gR a) (⇑g + ⇑vw) := kernelApply_congr (Lp.coeFn_add g vw)
    have h4 := kernelApply_add_ae hkG.aestronglyMeasurable hCG (Lp.memLp g) (Lp.memLp vw)
    have h5 : kernelApply volume (gR a) ⇑vw =
        kernelApply volume (gR a) (fun z => v z * kernelApply volume (kerR a v) g z) := by
      refine kernelApply_congr ?_
      filter_upwards [hvwm.coeFn_toLp, hTg] with z h h'
      rw [h, h']
    filter_upwards [hTg, h1, h2, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3, hx2, h3, hx4, Pi.add_apply, h5]
  obtain ⟨φ, hφ1, hφ2⟩ := resolvent_spec (γ := 1) one_pos MemLp.zero measurable_zero
    (fun _ => le_rfl) ha (noEigenAt_zero ha) (g + vw)
  have hφT : toL2 φ = T g := hφ1.trans heq.symm
  refine ⟨φ, hφT, fun ψ => ?_⟩
  have hw := hφ2 ψ
  rw [formV_zero, sub_zero, innerU_apply, inner_add_left] at hw
  rw [innerU_apply, formV_apply hFB]
  have hvw : ⟪vw, toL2 ψ⟫_ℝ = ∫ z, v z * T g z * toL2 ψ z := by
    rw [inner_L2_eq]
    refine integral_congr_ae ?_
    filter_upwards [hvwm.coeFn_toLp] with z hz
    rw [hz]
  have hφψ : ⟪toL2 φ, toL2 ψ⟫_ℝ = ∫ z, T g z * toL2 ψ z := by rw [inner_L2_eq, hφT]
  have hFΨ := integrable_L2_mul (T g) (toL2 ψ)
  have hUFΨ : Integrable fun z => U z * (T g z * toL2 ψ z) :=
    hFΨ.bdd_mul (c := M) hUm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hU0 z)]; exact hUM z)
  have hsplit : ∫ z, v z * T g z * toL2 ψ z =
      M * (∫ z, T g z * toL2 ψ z) - ∫ z, U z * (T g z * toL2 ψ z) := by
    rw [← integral_const_mul, ← integral_sub (hFΨ.const_mul M) hUFΨ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [v]; ring
  have hU : ∫ z, (-U) z * toL2 φ z * toL2 ψ z = -∫ z, U z * (T g z * toL2 ψ z) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [show (toL2 φ : Plane → ℝ) =ᵐ[volume] T g from by rw [hφT]] with z hz
    rw [hz, Pi.neg_apply]; ring
  rw [hU, hφψ]
  rw [hvw, hsplit, hφψ, ha2] at hw
  linarith

include hFB in
/-- The repulsive resolvent is the Neumann-series operator. -/
theorem resolvent_neg_eq :
    resolvent (-U) 1 = kernelOp volume (kerR (Real.sqrt (1 + M)) fun z => M - U z) := by
  have hex : ∃ T : L2 →L[ℝ] L2, ∀ g : L2, ∃ w : H1, toL2 w = T g ∧
      ∀ ψ : H1, innerU 1 w ψ - formV (-U) w ψ = ⟪g, toL2 ψ⟫_ℝ :=
    ⟨_, weak_eq_kerR hUm hU0 hUM hFB⟩
  rw [resolvent, dif_pos hex]
  ext1 g
  obtain ⟨w', hw1, hw2⟩ := hex.choose_spec g
  obtain ⟨φ, hφ1, hφ2⟩ := weak_eq_kerR hUm hU0 hUM hFB g
  rw [← hw1, ← hφ1, weak_unique hU0 hFB hw2 hφ2]

include hFB in
/-- The kernel `Γ_1^{-U}` of `(-Δ + 1 + U)⁻¹` is the Neumann-series kernel, a.e. -/
theorem resolventKernel_neg_ae_eq :
    Function.uncurry (resolventKernel (-U) 1) =ᵐ[volume.prod volume]
      Function.uncurry (kerR (Real.sqrt (1 + M)) fun z => M - U z) := by
  obtain ⟨hM, ha, -, hMa, hv, -, hvM⟩ := shift_facts hUm hU0 hUM
  have hkR := isBoundedKernel_kerR ha hM hMa hv hvM
  have hres := resolvent_neg_eq hUm hU0 hUM hFB
  have hex : ∃ k : Plane → Plane → ℝ, IsBoundedKernel volume k ∧
      kernelOp volume k = resolvent (-U) 1 := ⟨_, hkR, hres.symm⟩
  have hk := hex.choose_spec
  have : resolventKernel (-U) 1 = hex.choose := by rw [resolventKernel, dif_pos hex]
  rw [this]
  exact ae_eq_of_kernelOp_eq hk.1 hkR (hk.2.trans hres)

end Repulsive
end LTFixedRank
