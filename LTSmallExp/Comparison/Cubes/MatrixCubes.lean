import LTSmallExp.Comparison.Cubes.Lattice
import LTSmallExp.Comparison.Cubes.GradDomination

/-!
# Section 9: the cubes of `𝒰ᵀ𝒰(z)` from the weighted gradient integrals

With `ω_k(y) = e^{−|y − x_k|/20}`, the `1/2`-separation of the active centers gives
`Σ_k ω_k ≤ P` (`cubesPackConst`, `sum_exp_neg_dist_le_of_sep`), so `dominated_weightedFam` dominates
the weighted gradient columns `V_k(w)` (`gradFam`) by
`d_k(w) = P ∫ e^{|y − x_k|/20} W |∇u_k(w)|²` (`expGradInt`). With `𝒰ᵀ𝒰(z) =
(⟪V_k(z̄), V_l(z)⟫) + diag(𝒯_k)` (`UtU_eq_gram`), `0 ≤ 𝒯_k ≤ ∫ e^{−80|y|} dy ≤ 1` and
`cubes_of_dominated`:

* `cubes_of_expGradInt_le`: if `∫ e^{|y−x_k|/20} W |∇u_k(w)|² ≤ D` and
  `(∫ e^{|y−x_k|/20} W |∇u_k(w)|²)³ ≤ E e_k²` for `w ∈ {z, z̄}`, and `𝒯_k ≤ F e_k`, then
  `‖𝒰ᵀ𝒰(z)‖ ≤ P D + 1` and `‖𝒰ᵀ𝒰(z)‖_{𝔖_{3/2}}^{3/2} ≤ 2^{3/2} (2 P^{3/2} √E + F) Σ_k e_k`
  (`d_k^{3/2} = P^{3/2} (∫…)^{3/2} ≤ P^{3/2} √E e_k`).
* `norm_UtU_diag_le`: at a real point, `|𝒰ᵀ𝒰_kk| ≤ ∫ W |∇u_k|² + 𝒯_k`
  (`𝒰ᵀ𝒰_kk = ‖V_k‖² + 𝒯_k`, `norm_sq_mulL2C_sqrt`).
-/

open MeasureTheory Set Metric Matrix
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.Cubes

/-- The packing constant `(16/π) e^{ε/4} 2π/ε²` of `ε = 1/20`. -/
def cubesPackConst : ℝ := 16 / Real.pi * (Real.exp (1 / 20 / 4) * (2 * Real.pi / (1 / 20) ^ 2))

variable {ι : Type*} [Fintype ι]

/-- `∫ e^{|y − x_k|/20} W |∇u_k(w)|²`, `W = cubeWeight S`. -/
def expGradInt (S : BandSites ι) (κc : BandConsts) (w : ℂ) (k : Fin S.nAct) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 20 * dist y (S.xb (S.site k))) * cubeWeight S y) *
    ∑ m, ‖(S.gradCol κc m (S.site k) w : Plane → ℂ) y‖ₑ ^ 2

/-- **The cubes of `𝒰ᵀ𝒰(z)` from the weighted gradient integrals.** -/
theorem cubes_of_expGradInt_le (S : BandSites ι) (κc : BandConsts)
    (hsep : ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j → 1 / 2 ≤ dist (S.xb i) (S.xb j)) (z : ℂ)
    {D E F : ℝ} (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F) {e : Fin S.nAct → ℝ}
    (he : ∀ k, 0 ≤ e k)
    (hD : ∀ w ∈ ({z, conj z} : Set ℂ), ∀ k, expGradInt S κc w k ≤ ENNReal.ofReal D)
    (hE : ∀ w ∈ ({z, conj z} : Set ℂ), ∀ k, (expGradInt S κc w k).toReal ^ 3 ≤ E * e k ^ 2)
    (hT : ∀ k, S.srcErr (S.site k) ≤ F * e k) :
    specNorm (S.UtU κc z) ≤ cubesPackConst * D + 1 ∧
      schattenPow (3 / 2) (S.UtU κc z) ≤
        2 ^ (3 / 2 : ℝ) * ((2 * cubesPackConst ^ (3 / 2 : ℝ) * Real.sqrt E + F) * ∑ k, e k) := by
  have hP0 : 0 ≤ cubesPackConst := by unfold cubesPackConst; positivity
  have hz : z ∈ ({z, conj z} : Set ℂ) := Set.mem_insert _ _
  have hz' : conj z ∈ ({z, conj z} : Set ℂ) := Set.mem_insert_of_mem _ rfl
  have hdom : ∀ w ∈ ({z, conj z} : Set ℂ),
      Dominated (gradFam S κc w) fun k => cubesPackConst * (expGradInt S κc w k).toReal :=
    fun w hw => dominated_weightedFam_exp (fun k m => S.gradCol κc m (S.site k) w)
      (measurable_cubeWeight S) (cubeWeight_nonneg S) (cubeWeight_le S)
      (X := fun k => S.xb (S.site k)) (pairwise_sep_site S hsep) (ε := 1 / 20) (by norm_num)
      fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD w hw k)
  have hd0 : ∀ w k, 0 ≤ cubesPackConst * (expGradInt S κc w k).toReal := fun w k =>
    mul_nonneg hP0 ENNReal.toReal_nonneg
  have hdD : ∀ w ∈ ({z, conj z} : Set ℂ), ∀ k,
      cubesPackConst * (expGradInt S κc w k).toReal ≤ cubesPackConst * D := fun w hw k =>
    mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hD0 (hD w hw k)) hP0
  have hd32 : ∀ w ∈ ({z, conj z} : Set ℂ),
      ∑ k, (cubesPackConst * (expGradInt S κc w k).toReal) ^ (3 / 2 : ℝ) ≤
        cubesPackConst ^ (3 / 2 : ℝ) * Real.sqrt E * ∑ k, e k := by
    intro w hw
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.mul_rpow hP0 ENNReal.toReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rpow_three_halves_le_of_cube_le ENNReal.toReal_nonneg (he k) (hE w hw k))
      (Real.rpow_nonneg hP0 _)
  have hPD := mul_nonneg hP0 hD0
  rw [UtU_eq_gram]
  obtain ⟨h1, h2⟩ := cubes_of_dominated (T := fun k => S.srcErr (S.site k)) (hd0 (conj z))
    (hd0 z) (hdom _ hz') (hdom _ hz) hPD hPD (hdD _ hz') (hdD _ hz)
    (fun k => srcErr_nonneg S _) fun k => srcErr_le_one S _
  refine ⟨h1.trans_eq (by rw [Real.mul_self_sqrt hPD]), h2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hA0 : 0 ≤ cubesPackConst ^ (3 / 2 : ℝ) * Real.sqrt E * ∑ k, e k :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hP0 _) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun k _ => he k)
  have hsq : Real.sqrt (∑ k, (cubesPackConst * (expGradInt S κc (conj z) k).toReal) ^
        (3 / 2 : ℝ)) * Real.sqrt (∑ k, (cubesPackConst * (expGradInt S κc z k).toReal) ^
        (3 / 2 : ℝ)) ≤ cubesPackConst ^ (3 / 2 : ℝ) * Real.sqrt E * ∑ k, e k :=
    (mul_le_mul (Real.sqrt_le_sqrt (hd32 _ hz')) (Real.sqrt_le_sqrt (hd32 _ hz))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hA0)
  have hTs : ∑ k, S.srcErr (S.site k) ≤ F * ∑ k, e k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hT k
  linarith

/-- **The diagonal of `𝒰ᵀ𝒰` at a real point**: `|𝒰ᵀ𝒰_kk| ≤ ∫ W |∇u_k|² + 𝒯_k`. -/
theorem norm_UtU_diag_le (S : BandSites ι) (κc : BandConsts) (x : ℝ) (k : Fin S.nAct) :
    ‖S.UtU κc (x : ℂ) k k‖ ≤
      (∫⁻ y, ENNReal.ofReal (cubeWeight S y) *
          ∑ m, ‖(S.gradCol κc m (S.site k) x : Plane → ℂ) y‖ₑ ^ 2).toReal +
        S.srcErr (S.site k) := by
  have hT0 := srcErr_nonneg S (S.site k)
  have hV := norm_sq_weightedFam (fun k m => S.gradCol κc m (S.site k) (x : ℂ))
    (measurable_cubeWeight S) (cubeWeight_nonneg S) (cubeWeight_le S) k
  rw [UtU_eq_gram, Matrix.add_apply, diagonal_apply_eq, sesqMatrix, of_apply,
    ContinuousLinearMap.id_apply, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  calc ‖((‖gradFam S κc (x : ℂ) k‖ : ℂ) ^ 2 + (S.srcErr (S.site k) : ℂ))‖
      ≤ ‖((‖gradFam S κc (x : ℂ) k‖ : ℂ) ^ 2)‖ + ‖(S.srcErr (S.site k) : ℂ)‖ := norm_add_le _ _
    _ = ‖gradFam S κc (x : ℂ) k‖ ^ 2 + S.srcErr (S.site k) := by
        rw [norm_pow, Complex.norm_real, Complex.norm_real, norm_norm,
          Real.norm_of_nonneg hT0]
    _ = _ := by rw [gradFam, hV]

end LTSmallExp.Comparison.Cubes
