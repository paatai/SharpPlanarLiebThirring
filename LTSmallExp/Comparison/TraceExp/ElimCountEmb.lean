import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.TraceExp.ElimCountBasic
import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 10: the embedding

(paper, lines 1621–1640.) With `u = e^x`, `s_R = √R f`, `U f = (−Δ + u²)⁻¹ s_R ∈ H¹` and the real
columns `w c = Σ_i c_i w_i(x) ∈ H¹`, the map `(c, f) ↦ (c, αUf + wc)` is injective on the vectors
where (realform) is nonnegative, and (realform) is at most the embedded form there: on `{R > 0}`
the cutoff is `1`, so `Σ_{i∈S} c_i u_i = α wc` against `s_R`; completing the square in `f` gives
`2α⟪s_R, v⟫ − ‖√(1−θ) f‖² ≤ ∫ α²R v²/(1−θ)`, and `∫ Z (Uf)² ≤ 2∫Z v² + 2∫Z (wc)²` with
`∫ Z (wc)² ≤ Σ A'_i c_i²` (`elim_Zw_bound`).

## Main statements
* `elim_embedding_aux`: the statement of `elim_embedding`.
-/

open MeasureTheory Set Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.ElimEmb

open LTSmallExp.Comparison LTSmallExp.Comparison.ElimReal
open LTFixedRank (L2 L2C H1 H1u toH1 toL2 complexL2 bsSqrt innerU formV mulL2 coeFn_mulL2
  formIndex)

/-! ### Multiplication operators -/

theorem coeFn_bddMulL2 {T : Plane → ℝ} (hm : Measurable T) {b : ℝ} (hb : ∀ y, |T y| ≤ b)
    (f : L2) : (bddMulL2 T f : Plane → ℝ) =ᵐ[volume] fun y => T y * f y := by
  have h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b := ⟨hm, b, hb⟩
  rw [bddMulL2, dite_eq_left h]
  exact coeFn_mulL2 _ _ f

theorem inner_eq_integral (f g : L2) : ⟪f, g⟫_ℝ = ∫ y, f y * g y :=
  LTFixedRank.Repulsive.inner_L2_eq f g

theorem integrable_mul_L2 (f g : L2) : Integrable (fun y => f y * g y) := by
  refine (L2.integrable_inner (𝕜 := ℝ) f g).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem integrable_bdd_mul_L2 {T : Plane → ℝ} (hm : Measurable T) {b : ℝ} (hb : ∀ y, |T y| ≤ b)
    (f g : L2) : Integrable (fun y => T y * f y * g y) := by
  have := (integrable_mul_L2 f g).bdd_mul (c := b) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

/-! ### The embedded form on the diagonal -/

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice)

theorem embForm_self (x : ℝ) (c : Fin N → ℝ) (v : H1) :
    D.embForm P x (c, v) (c, v) =
      Matrix.toBilin' ((D.M₀ x + ((8 * Real.pi : ℝ) : ℂ) •
          diagonal (fun i => (D.excA P i : ℂ))).map Complex.re) c c +
        2 * Real.pi * (-innerU (Real.exp x) (v - ∑ i, c i • D.colH1 P i x)
          (v - ∑ i, c i • D.colH1 P i x) + formV D.Xκ v v) := by
  simp [RealFormData.embForm, LinearMap.sum_apply, smul_eq_mul]
  ring

theorem toBilin'_map_re_add_diag (M : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℝ) (r : ℝ)
    (c : Fin N → ℝ) :
    Matrix.toBilin' ((M + ((r : ℝ) : ℂ) • diagonal (fun i => (a i : ℂ))).map Complex.re) c c =
      Matrix.toBilin' (M.map Complex.re) c c + r * ∑ i, a i * c i ^ 2 := by
  have h : (M + ((r : ℝ) : ℂ) • diagonal (fun i => (a i : ℂ))).map Complex.re =
      M.map Complex.re + diagonal (fun i => r * a i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, map_add, LinearMap.add_apply, LinearMap.add_apply, Matrix.toBilin'_apply',
    Matrix.toBilin'_apply']
  congr 1
  simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### The field `U f = (−Δ + u²)⁻¹ √R f` in `H¹` -/

/-- `U f = (−Δ + u²)⁻¹ √R f ∈ H¹`, as `S_R† f` transported to `H¹`. -/
def Uop (u : ℝ) : L2 →L[ℝ] H1 :=
  (toH1 u : H1u u →L[ℝ] H1) ∘L ContinuousLinearMap.adjoint (bsSqrt D.R u)

variable {D} {Cu Cψ : ℝ}

theorem bsData_R (hD : D.Hyp Cu) : LTFixedRank.BSData 1 D.R :=
  ⟨hD.R_meas, hD.R_nonneg, memLp_of_compact hD.R_meas hD.R_bdd hD.R_nonneg hD.R_compact _⟩

theorem exists_abs_sqrt_R_le (hD : D.Hyp Cu) : ∃ b : ℝ, ∀ y, |Real.sqrt (D.R y)| ≤ b := by
  obtain ⟨M, hM⟩ := hD.R_bdd
  exact ⟨Real.sqrt M, abs_sqrt_le hM⟩

theorem innerU_Uop (hD : D.Hyp Cu) {u : ℝ} (hu : 0 < u) (g : L2) (v : H1) :
    innerU u (Uop D u g) v = ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) g, toL2 v⟫_ℝ := by
  obtain ⟨b, hb⟩ := exists_abs_sqrt_R_le hD
  have hOK := (bsData_R hD).sqrtMulOK one_pos
  have h1 : innerU u (Uop D u g) v = ⟪g, LTFixedRank.sqrtMul D.R v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left (bsSqrt D.R u) ((toH1 u).symm v) g
    rw [LTFixedRank.inner_H1u hu.ne', ContinuousLinearEquiv.apply_symm_apply] at h
    rw [Uop, ContinuousLinearMap.comp_apply]
    simpa [LTFixedRank.bsSqrt] using h
  have hs : (LTFixedRank.sqrtMul D.R v : Plane → ℝ) =ᵐ[volume]
      fun y => Real.sqrt (D.R y) * toL2 v y := by
    rw [LTFixedRank.sqrtMul_apply hOK]
    exact MemLp.coeFn_toLp _
  rw [h1, inner_eq_integral, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hs, coeFn_bddMulL2 hD.R_meas.sqrt hb g] with y h1 h2
  rw [h1, h2]
  ring

theorem toL2_Uop (hD : D.Hyp Cu) {u : ℝ} (hu : 0 < u) (g : L2) :
    toL2 (Uop D u g) =
      LTFixedRank.resolvent 0 u (bddMulL2 (fun y => Real.sqrt (D.R y)) g) :=
  ElimMul.resolvent_zero_eq_of_weak hu (innerU_Uop hD hu g)

theorem innerU_Uop_self (hD : D.Hyp Cu) {u : ℝ} (hu : 0 < u) (g : L2) :
    innerU u (Uop D u g) (Uop D u g) =
      ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) g,
        LTFixedRank.resolvent 0 u (bddMulL2 (fun y => Real.sqrt (D.R y)) g)⟫_ℝ := by
  rw [innerU_Uop hD hu, toL2_Uop hD hu]

/-! ### The real columns -/

theorem coeFn_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ) (F : ι → L2) :
    ((∑ i ∈ s, a i • F i : L2) : Plane → ℝ) =ᵐ[volume] fun y => ∑ i ∈ s, a i * F i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with y hy
    rw [Finset.sum_empty, hy, Finset.sum_empty]
    rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (a j • F j) (∑ i ∈ s, a i • F i), Lp.coeFn_smul (a j) (F j), ih]
      with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hj, Pi.smul_apply, smul_eq_mul]

theorem reL2_field (hD : D.Hyp Cu) {x : ℝ} (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d))
    (i : Fin N) :
    reL2 (D.field i x) = LTFixedRank.resolvent 0 (Real.exp x) (reL2 (D.src i x)) := by
  rw [field_eq_complexL2 hD (mem_bandRect_of_mem_Icc hD hx) i, reL2_complexL2]

/-- `w c = α⁻¹ ψ Σ_{i retained} c_i u_i(x)`. -/
theorem toL2_wc (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (c : Fin N → ℝ) :
    toL2 (∑ i, c i • D.colH1 P i x) =
      D.α⁻¹ • mulL2 P.ψ (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd
        (∑ i ∈ Finset.univ \ D.exc P, c i • reL2 (D.field i x)) := by
  set mψ := mulL2 P.ψ (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd
  have hcol : ∀ i, toL2 (D.colH1 P i x) =
      if i ∈ D.exc P then 0 else D.α⁻¹ • mψ (reL2 (D.field i x)) := by
    intro i
    rw [toL2_colH1 hD hC hx i]
    split_ifs with hi
    · simp [RealFormData.col, hi]
    · rw [col_eq_complexL2 hD hC hx i hi, reL2_complexL2, reL2_field hD hx i]
  rw [map_sum, map_sum, Finset.smul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hcol i]
  by_cases hi : i ∈ D.exc P
  · simp [hi]
  · simp only [hi, not_false_eq_true, ite_true, ite_false, map_smul]
    exact smul_comm _ _ _

/-- On `{R > 0}` the cutoff is one: `⟪√R f, ψ g⟫ = ⟪√R f, g⟫`. -/
theorem inner_sqrtR_mulL2_ψ (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) (f g : L2) :
    ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f,
        mulL2 P.ψ (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd g⟫_ℝ =
      ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f, g⟫_ℝ := by
  obtain ⟨b, hb⟩ := exists_abs_sqrt_R_le hD
  rw [inner_eq_integral, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bddMulL2 hD.R_meas.sqrt hb f,
    coeFn_mulL2 (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd g] with y h1 h2
  rw [h1, h2]
  by_cases hR : D.R y = 0
  · simp [hR]
  · have hψ : P.ψ y = 1 := hC.ψ_one y fun i => by
      have h := mt (hD.R_zero i y) hR
      linarith [hD.K_ge, not_lt.1 h]
    rw [hψ]
    ring

/-! ### Completing the square -/

theorem exists_abs_le_of_bdd {T : Plane → ℝ} (h0 : ∀ y, 0 ≤ T y) (hb : BddAbove (range T)) :
    ∃ b : ℝ, ∀ y, |T y| ≤ b := by
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun y => by rw [abs_of_nonneg (h0 y)]; exact hM ⟨y, rfl⟩⟩

/-- `2α√r a p − t a² + z μ² ≤ (α²r/t + 4z) p² + 2zω²` for `p = αμ + ω`, `α ≥ 1`, `t ≥ 1/2`. -/
theorem pointwise_le {α r t z a μ ω : ℝ} (hα : 1 ≤ α) (hr : 0 ≤ r) (ht : 1 / 2 ≤ t)
    (hz : 0 ≤ z) :
    2 * α * (Real.sqrt r * a * (α * μ + ω)) - t * a * a + z * μ * μ ≤
      (α ^ 2 * r / t + 4 * z) * (α * μ + ω) * (α * μ + ω) + 2 * (z * ω * ω) := by
  have ht0 : 0 < t := by linarith
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  set p := α * μ + ω with hp
  have hA : 2 * α * (Real.sqrt r * a * p) - t * a * a ≤ α ^ 2 * r / t * p * p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ht0]
    have h1 : (t * a - α * Real.sqrt r * p) ^ 2 =
        t ^ 2 * a ^ 2 - 2 * t * α * Real.sqrt r * a * p +
          α ^ 2 * (Real.sqrt r * Real.sqrt r) * p ^ 2 := by ring
    rw [hsq] at h1
    nlinarith [sq_nonneg (t * a - α * Real.sqrt r * p)]
  have hB : z * μ * μ ≤ 2 * z * p * p + 2 * (z * ω * ω) := by
    have hα2 : 0 ≤ α ^ 2 - 1 := by nlinarith
    have h1 : z * μ * μ ≤ z * (α * μ) * (α * μ) := by
      nlinarith [mul_nonneg (mul_nonneg hz (mul_self_nonneg μ)) hα2]
    have h2 : z * (α * μ) * (α * μ) = z * (p - ω) * (p - ω) := by rw [hp]; ring
    nlinarith [mul_nonneg hz (sq_nonneg (p + ω))]
  have hC : 0 ≤ z * p * p := by nlinarith [mul_nonneg hz (mul_self_nonneg p)]
  have hE : (α ^ 2 * r / t + 4 * z) * p * p = α ^ 2 * r / t * p * p + 4 * (z * p * p) := by ring
  linarith

/-- Completing the square and `μ² ≤ 2φ² + 2ω²`, integrated:
`2α⟪√R f, φ⟫ − ⟪(1−θ)f, f⟫ + ∫ Z μ² ≤ ∫ X_κ φ² + 2∫ Z ω²` for `φ = αμ + ω`. -/
theorem main_ineq (hD : D.Hyp Cu) (f μ ω : L2) :
    2 * D.α * ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f, D.α • μ + ω⟫_ℝ -
        ⟪bddMulL2 (fun y => 1 - D.θ y) f, f⟫_ℝ + ⟪bddMulL2 D.Z μ, μ⟫_ℝ ≤
      (∫ y, D.Xκ y * (D.α • μ + ω : L2) y * (D.α • μ + ω : L2) y) +
        2 * ∫ y, D.Z y * ω y * ω y := by
  obtain ⟨bR, hbR⟩ := exists_abs_sqrt_R_le hD
  obtain ⟨bZ, hbZ⟩ := exists_abs_le_of_bdd hD.Z_nonneg hD.Z_bdd
  obtain ⟨bX, hbX⟩ := exists_abs_le_of_bdd hD.Xκ_nonneg hD.bddAbove_Xκ
  have hθb : ∀ y, |1 - D.θ y| ≤ 1 := fun y => by
    rw [abs_le]; constructor <;> linarith [hD.θ_nonneg y, hD.θ_le y]
  have hθm : Measurable fun y => 1 - D.θ y := measurable_const.sub hD.θ_meas
  have hφ : ((D.α • μ + ω : L2) : Plane → ℝ) =ᵐ[volume] fun y => D.α * μ y + ω y := by
    filter_upwards [Lp.coeFn_add (D.α • μ) ω, Lp.coeFn_smul D.α μ] with y h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have e1 : ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f, D.α • μ + ω⟫_ℝ =
      ∫ y, Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bddMulL2 hD.R_meas.sqrt hbR f] with y hy
    rw [hy]
  have e2 : ⟪bddMulL2 (fun y => 1 - D.θ y) f, f⟫_ℝ = ∫ y, (1 - D.θ y) * f y * f y := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bddMulL2 hθm hθb f] with y hy
    rw [hy]
  have e3 : ⟪bddMulL2 D.Z μ, μ⟫_ℝ = ∫ y, D.Z y * μ y * μ y := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bddMulL2 hD.Z_meas hbZ μ] with y hy
    rw [hy]
  have i1 := integrable_bdd_mul_L2 hD.R_meas.sqrt hbR f (D.α • μ + ω)
  have i2 := integrable_bdd_mul_L2 hθm hθb f f
  have i3 := integrable_bdd_mul_L2 hD.Z_meas hbZ μ μ
  have i4 := integrable_bdd_mul_L2 hD.measurable_Xκ hbX (D.α • μ + ω) (D.α • μ + ω)
  have i5 := integrable_bdd_mul_L2 hD.Z_meas hbZ ω ω
  have i1' : Integrable fun y => 2 * D.α * (Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y) :=
    i1.const_mul _
  have i12 : Integrable fun y => 2 * D.α * (Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y) -
      (1 - D.θ y) * f y * f y := i1'.sub i2
  have iL : Integrable fun y => 2 * D.α * (Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y) -
      (1 - D.θ y) * f y * f y + D.Z y * μ y * μ y := i12.add i3
  have i5' : Integrable fun y => 2 * (D.Z y * ω y * ω y) := i5.const_mul _
  have iR : Integrable fun y => D.Xκ y * (D.α • μ + ω : L2) y * (D.α • μ + ω : L2) y +
      2 * (D.Z y * ω y * ω y) := i4.add i5'
  have hL : ∫ y, (2 * D.α * (Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y) -
        (1 - D.θ y) * f y * f y + D.Z y * μ y * μ y) =
      2 * D.α * (∫ y, Real.sqrt (D.R y) * f y * (D.α • μ + ω : L2) y) -
        (∫ y, (1 - D.θ y) * f y * f y) + ∫ y, D.Z y * μ y * μ y := by
    rw [integral_add i12 i3, integral_sub i1' i2, integral_const_mul]
  have hR : ∫ y, (D.Xκ y * (D.α • μ + ω : L2) y * (D.α • μ + ω : L2) y +
        2 * (D.Z y * ω y * ω y)) =
      (∫ y, D.Xκ y * (D.α • μ + ω : L2) y * (D.α • μ + ω : L2) y) +
        2 * ∫ y, D.Z y * ω y * ω y := by
    rw [integral_add i4 i5', integral_const_mul]
  have hmono := integral_mono_ae iL iR (by
    filter_upwards [hφ] with y hy
    rw [hy]
    have hX : D.Xκ y = D.α ^ 2 * D.R y / (1 - D.θ y) + 4 * D.Z y := rfl
    rw [hX]
    exact pointwise_le hD.α_ge (hD.R_nonneg y) (by linarith [hD.θ_le y]) (hD.Z_nonneg y))
  rw [e1, e2, e3]
  linarith

/-! ### The decay bound for the real columns -/

theorem integral_Z_wc_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (c : Fin N → ℝ) :
    ∫ y, D.Z y * (toL2 (∑ i, c i • D.colH1 P i x) : Plane → ℝ) y *
        (toL2 (∑ i, c i • D.colH1 P i x) : Plane → ℝ) y ≤
      ∫ y, D.Z y * (∑ i ∈ Finset.univ \ D.exc P,
        c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 := by
  set S := Finset.univ \ D.exc P
  set g : L2 := ∑ i ∈ S, c i • reL2 (D.field i x)
  have hω : (toL2 (∑ i, c i • D.colH1 P i x) : Plane → ℝ) =ᵐ[volume]
      fun y => D.α⁻¹ * (P.ψ y * ∑ i ∈ S, c i * (reL2 (D.field i x) : Plane → ℝ) y) := by
    rw [toL2_wc P hD hC hx c]
    filter_upwards [Lp.coeFn_smul D.α⁻¹
        (mulL2 P.ψ (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd g),
      coeFn_mulL2 (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd g,
      coeFn_sum_smul S c (fun i => reL2 (D.field i x))] with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  have hα : D.α⁻¹ ^ 2 ≤ 1 := by
    have h1 := hD.α_ge
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have h0 : 0 ≤ ∫ y, D.Z y * (∑ i ∈ S,
      c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hD.Z_nonneg y) (sq_nonneg _)
  calc _ = ∫ y, D.α⁻¹ ^ 2 * (D.Z y * (∑ i ∈ S,
          c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2) := by
        refine integral_congr_ae ?_
        filter_upwards [hω] with y hy
        rw [hy]
        have e : (∑ i ∈ S, c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) =
            P.ψ y * ∑ i ∈ S, c i * (reL2 (D.field i x) : Plane → ℝ) y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]
        ring
    _ = D.α⁻¹ ^ 2 * ∫ y, D.Z y * (∑ i ∈ S,
          c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 :=
        integral_const_mul _ _
    _ ≤ _ := by nlinarith

theorem siteMass_nonneg (hD : D.Hyp Cu) (i : Fin N) : 0 ≤ D.siteMass i :=
  integral_nonneg fun y => mul_nonneg (hD.Z_nonneg y) (Real.exp_pos _).le

theorem excA_nonneg (hD : D.Hyp Cu) (hC₁ : 0 ≤ P.C₁) (i : Fin N) : 0 ≤ D.excA P i := by
  unfold RealFormData.excA
  split_ifs
  · exact mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (siteMass_nonneg hD i)
  · exact le_rfl

/-- On the retained columns `C' e^{−K/16} m_i ≤ A'_i` when `C' ≤ C₁` and `c₁ ≤ 1/16`. -/
theorem sum_Zw_le_excA (hD : D.Hyp Cu) {C' : ℝ} (hC' : 0 < C') (hC₁ : C' ≤ P.C₁)
    (hc₁ : P.c₁ ≤ 1 / 16) (c : Fin N → ℝ) :
    ∑ i ∈ Finset.univ \ D.exc P, c i ^ 2 * (C' * Real.exp (-(D.K / 16)) * D.siteMass i) ≤
      ∑ i, D.excA P i * c i ^ 2 := by
  calc _ ≤ ∑ i ∈ Finset.univ \ D.exc P, D.excA P i * c i ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ∉ D.exc P := (Finset.mem_sdiff.1 hi).2
        have hle : D.siteMass i ≤ Real.exp (P.ε' * D.K) := by
          simpa [RealFormData.exc] using hi'
        have hA : D.excA P i = P.C₁ * Real.exp (-(P.c₁ * D.K)) * D.siteMass i := by
          simp [RealFormData.excA, hle]
        rw [hA]
        have hK : -(D.K / 16) ≤ -(P.c₁ * D.K) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hc₁) (zero_le_one.trans hD.K_ge)]
        have h1 : C' * Real.exp (-(D.K / 16)) ≤ P.C₁ * Real.exp (-(P.c₁ * D.K)) :=
          mul_le_mul hC₁ (Real.exp_le_exp.2 hK) (Real.exp_pos _).le (hC'.le.trans hC₁)
        have h2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (siteMass_nonneg hD i)) (sq_nonneg (c i))
        linarith
    _ ≤ ∑ i, D.excA P i * c i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          mul_nonneg (excA_nonneg P hD (hC'.le.trans hC₁) i) (sq_nonneg _)

/-! ### The embedding -/

/-- `⟪(1 − θ) f, f⟫ > 0` for `f ≠ 0`, as `θ ≤ 1/2`. -/
theorem inner_one_sub_θ_pos (hD : D.Hyp Cu) {f : L2} (hf : f ≠ 0) :
    0 < ⟪bddMulL2 (fun y => 1 - D.θ y) f, f⟫_ℝ := by
  have hθb : ∀ y, |1 - D.θ y| ≤ 1 := fun y => by
    rw [abs_le]; constructor <;> linarith [hD.θ_nonneg y, hD.θ_le y]
  have hθm : Measurable fun y => 1 - D.θ y := measurable_const.sub hD.θ_meas
  have e2 : ⟪bddMulL2 (fun y => 1 - D.θ y) f, f⟫_ℝ = ∫ y, (1 - D.θ y) * f y * f y := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bddMulL2 hθm hθb f] with y hy
    rw [hy]
  have hpos : 0 < ∫ y, f y * f y := by
    rw [← inner_eq_integral]
    exact real_inner_self_pos.2 hf
  have hle : ∫ y, 1 / 2 * (f y * f y) ≤ ∫ y, (1 - D.θ y) * f y * f y :=
    integral_mono ((integrable_mul_L2 f f).const_mul _) (integrable_bdd_mul_L2 hθm hθb f f)
      fun y => by nlinarith [hD.θ_le y, mul_self_nonneg (f y)]
  rw [integral_const_mul] at hle
  linarith

/-- The embedding at one real `x`, given the decay bound for the real columns. -/
theorem embedding_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {C' : ℝ} (hC' : 0 < C')
    (hC₁ : C' ≤ P.C₁) (hc₁ : P.c₁ ≤ 1 / 16) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d))
    (hZ : ∀ c : Fin N → ℝ, ∫ y, D.Z y * (∑ i ∈ Finset.univ \ D.exc P,
        c i * P.ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 ≤
      ∑ i ∈ Finset.univ \ D.exc P, c i ^ 2 * (C' * Real.exp (-(D.K / 16)) * D.siteMass i)) :
    formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) ≤
      formIndex (Ici 0) (D.embForm P x) := by
  have hu : 0 < Real.exp x := Real.exp_pos x
  have hα0 : D.α ≠ 0 := by linarith [hD.α_ge]
  have hFB : LTFixedRank.FormBounded D.Xκ :=
    LTFixedRank.formBounded_of_memLp one_pos hD.measurable_Xκ
      (memLp_of_compact hD.measurable_Xκ hD.bddAbove_Xκ hD.Xκ_nonneg (hasCompactSupport_Xκ hD) _)
  let wmap : (Fin N → ℝ) →ₗ[ℝ] H1 :=
    ∑ i, (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ).smulRight (D.colH1 P i x)
  have hwmap : ∀ c, wmap c = ∑ i, c i • D.colH1 P i x := fun c => by
    simp [wmap, LinearMap.sum_apply]
  let T : (Fin N → ℝ) × L2 →ₗ[ℝ] (Fin N → ℝ) × H1 :=
    LinearMap.prod (LinearMap.fst ℝ (Fin N → ℝ) L2)
      (D.α • ((Uop D (Real.exp x)).toLinearMap ∘ₗ LinearMap.snd ℝ (Fin N → ℝ) L2) +
        wmap ∘ₗ LinearMap.fst ℝ (Fin N → ℝ) L2)
  have hT : ∀ c f, T (c, f) = (c, D.α • Uop D (Real.exp x) f + ∑ i, c i • D.colH1 P i x) :=
    fun c f => by simp [T, hwmap]
  refine LTSmallExp.Comparison.formIndex_le_of_le_comp (fun a ha b hab => le_trans ha hab) T
    ?_ ?_
  · rintro ⟨c, f⟩ hne hpos hzero
    rw [hT] at hzero
    have hc : c = 0 := congrArg Prod.fst hzero
    have hv : D.α • Uop D (Real.exp x) f + ∑ i, c i • D.colH1 P i x = 0 :=
      congrArg Prod.snd hzero
    subst hc
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hv
    have hU : Uop D (Real.exp x) f = 0 := (smul_eq_zero.1 hv).resolve_left hα0
    have hf : f ≠ 0 := fun h => hne (by rw [h]; rfl)
    have hG : LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt (D.R y)) f) = 0 := by
      rw [← toL2_Uop hD hu, hU, map_zero]
    have h3 := inner_one_sub_θ_pos hD hf
    rw [Set.mem_Ici, RealFormData.realForm_self] at hpos
    simp only [hG, inner_zero_right, map_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      mul_zero, add_zero, zero_add] at hpos
    nlinarith [Real.pi_pos]
  · rintro ⟨c, f⟩
    rw [hT, RealFormData.realForm_self, embForm_self, add_sub_cancel_right,
      toBilin'_map_re_add_diag]
    dsimp only
    have e3 : innerU (Real.exp x) (D.α • Uop D (Real.exp x) f) (D.α • Uop D (Real.exp x) f) =
        D.α ^ 2 * ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f, LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt (D.R y)) f)⟫_ℝ := by
      have h1 : innerU (Real.exp x) (D.α • Uop D (Real.exp x) f) (D.α • Uop D (Real.exp x) f) =
          D.α * (D.α * innerU (Real.exp x) (Uop D (Real.exp x) f) (Uop D (Real.exp x) f)) := by
        rw [map_smul, ContinuousLinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]
      rw [h1, innerU_Uop_self hD hu]
      ring
    have hφ : toL2 (D.α • Uop D (Real.exp x) f + ∑ i, c i • D.colH1 P i x) =
        D.α • LTFixedRank.resolvent 0 (Real.exp x) (bddMulL2 (fun y => Real.sqrt (D.R y)) f) +
          toL2 (∑ i, c i • D.colH1 P i x) := by
      rw [map_add, map_smul, toL2_Uop hD hu]
    have e5 : ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f,
        ∑ i ∈ Finset.univ \ D.exc P, c i • reL2 (D.field i x)⟫_ℝ =
        D.α * ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) f, toL2 (∑ i, c i • D.colH1 P i x)⟫_ℝ := by
      rw [toL2_wc P hD hC hx c, real_inner_smul_right, inner_sqrtR_mulL2_ψ P hD hC]
      field_simp
    rw [e3, LTFixedRank.formV_apply hFB, hφ, e5]
    have hmain := main_ineq hD f
      (LTFixedRank.resolvent 0 (Real.exp x) (bddMulL2 (fun y => Real.sqrt (D.R y)) f))
      (toL2 (∑ i, c i • D.colH1 P i x))
    rw [inner_add_right, real_inner_smul_right] at hmain
    have hZ' := (integral_Z_wc_le P hD hC hx c).trans
      ((hZ c).trans (sum_Zw_le_excA P hD hC' hC₁ hc₁ c))
    have hA0 : 0 ≤ ∑ i, D.excA P i * c i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (excA_nonneg P hD (hC'.le.trans hC₁) i)
        (sq_nonneg _)
    nlinarith [Real.pi_pos]

/-- The statement of `elim_embedding`. -/
theorem elim_embedding_aux : ∀ Cu Cψ : ℝ, ∃ C₁' c₁' K₀ : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → K₀ ≤ D.K →
      ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d),
        formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) ≤
          formIndex (Ici 0) (D.embForm P x) := by
  intro Cu Cψ
  obtain ⟨C', K₀, hC', hZw⟩ := elim_Zw_bound Cu
  refine ⟨C', 1 / 16, K₀, hC', by norm_num, ?_⟩
  intro N D P hD hC hC₁ _ hc₁ hK x hx
  exact embedding_le P hD hC hC' hC₁ hc₁ hx fun c =>
    hZw N D hD hK P.ψ (c2Mult_ψ hC).measurable hC.ψ_mem hC.ψ_zero x hx _ c

end LTSmallExp.Comparison.ElimEmb
