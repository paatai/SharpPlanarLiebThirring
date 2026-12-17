import LTSmallExp.Trace.Gap
import LTSmallExp.Trace.DiscMean
import LTFixedRank.Screen.Joining.Averaged

/-!
# The smearing argument: `M^c(z) ⪰ -3U`

Paper, lines 512–515, quoted at line 717 ("`M̄_I(k₀) ≥ -CT` by the circle argument in
Lemma `trace`"). The paper smears the point `y_i = e^t x_i` on a circle; here it is smeared
uniformly on the closed disc `B_i` of radius `A_i = e^{C - ℓ_i}/4 ≤ 1/4` (as `ℓ_i ≥ C`), which is
at most a quarter of the distance from `y_i` to every other point. The doubly averaged kernel
`J⁰_ij = ⨍_{B_i} ⨍_{B_j} K₀(|z - w|)` is positive semidefinite (`LTFixedRank.avgMat_posSemidef`);
by the mean value property on discs (`lintegral_closedBall_besselK0`) its off-diagonal entries are
`c_i c_j K₀(|y_i - y_j|)` with `c_i = 2 I₁(A_i)/A_i ≥ 1`, and its diagonal entries are at most
`K₀(A_i) + C` (`LTFixedRank.disc_own_avg`). Dividing by `c_i c_j` gives a positive semidefinite
matrix with the off-diagonal entries of the Yukawa matrix and diagonal at most `log(1/A_i) + C'`.

* `yukawaMatrix_posSemidef`: a Yukawa point matrix whose diagonal dominates
  `C + log₊(1/(e^t |x_i - x_j|))` for all `j ≠ i` is positive semidefinite;
* `clipMatrix_add_posSemidef`: under the hypothesis of Lemma `trace` on `U`,
  `M^c(z) + 3U ⪰ 0` for every `z`.
-/

open Matrix MeasureTheory Metric Real

noncomputable section

namespace LTSmallExp.Trace

universe u

open LTFixedRank (besselK0 avgMat)

/-- The mean value property applied twice: for closed discs `B̄(c, A)`, `B̄(c', A')` with
`A + A' < |c - c'|`,
`∫_{B̄(c,A)} ∫_{B̄(c',A')} K₀(|z - w|) = 2π A' I₁(A') · 2π A I₁(A) K₀(|c - c'|)`. -/
theorem lintegral_closedBall_closedBall_besselK0 {c c' : Plane} {A A' : ℝ} (hA : 0 < A)
    (hA' : 0 < A') (h : A + A' < ‖c - c'‖) :
    ∫⁻ z in closedBall c A, ∫⁻ w in closedBall c' A', ENNReal.ofReal (besselK0 ‖z - w‖) =
      ENNReal.ofReal (2 * π * A' * besselI1 A') *
        ENNReal.ofReal (2 * π * A * besselI1 A * besselK0 ‖c - c'‖) := by
  have hI : 0 ≤ besselI1 A' := le_trans (by linarith) (half_mul_le_besselI1 hA'.le)
  have hin : ∀ z ∈ closedBall c A, ∫⁻ w in closedBall c' A', ENNReal.ofReal (besselK0 ‖z - w‖) =
      ENNReal.ofReal (2 * π * A' * besselI1 A') * ENNReal.ofReal (besselK0 ‖z - c'‖) := by
    intro z hz
    have hz' : A' < ‖c' - z‖ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_sub_le_norm_sub_add_norm_sub c z c'
      rw [norm_sub_rev c z] at h1
      rw [norm_sub_rev c' z]
      linarith
    have hp : 0 ≤ 2 * π * A' * besselI1 A' := by positivity
    simp_rw [norm_sub_rev z]
    rw [lintegral_closedBall_besselK0 hA' hz', ENNReal.ofReal_mul hp]
  rw [setLIntegral_congr_fun measurableSet_closedBall hin,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_closedBall_besselK0 hA (by linarith)]

/-- Off-diagonal entries of the doubly averaged kernel for discs at distance more than the sum
of their radii: `J⁰_ij = c_i c_j K₀(|x_i - x_j|)` with `c_i = 2 I₁(A_i)/A_i`. -/
theorem avgMat_apply_of_lt {m : ℕ} (x₀ : Fin m → Plane) (A : Fin m → ℝ) {i j : Fin m}
    (hi : 0 < A i) (hj : 0 < A j) (h : A i + A j < ‖x₀ i - x₀ j‖) :
    avgMat x₀ A i j =
      2 * besselI1 (A i) / A i * (2 * besselI1 (A j) / A j) * besselK0 ‖x₀ i - x₀ j‖ := by
  have hIi : 0 ≤ besselI1 (A i) := le_trans (by linarith) (half_mul_le_besselI1 hi.le)
  have hIj : 0 ≤ besselI1 (A j) := le_trans (by linarith) (half_mul_le_besselI1 hj.le)
  have hK := LTFixedRank.besselK0_nonneg ‖x₀ i - x₀ j‖
  simp only [avgMat]
  rw [lintegral_closedBall_closedBall_besselK0 hi hj h, LTFixedRank.volume_closedBall_plane_eq _ hi,
    LTFixedRank.volume_closedBall_plane_eq _ hj, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The smearing argument (paper, lines 512–515). -/
theorem yukawaMatrix_posSemidef : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (x : ι → Plane), Function.Injective x →
      ∀ (ℓ : ι → ℝ) (t : ℝ), (∀ i, C ≤ ℓ i) →
        (∀ i j, i ≠ j → C - t - Real.log ‖x i - x j‖ ≤ ℓ i) →
        (yukawaMatrix ℓ x t).PosSemidef := by
  obtain ⟨C₀, hC₀, hown⟩ := LTFixedRank.disc_own_avg
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 + 2 + C₀, by linarith, ?_⟩
  intro ι _ _ x hx ℓ t hℓ hsep
  set C := Real.log 4 + 2 + C₀ with hC
  set y : ι → Plane := fun i => Real.exp t • x i with hy
  have hyd : ∀ i j, ‖y i - y j‖ = Real.exp t * ‖x i - x j‖ := fun i j => by
    rw [hy]
    dsimp only
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  set A : ι → ℝ := fun i => Real.exp (C - ℓ i) / 4 with hAdef
  have hA : ∀ i, 0 < A i := fun i => by positivity
  have hA2 : ∀ i, A i ≤ 1 / 2 := fun i => by
    have : Real.exp (C - ℓ i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hℓ i])
    simp only [hAdef]
    linarith
  have hA4 : ∀ i j, i ≠ j → A i ≤ ‖y i - y j‖ / 4 := fun i j hij => by
    have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
    have h1 : Real.exp (C - ℓ i) ≤ Real.exp t * ‖x i - x j‖ := by
      rw [← Real.exp_log hpos, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hsep i j hij])
    rw [hyd]
    simp only [hAdef]
    linarith
  have hsum : ∀ i j, i ≠ j → A i + A j < ‖y i - y j‖ := fun i j hij => by
    have h1 := hA4 i j hij
    have h2 := hA4 j i (Ne.symm hij)
    rw [norm_sub_rev] at h2
    have := hA i
    linarith
  set c : ι → ℝ := fun i => 2 * besselI1 (A i) / A i with hcdef
  have hc1 : ∀ i, 1 ≤ c i := fun i => by
    have := half_mul_le_besselI1 (hA i).le
    simp only [hcdef]
    rw [le_div_iff₀ (hA i)]
    linarith
  have hc0 : ∀ i, 0 < c i := fun i => lt_of_lt_of_le one_pos (hc1 i)
  set e := Fintype.equivFin ι
  set J : Matrix ι ι ℝ := (avgMat (y ∘ e.symm) (A ∘ e.symm)).submatrix e e with hJdef
  have hJ : J.PosSemidef := (LTFixedRank.avgMat_posSemidef _ _ fun k => hA _).submatrix e
  have hJoff : ∀ i j, i ≠ j → J i j = c i * c j * besselK0 ‖y i - y j‖ := fun i j hij => by
    have h := avgMat_apply_of_lt (y ∘ e.symm) (A ∘ e.symm) (i := e i) (j := e j) (hA _) (hA _)
      (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hsum i j hij)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    simp only [hJdef, submatrix_apply, h, hcdef]
  have hJdiag : ∀ i, J i i ≤ besselK0 (A i) + C₀ := fun i => by
    have hb := LTFixedRank.Averaged.avgMat_bounds (y ∘ e.symm) (A ∘ e.symm) (fun k => hA _)
      (e i) (e i) (L := besselK0 (A i) - C₀) (U := besselK0 (A i) + C₀)
      (add_nonneg (LTFixedRank.besselK0_nonneg _) hC₀) fun z hz => by
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hz ⊢
        have h := hown (A i) (hA i) (hA2 i) (y i) z hz
        simp_rw [norm_sub_rev z]
        exact h
    exact hb.2
  set D : Matrix ι ι ℝ := diagonal fun i => (c i)⁻¹ with hDdef
  set Γ : Matrix ι ι ℝ := Dᴴ * J * D with hΓdef
  have hΓ : Γ.PosSemidef := hJ.conjTranspose_mul_mul_same D
  have hΓapply : ∀ i j, Γ i j = (c i)⁻¹ * J i j * (c j)⁻¹ := fun i j => by
    simp [hΓdef, hDdef, mul_diagonal, diagonal_mul]
  have hΓdiag : ∀ i, Γ i i ≤ ℓ i := fun i => by
    rw [hΓapply]
    have hJ0 : 0 ≤ J i i := hJ.diag_nonneg
    have hinv : (c i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hc1 i)
    have hinv0 : 0 ≤ (c i)⁻¹ := inv_nonneg.2 (hc0 i).le
    have hsq : (c i)⁻¹ * (c i)⁻¹ ≤ 1 := by nlinarith
    have h1 : (c i)⁻¹ * J i i * (c i)⁻¹ ≤ J i i := by
      calc (c i)⁻¹ * J i i * (c i)⁻¹ = J i i * ((c i)⁻¹ * (c i)⁻¹) := by ring
        _ ≤ J i i := mul_le_of_le_one_right hJ0 hsq
    have hK : besselK0 (A i) ≤ max 0 (Real.log (A i)⁻¹) + 2 := by
      have := LTFixedRank.abs_besselK0_sub_logPlus_le (hA i)
      linarith [le_abs_self (besselK0 (A i) - max 0 (Real.log (A i)⁻¹))]
    have hlogA : Real.log (A i)⁻¹ = Real.log 4 + (ℓ i - C) := by
      have : (A i)⁻¹ = 4 * Real.exp (ℓ i - C) := by
        simp only [hAdef]
        rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_sub]
      rw [this, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hmax : max 0 (Real.log (A i)⁻¹) = Real.log (A i)⁻¹ :=
      max_eq_right (by rw [hlogA]; linarith [hℓ i])
    rw [hmax, hlogA] at hK
    linarith [hJdiag i]
  have heq : yukawaMatrix ℓ x t = Γ + diagonal fun i => ℓ i - Γ i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [yukawaMatrix_apply_self]
    · rw [yukawaMatrix_apply_of_ne _ _ _ hij, Matrix.add_apply, diagonal_apply_ne _ hij, add_zero,
        hΓapply, hJoff i j hij, hyd]
      field_simp [(hc0 i).ne', (hc0 j).ne']
  rw [heq]
  exact hΓ.add (PosSemidef.diagonal fun i => sub_nonneg.2 (hΓdiag i))

/-- `M^c(z) ⪰ -3U` (paper, lines 512–515 and line 717), for
`U ≥ U₀ + log₊(e^{-s_i}/|x_i - x_j|)` (all `i ≠ j`) and every `z`. -/
theorem clipMatrix_add_posSemidef : ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (x : ι → Plane), Function.Injective x →
      ∀ (s : ι → ℝ) (U : ℝ), U₀ ≤ U →
        (∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U) →
        ∀ z : ℝ, (clipMatrix U s x z + (3 * U) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  obtain ⟨C, hC, hB⟩ := yukawaMatrix_posSemidef.{u}
  refine ⟨C, hC, ?_⟩
  intro ι _ _ x hx s U hU hlog z
  have heq : clipMatrix U s x z + (3 * U) • (1 : Matrix ι ι ℝ) =
      yukawaMatrix (fun i => clipDiag U s z i + 3 * U) x z := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [clipMatrix, yukawaMatrix_apply_self]
    · simp [clipMatrix, yukawaMatrix_apply_of_ne _ _ _ hij, one_apply_ne hij]
  rw [heq]
  refine hB x hx _ z (fun i => ?_) (fun i j hij => ?_)
  · have : -(2 * U) ≤ clipDiag U s z i := le_max_right _ _
    linarith
  · have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
    have h := hlog i j hij
    rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h
    have : s i - z ≤ clipDiag U s z i := le_max_left _ _
    linarith

end LTSmallExp.Trace
