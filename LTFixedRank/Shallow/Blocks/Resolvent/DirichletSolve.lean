import LTFixedRank.Shallow.Blocks.Resolvent.GapSolve
import LTFixedRank.Analysis.Dirichlet
import LTFixedRank.Spectral.BSBackgroundEq

/-!
# The Dirichlet problem on a disc across the local gap

On `H¹₀(B(x₀, R))` with the form `a(z, v) = ⟪z, v⟫_u - ∫ W z v`: if `a ≤ -κ ‖·‖²` on an
`h`-dimensional subspace and every `(h+1)`-dimensional subspace contains `f ≠ 0` with
`a(f, f) ≥ κ ‖f‖²`, then for every `f ∈ L²` there is `z ∈ H¹₀` with `a(z, v) = ⟪f, v⟫` on
`H¹₀` and `‖z‖₂ ≤ 2 ‖f‖₂ / κ` (`dirichlet_solve`). Compactness of `H¹₀(B) → L²` comes from the
Rellich property of `√(𝟙_B) ·` (`isCompactOperator_bsSqrt`).
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace DirichletSolve

/-- Elements of `H¹₀(B(x₀, R))` vanish a.e. outside the disc, in the weak form. -/
theorem inner_eq_zero_of_mem_H10 {x₀ : Plane} {R : ℝ} {f : H1} (hf : f ∈ H10 x₀ R) (ψ : L2)
    (hψ : ∀ᵐ x ∂volume, x ∈ ball x₀ R → ψ x = 0) : ⟪toL2 f, ψ⟫_ℝ = 0 := by
  refine H10_induction (p := fun f => ⟪toL2 f, ψ⟫_ℝ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun φ hφ => ?_) hf
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hψ, MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x h1 h2
  change ⟪(toL2 (ofTest φ) : Plane → ℝ) x, ψ x⟫_ℝ = 0
  rw [toL2_ofTest, h2]
  by_cases hx : x ∈ ball x₀ R
  · rw [h1 hx, inner_zero_right]
  · have : (φ : Plane → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφ h)
    rw [this, inner_zero_left]

theorem ae_eq_zero_of_mem_H10 {x₀ : Plane} {R : ℝ} {f : H1} (hf : f ∈ H10 x₀ R) :
    ∀ᵐ x ∂volume, x ∉ ball x₀ R → toL2 f x = 0 := by
  set ψ : L2 := ((Lp.memLp (toL2 f)).indicator (measurableSet_ball.compl.nullMeasurableSet :
    NullMeasurableSet (ball x₀ R)ᶜ volume)).toLp _
  have hψ : (ψ : Plane → ℝ) =ᵐ[volume] (ball x₀ R)ᶜ.indicator (toL2 f) := MemLp.coeFn_toLp _
  have h0 := inner_eq_zero_of_mem_H10 hf ψ (by
    filter_upwards [hψ] with x hx hxB
    rw [hx, Set.indicator_of_notMem (by simpa using hxB)])
  rw [L2.inner_def] at h0
  have hint : Integrable fun x => ⟪(toL2 f : Plane → ℝ) x, ψ x⟫_ℝ :=
    L2.integrable_inner (toL2 f) ψ
  have hnn : 0 ≤ᵐ[volume] fun x => ⟪(toL2 f : Plane → ℝ) x, ψ x⟫_ℝ := by
    filter_upwards [hψ] with x hx
    rw [hx]
    by_cases hxB : x ∈ ball x₀ R
    · rw [Set.indicator_of_notMem (by simpa using hxB), inner_zero_right]; rfl
    · rw [Set.indicator_of_mem (by simpa using hxB), real_inner_self_eq_norm_sq]
      exact sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  filter_upwards [hz, hψ] with x hx1 hx2 hxB
  rw [Pi.zero_apply, hx2, Set.indicator_of_mem (by simpa using hxB),
    real_inner_self_eq_norm_sq] at hx1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx1)

/-- `toL2` restricted to `H¹₀(B(x₀, R))` is compact. -/
theorem isCompactOperator_toL2_H10 {γ : ℝ} (hγ : 0 < γ) (x₀ : Plane) (R : ℝ) :
    IsCompactOperator (toL2 ∘L (H10 x₀ R).subtypeL) := by
  set Y : Plane → ℝ := (ball x₀ R).indicator fun _ => 1
  have hY : BSData γ Y := ⟨measurable_const.indicator measurableSet_ball,
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x,
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1
      (Or.inr (measure_ball_lt_top (μ := volume)).ne)⟩
  have hc : IsCompactOperator (sqrtMul Y) := by
    have h := (isCompactOperator_bsSqrt hγ hY one_pos).comp_clm
      ((toH1 1).symm : H1 →L[ℝ] H1u 1)
    convert h using 1
    ext1 f
    simp [bsSqrt]
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  have heq : toL2 ∘L (H10 x₀ R).subtypeL = sqrtMul Y ∘L (H10 x₀ R).subtypeL := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [BSBackgroundEq.coeFn_sqrtMul hYok (f : H1),
      ae_eq_zero_of_mem_H10 f.2] with x h1 h2
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [h1]
    by_cases hx : x ∈ ball x₀ R
    · simp [Y, hx]
    · simp [Y, hx, h2 hx]
  rw [heq]
  exact hc.comp_clm _

/-- **The Dirichlet problem across the gap.** -/
theorem dirichlet_solve {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hW : BSData γ W) {x₀ : Plane}
    {R u κ : ℝ} (hκ : 0 < κ) {h : ℕ}
    (hdeep : ∃ N : Submodule ℝ H1, N ≤ H10 x₀ R ∧ Module.finrank ℝ N = h ∧
      ∀ f ∈ N, innerU u f f - formV W f f ≤ -κ * ‖toL2 f‖ ^ 2)
    (hgapD : ∀ F : Submodule ℝ H1, F ≤ H10 x₀ R → Module.finrank ℝ F = h + 1 →
      ∃ f ∈ F, f ≠ 0 ∧ κ * ‖toL2 f‖ ^ 2 ≤ innerU u f f - formV W f f) (g : L2) :
    ∃ z ∈ H10 x₀ R, (∀ v ∈ H10 x₀ R, innerU u z v - formV W z v = ⟪g, toL2 v⟫_ℝ) ∧
      ‖toL2 z‖ ≤ 2 * ‖g‖ / κ := by
  set E := H10 x₀ R
  have : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set J : E →L[ℝ] L2 := toL2 ∘L E.subtypeL
  have hJ : IsCompactOperator J := isCompactOperator_toL2_H10 hγ x₀ R
  set a : E →L[ℝ] E →L[ℝ] ℝ := (innerU u - formV W).bilinearComp E.subtypeL E.subtypeL
  have ha : ∀ x y : E, a x y = innerU u x y - formV W x y := fun x y => rfl
  obtain ⟨C₀, hC₀⟩ := ResolventGap.exists_formV_le hγ hW.1 hW.2.1 hW.2.2
  have hgard : ∀ x : E, 1 / 2 * ‖x‖ ^ 2 ≤ a x x + (|C₀| + 1 / 2) * ‖J x‖ ^ 2 := fun x => by
    rw [ha, innerU_self]
    have h1 := hC₀ x
    have h2 : ‖x‖ ^ 2 = ‖toL2 (x : H1)‖ ^ 2 + ‖grad (x : H1)‖ ^ 2 := norm_sq_eq (x : H1)
    have h3 : J x = toL2 (x : H1) := rfl
    rw [h3, h2]
    nlinarith [le_abs_self C₀, sq_nonneg ‖toL2 (x : H1)‖, sq_nonneg u,
      mul_nonneg (sq_nonneg u) (sq_nonneg ‖toL2 (x : H1)‖)]
  have hdeepE : ∃ N : Submodule ℝ E, Module.finrank ℝ N = h ∧ ∀ x ∈ N, a x x ≤ -κ * ‖J x‖ ^ 2 := by
    obtain ⟨N, hNE, hNdim, hN⟩ := hdeep
    refine ⟨N.comap E.subtype, ?_, fun x hx => hN x hx⟩
    rw [← hNdim]; exact (Submodule.comapSubtypeEquivOfLe hNE).finrank_eq
  have hgapE : ∀ F : Submodule ℝ E, Module.finrank ℝ F = h + 1 →
      ∃ x ∈ F, x ≠ 0 ∧ κ * ‖J x‖ ^ 2 ≤ a x x := by
    intro F hF
    obtain ⟨f, hfF, hf0, hf⟩ := hgapD (F.map E.subtype) (by
      rintro _ ⟨x, -, rfl⟩; exact x.2) (by rw [Submodule.finrank_map_subtype_eq, hF])
    obtain ⟨x, hxF, rfl⟩ := Submodule.mem_map.1 hfF
    exact ⟨x, hxF, fun h0 => hf0 (by rw [h0]; rfl), hf⟩
  obtain ⟨z, hz, hzb⟩ := GapSolve.gap_solve J hJ a (fun x y => by
    rw [ha, ha, innerU_comm, formV_comm]) (by norm_num) (by positivity) hgard hκ hdeepE hgapE g
  exact ⟨z, z.2, fun v hv => hz ⟨v, hv⟩, hzb⟩

end DirichletSolve

end LTFixedRank
