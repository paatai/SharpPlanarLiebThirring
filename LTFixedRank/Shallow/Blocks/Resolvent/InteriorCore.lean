import LTFixedRank.Shallow.Blocks.Resolvent.Interior

/-!
# The interior estimate on one disc (paper, Section 5.4, l.586–595)

`interior_core`: the Dirichlet solution `z` of `(-Δ - W + u²) z = χF` on `B(X, 4A)` (across the
local gap, `dirichlet_solve`), the Caccioppoli bound for `ηz`, and the commutator identity give
`‖χF‖² ≤ |⟪√Y g, χz⟫| + |∫ F (2∇z·∇χ + zΔχ)|`, bounded through the form bound of `Y` on `ηz` and
the `L²` norm of `F` on the shell.
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace Interior

open CutoffH1

variable {W : Plane → ℝ} {u : ℝ}

/-- The constant of the interior estimate. -/
def interiorConst (κ K : ℝ) : ℝ :=
  Real.sqrt (8 / 5 * (2 / κ + 4 * (K ^ 2 + 3 / 8) / κ ^ 2) + 4 / κ ^ 2) +
    Real.sqrt (8 * K ^ 2 * (8 / 5 * (2 / κ + 4 * (K ^ 2 + 3 / 8) / κ ^ 2)) + 8 * K ^ 2 / κ ^ 2)

/-- The shell term of the commutator identity. -/
theorem shell_term_bound {χ η : Plane → ℝ} (hχ : χ ∈ testFunctions) (hη : η ∈ testFunctions)
    {A K B : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hχg : ∀ x, ‖gradient χ x‖ ≤ K / A) (hχl : ∀ x, |Δ χ x| ≤ K / A ^ 2)
    (hΔc : Continuous (Δ χ))
    (hshell : ∀ x, (gradient χ x ≠ 0 ∨ Δ χ x ≠ 0) → η x = 1 ∧ gradient η x = 0)
    (z F : H1)
    (hFsh : ∫⁻ x, {x | gradient χ x ≠ 0 ∨ Δ χ x ≠ 0}.indicator
      (fun x => ‖toL2 F x‖ₑ ^ 2) x ≤ ENNReal.ofReal (B ^ 2)) :
    |∫ x, toL2 F x * (2 * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x)| ≤
      B * Real.sqrt (8 * (K / A) ^ 2 * ‖grad (mulH1 hη z)‖ ^ 2 +
        2 * (K / A ^ 2) ^ 2 * ‖toL2 (mulH1 hη z)‖ ^ 2) := by
  set ηz := mulH1 hη z
  set S : Set Plane := {x | gradient χ x ≠ 0 ∨ Δ χ x ≠ 0}
  have hSm : MeasurableSet S :=
    ((isOpen_ne_fun (continuous_gradient hχ) continuous_const).union
      (isOpen_ne_fun hΔc continuous_const)).measurableSet
  set φ : Plane → ℝ := S.indicator (toL2 F)
  set ψ : Plane → ℝ := fun x =>
    2 * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x
  obtain ⟨b, hbdef⟩ : ∃ b : Plane → ℝ, b = fun x => 2 * (K / A) * ‖(grad ηz : Plane → Plane) x‖ +
      K / A ^ 2 * ‖(toL2 ηz : Plane → ℝ) x‖ := ⟨_, rfl⟩
  have hKA : 0 ≤ K / A := by positivity
  have hKA2 : 0 ≤ K / A ^ 2 := by positivity
  have hφL : MemLp φ 2 := (Lp.memLp (toL2 F)).indicator hSm.nullMeasurableSet
  have hbL : MemLp b 2 := by
    rw [hbdef]
    exact (((Lp.memLp (grad ηz)).norm.const_mul (2 * (K / A))).add
      ((Lp.memLp (toL2 ηz)).norm.const_mul (K / A ^ 2)))
  have hbx : ∀ x, b x = 2 * (K / A) * ‖(grad ηz : Plane → Plane) x‖ +
      K / A ^ 2 * ‖(toL2 ηz : Plane → ℝ) x‖ := fun x => by rw [hbdef]
  have hb0 : ∀ x, 0 ≤ b x := fun x => by rw [hbx]; positivity
  have hψS : ∀ x, x ∉ S → ψ x = 0 := fun x hx => by
    have h0 : gradient χ x = 0 ∧ Δ χ x = 0 := by
      simp only [S, Set.mem_ofPred_eq, not_or, not_not] at hx; exact hx
    simp only [ψ, h0.1, h0.2, inner_zero_right, mul_zero, add_zero]
  have hψb : ∀ᵐ x ∂volume, ‖ψ x‖ ≤ ‖b x‖ := by
    filter_upwards [toL2_mulH1 hη z, grad_mulH1 hη z] with x h1 h2
    rw [Real.norm_of_nonneg (hb0 x)]
    by_cases hx : x ∈ S
    · obtain ⟨he, hge⟩ := hshell x hx
      have e1 : (toL2 ηz : Plane → ℝ) x = toL2 z x := by rw [h1, he, one_mul]
      have e2 : (grad ηz : Plane → Plane) x = (grad z : Plane → Plane) x := by
        rw [h2, he, hge, one_smul, smul_zero, add_zero]
      have hb : b x = 2 * (K / A) * ‖(grad z : Plane → Plane) x‖ + K / A ^ 2 * ‖toL2 z x‖ := by
        rw [hbx, e1, e2]
      rw [hb]
      calc ‖ψ x‖ ≤ 2 * ‖⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ‖ +
            ‖toL2 z x‖ * ‖Δ χ x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Real.norm_two]
        _ ≤ 2 * (‖(grad z : Plane → Plane) x‖ * (K / A)) + ‖toL2 z x‖ * (K / A ^ 2) := by
            gcongr
            · exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hχg x) (norm_nonneg _))
            · rw [Real.norm_eq_abs]; exact hχl x
        _ = _ := by ring
    · rw [hψS x hx, norm_zero]; exact hb0 x
  have hψL : MemLp ψ 2 := hbL.of_le
    ((((Lp.aestronglyMeasurable (grad z)).inner
      (continuous_gradient hχ).aestronglyMeasurable).const_mul 2).add
      ((Lp.aestronglyMeasurable (toL2 z)).mul hΔc.aestronglyMeasurable)) hψb
  have hφψ : (∫ x, toL2 F x * ψ x) = ⟪hφL.toLp _, hψL.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hφL, MemLp.coeFn_toLp hψL] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial, φ]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, hψS x hx]; ring
  have hφn : ‖hφL.toLp _‖ ≤ B := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hB]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_integral_L2]
    have e : (∫ x, ((hφL.toLp _ : L2) : Plane → ℝ) x ^ 2) = ∫ x, φ x ^ 2 :=
      integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hφL] with x hx; rw [hx])
    rw [e]
    have hint : Integrable fun x => φ x ^ 2 :=
      (memLp_two_iff_integrable_sq hφL.aestronglyMeasurable).1 hφL
    have e2 : (∫⁻ x, S.indicator (fun x => ‖toL2 F x‖ₑ ^ 2) x) =
        ENNReal.ofReal (∫ x, φ x ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      simp only [φ]
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
    have hle := hFsh
    rw [e2] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  have hψn : ‖hψL.toLp _‖ ≤ Real.sqrt (8 * (K / A) ^ 2 * ‖grad ηz‖ ^ 2 +
      2 * (K / A ^ 2) ^ 2 * ‖toL2 ηz‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_integral_L2, norm_sq_eq_integral_grad, norm_sq_eq_integral_L2,
      ← integral_const_mul, ← integral_const_mul, ← integral_add
        ((integrable_sq_grad _).const_mul _) ((integrable_sq_L2 _).const_mul _)]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq
      (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (((integrable_sq_grad _).const_mul _).add ((integrable_sq_L2 _).const_mul _)) ?_
    filter_upwards [MemLp.coeFn_toLp hψL, hψb] with x h1 h2
    rw [h1]
    have h3 : ψ x ^ 2 ≤ b x ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      simpa only [Real.norm_eq_abs, sq_abs] using this
    refine h3.trans ?_
    have key : ∀ a c : ℝ, (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := fun a c => by
      nlinarith [sq_nonneg (a - c)]
    rw [hbx]
    refine (key _ _).trans (le_of_eq ?_)
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hφψ]
  refine le_trans (abs_real_inner_le_norm (hφL.toLp φ) (hψL.toLp ψ)) ?_
  exact mul_le_mul hφn hψn (norm_nonneg _) hB

set_option maxHeartbeats 1600000 in
/-- **The interior estimate on one disc** (abstract form): `F` solves the full-plane weak
equation with source `√Y g`, the Dirichlet problem on `B(X, 4A)` has the gap `κ/A²`, `W` is
form-small on the support of `η`, `Y` lives where `η = 1` inside the support of `χ`, and `F` has
`L²` norm at most `B` on the shell where `∇χ` and `Δχ` live. Then
`‖χ F‖₂ ≤ interiorConst κ K (A √M ‖g‖ + B)`. -/
theorem interior_core {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hW : BSData γ W)
    (hY : BSData γ Y) {X : Plane} {A κ K M : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) {h : ℕ}
    (hdeep : ∃ N : Submodule ℝ H1, N ≤ H10 X (4 * A) ∧ Module.finrank ℝ N = h ∧
      ∀ f ∈ N, innerU u f f - formV W f f ≤ -(κ / A ^ 2) * ‖toL2 f‖ ^ 2)
    (hgapD : ∀ F : Submodule ℝ H1, F ≤ H10 X (4 * A) → Module.finrank ℝ F = h + 1 →
      ∃ f ∈ F, f ≠ 0 ∧ κ / A ^ 2 * ‖toL2 f‖ ^ 2 ≤ innerU u f f - formV W f f)
    {χ η : Plane → ℝ} (hχ : χ ∈ testFunctions) (hη : η ∈ testFunctions)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hχsupp : tsupport χ ⊆ ball X (4 * A)) (hηsupp : tsupport η ⊆ ball X (4 * A))
    (hχg : ∀ x, ‖gradient χ x‖ ≤ K / A) (hχl : ∀ x, |Δ χ x| ≤ K / A ^ 2)
    (hΔc : Continuous (Δ χ)) (hηg : ∀ x, ‖gradient η x‖ ≤ K / A)
    (hshell : ∀ x, (gradient χ x ≠ 0 ∨ Δ χ x ≠ 0) → η x = 1 ∧ gradient η x = 0)
    (hYη : ∀ x, Y x ≠ 0 → χ x ≠ 0 → η x = 1)
    (hWη : ∀ f : H1, formV W (mulH1 hη f) (mulH1 hη f) ≤
      3 / 8 * (‖grad (mulH1 hη f)‖ ^ 2 + ‖toL2 (mulH1 hη f)‖ ^ 2 / A ^ 2))
    (hYM : ∀ f : H1, formV Y (mulH1 hη f) (mulH1 hη f) ≤
      M * (‖grad (mulH1 hη f)‖ ^ 2 + ‖toL2 (mulH1 hη f)‖ ^ 2 / A ^ 2))
    (g : L2) (hg : MemLp (fun x => Real.sqrt (Y x) * g x) 2) {F : H1}
    (hF : ∀ v, innerU u F v - formV W F v = ⟪hg.toLp _, toL2 v⟫_ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hFsh : ∫⁻ x, {x | gradient χ x ≠ 0 ∨ Δ χ x ≠ 0}.indicator
      (fun x => ‖toL2 F x‖ₑ ^ 2) x ≤ ENNReal.ofReal (B ^ 2)) :
    ‖toL2 (mulH1 hχ F)‖ ≤ interiorConst κ K * (A * Real.sqrt M * ‖g‖ + B) := by
  have hFB : FormBounded W := formBounded_of_memLp hγ hW.1 hW.2.2
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  have hA2 : 0 < A ^ 2 := by positivity
  set χF := mulH1 hχ F
  set f : L2 := toL2 χF
  obtain ⟨z, hzE, hz, hzb⟩ :=
    DirichletSolve.dirichlet_solve hγ hW (by positivity : 0 < κ / A ^ 2) hdeep hgapD f
  have hzb' : ‖toL2 z‖ ≤ 2 * A ^ 2 / κ * ‖f‖ := by
    refine hzb.trans_eq ?_; field_simp
  set ηz := mulH1 hη z
  have hηle : ∀ h : H1, ‖toL2 (mulH1 hη h)‖ ≤ ‖toL2 h‖ := fun h => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [toL2_mulH1 hη h] with x hx
    rw [hx, norm_mul, Real.norm_of_nonneg (hη01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  have hηz : ‖toL2 ηz‖ ≤ 2 * A ^ 2 / κ * ‖f‖ := (hηle z).trans hzb'
  have hcac := caccioppoli hFB hη hηsupp hη01 hA hηg hWη hz
  set G := ‖grad ηz‖
  set D1 : ℝ := 8 / 5 * (2 / κ + 4 * (K ^ 2 + 3 / 8) / κ ^ 2)
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hG : G ^ 2 ≤ D1 * A ^ 2 * ‖f‖ ^ 2 := by
    have hz0 := norm_nonneg (toL2 z)
    have h1 : ‖f‖ * ‖toL2 z‖ ≤ 2 * A ^ 2 / κ * ‖f‖ ^ 2 := by
      calc ‖f‖ * ‖toL2 z‖ ≤ ‖f‖ * (2 * A ^ 2 / κ * ‖f‖) := mul_le_mul_of_nonneg_left hzb' hf0
        _ = _ := by ring
    have h2 : ‖toL2 z‖ ^ 2 ≤ (2 * A ^ 2 / κ * ‖f‖) ^ 2 := pow_le_pow_left₀ hz0 hzb' 2
    have h3 : (K ^ 2 + 3 / 8) / A ^ 2 * ‖toL2 z‖ ^ 2 ≤
        (K ^ 2 + 3 / 8) / A ^ 2 * (2 * A ^ 2 / κ * ‖f‖) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : D1 * A ^ 2 * ‖f‖ ^ 2 = 8 / 5 * (2 * A ^ 2 / κ * ‖f‖ ^ 2 +
        (K ^ 2 + 3 / 8) / A ^ 2 * (2 * A ^ 2 / κ * ‖f‖) ^ 2) := by
      simp only [D1]; field_simp; ring
    rw [e]; linarith
  -- the commutator identity
  set K₁ := 1 + K / A + K / A ^ 2
  have hKA : 0 ≤ K / A := by positivity
  have hKA2 : 0 ≤ K / A ^ 2 := by positivity
  have hid := commutator_identity hFB hχ hχsupp (K := K₁)
    (fun x => by rw [abs_of_nonneg (hχ01 x).1]; linarith [(hχ01 x).2])
    (fun x => by linarith [hχg x]) (fun x => by linarith [hχl x]) hΔc hz hF
  have hff : ‖f‖ ^ 2 = ⟪f, toL2 χF⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
  -- the source term
  set ζ : Plane → ℝ := fun x => Real.sqrt (Y x) * (χ x * toL2 z x)
  have hηz1 := toL2_mulH1 hη z
  have hχz1 := toL2_mulH1 hχ z
  have hζle : ∀ᵐ x ∂volume, ‖ζ x‖ ≤ ‖Real.sqrt (Y x) * toL2 ηz x‖ := by
    filter_upwards [hηz1] with x hx
    rw [hx]
    by_cases hYx : Y x = 0
    · simp only [ζ, hYx, Real.sqrt_zero, zero_mul, norm_zero, le_refl]
    by_cases hχx : χ x = 0
    · simp only [ζ, hχx, zero_mul, mul_zero, norm_zero]; positivity
    rw [hYη x hYx hχx, one_mul]
    simp only [ζ, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hχ01 x).1]
    nlinarith [abs_nonneg (Real.sqrt (Y x)), abs_nonneg (toL2 z x), (hχ01 x).2,
      mul_nonneg (abs_nonneg (Real.sqrt (Y x))) (abs_nonneg (toL2 z x))]
  have hζL : MemLp ζ 2 := (memLp_sqrtMul hYok ηz).of_le
    (hY.1.sqrt.aestronglyMeasurable.mul (hχ.1.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _))) hζle
  have hterm1 : ⟪hg.toLp _, toL2 (mulH1 hχ z)⟫_ℝ ≤
      ‖g‖ * Real.sqrt (M * (G ^ 2 + ‖toL2 ηz‖ ^ 2 / A ^ 2)) := by
    have e : ⟪hg.toLp _, toL2 (mulH1 hχ z)⟫_ℝ = ⟪g, hζL.toLp _⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg, MemLp.coeFn_toLp hζL, hχz1] with x h1 h2 h3
      rw [h1, h2, h3]
      simp only [RCLike.inner_apply, conj_trivial, ζ]; ring
    rw [e]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hn : ‖hζL.toLp _‖ ^ 2 = ∫ x, ζ x ^ 2 := by
      rw [norm_sq_eq_integral_L2]
      exact integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hζL] with x hx; rw [hx])
    have hY2 : formV Y ηz ηz = ∫ x, (Real.sqrt (Y x) * toL2 ηz x) ^ 2 := by
      rw [formV_apply hYok.2.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only; rw [mul_pow, Real.sq_sqrt (hY.2.1 x)]; ring
    rw [hn]
    refine le_trans ?_ ((hY2 ▸ (hYM z)))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      ((memLp_two_iff_integrable_sq (memLp_sqrtMul hYok ηz).aestronglyMeasurable).1 (memLp_sqrtMul hYok ηz)) ?_
    filter_upwards [hζle] with x hx
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hterm2 := shell_term_bound hχ hη hA hK hB hχg hχl hΔc hshell z F hFsh
  have hsq : ∀ {X Y : ℝ}, 0 ≤ Y → X ≤ Y ^ 2 → Real.sqrt X ≤ Y := fun hY hXY =>
    (Real.sqrt_le_sqrt hXY).trans_eq (Real.sqrt_sq hY)
  set c1 := Real.sqrt (D1 + 4 / κ ^ 2)
  set c2 := Real.sqrt (8 * K ^ 2 * D1 + 8 * K ^ 2 / κ ^ 2)
  have hD1 : 0 ≤ D1 := by positivity
  have hc1 : 0 ≤ c1 := Real.sqrt_nonneg _
  have hc2 : 0 ≤ c2 := Real.sqrt_nonneg _
  have hηz2 : ‖toL2 ηz‖ ^ 2 ≤ (2 * A ^ 2 / κ * ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hηz 2
  have hb1 : Real.sqrt (M * (G ^ 2 + ‖toL2 ηz‖ ^ 2 / A ^ 2)) ≤
      Real.sqrt M * (c1 * (A * ‖f‖)) := by
    refine hsq (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt (by positivity)]
    have h1 : ‖toL2 ηz‖ ^ 2 / A ^ 2 ≤ 4 / κ ^ 2 * (A * ‖f‖) ^ 2 := by
      rw [div_le_iff₀ hA2]
      calc ‖toL2 ηz‖ ^ 2 ≤ (2 * A ^ 2 / κ * ‖f‖) ^ 2 := hηz2
        _ = 4 / κ ^ 2 * (A * ‖f‖) ^ 2 * A ^ 2 := by field_simp; ring
    have h2 : G ^ 2 ≤ D1 * (A * ‖f‖) ^ 2 := by rw [mul_pow]; linarith
    have := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hM
    nlinarith
  have hb2 : Real.sqrt (8 * (K / A) ^ 2 * G ^ 2 + 2 * (K / A ^ 2) ^ 2 * ‖toL2 ηz‖ ^ 2) ≤
      c2 * ‖f‖ := by
    refine hsq (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : 8 * (K / A) ^ 2 * G ^ 2 ≤ 8 * K ^ 2 * D1 * ‖f‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 8 * (K / A) ^ 2)
      calc 8 * (K / A) ^ 2 * G ^ 2 ≤ 8 * (K / A) ^ 2 * (D1 * A ^ 2 * ‖f‖ ^ 2) := this
        _ = _ := by field_simp
    have h2 : 2 * (K / A ^ 2) ^ 2 * ‖toL2 ηz‖ ^ 2 ≤ 8 * K ^ 2 / κ ^ 2 * ‖f‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hηz2 (by positivity : 0 ≤ 2 * (K / A ^ 2) ^ 2)
      calc 2 * (K / A ^ 2) ^ 2 * ‖toL2 ηz‖ ^ 2 ≤ 2 * (K / A ^ 2) ^ 2 *
            (2 * A ^ 2 / κ * ‖f‖) ^ 2 := this
        _ = _ := by field_simp; ring
    nlinarith
  have hmain : ‖f‖ ^ 2 ≤ ‖f‖ * (c1 * (A * Real.sqrt M * ‖g‖) + c2 * B) := by
    rw [hff, hid]
    have h1 := hterm1.trans (mul_le_mul_of_nonneg_left hb1 (norm_nonneg g))
    have h2 := (le_abs_self _).trans (hterm2.trans (mul_le_mul_of_nonneg_left hb2 hB))
    nlinarith
  have hfinal : ‖f‖ ≤ c1 * (A * Real.sqrt M * ‖g‖) + c2 * B := by
    rcases hf0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  calc ‖f‖ ≤ c1 * (A * Real.sqrt M * ‖g‖) + c2 * B := hfinal
    _ ≤ (c1 + c2) * (A * Real.sqrt M * ‖g‖ + B) := by
        have : 0 ≤ A * Real.sqrt M * ‖g‖ := by positivity
        nlinarith
    _ = interiorConst κ K * (A * Real.sqrt M * ‖g‖ + B) := by
        simp only [interiorConst, c1, c2, D1]

end Interior

end LTFixedRank
