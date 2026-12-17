import LTSmallExp.Comparison.Fields.Affine.Cutoff
import LTSmallExp.Comparison.Fields.Affine.Square

/-!
# The smooth part of the affine remainder

For `S = φ_R * f` and its affine Taylor polynomial `P` at `x`, on `B(x, LR)`:
`|S - P|² ≤ L⁴ (∫φ'₀)⁻¹ Σ_{a,b} ∫_{B(x,(L+1)R)} |(∂_a φ')_R * F_b|²`,
where `F_b` is any test function equal to `∂_b f` on `B̄(x, (L+3/4)R)`. The second derivatives
of `S` are `∂_a∂_b S = R⁻¹ φ'_R * ((∂_a φ')_R * ∂_b f)`, whose inner kernel has mean zero; this is
what makes the sum over the scales (paper lines 1291–1294) a square function.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-- The partial derivatives `∂_a φ'` of the bump. -/
def dbump (a : Fin 2) (y : Plane) : ℝ := fderiv ℝ bump y (ev a)

theorem bump_mem : bump ∈ testFunctions := ⟨contDiff_bump, hasCompactSupport_bump⟩

theorem fderiv_apply_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) (v : Plane) :
    (fun y => fderiv ℝ f y v) ∈ testFunctions :=
  ⟨(hf.1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const,
    hasCompactSupport_fderiv_apply hf v⟩

theorem dbump_mem (a : Fin 2) : dbump a ∈ testFunctions := fderiv_apply_mem bump_mem (ev a)

theorem support_dbump (a : Fin 2) : support (dbump a) ⊆ ball 0 (1 / 16) := by
  intro y hy
  have h1 : y ∈ support (fderiv ℝ bump) := fun h => hy (by simp [dbump, h])
  have h2 := support_fderiv_subset ℝ h1
  have h3 : tsupport bump ⊆ closedBall 0 (1 / 32) :=
    closure_minimal (support_bump.trans ball_subset_closedBall) isClosed_closedBall
  exact closedBall_subset_ball (by norm_num) (h3 h2)

theorem conv_const_mul_left (k G : Plane → ℝ) (a : ℝ) (z : Plane) :
    conv (fun t => a * k t) G z = a * conv k G z := by
  rw [conv, conv, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

/-- `∂_a ∂_b (φ_R * f) = R⁻¹ φ'_R * ((∂_a φ')_R * ∂_b f)`. -/
theorem fderiv_fderiv_smoothOp_apply {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) (a b : Fin 2) (z : Plane) :
    fderiv ℝ (fun w => fderiv ℝ (smoothOp R f) w (ev b)) z (ev a) =
      R⁻¹ * conv (dil R bump) (conv (dil R (dbump a)) (fun y => fderiv ℝ f y (ev b))) z := by
  have hGb := fderiv_apply_mem hf (ev b)
  have e1 : (fun w => fderiv ℝ (smoothOp R f) w (ev b)) =
      smoothOp R (fun y => fderiv ℝ f y (ev b)) :=
    funext fun w => fderiv_smoothOp_apply hR hf w (ev b)
  rw [e1, smoothOp]
  have hb : dil R bump ∈ testFunctions := dil_mem hR bump_mem
  have hH := conv_mem hb hGb
  rw [fderiv_conv_right_apply hb.1.continuous.locallyIntegrable (hH.1.of_le (by simp)) hH.2,
    ← conv_const_mul_right]
  congr 1
  funext w
  rw [fderiv_conv_left_apply (hb.1.of_le (by simp)) hb.2 hGb.1.continuous.locallyIntegrable,
    ← conv_const_mul_left]
  congr 1
  funext t
  rw [fderiv_dil_apply (contDiff_bump.differentiable (by simp))]
  rfl

/-- Jensen's inequality for a probability kernel: `(ρ * W)² ≤ ρ * W²`. -/
theorem sq_conv_le_conv_sq {ρ W : Plane → ℝ} (hρ : ρ ∈ testFunctions) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hW : Continuous W) (z : Plane) :
    conv ρ W z ^ 2 ≤ conv ρ (fun y => W y ^ 2) z := by
  have hρc := hρ.1.continuous
  have hpd : IsProbDensity ρ univ := ⟨hρc.measurable, hρ0, hρ1, subset_univ _⟩
  have h1 : Integrable fun t => W (z - t) * ρ t := by
    simpa only [mul_comm] using integrable_conv_integrand hρc hρ.2 hW z
  have h2 : Integrable fun t => W (z - t) ^ 2 * ρ t := by
    simpa only [mul_comm] using
      integrable_conv_integrand (G := fun y => W y ^ 2) hρc hρ.2 (hW.pow 2) z
  have := hpd.sq_integral_le h1 h2
  simp only [conv]
  simpa only [mul_comm] using this

theorem sq_fderiv_fderiv_smoothOp_le {R L : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    (a b : Fin 2) {z : Plane} (hz : z ∈ ball x (L * R)) :
    (fderiv ℝ (fun w => fderiv ℝ (smoothOp R f) w (ev b)) z (ev a)) ^ 2 ≤
      (bumpMass * R ^ 4)⁻¹ * ∫ w in ball x ((L + 1) * R), conv (dil R (dbump a)) (F b) w ^ 2 := by
  rw [fderiv_fderiv_smoothOp_apply hR hf a b z]
  set W := conv (dil R (dbump a)) (F b) with hW
  have hWm : W ∈ testFunctions := conv_mem (dil_mem hR (dbump_mem a)) (hF b)
  have hsuppd : support (dil R (dbump a)) ⊆ ball 0 (R * (1 / 16)) :=
    support_dil hR (support_dbump a)
  have hloc : conv (dil R bump) (conv (dil R (dbump a)) (fun y => fderiv ℝ f y (ev b))) z =
      conv (dil R bump) W z := by
    refine conv_congr_ball (support_dil_bump hR) fun w hw => ?_
    refine conv_congr_ball hsuppd fun v hv => (hFf b v ?_).symm
    rw [mem_ball] at hw hv hz
    rw [mem_closedBall]
    calc dist v x ≤ dist v w + dist w z + dist z x := dist_triangle4 _ _ _ _
      _ ≤ R * (1 / 16) + R / 32 + L * R := by linarith
      _ ≤ (L + 3 / 4) * R := by nlinarith
  rw [hloc]
  have hb : dil R bump ∈ testFunctions := dil_mem hR bump_mem
  have hJ := sq_conv_le_conv_sq hb (dil_nonneg bump_nonneg) (integral_dil_bump hR)
    hWm.1.continuous z
  have hW2 : Integrable fun y => W y ^ 2 := integrable_of_mem_testFunctions (sq_mem_testFunctions hWm)
  have hA := abs_conv_le_mul_setIntegral (support_dil_bump hR) (dil_nonneg bump_nonneg)
    (dil_bump_le (R := R)) hW2 z
  have hsub : ball z (R / 32) ⊆ ball x ((L + 1) * R) := by
    intro v hv
    rw [mem_ball] at hv hz ⊢
    calc dist v x ≤ dist v z + dist z x := dist_triangle _ _ _
      _ < R / 32 + L * R := add_lt_add hv hz
      _ ≤ (L + 1) * R := by nlinarith
  have hmono : ∫ u in ball z (R / 32), |W u ^ 2| ≤ ∫ u in ball x ((L + 1) * R), W u ^ 2 := by
    simp only [abs_pow, sq_abs]
    exact setIntegral_mono_set hW2.integrableOn
      (Filter.Eventually.of_forall fun u => sq_nonneg _) (Filter.Eventually.of_forall fun v hv => hsub hv)
  have hbm := bumpMass_pos
  calc (R⁻¹ * conv (dil R bump) W z) ^ 2 = (R ^ 2)⁻¹ * conv (dil R bump) W z ^ 2 := by
        rw [mul_pow, inv_pow]
    _ ≤ (R ^ 2)⁻¹ * conv (dil R bump) (fun y => W y ^ 2) z :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ (R ^ 2)⁻¹ * ((bumpMass * R ^ 2)⁻¹ * ∫ u in ball z (R / 32), |W u ^ 2|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) (by positivity)
    _ ≤ (R ^ 2)⁻¹ * ((bumpMass * R ^ 2)⁻¹ * ∫ u in ball x ((L + 1) * R), W u ^ 2) := by
        gcongr
    _ = (bumpMass * R ^ 4)⁻¹ * ∫ w in ball x ((L + 1) * R), W w ^ 2 := by
        field_simp

/-- **The smooth part near the center.** For `0 < τ ≤ L`, on `B(x, τR)`,
`|φ_R * f - P f|² ≤ τ⁴ (∫φ'₀)⁻¹ Σ_{a,b} ∫_{B(x,(L+1)R)} |(∂_a φ')_R * F_b|²`. -/
theorem sq_smoothOp_sub_affineApprox_le_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {R L τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hτL : τ ≤ L) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {y : Plane} (hy : y ∈ ball x (τ * R)) :
    (smoothOp R f y - affineApprox R x f y) ^ 2 ≤
      τ ^ 4 * bumpMass⁻¹ * ∑ a, ∑ b, ∫ z in ball x ((L + 1) * R),
        conv (dil R (dbump a)) (F b) z ^ 2 := by
  set S := smoothOp R f with hS
  have hSm : S ∈ testFunctions := smoothOp_mem hR hf
  have hLR : 0 < τ * R := by positivity
  have hsubL : ball x (τ * R) ⊆ ball x (L * R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hτL hR.le)
  set c := (bumpMass * R ^ 4)⁻¹ with hc
  have hbm := bumpMass_pos
  have hc0 : 0 ≤ c := by positivity
  set I : Fin 2 → Fin 2 → ℝ := fun a b =>
    ∫ z in ball x ((L + 1) * R), conv (dil R (dbump a)) (F b) z ^ 2 with hI
  have hI0 : ∀ a b, 0 ≤ I a b := fun a b =>
    setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  set K : Fin 2 → ℝ := fun b => Real.sqrt (∑ a, c * I a b) with hK
  have hB : Convex ℝ (ball x (τ * R)) := convex_ball x (τ * R)
  have hx : x ∈ ball x (τ * R) := mem_ball_self hLR
  have hgb_diff : ∀ b, Differentiable ℝ (fun w => fderiv ℝ S w (ev b)) := fun b =>
    (fderiv_apply_mem hSm (ev b)).1.differentiable (by simp)
  have hgb : ∀ b, ∀ z ∈ ball x (τ * R),
      ‖fderiv ℝ (fun w => fderiv ℝ S w (ev b)) z‖ ≤ K b := by
    intro b z hz
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_eq_sum]
    exact Finset.sum_le_sum fun a _ =>
      sq_fderiv_fderiv_smoothOp_le hR hf hF hFf a b (hsubL hz)
  have hmvt1 : ∀ b, ∀ z ∈ ball x (τ * R),
      |fderiv ℝ S z (ev b) - fderiv ℝ S x (ev b)| ≤ K b * ‖z - x‖ := by
    intro b z hz
    have := hB.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hgb_diff b) w) (hgb b) hx hz
    simpa [Real.norm_eq_abs] using this
  set K2 := Real.sqrt (∑ b, K b ^ 2) with hK2
  have hmvt2 : ∀ z ∈ ball x (τ * R), ‖fderiv ℝ S z - fderiv ℝ S x‖ ≤ K2 * (τ * R) := by
    intro z hz
    have hzx : ‖z - x‖ ≤ τ * R := by rw [mem_ball, dist_eq_norm] at hz; exact hz.le
    have hsq : ‖fderiv ℝ S z - fderiv ℝ S x‖ ^ 2 ≤ (K2 * (τ * R)) ^ 2 := by
      rw [norm_sq_eq_sum, mul_pow, hK2, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [sub_apply]
      have h2 : |fderiv ℝ S z (ev b) - fderiv ℝ S x (ev b)| ≤ K b * (τ * R) :=
        (hmvt1 b z hz).trans (mul_le_mul_of_nonneg_left hzx (Real.sqrt_nonneg _))
      calc (fderiv ℝ S z (ev b) - fderiv ℝ S x (ev b)) ^ 2
          = |fderiv ℝ S z (ev b) - fderiv ℝ S x (ev b)| ^ 2 := (sq_abs _).symm
        _ ≤ (K b * (τ * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = K b ^ 2 * (τ * R) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  set g : Plane → ℝ := fun w => S w - fderiv ℝ S x (w - x) with hg
  have hgd : ∀ w, HasFDerivAt g (fderiv ℝ S w - fderiv ℝ S x) w := fun w => by
    have h1 := ((hSm.1.differentiable (by simp)) w).hasFDerivAt
    have h2 : HasFDerivAt (fun w => fderiv ℝ S x (w - x)) (fderiv ℝ S x) w := by
      have := ((fderiv ℝ S x).hasFDerivAt (x := w)).sub_const (fderiv ℝ S x x)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
      simp [map_sub]
    exact h1.sub h2
  have hgb' : ∀ w ∈ ball x (τ * R), ‖fderiv ℝ g w‖ ≤ K2 * (τ * R) := fun w hw => by
    rw [(hgd w).fderiv]; exact hmvt2 w hw
  have hfin := hB.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hgd w).differentiableAt) hgb' hx hy
  have e : g y - g x = smoothOp R f y - affineApprox R x f y := by
    simp only [hg, affineApprox, hS, sub_self, map_zero]; ring
  rw [← e]
  have hyx : ‖y - x‖ ≤ τ * R := by rw [mem_ball, dist_eq_norm] at hy; exact hy.le
  have hK20 : 0 ≤ K2 := Real.sqrt_nonneg _
  have h1 : |g y - g x| ≤ K2 * (τ * R) * (τ * R) := by
    rw [← Real.norm_eq_abs]
    exact hfin.trans (mul_le_mul_of_nonneg_left hyx (by positivity))
  have hKb : ∀ b, K b ^ 2 = ∑ a, c * I a b := fun b =>
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg hc0 (hI0 a b))
  calc (g y - g x) ^ 2 = |g y - g x| ^ 2 := (sq_abs _).symm
    _ ≤ (K2 * (τ * R) * (τ * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (∑ b, K b ^ 2) * (τ ^ 4 * R ^ 4) := by
        rw [show K2 * (τ * R) * (τ * R) = K2 * (τ ^ 2 * R ^ 2) by ring, mul_pow, hK2,
          Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)]
        ring
    _ = τ ^ 4 * bumpMass⁻¹ * ∑ a, ∑ b, I a b := by
        simp only [hKb]
        rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc]
        field_simp


/-- **The smooth part.** On `B(x, LR)`,
`|φ_R * f - P f|² ≤ L⁴ (∫φ'₀)⁻¹ Σ_{a,b} ∫_{B(x,(L+1)R)} |(∂_a φ')_R * F_b|²`. -/
theorem sq_smoothOp_sub_affineApprox_le {f : Plane → ℝ} (hf : f ∈ testFunctions) {R L : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {y : Plane} (hy : y ∈ ball x (L * R)) :
    (smoothOp R f y - affineApprox R x f y) ^ 2 ≤
      L ^ 4 * bumpMass⁻¹ * ∑ a, ∑ b, ∫ z in ball x ((L + 1) * R),
        conv (dil R (dbump a)) (F b) z ^ 2 :=
  sq_smoothOp_sub_affineApprox_le_of_mem hf hR (by linarith) le_rfl hF hFf hy

end LTSmallExp.Comparison.AffineApprox
