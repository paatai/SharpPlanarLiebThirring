import Mathlib

/-!
# The capacity Cauchy–Schwarz inequality behind `(capenergy)`, abstract form

Paper, Section 3.1, the Fourier Cauchy–Schwarz step of `(capenergy)`, written without Fourier
transforms. On a real vector space `E` (later `H¹(ℝ²)`) let `a_k ≤ a_d` be symmetric nonnegative
bilinear forms (the `u`-inner products at `u = k ≤ d`) with resolvents `R_u ℓ` characterized by
`a_u (R_u ℓ) v = ℓ v` (for `R_u = (-Δ + u²)⁻¹`). The form
`Θ(ℓ, m) = ℓ (R_k m) - ℓ (R_d m)` (the kernel `G_k - G_d` between two sources) is symmetric and
positive semidefinite (`theta_nonneg`). If a source `ψ` satisfies `R_k ψ - R_d ψ = c φ`
(for a test function `φ`, `ψ = (-Δ + k²)(-Δ + d²) φ`, `c = d² - k²`), then

`(ℓ φ)² ≤ (ψ φ / c) Θ(ℓ, ℓ)`   (`sq_apply_le_theta`),

and `ψ φ = ‖Δφ‖² + (d² + k²)‖∇φ‖² + d²k²‖φ‖²` is the numerator of `𝓔(φ)`.
-/

noncomputable section

namespace LTFixedRank.CapEnergy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cauchy–Schwarz for a symmetric positive semidefinite bilinear form. -/
theorem sq_le_of_psd (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, a x y = a y x)
    (hpos : ∀ x, 0 ≤ a x x) (x y : E) : a x y ^ 2 ≤ a x x * a y y := by
  have h : ∀ t : ℝ, 0 ≤ a y y * (t * t) + (2 * a x y) * t + a x x := by
    intro t
    have := hpos (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hsymm y x] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The data: functionals `F` acting on `E` by `ev`, two forms and their resolvents. -/
structure Data (ev : F →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  ak : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  ad : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  Rk : F →ₗ[ℝ] E
  Rd : F →ₗ[ℝ] E
  ak_symm : ∀ x y, ak x y = ak y x
  ad_symm : ∀ x y, ad x y = ad y x
  ak_nonneg : ∀ x, 0 ≤ ak x x
  ak_le_ad : ∀ x, ak x x ≤ ad x x
  Rk_spec : ∀ ℓ v, ak (Rk ℓ) v = ev ℓ v
  Rd_spec : ∀ ℓ v, ad (Rd ℓ) v = ev ℓ v

variable {ev : F →ₗ[ℝ] E →ₗ[ℝ] ℝ} (D : Data ev)

namespace Data

/-- `Θ(ℓ, m) = ℓ (R_k m) - ℓ (R_d m)`. -/
def theta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ℓ m => ev ℓ (D.Rk m) - ev ℓ (D.Rd m))
    (fun a b c => by simp only [map_add, LinearMap.add_apply]; ring)
    (fun t a c => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun a b c => by simp only [map_add]; ring)
    (fun t a c => by simp only [map_smul, smul_eq_mul]; ring)

theorem theta_apply (ℓ m : F) : D.theta ℓ m = ev ℓ (D.Rk m) - ev ℓ (D.Rd m) := rfl

theorem ev_Rk_symm (ℓ m : F) : ev ℓ (D.Rk m) = ev m (D.Rk ℓ) := by
  rw [← D.Rk_spec, ← D.Rk_spec, D.ak_symm]

theorem ev_Rd_symm (ℓ m : F) : ev ℓ (D.Rd m) = ev m (D.Rd ℓ) := by
  rw [← D.Rd_spec, ← D.Rd_spec, D.ad_symm]

theorem theta_symm (ℓ m : F) : D.theta ℓ m = D.theta m ℓ := by
  rw [theta_apply, theta_apply, D.ev_Rk_symm, D.ev_Rd_symm]

/-- `Θ ≥ 0`: the dual norm at `k` dominates the dual norm at `d`. -/
theorem theta_nonneg (ℓ : F) : 0 ≤ D.theta ℓ ℓ := by
  rw [theta_apply]
  set a := D.Rk ℓ
  set b := D.Rd ℓ
  have hb : ev ℓ b = D.ad b b := (D.Rd_spec ℓ b).symm
  have ha : ev ℓ a = D.ak a a := (D.Rk_spec ℓ a).symm
  have hab : ev ℓ b = D.ak a b := (D.Rk_spec ℓ b).symm
  have hcs := sq_le_of_psd D.ak D.ak_symm D.ak_nonneg a b
  have hbb := D.ak_le_ad b
  have h0 := D.ak_nonneg a
  have h1 := D.ak_nonneg b
  rw [ha, hb]
  rw [← hab, hb] at hcs
  -- `x² ≤ A·y`, `y ≤ x` ⇒ `x ≤ A`
  by_contra hc
  push Not at hc
  have hx : 0 ≤ D.ad b b := le_trans h1 hbb
  nlinarith [mul_le_mul_of_nonneg_left hbb h0]

/-- The capacity Cauchy–Schwarz inequality. -/
theorem sq_apply_le_theta {ψ : F} {φ : E} {c : ℝ} (hc : 0 < c)
    (hψ : D.Rk ψ - D.Rd ψ = c • φ) (ℓ : F) :
    ev ℓ φ ^ 2 ≤ ev ψ φ / c * D.theta ℓ ℓ := by
  have hcs := sq_le_of_psd D.theta D.theta_symm D.theta_nonneg ℓ ψ
  have e1 : D.theta ℓ ψ = c * ev ℓ φ := by
    rw [theta_apply, ← map_sub, hψ, map_smul, smul_eq_mul]
  have e2 : D.theta ψ ψ = c * ev ψ φ := by
    rw [theta_apply, ← map_sub, hψ, map_smul, smul_eq_mul]
  rw [e1, e2] at hcs
  have hθ := D.theta_nonneg ℓ
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

end Data

end LTFixedRank.CapEnergy
