import LTFixedRank.Statement

/-!
# The planar heat kernel

`heatKernel t x = (4πt)⁻¹ e^{-|x|²/(4t)}` on `ℝ²`, `t > 0`: positivity, total mass one, the
semigroup law `h_s * h_t = h_{s+t}` in the form `∫ h_s(x-a) h_t(x-b) dx = h_{s+t}(a-b)`, and the
Fourier transform `ĥ_t(ξ) = e^{-4π²t|ξ|²}` (Mathlib convention `e^{-2πi⟨x,ξ⟩}`).
-/

open MeasureTheory Set Real
open scoped FourierTransform

noncomputable section

namespace LTFixedRank

/-- The heat kernel `(4πt)⁻¹ e^{-|x|²/(4t)}` of `∂_t - Δ` on `ℝ²`. -/
def heatKernel (t : ℝ) (x : Plane) : ℝ := (4 * π * t)⁻¹ * exp (-(‖x‖ ^ 2 / (4 * t)))

namespace FreeKernel

lemma finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

private lemma cexp_gauss (B c : ℝ) (w x : Plane) :
    Complex.exp (-(B : ℂ) * (‖x‖ : ℂ) ^ 2 + (c : ℂ) * ((inner ℝ w x : ℝ) : ℂ)) =
      ((exp (-B * ‖x‖ ^ 2 + c * inner ℝ w x) : ℝ) : ℂ) := by
  push_cast; ring_nf

lemma integrable_gauss {B : ℝ} (hB : 0 < B) (c : ℝ) (w : Plane) :
    Integrable (fun x : Plane => exp (-B * ‖x‖ ^ 2 + c * inner ℝ w x)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := (B : ℂ))
    (by simpa using hB) (c : ℂ) w
  refine h.re.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.re_to_complex]
  rw [cexp_gauss, Complex.ofReal_re]

lemma integral_gauss {B : ℝ} (hB : 0 < B) (c : ℝ) (w : Plane) :
    ∫ x : Plane, exp (-B * ‖x‖ ^ 2 + c * inner ℝ w x) =
      π / B * exp (c ^ 2 * ‖w‖ ^ 2 / (4 * B)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Plane) (b := (B : ℂ))
    (by simpa using hB) (c : ℂ) w
  have e : (fun v : Plane => Complex.exp (-(B : ℂ) * (‖v‖ : ℂ) ^ 2 +
      (c : ℂ) * ((inner ℝ w v : ℝ) : ℂ))) = fun v => ((exp (-B * ‖v‖ ^ 2 + c * inner ℝ w v) : ℝ) : ℂ) :=
    funext fun v => cexp_gauss B c w v
  rw [e, integral_complex_ofReal, finrank_plane] at h
  have h2 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [h2, Complex.cpow_one] at h
  exact_mod_cast h

lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x := by
  unfold heatKernel; positivity

lemma heatKernel_eq {t : ℝ} (ht : 0 < t) (x : Plane) :
    heatKernel t x = (4 * π * t)⁻¹ * exp (-(4 * t)⁻¹ * ‖x‖ ^ 2 + 0 * inner ℝ (0 : Plane) x) := by
  unfold heatKernel
  congr 2
  rw [div_eq_inv_mul]; ring

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  have := (integrable_gauss (B := (4 * t)⁻¹) (by positivity) 0 0).const_mul (4 * π * t)⁻¹
  exact this.congr (Filter.Eventually.of_forall fun x => (heatKernel_eq ht x).symm)

lemma integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel t x = 1 := by
  simp_rw [heatKernel_eq ht]
  rw [integral_const_mul, integral_gauss (by positivity)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    exp_zero, mul_one]
  field_simp

lemma measurable_heatKernel_uncurry :
    Measurable (fun p : Plane × ℝ => heatKernel p.2 p.1) := by
  unfold heatKernel; fun_prop

/-- Semigroup law of the heat kernel. -/
lemma integral_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : Plane) :
    ∫ x, heatKernel s (x - a) * heatKernel t (x - b) = heatKernel (s + t) (a - b) := by
  rw [← integral_add_right_eq_self (fun x => heatKernel s (x - a) * heatKernel t (x - b)) b]
  set w := a - b
  set B := (4 * s)⁻¹ + (4 * t)⁻¹
  have hB : 0 < B := by positivity
  have key : ∀ x : Plane, heatKernel s (x + b - a) * heatKernel t (x + b - b) =
      ((4 * π * s)⁻¹ * (4 * π * t)⁻¹ * exp (-(‖w‖ ^ 2 / (4 * s)))) *
        exp (-B * ‖x‖ ^ 2 + (2 * s)⁻¹ * inner ℝ w x) := by
    intro x
    have hx : x + b - a = x - w := by simp only [w]; abel
    rw [hx, add_sub_cancel_right]
    unfold heatKernel
    rw [norm_sub_sq_real, real_inner_comm]
    have : ∀ A B C D : ℝ, A * exp B * (C * exp D) = A * C * exp (B + D) := by
      intro A B C D; rw [exp_add]; ring
    rw [this, mul_assoc (_ * _) (exp _) (exp _), ← exp_add]
    congr 2
    simp only [B]
    field_simp
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_gauss hB]
  unfold heatKernel
  have hst : 0 < s + t := by positivity
  have hB' : B = (s + t) / (4 * s * t) := by simp only [B]; field_simp; ring
  have hPQ : -(‖w‖ ^ 2 / (4 * s)) + (2 * s)⁻¹ ^ 2 * ‖w‖ ^ 2 / (4 * B) =
      -(‖w‖ ^ 2 / (4 * (s + t))) := by
    rw [hB']; field_simp; ring
  have hX : ∀ X Y P Q : ℝ, X * exp P * (Y * exp Q) = X * Y * exp (P + Q) := by
    intros; rw [exp_add]; ring
  rw [hX, hPQ, hB']
  field_simp

/-- Fourier transform of the heat kernel: `ĥ_t(ξ) = e^{-4π²t|ξ|²}`. -/
lemma fourier_heatKernel {t : ℝ} (ht : 0 < t) (ξ : Plane) :
    𝓕 (fun x => (heatKernel t x : ℂ)) ξ = ((exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; positivity
  have hfun : (fun x => (heatKernel t x : ℂ)) = fun x => (((4 * π * t)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [heatKernel_eq ht]
    simp only [zero_mul, add_zero]
    push_cast; ring_nf
  have hsmul : ∀ (c : ℂ) (g : Plane → ℂ), 𝓕 (fun x => c * g x) ξ = c * 𝓕 g ξ := by
    intro c g
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    congr 1; ext v; simp only [smul_eq_mul]; ring
  rw [hfun, hsmul, fourier_gaussian_innerProductSpace hb, finrank_plane]
  have h2 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [h2, Complex.cpow_one, ← mul_assoc]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  congr 1
  field_simp

end FreeKernel

end LTFixedRank
