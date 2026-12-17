import LTFixedRank.Tree.Terminal.Defs
import LTFixedRank.Bessel.Norms
import LTFixedRank.Complex.HalfDisc
import LTFixedRank.Complex.ArgumentPrinciple

/-!
# The relative derivative of the mixed entries (paper §6.4)

Let `F` be analytic on the strip, bounded by `A₀` there and by `ε K(e^t D)` on the real axis.
Multiplying by the entire function `e^{D e^z} (1 + D e^z)` and applying the two-constants bound on
half discs of radius `ρ = β/4` gives, for `|y| ≤ β/8`,
`|F(t + iy)| ≤ C ε^{1-κ} K(e^t D) e^{C' D |y|}`, `κ = 4|y|/(πρ)` (`halfDisc_strip_bound`).
(The paper's multiplier `√(1 + D e^z)` is replaced by `1 + D e^z`; the extra `√(1 + x)` is
absorbed by the two-sided Bessel bounds.) Consequences:

* `norm_mixed_le`: `|c(t + iy)| ≤ C K(e^t D) e^{C' D |y|}` (the case `ε = 1`);
* `norm_deriv_mixed_add_le`: `|c'(t) + P(e^t D)| ≤ C ε^{1/2} P(e^t D)`, i.e.
  `-ċ = (1 + O(ε^{1/2})) P(e^t D)`, by Cauchy's estimate on circles of radius `≍ 1/(1 + D)`.
-/

open Complex Set Metric

noncomputable section

namespace LTFixedRank

lemma isOpen_termStrip (B β : ℝ) : IsOpen (termStrip B β) := by
  have h1 : IsOpen {z : ℂ | -β < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < B + β} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < β} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

lemma mem_termStrip_of_mem_closedBall {B β t₀ : ℝ} (hβ : 0 < β) (h0 : -(β / 2) ≤ t₀)
    (h1 : t₀ ≤ B + β / 2) {r : ℝ} (hr : r ≤ β / 4) {z : ℂ} (hz : z ∈ closedBall (t₀ : ℂ) r) :
    z ∈ termStrip B β := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre := (abs_re_le_norm (z - t₀)).trans hz
  have him := (abs_im_le_norm (z - t₀)).trans hz
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at hre him
  rw [abs_le] at hre
  refine ⟨by linarith, by linarith, by linarith⟩

lemma besselK0_mul_exp_le {x : ℝ} (hx : 1 ≤ x) :
    besselK0 x * (Real.exp x * (1 + x)) ≤ 12 * √(1 + x) := by
  have h := besselK0_le_exp_ell (by linarith : 0 < x)
  rw [ell_of_one_le hx, mul_one] at h
  have hs : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 + x) * √(1 + x) = 1 + x := Real.mul_self_sqrt (by linarith)
  calc besselK0 x * (Real.exp x * (1 + x))
      ≤ 12 * (Real.exp (-x) / √(1 + x)) * (Real.exp x * (1 + x)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 12 * (Real.exp (-x) * Real.exp x) * ((1 + x) / √(1 + x)) := by ring
    _ = 12 * √(1 + x) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.div_sqrt]; ring

lemma exp_neg_div_sqrt_le_besselK0 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / √(1 + x) ≤ 3 * Real.exp 2 * besselK0 x := by
  have h := exp_ell_le_besselK0 hx
  have hell := ell_ge_one x
  have hs : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  have h2 : Real.exp (-x) / √(1 + x) ≤ Real.exp (-x) * ell x / √(1 + x) := by
    gcongr; nlinarith [Real.exp_pos (-x)]
  have h3 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have key : 3 * Real.exp 2 * (Real.exp (-2) / 3) = 1 := by linear_combination h3
  calc Real.exp (-x) / √(1 + x) ≤ Real.exp (-x) * ell x / √(1 + x) := h2
    _ = (3 * Real.exp 2 * (Real.exp (-2) / 3)) * (Real.exp (-x) * ell x / √(1 + x)) := by
        rw [key, one_mul]
    _ = 3 * Real.exp 2 * (Real.exp (-2) / 3 * (Real.exp (-x) * ell x / √(1 + x))) := by ring
    _ ≤ 3 * Real.exp 2 * besselK0 x := by gcongr

private lemma exp_neg_mul_cos_le {x K y : ℝ} (hx : 0 ≤ x) (hxK : x ≤ K) (hy : |y| ≤ 1) :
    Real.exp (-(x * Real.cos y)) ≤ Real.exp (-x) * Real.exp (K * |y|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have hy0 := abs_nonneg y
  have e : y ^ 2 = |y| * |y| := by rw [abs_mul_abs_self, sq]
  have hy2 : y ^ 2 ≤ |y| := by rw [e]; nlinarith
  have h3 : x * (1 - y ^ 2 / 2) ≤ x * Real.cos y := mul_le_mul_of_nonneg_left h1 hx
  have h4 : x * y ^ 2 ≤ x * |y| := mul_le_mul_of_nonneg_left hy2 hx
  have h5 : x * |y| ≤ K * |y| := mul_le_mul_of_nonneg_right hxK hy0
  nlinarith

private lemma norm_cexp_mul_exp (D : ℝ) (z : ℂ) :
    ‖Complex.exp (D * Complex.exp z)‖ = Real.exp (D * Real.exp z.re * Real.cos z.im) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.exp_re]; ring

private lemma re_one_add_mul_exp (D : ℝ) (z : ℂ) :
    (1 + D * Complex.exp z).re = 1 + D * Real.exp z.re * Real.cos z.im := by
  simp [Complex.mul_re, Complex.exp_re]; ring

set_option maxHeartbeats 1000000 in
/-- **Two-constants bound on the strip** (paper l. 808–817). -/
theorem halfDisc_strip_bound {B β A₀ : ℝ} (_hB : 0 ≤ B) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hA₀ : 0 ≤ A₀) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ (D ε : ℝ) (F : ℂ → ℂ), 2 * Real.exp 1 ≤ D → 0 < ε →
      ε ≤ 1 → DifferentiableOn ℂ F (termStrip B β) → (∀ z ∈ termStrip B β, ‖F z‖ ≤ A₀) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β → ‖F t‖ ≤ ε * besselK0 (Real.exp t * D)) →
      ∀ t₀ y : ℝ, -(β / 2) ≤ t₀ → t₀ ≤ B + β / 2 → |y| ≤ β / 8 →
        ‖F (t₀ + y * I)‖ ≤ C₃ * ε ^ (1 - 4 * |y| / (Real.pi * (β / 4))) *
          besselK0 (Real.exp t₀ * D) * Real.exp (C₄ * D * |y|) := by
  set ρ := β / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set C₄ := Real.exp (B + 1) * (12 / (Real.pi * ρ) + 1)
  refine ⟨72 * √3 * Real.exp 2 * (A₀ + 1), C₄, by positivity, by positivity, ?_⟩
  intro D ε F hD hε hε1 hF hFA hFr t₀ y ht0 ht1 hy
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hy1 : |y| ≤ 1 / 8 := hy.trans (by linarith)
  have hyρ : |y| ≤ ρ := hy.trans (by rw [hρ]; linarith)
  set c : ℂ := (t₀ : ℂ)
  set x := D * Real.exp t₀ with hx
  have hx0 : 0 < x := by positivity
  set X₁ := D * Real.exp (B + 1) with hX₁
  have hxX : x ≤ X₁ := by
    rw [hx, hX₁]; gcongr; linarith
  set G : ℂ → ℂ := fun z => Complex.exp (D * Complex.exp z) * (1 + D * Complex.exp z)
  set H : ℂ → ℂ := fun z => F z * G z
  have hball : closedBall c ρ ⊆ termStrip B β :=
    fun z hz => mem_termStrip_of_mem_closedBall hβ ht0 ht1 le_rfl hz
  have hHd : DifferentiableOn ℂ H (closedBall c ρ) :=
    (hF.mono hball).mul (by fun_prop)
  -- the two constants
  set a := 12 * √3 * √(1 + x) * ε with ha
  set A := 12 * √3 * (A₀ + 1) * Real.exp (3 * X₁) with hA
  have hsqx : √(1 + x) ≤ Real.exp X₁ := by
    calc √(1 + x) ≤ 1 + x := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      _ ≤ Real.exp X₁ := Real.exp_le_exp.2 hxX
  have ha0 : 0 < a := by positivity
  have haA : a ≤ A := by
    rw [ha, hA]
    have h1 : √(1 + x) * ε ≤ Real.exp X₁ * 1 := mul_le_mul hsqx hε1 hε.le (by positivity)
    have h2 : Real.exp X₁ ≤ (A₀ + 1) * Real.exp (3 * X₁) := by
      calc Real.exp X₁ ≤ Real.exp (3 * X₁) := Real.exp_le_exp.2 (by nlinarith)
        _ ≤ (A₀ + 1) * Real.exp (3 * X₁) := le_mul_of_one_le_left (by positivity) (by linarith)
    have : 12 * √3 * √(1 + x) * ε = 12 * √3 * (√(1 + x) * ε) := by ring
    rw [this]
    calc 12 * √3 * (√(1 + x) * ε) ≤ 12 * √3 * (Real.exp X₁ * 1) := by gcongr
      _ ≤ 12 * √3 * ((A₀ + 1) * Real.exp (3 * X₁)) :=
          mul_le_mul_of_nonneg_left (by linarith [h2]) (by positivity)
      _ = _ := by ring
  -- diameter bound
  have hdiam : ∀ z ∈ closedBall c ρ, z.im = c.im → ‖H z‖ ≤ a := by
    intro z hz hzim
    have hzr : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [c] at hzim ⊢; exact hzim
    set s := z.re
    have hs := hball hz
    have hsr : |s - t₀| ≤ ρ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have := (abs_re_le_norm (z - c)).trans hz
      simpa [c, s] using this
    rw [abs_le] at hsr
    set xs := D * Real.exp s
    have hxs1 : 1 ≤ xs := by
      have : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith [hsr.1, hρ, hβ1, ht0])
      have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) ≤ 2 * (Real.exp 1 * Real.exp (-1)) := by rw [he]; norm_num
        _ = (2 * Real.exp 1) * Real.exp (-1) := by ring
        _ ≤ D * Real.exp s := mul_le_mul hD this (by positivity) hD0.le
    have hxs2 : xs ≤ 3 * x := by
      have : Real.exp s ≤ 3 * Real.exp t₀ := by
        calc Real.exp s ≤ Real.exp (t₀ + ρ) := Real.exp_le_exp.2 (by linarith [hsr.2])
          _ = Real.exp ρ * Real.exp t₀ := by rw [Real.exp_add]; ring
          _ ≤ 3 * Real.exp t₀ := by
              gcongr
              calc Real.exp ρ ≤ Real.exp 1 := Real.exp_le_exp.2 (by rw [hρ]; linarith)
                _ ≤ 3 := by
                    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      calc xs = D * Real.exp s := rfl
        _ ≤ D * (3 * Real.exp t₀) := by gcongr
        _ = 3 * x := by rw [hx]; ring
    have hGs : ‖G z‖ = Real.exp xs * (1 + xs) := by
      rw [hzr]
      simp only [G]
      rw [norm_mul, norm_cexp_mul_exp]
      simp only [ofReal_re, ofReal_im, Real.cos_zero, mul_one]
      have : (1 + (D : ℂ) * Complex.exp (s : ℂ)) = ((1 + xs : ℝ) : ℂ) := by
        simp [xs, Complex.ofReal_exp]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hFs : ‖F z‖ ≤ ε * besselK0 xs := by
      rw [hzr]
      have := hFr s (by rw [← hzr]; exact hs)
      rwa [show Real.exp s * D = xs by simp [xs]; ring] at this
    calc ‖H z‖ = ‖F z‖ * ‖G z‖ := norm_mul _ _
      _ ≤ (ε * besselK0 xs) * (Real.exp xs * (1 + xs)) := by
          rw [hGs]; exact mul_le_mul_of_nonneg_right hFs (by positivity)
      _ = ε * (besselK0 xs * (Real.exp xs * (1 + xs))) := by ring
      _ ≤ ε * (12 * √(1 + xs)) := mul_le_mul_of_nonneg_left (besselK0_mul_exp_le hxs1) hε.le
      _ ≤ ε * (12 * (√3 * √(1 + x))) := by
          gcongr
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
      _ = a := by rw [ha]; ring
  -- disc bound
  have hdisc : ∀ z ∈ closedBall c ρ, ‖H z‖ ≤ A := by
    intro z hz
    have hs := hball hz
    obtain ⟨_, hzre, _⟩ := hs
    have hez : D * Real.exp z.re ≤ X₁ := by
      rw [hX₁]; gcongr; linarith
    have hcos := Real.cos_le_one z.im
    have h1 : ‖Complex.exp (D * Complex.exp z)‖ ≤ Real.exp X₁ := by
      rw [norm_cexp_mul_exp]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ D * Real.exp z.re)
      linarith
    have h2 : ‖1 + D * Complex.exp z‖ ≤ Real.exp X₁ := by
      calc ‖1 + D * Complex.exp z‖ ≤ 1 + ‖(D : ℂ) * Complex.exp z‖ := by
            simpa using norm_add_le (1 : ℂ) (D * Complex.exp z)
        _ = 1 + D * Real.exp z.re := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0.le, Complex.norm_exp]
        _ ≤ 1 + X₁ := by linarith
        _ ≤ Real.exp X₁ := by linarith [Real.add_one_le_exp X₁]
    calc ‖H z‖ = ‖F z‖ * (‖Complex.exp (D * Complex.exp z)‖ * ‖1 + D * Complex.exp z‖) := by
          simp only [H, G, norm_mul]
      _ ≤ A₀ * (Real.exp X₁ * Real.exp X₁) := by
          gcongr
          exact hFA z (hball hz)
      _ ≤ A := by
          rw [hA, ← Real.exp_add]
          have : Real.exp (X₁ + X₁) ≤ Real.exp (3 * X₁) := Real.exp_le_exp.2 (by nlinarith)
          have h12 : (1 : ℝ) ≤ 12 * √3 := by
            have : (1 : ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
            linarith
          calc A₀ * Real.exp (X₁ + X₁) ≤ (A₀ + 1) * Real.exp (3 * X₁) := by
                gcongr <;> linarith
            _ ≤ 12 * √3 * (A₀ + 1) * Real.exp (3 * X₁) := by
                rw [mul_assoc (12 * √3)]
                exact le_mul_of_one_le_left (by positivity) h12
  have hyabs : |y| ≤ ρ := hyρ
  have hhalf := norm_le_halfDisc_abs hρ0 hHd hdiam hdisc ha0 haA hyabs
  set κ := 4 * |y| / (Real.pi * ρ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    have : |y| ≤ ρ / 2 := by rw [hρ]; linarith
    nlinarith [Real.pi_gt_three]
  -- divide by the multiplier
  have hcosy : 1 / 2 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    have hy2 : y ^ 2 ≤ 1 := by
      have : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
      rwa [sq_abs] at this
    linarith
  have hGy : Real.exp (x * Real.cos y) * ((1 + x) / 2) ≤ ‖G (c + y * I)‖ := by
    have hre : (c + y * I).re = t₀ := by simp [c]
    have him : (c + y * I).im = y := by simp [c]
    simp only [G]
    rw [norm_mul, norm_cexp_mul_exp, hre, him]
    refine mul_le_mul (le_of_eq (by rw [hx])) ?_ (by positivity) (by positivity)
    · calc (1 + x) / 2 ≤ 1 + x * Real.cos y := by nlinarith
        _ = (1 + D * Complex.exp (c + y * I)).re := by
            rw [re_one_add_mul_exp, hre, him, hx]
        _ ≤ ‖1 + D * Complex.exp (c + y * I)‖ := Complex.re_le_norm _
  have hGpos : 0 < Real.exp (x * Real.cos y) * ((1 + x) / 2) := by positivity
  have hFH : ‖F (c + y * I)‖ * ‖G (c + y * I)‖ = ‖H (c + y * I)‖ := (norm_mul _ _).symm
  have hF1 : ‖F (c + y * I)‖ ≤ a ^ (1 - κ) * A ^ κ /
      (Real.exp (x * Real.cos y) * ((1 + x) / 2)) := by
    rw [le_div_iff₀ hGpos]
    calc ‖F (c + y * I)‖ * (Real.exp (x * Real.cos y) * ((1 + x) / 2))
        ≤ ‖F (c + y * I)‖ * ‖G (c + y * I)‖ := by gcongr
      _ = ‖H (c + y * I)‖ := hFH
      _ ≤ a ^ (1 - κ) * A ^ κ := by simpa [κ] using hhalf
  -- estimate the interpolated constant
  have hA0 : 0 < A := by positivity
  have hinterp : a ^ (1 - κ) * A ^ κ ≤
      12 * √3 * √(1 + x) * ((A₀ + 1) * Real.exp (3 * X₁ * κ)) * ε ^ (1 - κ) := by
    have e1 : a ^ (1 - κ) * A ^ κ = a * (A / a) ^ κ := by
      rw [Real.rpow_sub ha0, Real.rpow_one, Real.div_rpow hA0.le ha0.le]; field_simp
    have hAa : A / a ≤ (A₀ + 1) * Real.exp (3 * X₁) / ε := by
      rw [div_le_div_iff₀ ha0 hε, ha, hA]
      have h1 : (1 : ℝ) ≤ √(1 + x) := by rw [Real.one_le_sqrt]; linarith
      have : 0 ≤ 12 * √3 * (A₀ + 1) * Real.exp (3 * X₁) * ε := by positivity
      nlinarith
    have hpow : (A / a) ^ κ ≤ (A₀ + 1) * Real.exp (3 * X₁ * κ) * ε ^ (-κ) := by
      calc (A / a) ^ κ ≤ ((A₀ + 1) * Real.exp (3 * X₁) / ε) ^ κ :=
            Real.rpow_le_rpow (by positivity) hAa hκ0
        _ = (A₀ + 1) ^ κ * Real.exp (3 * X₁ * κ) * ε ^ (-κ) := by
            rw [Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) (by positivity),
              ← Real.exp_mul, Real.rpow_neg hε.le]
            ring
        _ ≤ (A₀ + 1) * Real.exp (3 * X₁ * κ) * ε ^ (-κ) := by
            gcongr
            exact Real.rpow_le_self_of_one_le (by linarith) hκ1
    rw [e1]
    calc a * (A / a) ^ κ ≤ a * ((A₀ + 1) * Real.exp (3 * X₁ * κ) * ε ^ (-κ)) := by gcongr
      _ = 12 * √3 * √(1 + x) * ((A₀ + 1) * Real.exp (3 * X₁ * κ)) * (ε * ε ^ (-κ)) := by
          rw [ha]; ring
      _ = 12 * √3 * √(1 + x) * ((A₀ + 1) * Real.exp (3 * X₁ * κ)) * ε ^ (1 - κ) := by
          rw [Real.rpow_sub hε, Real.rpow_one, Real.rpow_neg hε.le, div_eq_mul_inv]
  -- assemble
  have hxe : x ≤ Real.exp (B + 1) * D := by
    have : Real.exp t₀ ≤ Real.exp (B + 1) := Real.exp_le_exp.2 (by linarith)
    calc x = D * Real.exp t₀ := hx
      _ ≤ D * Real.exp (B + 1) := mul_le_mul_of_nonneg_left this hD0.le
      _ = Real.exp (B + 1) * D := mul_comm _ _
  have hexp := exp_neg_mul_cos_le hx0.le hxe (by linarith : |y| ≤ 1)
  have hX₁κ : 3 * X₁ * κ = (12 * Real.exp (B + 1) / (Real.pi * ρ)) * D * |y| := by
    rw [hX₁, hκ]; field_simp; ring
  have hK := exp_neg_div_sqrt_le_besselK0 hx0
  have hxeq : Real.exp t₀ * D = x := (mul_comm _ _).trans hx.symm
  have hKx : besselK0 (Real.exp t₀ * D) = besselK0 x := by rw [hxeq]
  rw [hKx]
  set Q := (A₀ + 1) * Real.exp (3 * X₁ * κ) * ε ^ (1 - κ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set sq := √(1 + x) with hsqdef
  have hsq : sq * sq = 1 + x := Real.mul_self_sqrt (by linarith)
  have hs : 0 < sq := Real.sqrt_pos.2 (by linarith)
  set ec := Real.exp (x * Real.cos y)
  have hec : 0 < ec := Real.exp_pos _
  have hstep : 12 * √3 * sq * ((A₀ + 1) * Real.exp (3 * X₁ * κ)) * ε ^ (1 - κ) /
      (ec * ((1 + x) / 2)) = 24 * √3 * Q * (Real.exp (-(x * Real.cos y)) / sq) := by
    rw [div_eq_iff (by positivity), Real.exp_neg, ← hsq, hQ]
    field_simp
    show _ = 24 * Real.exp (x * Real.cos y)
    ring
  calc ‖F (c + y * I)‖
      ≤ a ^ (1 - κ) * A ^ κ / (ec * ((1 + x) / 2)) := hF1
    _ ≤ 12 * √3 * sq * ((A₀ + 1) * Real.exp (3 * X₁ * κ)) * ε ^ (1 - κ) /
          (ec * ((1 + x) / 2)) := by gcongr
    _ = 24 * √3 * Q * (Real.exp (-(x * Real.cos y)) / sq) := hstep
    _ ≤ 24 * √3 * Q * (Real.exp (-x) * Real.exp (Real.exp (B + 1) * D * |y|) / sq) := by gcongr
    _ = 24 * √3 * Q * Real.exp (Real.exp (B + 1) * D * |y|) * (Real.exp (-x) / sq) := by ring
    _ ≤ 24 * √3 * Q * Real.exp (Real.exp (B + 1) * D * |y|) * (3 * Real.exp 2 * besselK0 x) := by
        gcongr
    _ = 72 * √3 * Real.exp 2 * (A₀ + 1) * ε ^ (1 - κ) * besselK0 x *
          (Real.exp (3 * X₁ * κ) * Real.exp (Real.exp (B + 1) * D * |y|)) := by
        rw [hQ]; ring
    _ = 72 * √3 * Real.exp 2 * (A₀ + 1) * ε ^ (1 - κ) * besselK0 x *
          Real.exp (C₄ * D * |y|) := by
        rw [← Real.exp_add, hX₁κ]
        congr 2
        simp only [C₄]; ring

/-- On the real axis `d/dz K₀(e^z D) = -P(e^t D)`. -/
theorem hasDerivAt_besselK0C_exp_mul {D : ℝ} (hD : 0 < D) (t : ℝ) :
    HasDerivAt (fun z : ℂ => besselK0C (Complex.exp z * D))
      (-(besselP (Real.exp t * D) : ℂ)) (t : ℂ) := by
  set f : ℂ → ℂ := fun z => besselK0C (Complex.exp z * D)
  have hw : 0 < (Complex.exp (t : ℂ) * D).re := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  have hf : HasDerivAt f (deriv f t) (t : ℂ) := by
    have h1 := (hasDerivAt_besselK0C hw).comp (t : ℂ) ((Complex.hasDerivAt_exp (t : ℂ)).mul_const
      (D : ℂ))
    exact h1.differentiableAt.hasDerivAt
  have hr := hf.comp_ofReal
  have hreal : HasDerivAt (fun s : ℝ => ((besselK0 (Real.exp s * D) : ℝ) : ℂ))
      ((-(besselP (Real.exp t * D)) : ℝ) : ℂ) t := by
    have hz : 0 < Real.exp t * D := by positivity
    have h1 := (hasDerivAt_besselK0_P hz).comp t ((Real.hasDerivAt_exp t).mul_const D)
    have h2 : -(besselP (Real.exp t * D) / (Real.exp t * D)) * (Real.exp t * D) =
        -besselP (Real.exp t * D) := by field_simp
    rw [h2] at h1
    exact h1.ofReal_comp
  have heq : (fun s : ℝ => f s) = fun s : ℝ => ((besselK0 (Real.exp s * D) : ℝ) : ℂ) := by
    funext s
    simp only [f]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, besselK0C_ofReal]
  rw [heq] at hr
  have := hr.unique hreal
  rw [this] at hf
  simpa using hf

private lemma one_le_exp_re_mul {B β D : ℝ} (hβ1 : β ≤ 1) (hD : 6 ≤ D) {z : ℂ}
    (hz : z ∈ termStrip B β) : 1 ≤ (Complex.exp z * D).re := by
  obtain ⟨h1, -, h3⟩ := hz
  have hre : (Complex.exp z * D).re = Real.exp z.re * Real.cos z.im * D := by
    simp [Complex.mul_re, Complex.exp_re]
  rw [hre]
  have hcos : 1 / 2 ≤ Real.cos z.im := by
    have := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have : z.im ^ 2 ≤ 1 := by
      have : |z.im| ^ 2 ≤ 1 := by nlinarith [abs_nonneg z.im]
      rwa [sq_abs] at this
    linarith
  have hexp : 1 / 3 ≤ Real.exp z.re := by
    have : Real.exp (-1) ≤ Real.exp z.re := Real.exp_le_exp.2 (by linarith)
    have h := Real.exp_one_lt_d9
    have : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
    have h3 : 1 / 3 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; norm_num at h; linarith
    linarith
  have : (1 / 3) * (1 / 2) * 6 ≤ Real.exp z.re * Real.cos z.im * D := by gcongr
  linarith

/-- Analyticity and boundedness of `K₀(e^z D)` on the strip. -/
lemma besselK0C_exp_mul_strip {B β D : ℝ} (hβ1 : β ≤ 1) (hD : 6 ≤ D) :
    DifferentiableOn ℂ (fun z : ℂ => besselK0C (Complex.exp z * D)) (termStrip B β) ∧
      ∀ z ∈ termStrip B β, ‖besselK0C (Complex.exp z * D)‖ ≤ besselK0 1 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hw : 0 < (Complex.exp z * D).re := lt_of_lt_of_le one_pos (one_le_exp_re_mul hβ1 hD hz)
    exact ((hasDerivAt_besselK0C hw).comp z ((Complex.hasDerivAt_exp z).mul_const
      (D : ℂ))).differentiableAt.differentiableWithinAt
  · refine (norm_besselK0C_le _).trans ?_
    exact besselK0_antitoneOn (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (one_le_exp_re_mul hβ1 hD hz)))
      (one_le_exp_re_mul hβ1 hD hz)

/-- `K₀(x cos y) ≤ C e^{K |y|} K₀(x)` for `x ≤ K`, `|y| ≤ 1`. -/
lemma besselK0_mul_cos_le : ∃ C > 0, ∀ x K y : ℝ, 0 < x → x ≤ K → |y| ≤ 1 →
    besselK0 (x * Real.cos y) ≤ C * Real.exp (K * |y|) * besselK0 x := by
  obtain ⟨C, hC, h⟩ := besselK0_sub_le
  refine ⟨C, hC, fun x K y hx hxK hy => ?_⟩
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have hy0 := abs_nonneg y
  have e : y ^ 2 = |y| * |y| := by rw [abs_mul_abs_self, sq]
  have hy2 : y ^ 2 ≤ |y| := by rw [e]; nlinarith
  have hcos1 := Real.cos_le_one y
  set d := x * (1 - Real.cos y)
  have hd0 : 0 ≤ d := mul_nonneg hx.le (by linarith)
  have hd2 : d ≤ x / 2 := by
    have : y ^ 2 ≤ 1 := hy2.trans hy
    nlinarith
  have hdK : d ≤ K * |y| := by
    have h3 : d ≤ x * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hx.le
    have h4 : x * y ^ 2 ≤ x * |y| := mul_le_mul_of_nonneg_left hy2 hx.le
    have h5 : x * |y| ≤ K * |y| := mul_le_mul_of_nonneg_right hxK hy0
    nlinarith
  have := h x d hx hd0 hd2
  rw [show x - d = x * Real.cos y by simp only [d]; ring] at this
  calc besselK0 (x * Real.cos y) ≤ C * Real.exp d * besselK0 x := this
    _ ≤ C * Real.exp (K * |y|) * besselK0 x := by
        gcongr
        exact besselK0_nonneg x

/-- **Complex leg bound** (paper l. 829–836, the case `ε = 1`). -/
theorem norm_mixed_le {B β C : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (hβ1 : β ≤ 1) (hC : 0 ≤ C) :
    ∃ C₇ C₄ : ℝ, 0 < C₇ ∧ 0 < C₄ ∧ ∀ (D : ℝ) (c : ℂ → ℂ), 6 ≤ D →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ besselK0 (Real.exp t * D)) →
      ∀ t₀ y : ℝ, -(β / 2) ≤ t₀ → t₀ ≤ B + β / 2 → |y| ≤ β / 8 →
        ‖c (t₀ + y * I)‖ ≤ C₇ * besselK0 (Real.exp t₀ * D) * Real.exp (C₄ * D * |y|) := by
  obtain ⟨C₃, C₄, hC₃, hC₄, hF⟩ := halfDisc_strip_bound (A₀ := C + besselK0 1) hB hβ hβ1
    (add_nonneg hC (besselK0_nonneg 1))
  obtain ⟨Cc, hCc, hcos⟩ := besselK0_mul_cos_le
  refine ⟨C₃ + Cc, C₄ + Real.exp (B + 1), by positivity, by positivity, ?_⟩
  intro D c hD hc hcC hcr t₀ y ht0 ht1 hy
  have hD' : 2 * Real.exp 1 ≤ D := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  obtain ⟨hKd, hKb⟩ := besselK0C_exp_mul_strip (B := B) hβ1 hD
  set F : ℂ → ℂ := fun z => c z - besselK0C (Complex.exp z * D)
  have hFd : DifferentiableOn ℂ F (termStrip B β) := hc.sub hKd
  have hFb : ∀ z ∈ termStrip B β, ‖F z‖ ≤ C + besselK0 1 := fun z hz =>
    (norm_sub_le _ _).trans (add_le_add (hcC z hz) (hKb z hz))
  have hFr : ∀ t : ℝ, (t : ℂ) ∈ termStrip B β → ‖F t‖ ≤ 1 * besselK0 (Real.exp t * D) := by
    intro t ht
    simp only [F]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, besselK0C_ofReal, one_mul]
    exact hcr t ht
  have h1 := hF D 1 F hD' one_pos le_rfl hFd hFb hFr t₀ y ht0 ht1 hy
  rw [Real.one_rpow, mul_one] at h1
  set x := Real.exp t₀ * D
  have hx : 0 < x := by positivity
  have hxK : x ≤ Real.exp (B + 1) * D := by
    have : Real.exp t₀ ≤ Real.exp (B + 1) := Real.exp_le_exp.2 (by linarith)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hk : ‖besselK0C (Complex.exp (t₀ + y * I) * D)‖ ≤
      Cc * Real.exp (Real.exp (B + 1) * D * |y|) * besselK0 x := by
    refine (norm_besselK0C_exp_mul_le _ D).trans ?_
    have hre : (Complex.exp ((t₀ : ℂ) + y * I)).re * D = x * Real.cos y := by
      simp [Complex.exp_re, x]; ring
    rw [hre]
    exact hcos x (Real.exp (B + 1) * D) y hx hxK (by linarith)
  have hcF : c (t₀ + y * I) = F (t₀ + y * I) + besselK0C (Complex.exp (t₀ + y * I) * D) := by
    simp only [F]; ring
  have he1 : Real.exp (C₄ * D * |y|) ≤ Real.exp ((C₄ + Real.exp (B + 1)) * D * |y|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg y, Real.exp_pos (B + 1)])
  have he2 : Real.exp (Real.exp (B + 1) * D * |y|) ≤
      Real.exp ((C₄ + Real.exp (B + 1)) * D * |y|) := by
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ C₄ * D * |y| := mul_nonneg (mul_nonneg hC₄.le (by linarith)) (abs_nonneg y)
    linarith [show (C₄ + Real.exp (B + 1)) * D * |y| =
      C₄ * D * |y| + Real.exp (B + 1) * D * |y| by ring]
  have hKx := besselK0_nonneg x
  rw [hcF]
  calc ‖F (t₀ + y * I) + besselK0C (Complex.exp (t₀ + y * I) * D)‖
      ≤ ‖F (t₀ + y * I)‖ + ‖besselK0C (Complex.exp (t₀ + y * I) * D)‖ := norm_add_le _ _
    _ ≤ C₃ * besselK0 x * Real.exp (C₄ * D * |y|) +
          Cc * Real.exp (Real.exp (B + 1) * D * |y|) * besselK0 x := add_le_add h1 hk
    _ ≤ C₃ * besselK0 x * Real.exp ((C₄ + Real.exp (B + 1)) * D * |y|) +
          Cc * Real.exp ((C₄ + Real.exp (B + 1)) * D * |y|) * besselK0 x := by gcongr
    _ = (C₃ + Cc) * besselK0 x * Real.exp ((C₄ + Real.exp (B + 1)) * D * |y|) := by ring

/-- **Relative derivative of the mixed entries** (paper l. 821–827):
`|c'(t) + P(e^t D)| ≤ C ε^{1/2} P(e^t D)`. -/
theorem norm_deriv_mixed_add_le {B β C : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hC : 0 ≤ C) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ (D ε : ℝ) (c : ℂ → ℂ), 6 ≤ D → 0 < ε → ε ≤ 1 →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ ε * besselK0 (Real.exp t * D)) →
      ∀ t₀ : ℝ, -(β / 4) ≤ t₀ → t₀ ≤ B + β / 4 →
        ‖deriv c t₀ + besselP (Real.exp t₀ * D)‖ ≤
          C₆ * ε ^ (1 / 2 : ℝ) * besselP (Real.exp t₀ * D) := by
  obtain ⟨C₃, C₄, hC₃, hC₄, hF⟩ := halfDisc_strip_bound (A₀ := C + besselK0 1) hB hβ hβ1
    (add_nonneg hC (besselK0_nonneg 1))
  obtain ⟨Cs, hCs, hsub⟩ := besselK0_sub_le
  set M₀ := C₃ * Cs * Real.exp (Real.exp (B + 1)) * Real.exp C₄
  refine ⟨M₀ * (16 / β) * (2 * Real.exp 1), by positivity, ?_⟩
  intro D ε c hD hε hε1 hc hcC hcr t₀ ht0 ht1
  have hD0 : 0 < D := by linarith
  have hD' : 2 * Real.exp 1 ≤ D := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  obtain ⟨hKd, hKb⟩ := besselK0C_exp_mul_strip (B := B) hβ1 hD
  set F : ℂ → ℂ := fun z => c z - besselK0C (Complex.exp z * D)
  have hFd : DifferentiableOn ℂ F (termStrip B β) := hc.sub hKd
  have hFb : ∀ z ∈ termStrip B β, ‖F z‖ ≤ C + besselK0 1 := fun z hz =>
    (norm_sub_le _ _).trans (add_le_add (hcC z hz) (hKb z hz))
  have hFr : ∀ t : ℝ, (t : ℂ) ∈ termStrip B β → ‖F t‖ ≤ ε * besselK0 (Real.exp t * D) := by
    intro t ht
    simp only [F]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, besselK0C_ofReal]
    exact hcr t ht
  set x := Real.exp t₀ * D with hx
  have hx0 : 0 < x := by positivity
  set r₀ := β / (16 * (1 + D)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀β : r₀ ≤ β / 16 := by
    rw [hr₀]; apply div_le_div_of_nonneg_left hβ.le (by norm_num); nlinarith
  have hDr₀ : D * r₀ ≤ β / 16 := by
    rw [hr₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- bound on the Cauchy circle
  have hbound : ∀ z ∈ closedBall (t₀ : ℂ) r₀,
      ‖F z‖ ≤ M₀ * ε ^ (1 / 2 : ℝ) * besselK0 x := by
    intro z hz
    have hz' : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - t₀| ≤ r₀ := by
      have := (abs_re_le_norm (z - t₀)).trans hz; simpa using this
    have him : |z.im| ≤ r₀ := by
      have := (abs_im_le_norm (z - t₀)).trans hz; simpa using this
    rw [abs_le] at hre
    have hcen1 : -(β / 2) ≤ z.re := by linarith
    have hcen2 : z.re ≤ B + β / 2 := by linarith
    have hy : |z.im| ≤ β / 8 := by linarith
    have h1 := hF D ε F hD' hε hε1 hFd hFb hFr z.re z.im hcen1 hcen2 hy
    rw [← hz'] at h1
    -- the exponent
    have hκ : 1 / 2 ≤ 1 - 4 * |z.im| / (Real.pi * (β / 4)) := by
      have : 4 * |z.im| / (Real.pi * (β / 4)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have hεκ : ε ^ (1 - 4 * |z.im| / (Real.pi * (β / 4))) ≤ ε ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 hκ
    have hexp : Real.exp (C₄ * D * |z.im|) ≤ Real.exp C₄ := by
      apply Real.exp_le_exp.2
      have : D * |z.im| ≤ 1 := by nlinarith [abs_nonneg z.im]
      nlinarith
    -- move the Bessel argument to the centre
    have hK : besselK0 (Real.exp z.re * D) ≤ Cs * Real.exp (Real.exp (B + 1)) * besselK0 x := by
      set d := x * (1 - Real.exp (-r₀))
      have hed : Real.exp (-r₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hd0 : 0 ≤ d := mul_nonneg hx0.le (by linarith)
      have hr1 : 1 - Real.exp (-r₀) ≤ r₀ := by linarith [Real.add_one_le_exp (-r₀)]
      have hd2 : d ≤ x / 2 := by
        have : r₀ ≤ 1 / 2 := by linarith
        nlinarith
      have hdB : d ≤ Real.exp (B + 1) := by
        have hxB : x ≤ Real.exp (B + 1) * D := by
          have : Real.exp t₀ ≤ Real.exp (B + 1) := Real.exp_le_exp.2 (by linarith)
          exact mul_le_mul_of_nonneg_right this hD0.le
        calc d ≤ x * r₀ := mul_le_mul_of_nonneg_left hr1 hx0.le
          _ ≤ Real.exp (B + 1) * D * r₀ := mul_le_mul_of_nonneg_right hxB hr₀0.le
          _ ≤ Real.exp (B + 1) * 1 := by
              rw [mul_assoc]; gcongr; linarith
          _ = Real.exp (B + 1) := mul_one _
      have hmono : x - d ≤ Real.exp z.re * D := by
        have : x - d = Real.exp (t₀ - r₀) * D := by
          simp only [d, hx, Real.exp_sub, Real.exp_neg]; field_simp; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hD0.le
      have hpos : 0 < x - d := by linarith
      calc besselK0 (Real.exp z.re * D) ≤ besselK0 (x - d) :=
            besselK0_antitoneOn (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 (by positivity)) hmono
        _ ≤ Cs * Real.exp d * besselK0 x := hsub x d hx0 hd0 hd2
        _ ≤ Cs * Real.exp (Real.exp (B + 1)) * besselK0 x := by
            gcongr
            exact besselK0_nonneg x
    have hK0 := besselK0_nonneg (Real.exp z.re * D)
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεκ hC₃.le) hK0
    have e2 : C₃ * ε ^ (1 / 2 : ℝ) * besselK0 (Real.exp z.re * D) ≤
        C₃ * ε ^ (1 / 2 : ℝ) * (Cs * Real.exp (Real.exp (B + 1)) * besselK0 x) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have hKx0 := besselK0_nonneg x
    calc ‖F z‖ ≤ C₃ * ε ^ (1 - 4 * |z.im| / (Real.pi * (β / 4))) *
          besselK0 (Real.exp z.re * D) * Real.exp (C₄ * D * |z.im|) := h1
      _ ≤ C₃ * ε ^ (1 / 2 : ℝ) * (Cs * Real.exp (Real.exp (B + 1)) * besselK0 x) *
          Real.exp C₄ :=
        mul_le_mul (e1.trans e2) hexp (by positivity)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) hKx0))
      _ = M₀ * ε ^ (1 / 2 : ℝ) * besselK0 x := by simp only [M₀]; ring
  have hcauchy := norm_deriv_le_of_closedBall hr₀0
    (hFd.mono fun z hz => mem_termStrip_of_mem_closedBall hβ (by linarith) (by linarith)
      (by linarith) hz) hbound
  -- identify the derivative
  have hct : HasDerivAt c (deriv c t₀) (t₀ : ℂ) :=
    (hc.differentiableAt ((isOpen_termStrip B β).mem_nhds
      (mem_termStrip_of_mem_closedBall hβ (by linarith) (by linarith) le_rfl
        (mem_closedBall_self (by positivity))))).hasDerivAt
  have hkt := hasDerivAt_besselK0C_exp_mul hD0 t₀
  have hFt : deriv F t₀ = deriv c t₀ + besselP x := by
    have := (hct.sub hkt).deriv
    rw [show (c - fun z => besselK0C (Complex.exp z * D)) = F from rfl] at this
    rw [this]; simp [x]
  rw [show besselP (Real.exp t₀ * D) = besselP x from rfl, ← hFt]
  have hP := mul_besselK0_le_besselP hx0
  have hDx : 1 + D ≤ 2 * Real.exp 1 * x := by
    have : Real.exp (-1) ≤ Real.exp t₀ := Real.exp_le_exp.2 (by linarith)
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h1 : D ≤ Real.exp 1 * x := by
      calc D = Real.exp 1 * Real.exp (-1) * D := by rw [he, one_mul]
        _ ≤ Real.exp 1 * Real.exp t₀ * D := by gcongr
        _ = Real.exp 1 * x := by rw [hx]; ring
    nlinarith [Real.add_one_le_exp 1]
  have hKx := besselK0_nonneg x
  have hεh : 0 ≤ ε ^ (1 / 2 : ℝ) := by positivity
  calc ‖deriv F t₀‖ ≤ M₀ * ε ^ (1 / 2 : ℝ) * besselK0 x / r₀ := hcauchy
    _ = M₀ * ε ^ (1 / 2 : ℝ) * (16 / β) * ((1 + D) * besselK0 x) := by
        rw [hr₀]; field_simp
    _ ≤ M₀ * ε ^ (1 / 2 : ℝ) * (16 / β) * (2 * Real.exp 1 * (x * besselK0 x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (1 + D) * besselK0 x ≤ (2 * Real.exp 1 * x) * besselK0 x :=
              mul_le_mul_of_nonneg_right hDx hKx
          _ = 2 * Real.exp 1 * (x * besselK0 x) := by ring
    _ ≤ M₀ * ε ^ (1 / 2 : ℝ) * (16 / β) * (2 * Real.exp 1 * besselP x) := by gcongr
    _ = M₀ * (16 / β) * (2 * Real.exp 1) * ε ^ (1 / 2 : ℝ) * besselP x := by ring

end LTFixedRank
