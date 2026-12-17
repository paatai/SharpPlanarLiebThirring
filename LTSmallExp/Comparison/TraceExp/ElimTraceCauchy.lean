import LTSmallExp.Comparison.TraceExp.DefsAux

/-!
# Section 10: Cauchy's estimate on the band rectangle

(paper, lines 1790–1797.) A holomorphic function on the band rectangle bounded by `M` has
derivative at most `25M/d` on the closed rectangle `|x| ≤ 0.65d`, `|y| ≤ 0.6d` (discs of radius
`d/25`), hence `‖f(z) − f(z̄)‖ ≤ 50M|y|/d` there. For a scalar function with `f(z̄) = conj f(z)`
this bounds the imaginary part: `|Im f(z)| ≤ 25M|y|/d`.
-/

open Metric Set
open scoped ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

/-- The closed rectangle `|x| ≤ 0.65d`, `|y| ≤ 0.6d`. -/
def cauchyRect (d : ℝ) : Set ℂ := {w | |w.re| ≤ 13 / 20 * d ∧ |w.im| ≤ 3 / 5 * d}

theorem convex_cauchyRect (d : ℝ) : Convex ℝ (cauchyRect d) := by
  have e : cauchyRect d = ({w : ℂ | -(13 / 20 * d) ≤ w.re} ∩ {w | w.re ≤ 13 / 20 * d}) ∩
      ({w : ℂ | -(3 / 5 * d) ≤ w.im} ∩ {w | w.im ≤ 3 / 5 * d}) := by
    ext w
    simp only [cauchyRect, mem_ofPred_eq, mem_inter_iff, abs_le]
  rw [e]
  exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

theorem conj_mem_cauchyRect {d : ℝ} {z : ℂ} (hz : z ∈ cauchyRect d) : conj z ∈ cauchyRect d := by
  obtain ⟨h1, h2⟩ := hz
  exact ⟨by simpa using h1, by simpa using h2⟩

theorem closedBall_subset_bandRect_of_mem_cauchyRect {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w ∈ cauchyRect d) :
    closedBall w (d / 25) ⊆ bandRect d := by
  intro ζ hζ
  rw [mem_closedBall, dist_eq_norm] at hζ
  obtain ⟨hx, hy⟩ := hw
  have h1 : |(ζ - w).re| ≤ d / 25 := (Complex.abs_re_le_norm _).trans hζ
  have h2 : |(ζ - w).im| ≤ d / 25 := (Complex.abs_im_le_norm _).trans hζ
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  refine ⟨?_, ?_⟩
  · calc |ζ.re| = |(ζ.re - w.re) + w.re| := by ring_nf
      _ ≤ |ζ.re - w.re| + |w.re| := abs_add_le _ _
      _ < 7 / 10 * d := by linarith
  · calc |ζ.im| = |(ζ.im - w.im) + w.im| := by ring_nf
      _ ≤ |ζ.im - w.im| + |w.im| := abs_add_le _ _
      _ < 7 / 10 * d := by linarith

theorem cauchyRect_subset_bandRect {d : ℝ} (hd : 0 < d) : cauchyRect d ⊆ bandRect d :=
  fun w hw => closedBall_subset_bandRect_of_mem_cauchyRect hd hw (mem_closedBall_self (by positivity))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's estimate: `‖f′‖ ≤ 25M/d` on the closed rectangle. -/
theorem norm_deriv_le_of_bandRect {d : ℝ} (hd : 0 < d) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (bandRect d)) {M : ℝ} (hM : ∀ w ∈ bandRect d, ‖f w‖ ≤ M)
    {w : ℂ} (hw : w ∈ cauchyRect d) : ‖deriv f w‖ ≤ 25 * M / d := by
  have hR : 0 < d / 25 := by positivity
  have hsub := closedBall_subset_bandRect_of_mem_cauchyRect hd hw
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (DifferentiableOn.diffContOnCl (by rw [closure_ball w hR.ne']; exact hf.mono hsub))
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))
  calc ‖deriv f w‖ ≤ M / (d / 25) := h
    _ = 25 * M / d := by field_simp

/-- `‖f(z) − f(z̄)‖ ≤ 50M|y|/d` on the closed rectangle. -/
theorem norm_sub_conj_le_of_bandRect {d : ℝ} (hd : 0 < d) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (bandRect d)) {M : ℝ} (hM : ∀ w ∈ bandRect d, ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ cauchyRect d) : ‖f z - f (conj z)‖ ≤ 50 * M / d * |z.im| := by
  have h := (convex_cauchyRect d).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.differentiableAt ((isOpen_bandRect d).mem_nhds
      (cauchyRect_subset_bandRect hd hw)))
    (fun w hw => norm_deriv_le_of_bandRect hd hf hM hw) (conj_mem_cauchyRect hz) hz
  have e : ‖z - conj z‖ = 2 * |z.im| := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
  rw [e] at h
  calc ‖f z - f (conj z)‖ ≤ 25 * M / d * (2 * |z.im|) := h
    _ = 50 * M / d * |z.im| := by ring

/-- For `f(z̄) = conj f(z)`: `|Im f(z)| ≤ 25M|y|/d` on the closed rectangle. -/
theorem abs_im_le_of_bandRect {d : ℝ} (hd : 0 < d) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bandRect d)) {M : ℝ} (hM : ∀ w ∈ bandRect d, ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ cauchyRect d) (hconj : f (conj z) = conj (f z)) :
    |(f z).im| ≤ 25 * M / d * |z.im| := by
  have h := norm_sub_conj_le_of_bandRect hd hf hM hz
  rw [hconj, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_two] at h
  have e : 50 * M / d * |z.im| = 2 * (25 * M / d * |z.im|) := by ring
  linarith

end LTSmallExp.Comparison
