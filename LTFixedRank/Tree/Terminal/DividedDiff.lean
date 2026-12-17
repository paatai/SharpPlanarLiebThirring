import Mathlib

/-!
# Divided differences of a fast-decaying positive function

Paper §6.4: on the real interval between two separate logs, `F = e^{rt} c_ij² / (α_i α_j)` is
positive with `(log F)' ≤ -c d̂`, hence its divided difference is at most `-c_{B₀} F(min)`, using
`(1 - e^{-κ s}) / s ≥ (1 - e^{-B}) / B` for `0 < s ≤ B`, `κ ≥ 1`.
-/

open Real Set

namespace LTFixedRank

/-- The constant `(1 - e^{-B}) / B` of the divided-difference bound. -/
noncomputable def ddConst (B : ℝ) : ℝ := (1 - exp (-B)) / B

lemma ddConst_pos {B : ℝ} (hB : 0 < B) : 0 < ddConst B :=
  div_pos (by linarith [exp_lt_one_iff.2 (neg_lt_zero.2 hB)]) hB

lemma ddConst_le_one {B : ℝ} (hB : 0 < B) : ddConst B ≤ 1 := by
  rw [ddConst, div_le_one hB]
  linarith [add_one_le_exp (-B)]

/-- Chord bound for the concave function `1 - e^{-s}`. -/
lemma ddConst_le {B s : ℝ} (hB : 0 < B) (hs : 0 < s) (hsB : s ≤ B) :
    ddConst B ≤ (1 - exp (-s)) / s := by
  have hθ0 : 0 ≤ s / B := div_nonneg hs.le hB.le
  have hθ1 : 0 ≤ 1 - s / B := by rw [sub_nonneg, div_le_one hB]; exact hsB
  have hc := convexOn_exp.2 (mem_univ (-B)) (mem_univ 0) hθ0 hθ1 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  have hsθ : s / B * -B = -s := by field_simp
  rw [hsθ] at hc
  rw [ddConst, div_le_div_iff₀ hB hs]
  have h1 := mul_le_mul_of_nonneg_left hc hB.le
  have e1 : B * (s / B * exp (-B) + (1 - s / B)) = s * exp (-B) + (B - s) := by
    field_simp
  rw [e1] at h1
  nlinarith

/-- **Divided difference of a fast-decaying positive function.** If `F > 0` on `[a, b]`,
`b - a ≤ B`, and `F' ≤ -κ F` with `κ ≥ 1`, then
`(F b - F a) / (b - a) ≤ -ddConst B · F a`. -/
theorem divided_diff_le {F F' : ℝ → ℝ} {a b B κ : ℝ} (hab : a < b) (hbB : b - a ≤ B)
    (hκ : 1 ≤ κ) (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t) (hpos : ∀ t ∈ Icc a b, 0 < F t)
    (hdec : ∀ t ∈ Icc a b, F' t ≤ -κ * F t) :
    (F b - F a) / (b - a) ≤ -(ddConst B * F a) := by
  have hB : 0 < B := lt_of_lt_of_le (sub_pos.2 hab) hbB
  set H : ℝ → ℝ := fun t => F t * exp (κ * (t - a))
  have hH : ∀ t ∈ Icc a b,
      HasDerivAt H ((F' t + κ * F t) * exp (κ * (t - a))) t := by
    intro t ht
    have he : HasDerivAt (fun t => exp (κ * (t - a))) (exp (κ * (t - a)) * κ) t := by
      have := ((hasDerivAt_id t).sub_const a).const_mul κ
      simpa using this.exp
    convert (hF t ht).mul he using 1
    ring
  have hanti : AntitoneOn H (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hH t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hH t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hH t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hdec t (interior_subset ht)])
        (exp_pos _).le
  have hHb := hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  simp only [H, sub_self, mul_zero, exp_zero, mul_one] at hHb
  set s := b - a with hs
  have hs0 : 0 < s := sub_pos.2 hab
  have hFb : F b ≤ F a * exp (-s) := by
    have hk : exp (-(κ * s)) ≤ exp (-s) := exp_le_exp.2 (by nlinarith)
    have h1 : F b = F b * exp (κ * s) * exp (-(κ * s)) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [h1]
    calc F b * exp (κ * s) * exp (-(κ * s)) ≤ F a * exp (-(κ * s)) :=
          mul_le_mul_of_nonneg_right hHb (exp_pos _).le
      _ ≤ F a * exp (-s) := mul_le_mul_of_nonneg_left hk (hpos a ⟨le_rfl, hab.le⟩).le
  have hd := ddConst_le hB hs0 hbB
  have hFa := hpos a ⟨le_rfl, hab.le⟩
  rw [div_le_iff₀ hs0]
  have : ddConst B * s ≤ 1 - exp (-s) := by
    rwa [le_div_iff₀ hs0] at hd
  nlinarith

/-- The coincident case: `F' a ≤ -ddConst B · F a`. -/
theorem deriv_le_ddConst {F F'a B κ : ℝ} (hB : 0 < B) (hκ : 1 ≤ κ) (hpos : 0 < F)
    (hdec : F'a ≤ -κ * F) : F'a ≤ -(ddConst B * F) := by
  have := ddConst_le_one hB
  nlinarith

end LTFixedRank
