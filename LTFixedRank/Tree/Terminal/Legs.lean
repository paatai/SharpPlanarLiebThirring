import LTFixedRank.Tree.Terminal.Defs
import LTFixedRank.Bessel.Norms

/-!
# Sizes of legs on the contours (paper §6.4, "short leg / long leg")

The weight `legW K₀ D z = K(e^{re z} D) e^{K₀ (1 + D) |im z|}` bounds both the mixed entries
(complex leg bound) and the summands of the column bound `colW`. Near the real axis
(`re z ≥ -ρ`, `|im z| ≤ ρ`, `K₀ ρ ≤ 1/8`) every leg is at most `12 e^{-D/4}` (`legW_le`). Near a
site `ℓ` (`|z - ℓ| ≲ ρ` with `d ρ ≤ P`), a leg is at most `C_A K(e^ℓ D) + 12 e^{-A d/4}`
(`legW_le_site`): short legs (`D ≤ A d`) lose a bounded factor, long legs are exponentially small.
-/

open Real

noncomputable section

namespace LTFixedRank

/-- The leg weight `K(e^{re z} D) e^{K₀ (1 + D) |im z|}`. -/
def legW (K₀ D : ℝ) (z : ℂ) : ℝ := besselK0 (Real.exp z.re * D) * Real.exp (K₀ * (1 + D) * |z.im|)

lemma colW_eq {n : ℕ} (D : Fin n → Fin n → ℝ) (C : ℝ) (i : Fin n) (z : ℂ) :
    colW D C i z = ∑ k ∈ Finset.univ.erase i, legW C (D i k) z := rfl

lemma legW_nonneg (K₀ D : ℝ) (z : ℂ) : 0 ≤ legW K₀ D z :=
  mul_nonneg (besselK0_nonneg _) (Real.exp_pos _).le

lemma besselK0_le_twelve_exp {x : ℝ} (hx : 1 ≤ x) : besselK0 x ≤ 12 * Real.exp (-x) := by
  have h := besselK0_le_exp_ell (by linarith : 0 < x)
  rw [ell_of_one_le hx, mul_one] at h
  have hs : 1 ≤ √(1 + x) := by rw [Real.one_le_sqrt]; linarith
  calc besselK0 x ≤ 12 * (Real.exp (-x) / √(1 + x)) := h
    _ ≤ 12 * Real.exp (-x) := by
        gcongr
        exact div_le_self (Real.exp_pos _).le hs

lemma half_le_exp_neg {ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) : 1 / 2 ≤ Real.exp (-ρ) := by
  have := Real.add_one_le_exp (-ρ); linarith

/-- **Every leg near the real axis is exponentially small.** -/
lemma legW_le {K₀ ρ D : ℝ} (hK₀ : 0 ≤ K₀) (hρ1 : ρ ≤ 1 / 2) (hKρ : K₀ * ρ ≤ 1 / 8)
    (hD : 2 ≤ D) {z : ℂ} (hre : -ρ ≤ z.re) (him : |z.im| ≤ ρ) :
    legW K₀ D z ≤ 12 * Real.exp (-(D / 4)) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans him
  have hx : D / 2 ≤ Real.exp z.re * D := by
    have := (half_le_exp_neg hρ1).trans (Real.exp_le_exp.2 hre)
    nlinarith
  have hK : besselK0 (Real.exp z.re * D) ≤ 12 * Real.exp (-(D / 2)) :=
    (besselK0_antitoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) hx).trans
      (besselK0_le_twelve_exp (by linarith))
  have he : Real.exp (K₀ * (1 + D) * |z.im|) ≤ Real.exp (D / 4) := by
    apply Real.exp_le_exp.2
    have h1 : K₀ * |z.im| ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left him hK₀) hKρ
    have : K₀ * (1 + D) * |z.im| = (1 + D) * (K₀ * |z.im|) := by ring
    rw [this]
    nlinarith
  calc legW K₀ D z ≤ 12 * Real.exp (-(D / 2)) * Real.exp (D / 4) :=
        mul_le_mul hK he (Real.exp_pos _).le (by positivity)
    _ = 12 * Real.exp (-(D / 4)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **Legs near a site.** -/
lemma legW_le_site {K₀ B P A : ℝ} (hK₀ : 0 ≤ K₀) (hB : 0 ≤ B) (hP : 0 ≤ P) (hA : 0 ≤ A) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ (d D ℓ ρ : ℝ) (z : ℂ), 0 ≤ ℓ → ℓ ≤ B → 2 ≤ d → d ≤ D →
      ρ ≤ 1 / 2 → K₀ * ρ ≤ 1 / 8 → d * ρ ≤ P → |z.re - ℓ| ≤ ρ → |z.im| ≤ ρ →
      legW K₀ D z ≤ C_A * besselK0 (Real.exp ℓ * D) + 12 * Real.exp (-(A * d / 4)) := by
  obtain ⟨Cs, hCs, hsub⟩ := besselK0_sub_le
  refine ⟨Cs * Real.exp (Real.exp B * A * P) * (Real.exp (1 / 8) * Real.exp (K₀ * A * P)),
    by positivity, ?_⟩
  intro d D ℓ ρ z hℓ0 hℓB hd hdD hρ1 hKρ hdρ hre him
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans him
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  have hKnn : 0 ≤ besselK0 (Real.exp ℓ * D) := besselK0_nonneg _
  by_cases hshort : D ≤ A * d
  · -- short leg
    have hDρ : D * ρ ≤ A * P := by nlinarith
    set x := Real.exp ℓ * D
    have hx : 0 < x := mul_pos (Real.exp_pos _) (by linarith)
    set dd := x * (1 - Real.exp (-ρ))
    have hed : Real.exp (-ρ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hdd0 : 0 ≤ dd := mul_nonneg hx.le (by linarith)
    have hr1 : 1 - Real.exp (-ρ) ≤ ρ := by linarith [Real.add_one_le_exp (-ρ)]
    have hdd2 : dd ≤ x / 2 := by nlinarith
    have hddB : dd ≤ Real.exp B * A * P := by
      have hxB : x ≤ Real.exp B * D :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hℓB) (by linarith)
      calc dd ≤ x * ρ := mul_le_mul_of_nonneg_left hr1 hx.le
        _ ≤ Real.exp B * D * ρ := mul_le_mul_of_nonneg_right hxB hρ0
        _ = Real.exp B * (D * ρ) := by ring
        _ ≤ Real.exp B * (A * P) := by gcongr
        _ = Real.exp B * A * P := by ring
    have hmono : x - dd ≤ Real.exp z.re * D := by
      have : x - dd = Real.exp (ℓ - ρ) * D := by
        simp only [dd, x, Real.exp_sub, Real.exp_neg]; field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by linarith)
    have hK : besselK0 (Real.exp z.re * D) ≤ Cs * Real.exp (Real.exp B * A * P) * besselK0 x :=
      calc besselK0 (Real.exp z.re * D) ≤ besselK0 (x - dd) :=
            besselK0_antitoneOn (Set.mem_Ioi.2 (by linarith))
              (Set.mem_Ioi.2 (mul_pos (Real.exp_pos _) (by linarith))) hmono
        _ ≤ Cs * Real.exp dd * besselK0 x := hsub x dd hx hdd0 hdd2
        _ ≤ Cs * Real.exp (Real.exp B * A * P) * besselK0 x := by gcongr
    have he : Real.exp (K₀ * (1 + D) * |z.im|) ≤ Real.exp (1 / 8) * Real.exp (K₀ * A * P) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : K₀ * |z.im| ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left him hK₀) hKρ
      have h2 : K₀ * D * |z.im| ≤ K₀ * A * P := by
        have : D * |z.im| ≤ A * P := le_trans (mul_le_mul_of_nonneg_left him (by linarith)) hDρ
        nlinarith
      nlinarith
    calc legW K₀ D z ≤ (Cs * Real.exp (Real.exp B * A * P) * besselK0 x) *
          (Real.exp (1 / 8) * Real.exp (K₀ * A * P)) :=
          mul_le_mul hK he (Real.exp_pos _).le (by positivity)
      _ = Cs * Real.exp (Real.exp B * A * P) * (Real.exp (1 / 8) * Real.exp (K₀ * A * P)) *
          besselK0 x := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · -- long leg
    push Not at hshort
    have h := legW_le (D := D) hK₀ hρ1 hKρ (by linarith) (by linarith : -ρ ≤ z.re) him
    have : Real.exp (-(D / 4)) ≤ Real.exp (-(A * d / 4)) := Real.exp_le_exp.2 (by linarith)
    calc legW K₀ D z ≤ 12 * Real.exp (-(D / 4)) := h
      _ ≤ 12 * Real.exp (-(A * d / 4)) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Long legs are dominated by a nearest pair: `e^{-A d/4} ≤ 3 e² K(e^B d) e^{-d/4}` for
`A = 8 e^B + 1`. -/
lemma exp_long_le {B d : ℝ} (hd : 0 < d) :
    Real.exp (-((8 * Real.exp B + 1) * d / 4)) ≤
      3 * Real.exp 2 * besselK0 (Real.exp B * d) * Real.exp (-(d / 4)) := by
  have h := exp_neg_two_mul_le_besselK0 (by positivity : 0 < Real.exp B * d)
  have h3 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have e : Real.exp (-((8 * Real.exp B + 1) * d / 4)) =
      Real.exp (-(2 * (Real.exp B * d))) * Real.exp (-(d / 4)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have : Real.exp (-(2 * (Real.exp B * d))) ≤ 3 * Real.exp 2 * besselK0 (Real.exp B * d) := by
    calc Real.exp (-(2 * (Real.exp B * d)))
        = 3 * Real.exp 2 * (Real.exp (-2) / 3 * Real.exp (-(2 * (Real.exp B * d)))) := by
          rw [show 3 * Real.exp 2 * (Real.exp (-2) / 3 * Real.exp (-(2 * (Real.exp B * d)))) =
            (Real.exp 2 * Real.exp (-2)) * Real.exp (-(2 * (Real.exp B * d))) by ring, h3,
            one_mul]
      _ ≤ 3 * Real.exp 2 * besselK0 (Real.exp B * d) := by gcongr
  gcongr

end LTFixedRank
