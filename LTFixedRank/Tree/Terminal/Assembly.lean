import LTFixedRank.Tree.Terminal.CircleData
import LTFixedRank.Tree.Terminal.Counting

/-!
# Pieces of the final estimate (paper §6.4)

* `norm_circleRem_le`: the remainder on a circle is `O(n² M / δ² + n³ α² μ)` (mixed quadratic
  terms at incident pairs, and the higher trace powers).
* `sum_circles_lin`, `sum_circles_pair`: summing the per-circle residues over the clusters gives
  the linear residues `Σ_i e^{rℓ_i} E_ii(ℓ_i)/α_i(ℓ_i)` and the divided differences
  `dslope G ℓ_i ℓ_j`, since every separate root lies in exactly one disc.
-/

open Complex Set Metric Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- **The remainder on a circle.** -/
lemma norm_circleRem_le {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ}
    {cl : Finset (Fin n)} {r : ℝ} {z : ℂ} {δ M α μ eB : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M) (hα : 0 ≤ α)
    (hαμ : α ≤ μ) (hnμ : n * μ ≤ 1 / 2) (heB : ‖Complex.exp (r * z)‖ ≤ eB)
    (hf : ∀ i, δ / 4 ≤ ‖f i z‖)
    (hmix : ∀ i j, i ∈ cl ∨ j ∈ cl → ‖mixQ c E i j z‖ ≤ M)
    (hX : ∀ i j, ‖chargeX f c E z i j‖ ≤ μ)
    (hXa : ∀ i j, i ∈ cl ∨ j ∈ cl → ‖chargeX f c E z i j‖ ≤ α) :
    ‖circleRem f c E cl r z‖ ≤ eB * ((n : ℝ) ^ 2 * (M * (16 / δ ^ 2)) / 2 +
      2 * n ^ 3 * α ^ 2 * μ) := by
  have hterm : ∀ i j, ‖(if i ∈ cl ∨ j ∈ cl then mixQ c E i j z / (f i z * f j z) else 0)‖ ≤
      M * (16 / δ ^ 2) := by
    intro i j
    split_ifs with h
    · have hfi := hf i; have hfj := hf j
      have hpos : 0 < ‖f i z‖ * ‖f j z‖ :=
        mul_pos (lt_of_lt_of_le (by positivity) hfi) (lt_of_lt_of_le (by positivity) hfj)
      rw [norm_div, norm_mul, div_le_iff₀ hpos]
      calc ‖mixQ c E i j z‖ ≤ M := hmix i j h
        _ = M * (16 / δ ^ 2) * (δ / 4 * (δ / 4)) := by field_simp; ring
        _ ≤ M * (16 / δ ^ 2) * (‖f i z‖ * ‖f j z‖) := by gcongr
    · simp; positivity
  have hsum : ‖∑ i, ∑ j, (if i ∈ cl ∨ j ∈ cl then mixQ c E i j z / (f i z * f j z) else 0)‖ ≤
      (n : ℝ) ^ 2 * (M * (16 / δ ^ 2)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, (if i ∈ cl ∨ j ∈ cl then mixQ c E i j z / (f i z * f j z) else 0)‖
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, M * (16 / δ ^ 2) :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = (n : ℝ) ^ 2 * (M * (16 / δ ^ 2)) := by simp; ring
  have htail := norm_logDetTail_sub_offCluster_le (a := cl) hα hαμ hnμ hX hXa
  unfold circleRem
  rw [norm_mul]
  refine mul_le_mul heB ?_ (norm_nonneg _) ((norm_nonneg _).trans heB)
  refine (norm_add_le _ _).trans (add_le_add ?_ htail)
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc 1 / 2 * ‖∑ i, ∑ j, (if i ∈ cl ∨ j ∈ cl then mixQ c E i j z / (f i z * f j z) else 0)‖
      ≤ 1 / 2 * ((n : ℝ) ^ 2 * (M * (16 / δ ^ 2))) := by gcongr
    _ = (n : ℝ) ^ 2 * (M * (16 / δ ^ 2)) / 2 := by ring

open scoped Classical in
/-- **Linear residues summed over the circles.** -/
lemma sum_circles_lin {ℓ : Fin n → ℝ} {reps : Finset (Fin n)} {rep : Fin n → Fin n} {R : ℝ}
    (v : Fin n → ℂ) (hball : ∀ a ∈ reps, ∀ i, (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R ↔ rep i = a)
    (hrep : ∀ i, rep i ∈ reps) :
    ∑ a ∈ reps, ∑ i, (if (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R then v i else 0) = ∑ i, v i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (rep i)]
  · rw [if_pos ((hball _ (hrep i) i).2 rfl)]
  · intro b hb hne
    rw [if_neg]
    rw [hball b hb i]
    exact fun h => hne h.symm
  · intro h; exact absurd (hrep i) h

open scoped Classical in
/-- **Pair residues summed over the circles: the divided difference.** -/
lemma sum_circles_pair {ℓ : Fin n → ℝ} {reps : Finset (Fin n)} {rep : Fin n → Fin n}
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') {G : ℂ → ℂ}
    (hG : ∀ a ∈ reps, DifferentiableOn ℂ G (ball (ℓ a : ℂ) R'))
    (hball : ∀ a ∈ reps, ∀ i, (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R ↔ rep i = a)
    (hsph : ∀ a ∈ reps, ∀ i, (ℓ i : ℂ) ∉ sphere (ℓ a : ℂ) R)
    (hrep : ∀ i, rep i ∈ reps) {i j : Fin n} (hne : rep i ≠ rep j → (ℓ i : ℂ) ≠ ℓ j) :
    ∑ a ∈ reps, (2 * Real.pi * I : ℂ)⁻¹ *
        (∮ z in C((ℓ a : ℂ), R), G z / ((z - ℓ i) * (z - ℓ j))) =
      dslope G (ℓ i) (ℓ j) := by
  have hval : ∀ a ∈ reps, (2 * Real.pi * I : ℂ)⁻¹ *
      (∮ z in C((ℓ a : ℂ), R), G z / ((z - ℓ i) * (z - ℓ j))) =
      if rep i = a then (if rep j = a then dslope G (ℓ i) (ℓ j) else G (ℓ i) / ((ℓ i : ℂ) - ℓ j))
      else (if rep j = a then G (ℓ j) / ((ℓ j : ℂ) - ℓ i) else 0) := by
    intro a ha
    rw [circleIntegral_div_sub_mul_sub hR hRR' (hG a ha) (hsph a ha i) (hsph a ha j)]
    simp only [hball a ha i, hball a ha j]
  rw [Finset.sum_congr rfl hval]
  by_cases hij : rep i = rep j
  · rw [Finset.sum_eq_single (rep i)]
    · simp [hij]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), if_neg (by rw [← hij]; exact Ne.symm hb)]
    · intro h; exact absurd (hrep i) h
  · have hℓ := hne hij
    rw [Finset.sum_eq_add (rep i) (rep j) hij]
    · rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij, if_pos rfl,
        dslope_of_ne _ (Ne.symm hℓ), slope_def_field]
      have h1 : (ℓ i : ℂ) - ℓ j ≠ 0 := sub_ne_zero.2 hℓ
      have h2 : (ℓ j : ℂ) - ℓ i ≠ 0 := sub_ne_zero.2 (Ne.symm hℓ)
      field_simp
      ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb.1), if_neg (Ne.symm hb.2)]
    · intro h; exact absurd (hrep i) h
    · intro h; exact absurd (hrep j) h

end LTFixedRank
