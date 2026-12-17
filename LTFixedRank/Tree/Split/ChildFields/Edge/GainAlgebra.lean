import Mathlib

/-!
# The finite-dimensional step of the edge gain

Paper, Section 6.3: `m^*(M_FF + b₀L)⁻¹ m ≥ |m|² / (3 b₀ L / 2)` and `|m|² ≥ c (Σ_f K_fi)²`.
Here in the test-vector form used with `compScalar_fastElim_ge`: on `S = F ∪ {i}` take the
charges `c_i = s`, `c_f = -(s/2κ) M_fi`. If `|M_fg| ≤ Λ₀` on `F` with `|F| Λ₀ ≤ κ/2`, and
`M_fi ≥ K_f/2 - δ Σ_g K_g` with `|F| δ ≤ 1/4`, then

  `-s⁻² (cᵀ M c + κ Σ_F c_f²) ≥ -M_ii + (Σ_f K_f)² / (32 (|F| + 1) κ)`.
-/

open Finset

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [DecidableEq ι]

/-- The edge test charges `c_i = s`, `c_f = -(s/2κ) M_fi`. -/
def edgeCharges (i : ι) (M : ι → ι → ℝ) (s κ : ℝ) (k : ι) : ℝ :=
  if k = i then s else -(s / (2 * κ)) * M k i

theorem edge_gain_algebra (Fs : Finset ι) {i : ι} (hi : i ∉ Fs) (M : ι → ι → ℝ)
    (hsym : ∀ k l, M k l = M l k) (K : ι → ℝ) (hK : ∀ f ∈ Fs, 0 ≤ K f) {s κ δ Λ₀ : ℝ}
    (hs : 0 < s) (hκ : 0 < κ) (hFF : ∀ f ∈ Fs, ∀ g ∈ Fs, |M f g| ≤ Λ₀)
    (hΛ : (Fs.card : ℝ) * Λ₀ ≤ κ / 2)
    (hm : ∀ f ∈ Fs, K f / 2 - δ * ∑ g ∈ Fs, K g ≤ M f i) (hδ : (Fs.card : ℝ) * δ ≤ 1 / 4) :
    -M i i + (∑ f ∈ Fs, K f) ^ 2 / (32 * ((Fs.card : ℝ) + 1) * κ) ≤
      -(s ^ 2)⁻¹ * (∑ k ∈ insert i Fs, ∑ l ∈ insert i Fs,
        edgeCharges i M s κ k * M k l * edgeCharges i M s κ l +
          κ * ∑ f ∈ Fs, edgeCharges i M s κ f ^ 2) := by
  set τ := 1 / (2 * κ) with hτ
  set c := edgeCharges i M s κ
  set m : ι → ℝ := fun f => M f i
  set σ := ∑ f ∈ Fs, K f
  set N : ℝ := (Fs.card : ℝ)
  have hci : c i = s := by simp [c, edgeCharges]
  have hcF : ∀ f ∈ Fs, c f = -(s * τ) * m f := fun f hf => by
    have : f ≠ i := fun h => hi (h ▸ hf)
    simp only [c, edgeCharges, if_neg this, m, hτ]; ring
  set A1 := ∑ f ∈ Fs, m f ^ 2
  set A2 := ∑ f ∈ Fs, ∑ g ∈ Fs, m f * M f g * m g
  have hsum : ∑ k ∈ insert i Fs, ∑ l ∈ insert i Fs, c k * M k l * c l =
      s ^ 2 * M i i - 2 * s ^ 2 * τ * A1 + s ^ 2 * τ ^ 2 * A2 := by
    rw [sum_insert hi, sum_insert hi]
    have h2 : ∑ k ∈ Fs, ∑ l ∈ insert i Fs, c k * M k l * c l =
        ∑ k ∈ Fs, (c k * M k i * c i + ∑ l ∈ Fs, c k * M k l * c l) :=
      sum_congr rfl fun k _ => sum_insert hi
    rw [h2, sum_add_distrib, hci]
    have e1 : ∑ l ∈ Fs, s * M i l * c l = -(s ^ 2 * τ) * A1 := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [hcF l hl, hsym i l]; ring
    have e2 : ∑ k ∈ Fs, c k * M k i * s = -(s ^ 2 * τ) * A1 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hcF k hk]; ring
    have e3 : ∑ k ∈ Fs, ∑ l ∈ Fs, c k * M k l * c l = s ^ 2 * τ ^ 2 * A2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [hcF k hk, hcF l hl]; ring
    rw [e1, e2, e3]; ring
  have hsq : κ * ∑ f ∈ Fs, c f ^ 2 = κ * (s ^ 2 * τ ^ 2) * A1 := by
    have : ∑ f ∈ Fs, c f ^ 2 = ∑ f ∈ Fs, (s ^ 2 * τ ^ 2) * m f ^ 2 :=
      sum_congr rfl fun f hf => by rw [hcF f hf]; ring
    rw [this, ← mul_sum]; ring
  -- `A2 ≤ (κ/2) A1`
  have hA2 : A2 ≤ κ / 2 * A1 := by
    have h1 : A2 ≤ ∑ f ∈ Fs, ∑ g ∈ Fs, |m f| * Λ₀ * |m g| := by
      refine sum_le_sum fun f hf => sum_le_sum fun g hg => ?_
      calc m f * M f g * m g ≤ |m f * M f g * m g| := le_abs_self _
        _ = |m f| * |M f g| * |m g| := by rw [abs_mul, abs_mul]
        _ ≤ |m f| * Λ₀ * |m g| := by gcongr; exact hFF f hf g hg
    have h2 : ∑ f ∈ Fs, ∑ g ∈ Fs, |m f| * Λ₀ * |m g| = Λ₀ * (∑ f ∈ Fs, |m f|) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    rcases Fs.eq_empty_or_nonempty with hE | ⟨f₀, hf₀⟩
    · simp [A1, A2, hE]
    have hΛ0 : 0 ≤ Λ₀ := (abs_nonneg _).trans (hFF f₀ hf₀ f₀ hf₀)
    have hA1 : 0 ≤ A1 := sum_nonneg fun f _ => sq_nonneg _
    have h3 : (∑ f ∈ Fs, |m f|) ^ 2 ≤ N * A1 := by
      have h : (∑ f ∈ Fs, |m f|) ^ 2 ≤ (Fs.card : ℝ) * ∑ f ∈ Fs, |m f| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      simpa only [sq_abs] using h
    calc A2 ≤ Λ₀ * (∑ f ∈ Fs, |m f|) ^ 2 := h2 ▸ h1
      _ ≤ Λ₀ * (N * A1) := by gcongr
      _ = (N * Λ₀) * A1 := by ring
      _ ≤ κ / 2 * A1 := by gcongr
  -- `A1 ≥ σ² / (16 (N + 1))`
  have hσ0 : 0 ≤ σ := sum_nonneg hK
  have hsm : σ / 4 ≤ ∑ f ∈ Fs, m f := by
    have h := sum_le_sum hm
    have e : ∑ f ∈ Fs, (K f / 2 - δ * σ) = σ / 2 - N * (δ * σ) := by
      rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul]
    rw [e] at h
    have : N * (δ * σ) ≤ σ / 4 := by
      rw [← mul_assoc]; nlinarith
    linarith
  have hA1 : σ ^ 2 / (16 * (N + 1)) ≤ A1 := by
    have h : (∑ f ∈ Fs, m f) ^ 2 ≤ (Fs.card : ℝ) * ∑ f ∈ Fs, m f ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hA1' : 0 ≤ A1 := sum_nonneg fun f _ => sq_nonneg _
    have h1 : (σ / 4) ^ 2 ≤ (∑ f ∈ Fs, m f) ^ 2 := by
      have := div_nonneg hσ0 (by norm_num : (0 : ℝ) ≤ 4)
      exact pow_le_pow_left₀ this hsm 2
    rw [div_le_iff₀ (by positivity)]
    have : (∑ f ∈ Fs, m f) ^ 2 ≤ (N + 1) * A1 := h.trans (by nlinarith)
    nlinarith
  rw [hsum, hsq]
  have hs2 : 0 < s ^ 2 := by positivity
  have e : -(s ^ 2)⁻¹ * (s ^ 2 * M i i - 2 * s ^ 2 * τ * A1 + s ^ 2 * τ ^ 2 * A2 +
      κ * (s ^ 2 * τ ^ 2) * A1) = -M i i + 2 * τ * A1 - τ ^ 2 * A2 - κ * τ ^ 2 * A1 := by
    field_simp; ring
  rw [e]
  have hτκ : τ * κ = 1 / 2 := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by positivity
  have hgain : (5 / 8) * A1 / κ ≤ 2 * τ * A1 - τ ^ 2 * A2 - κ * τ ^ 2 * A1 := by
    have hA1' : 0 ≤ A1 := sum_nonneg fun f _ => sq_nonneg _
    have h1 : τ ^ 2 * A2 ≤ τ ^ 2 * (κ / 2 * A1) := mul_le_mul_of_nonneg_left hA2 (by positivity)
    have hτ' : τ = 1 / (2 * κ) := hτ
    rw [hτ'] at h1 ⊢
    rw [div_le_iff₀ hκ]
    field_simp at h1 ⊢
    nlinarith
  have hfin : σ ^ 2 / (32 * (N + 1) * κ) ≤ (5 / 8) * A1 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (N + 1))).1 hA1
    nlinarith [sq_nonneg σ]
  linarith

end LTFixedRank

end
