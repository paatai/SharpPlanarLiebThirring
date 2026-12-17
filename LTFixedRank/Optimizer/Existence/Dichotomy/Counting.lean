import LTFixedRank.Optimizer.Existence.Dichotomy.IMS
import LTFixedRank.Optimizer.Existence.Dichotomy.Inertia

/-!
# Counting levels across a two-piece localization

`exists_count_of_lt_kSq`: with an IMS partition `χ² + ζ² = 1`, `|∇χ|² + |∇ζ|² ≤ K`, and
`W = W₁ χ² + W₂ ζ²`, if `k_k(W)² > E + K` then there are `a + b ≥ k` with `k_a(W₁)² ≥ E` and
`k_b(W₂)² ≥ E`. Proof: on a `k`-dimensional test space `G` with `q_W < -(E + K)‖·‖²`, the
forms `B₁(f) = q_{W₁ - E}(χf)` and `B₂(f) = q_{W₂ - E}(ζf)` have negative sum, so `G` is
covered by their negative-definite parts (`finrank_le_add_of_neg`), whose images under
multiplication by `χ`, resp. `ζ`, are test spaces of the same dimension on which
`q_{W_i} ≤ -E ‖·‖²`.
-/

open MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Image of the negative part of `B_i` in `Plane → ℝ`, with `ofReal E ≤ kSq`. -/
theorem le_kSq_of_neg_part {U : Type*} [AddCommGroup U] [Module ℝ U]
    (T : U →ₗ[ℝ] (Plane → ℝ)) (hT : ∀ x, T x ∈ testFunctions) {V : Plane → ℝ}
    (hV : LocallyIntegrable V) (E : ℝ) (N : Submodule ℝ U)
    (hN : ∀ x ∈ N, x ≠ 0 → energy (fun y => V y - E) (T x) < 0) :
    ENNReal.ofReal E ≤ kSq V (finrank ℝ N) := by
  set F := LinearMap.range (T ∘ₗ N.subtype)
  have h0 : ∀ x : N, (T ∘ₗ N.subtype) x = 0 → x = 0 := by
    intro x hx
    by_contra h0
    have h0' : (x : U) ≠ 0 := fun h => h0 (Subtype.ext h)
    have := hN x x.2 h0'
    have e : T x = 0 := hx
    rw [e] at this
    simp [energy] at this
  have hF : F ≤ testFunctions := by
    rintro _ ⟨x, rfl⟩
    exact hT _
  have hdim : finrank ℝ F = finrank ℝ N :=
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 h0))
  refine hdim ▸ le_kSq_of_subspace F hF rfl fun g hg hg0 => ?_
  obtain ⟨x, rfl⟩ := hg
  have hx0 : (x : U) ≠ 0 := by
    intro h
    apply hg0
    simp [h]
  have hneg := hN x x.2 hx0
  rw [energy_sub_const hV (hT _)] at hneg
  exact (by linarith : energy V (T x) ≤ -E * massSq (T x))

/-- **Counting across an IMS localization** (E3c). -/
theorem exists_count_of_lt_kSq {χ ζ : Plane → ℝ} {K : ℝ} (hP : IsPartition χ ζ K)
    {W W₁ W₂ : Plane → ℝ} (hW₁ : LocallyIntegrable W₁) (hW₂ : LocallyIntegrable W₂)
    (hW : ∀ x, W x = W₁ x * χ x ^ 2 + W₂ x * ζ x ^ 2) {E : ℝ} (hE : 0 ≤ E) {k : ℕ}
    (hk : ENNReal.ofReal (E + K) < kSq W k) :
    ∃ a b : ℕ, k ≤ a + b ∧ ENNReal.ofReal E ≤ kSq W₁ a ∧ ENNReal.ofReal E ≤ kSq W₂ b := by
  have hK : 0 ≤ K := le_trans (by positivity) (hP.grad_le 0)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine ⟨0, 0, le_rfl, ?_, ?_⟩ <;>
      exact le_kSq_of_subspace ⊥ bot_le (finrank_bot ℝ _) fun f hf hf0 =>
        absurd ((Submodule.mem_bot ℝ).1 hf) hf0
  obtain ⟨r, hr1, hr2⟩ := exists_between hk
  have hr : r ≠ ⊤ := ne_top_of_lt hr2
  set E' := r.toReal - K
  have hEK : E + K < r.toReal := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hr).1 hr1
    exact this
  have hE'K : ENNReal.ofReal (E' + K) = r := by
    rw [show E' + K = r.toReal by ring, ENNReal.ofReal_toReal hr]
  obtain ⟨G, hG, hdim, hGq⟩ := exists_subspace_of_lt_kSq (V := W) (j := k) (E := E' + K)
    (by rw [show E' + K = r.toReal by ring]; exact ENNReal.toReal_nonneg) (hE'K ▸ hr2)
  have : FiniteDimensional ℝ G := Module.finite_of_finrank_pos (hdim ▸ hkpos)
  have hV₁ : LocallyIntegrable (fun y => W₁ y - E) := hW₁.sub (locallyIntegrable_const E)
  have hV₂ : LocallyIntegrable (fun y => W₂ y - E) := hW₂.sub (locallyIntegrable_const E)
  set ι := Submodule.inclusion hG
  set B₁ := (energyBil _ hV₁).compl₁₂ (mulTest χ hP.smooth_in ∘ₗ ι)
    (mulTest χ hP.smooth_in ∘ₗ ι)
  set B₂ := (energyBil _ hV₂).compl₁₂ (mulTest ζ hP.smooth_out ∘ₗ ι)
    (mulTest ζ hP.smooth_out ∘ₗ ι)
  have hB₁ : ∀ x : G, B₁ x x = energy (fun y => W₁ y - E) (fun y => χ y * (x : Plane → ℝ) y) :=
    fun x => energyBil_self _ hV₁ _
  have hB₂ : ∀ x : G, B₂ x x = energy (fun y => W₂ y - E) (fun y => ζ y * (x : Plane → ℝ) y) :=
    fun x => energyBil_self _ hV₂ _
  have hS₁ : LinearMap.IsSymm B₁ := ⟨fun x y => (energyBil_isSymm _ hV₁).eq _ _⟩
  have hS₂ : LinearMap.IsSymm B₂ := ⟨fun x y => (energyBil_isSymm _ hV₂).eq _ _⟩
  have hneg : ∀ x : G, x ≠ 0 → B₁ x x + B₂ x x < 0 := by
    intro x hx0
    have hxT : (x : Plane → ℝ) ∈ testFunctions := hG x.2
    have hx0' : (x : Plane → ℝ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hm := massSq_pos hxT hx0'
    rw [hB₁, hB₂, energy_sub_const hW₁ (mul_mem_testFunctions hP.smooth_in hxT),
      energy_sub_const hW₂ (mul_mem_testFunctions hP.smooth_out hxT)]
    have hsplit := massSq_mul_add hP.sum_sq hP.smooth_in.continuous hP.smooth_out.continuous hxT
    have hims := energy_ge_ims hP hW₁ hW₂ hW hxT
    have hq := hGq x x.2
    have hEE : E < E' := by simp only [E']; linarith
    nlinarith
  obtain ⟨N₁, N₂, hN₁, hN₂, hle⟩ := finrank_le_add_of_neg B₁ B₂ hS₁ hS₂ hneg
  refine ⟨finrank ℝ N₁, finrank ℝ N₂, hdim ▸ hle, ?_, ?_⟩
  · exact le_kSq_of_neg_part (testFunctions.subtype ∘ₗ mulTest χ hP.smooth_in ∘ₗ ι)
      (fun x => (mulTest χ hP.smooth_in (ι x)).2) hW₁ E N₁ fun x hx hx0 => hB₁ x ▸ hN₁ x hx hx0
  · exact le_kSq_of_neg_part (testFunctions.subtype ∘ₗ mulTest ζ hP.smooth_out ∘ₗ ι)
      (fun x => (mulTest ζ hP.smooth_out (ι x)).2) hW₂ E N₂ fun x hx hx0 => hB₂ x ▸ hN₂ x hx hx0

end LTFixedRank
