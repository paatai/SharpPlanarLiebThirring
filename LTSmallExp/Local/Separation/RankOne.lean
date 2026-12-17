import LTSmallExp.Local.Separation.Drop

/-!
# Rank-one perturbations of the positive dimension (paper, lines 900–913)

For a bounded symmetric operator `T` on `L²` let `q(u) = ⟪T u, u⟫ - ‖u‖²` be the form of
`X = T - 1`, so that `posDim T W` is the largest dimension of a subspace of `W` on which `q` is
positive definite. For `c ∈ ℝ` and `w ∈ L²` let `rankOneOp c w = c ⟨w, ·⟩ w`. Suppose `X u = w`.
With `β = ⟨w, u⟩` the inertia of the block matrix `[[X, w], [wᵗ, 1/c]]` gives
`n₊(X - c wwᵗ) = n₊(X) - 1 + [cβ < 1]`; here this is proved directly on positive spaces.

* `posDim_sub_rankOneOp_le`, `posDim_le_sub_rankOneOp_add_one`: for `c ≥ 0` the penalty lowers the
  positive dimension by at most one;
* `posDim_le_sub_rankOneOp`: no loss if `cβ < 1` (a positive space `E` is replaced by its image
  under `x ↦ x + s ⟨w, x⟩ u`, that is by `(E ∩ w^⊥) ⊕ ℝ(e + s u)` if `e ∈ E`, `⟨w, e⟩ = 1`, where
  `2s + s²β - c (1 + sβ)² ≥ 0`);
* `posDim_sub_rankOneOp_add_one_le`: a loss if `cβ ≥ 1` (`E ⊕ ℝu` is positive for `q`);
* `posDim_add_one_le_neutral`: if `w = Σ_{i ∈ J} β_i v_i` and `⟨w, u⟩ < 0` then imposing the `|J|`
  constraints `⟨v_i, ·⟩ = 0` lowers the positive dimension by at most `|J| - 1` (the Schur
  complement on the span of the `v_i` has a negative direction);
* `exists_degenerate_of_inner_eq_zero`: if the form `⟨w', X⁻¹ w'⟩` is nonnegative on the span of
  the `v_i` and vanishes at some `w ≠ 0` there, then `u = X⁻¹ w` is a degenerate direction of `q`
  on the constrained space.

`penalty_smul_vecMulVec` identifies the penalty `s b bᵗ` on the charges with `rankOneOp`.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2)

/-- The rank-one operator `u ↦ c ⟨w, u⟩ w`. -/
def rankOneOp (c : ℝ) (w : L2) : L2 →L[ℝ] L2 := c • (innerSL ℝ w).smulRight w

theorem rankOneOp_apply (c : ℝ) (w u : L2) : rankOneOp c w u = (c * ⟪w, u⟫) • w := by
  simp [rankOneOp, smul_smul]

/-- The penalty `s b bᵗ` on the charges `w_i` is `2gs ⟨w, ·⟩ w` with `w = Σ b_i w_i`. -/
theorem penalty_smul_vecMulVec {ι : Type*} [Fintype ι] (g s : ℝ) (bv : ι → ℝ) (w : ι → L2) :
    penalty g (s • vecMulVec bv bv) w = rankOneOp (2 * g * s) (∑ i, bv i • w i) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [penalty, rankOneOp_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, sum_inner, real_inner_smul_left, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

variable {T : L2 →L[ℝ] L2}

/-- The form of the penalized operator: `⟪(T - c ⟨w, ·⟩ w) u, u⟫ = ⟪T u, u⟫ - c ⟨w, u⟩²`. -/
theorem inner_sub_rankOneOp_apply_self (c : ℝ) (w u : L2) :
    ⟪(T - rankOneOp c w) u, u⟫ = ⟪T u, u⟫ - c * ⟪w, u⟫ ^ 2 := by
  rw [_root_.sub_apply, rankOneOp_apply, inner_sub_left, real_inner_smul_left]
  ring

/-- On a subspace orthogonal to `w` the forms of `T` and `T - rankOneOp c w` agree. -/
theorem isPosSpace_sub_rankOneOp_iff {E : Submodule ℝ L2} {w : L2} (hw : ∀ f ∈ E, ⟪w, f⟫ = 0)
    (c : ℝ) : IsPosSpace (T - rankOneOp c w) E ↔ IsPosSpace T E := by
  have key : ∀ u ∈ E, ⟪(T - rankOneOp c w) u, u⟫ = ⟪T u, u⟫ := fun u hu => by
    rw [inner_sub_rankOneOp_apply_self, hw u hu]; ring
  constructor
  · intro h u hu h0; rw [← key u hu]; exact h u hu h0
  · intro h u hu h0; rw [key u hu]; exact h u hu h0

/-- For `c ≥ 0` the rank-one penalty can only lower the positive dimension. -/
theorem posDim_sub_rankOneOp_le {c : ℝ} (hc : 0 ≤ c) (w : L2) (W : Submodule ℝ L2) :
    posDim (T - rankOneOp c w) W ≤ posDim T W := by
  refine posDim_anti_left (fun u => ?_) W
  rw [inner_sub_rankOneOp_apply_self]
  exact sub_le_self _ (mul_nonneg hc (sq_nonneg _))

/-- The rank-one penalty lowers the positive dimension by at most one. -/
theorem posDim_le_sub_rankOneOp_add_one (c : ℝ) (w : L2) :
    posDim T ⊤ ≤ posDim (T - rankOneOp c w) ⊤ + 1 := by
  have h := posDim_top_le_add_card (T := T) (fun _ : Fin 1 => w) Finset.univ
  have hw : ∀ f ∈ ⨅ i ∈ (Finset.univ : Finset (Fin 1)), (ℝ ∙ (fun _ : Fin 1 => w) i)ᗮ,
      ⟪w, f⟫ = 0 := by
    intro f hf
    simp only [Submodule.mem_iInf] at hf
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hf 0 (Finset.mem_univ 0))
  have hle : posDim T (⨅ i ∈ (Finset.univ : Finset (Fin 1)), (ℝ ∙ (fun _ : Fin 1 => w) i)ᗮ) ≤
      posDim (T - rankOneOp c w) ⊤ :=
    posDim_le fun E hEW hE => le_posDim le_top
      ((isPosSpace_sub_rankOneOp_iff (fun f hf => hw f (hEW hf)) c).2 hE)
  simpa using h.trans (add_le_add hle le_rfl)

/-- On a subspace orthogonal to `w` the penalty is invisible. -/
theorem posDim_sub_rankOneOp_eq_of_forall_inner_eq_zero {W : Submodule ℝ L2} {w : L2}
    (hw : ∀ f ∈ W, ⟪w, f⟫ = 0) (c : ℝ) : posDim (T - rankOneOp c w) W = posDim T W := by
  refine le_antisymm (posDim_le fun _ hEW hE => le_posDim hEW ?_)
    (posDim_le fun _ hEW hE => le_posDim hEW ?_)
  · exact (isPosSpace_sub_rankOneOp_iff (fun f hf => hw f (hEW hf)) c).1 hE
  · exact (isPosSpace_sub_rankOneOp_iff (fun f hf => hw f (hEW hf)) c).2 hE

/-- If `T` is symmetric and `T u - u = w`, the form `q(x) = ⟪T x, x⟫ - ‖x‖²` of `T - 1` satisfies
`q(x + a u) = q(x) + 2a ⟨w, x⟩ + a² ⟨w, u⟩`. -/
private theorem form_add_smul_of_sub_eq (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {w u : L2}
    (hu : T u - u = w) (x : L2) (a : ℝ) :
    ⟪T (x + a • u), x + a • u⟫ - ‖x + a • u‖ ^ 2 =
      ⟪T x, x⟫ - ‖x‖ ^ 2 + 2 * a * ⟪w, x⟫ + a ^ 2 * ⟪w, u⟫ := by
  have hTu : T u = u + w := by rw [← hu]; abel
  have hxu : ⟪T x, u⟫ = ⟪u, x⟫ + ⟪w, x⟫ := by
    rw [hT, hTu, inner_add_right, real_inner_comm w x, real_inner_comm u x]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [map_add, map_smul, hTu, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hxu]
  rw [real_inner_comm u x, real_inner_comm u w]
  ring

/-- With `β = ⟨w, u⟩`, the form of `T - rankOneOp c w - 1` at `x + s ⟨w, x⟩ u` is the form of
`T - 1` at `x` plus `⟨w, x⟩² (2s + s²β - c (1 + sβ)²)`. -/
private theorem form_sub_rankOneOp_shift (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {w u : L2}
    (hu : T u - u = w) (c s : ℝ) (x : L2) :
    ⟪(T - rankOneOp c w) (x + (s * ⟪w, x⟫) • u), x + (s * ⟪w, x⟫) • u⟫ -
        ‖x + (s * ⟪w, x⟫) • u‖ ^ 2 =
      ⟪T x, x⟫ - ‖x‖ ^ 2 + ⟪w, x⟫ ^ 2 * (2 * s + s ^ 2 * ⟪w, u⟫ - c * (1 + s * ⟪w, u⟫) ^ 2) := by
  rw [inner_sub_rankOneOp_apply_self, sub_right_comm, form_add_smul_of_sub_eq hT hu,
    inner_add_right, real_inner_smul_right]
  ring

/-- If `cβ < 1` some `s` makes `2s + s²β - c (1 + sβ)²` nonnegative: `s = -1/β` if `β < 0` and
`s = |c|/(1 - cβ)` if `β ≥ 0`. -/
private theorem exists_rankOne_shift {β c : ℝ} (hc : c * β < 1) :
    ∃ s : ℝ, 0 ≤ 2 * s + s ^ 2 * β - c * (1 + s * β) ^ 2 := by
  rcases lt_or_ge β 0 with hβ | hβ
  · refine ⟨-β⁻¹, ?_⟩
    have hβ0 : β ≠ 0 := hβ.ne
    have h1 : 1 + -β⁻¹ * β = 0 := by rw [neg_mul, inv_mul_cancel₀ hβ0]; ring
    have h2 : 2 * -β⁻¹ + (-β⁻¹) ^ 2 * β = -β⁻¹ := by field_simp; ring
    rw [h1, h2]
    have : β⁻¹ < 0 := inv_lt_zero.2 hβ
    nlinarith
  · have hD : 0 < 1 - c * β := by linarith
    refine ⟨|c| / (1 - c * β), ?_⟩
    have hsD : |c| / (1 - c * β) * (1 - c * β) = |c| := div_mul_cancel₀ _ hD.ne'
    have h : 2 * (|c| / (1 - c * β)) + (|c| / (1 - c * β)) ^ 2 * β -
        c * (1 + |c| / (1 - c * β) * β) ^ 2 =
        (1 - c * β) * (|c| / (1 - c * β)) ^ 2 * β +
          2 * (|c| / (1 - c * β) * (1 - c * β)) - c := by ring
    rw [h, hsD]
    nlinarith [abs_nonneg c, le_abs_self c,
      mul_nonneg (mul_nonneg hD.le (sq_nonneg (|c| / (1 - c * β)))) hβ]

/-- **No loss** if `X u = w` and `c ⟨w, u⟩ < 1`. -/
theorem posDim_le_sub_rankOneOp (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {w u : L2} (hu : T u - u = w)
    {c : ℝ} (hc : c * ⟪w, u⟫ < 1) : posDim T ⊤ ≤ posDim (T - rankOneOp c w) ⊤ := by
  obtain ⟨s, hs⟩ := exists_rankOne_shift hc
  refine posDim_le fun E _ hE => ?_
  let Φ : E →ₗ[ℝ] L2 := E.subtype + ((s • innerₛₗ ℝ w).comp E.subtype).smulRight u
  have hΦ : ∀ x : E, Φ x = (x : L2) + (s * ⟪w, (x : L2)⟫) • u := fun x => by
    simp [Φ]
  have hle : ∀ x : E, ⟪T x, x⟫ - ‖(x : L2)‖ ^ 2 ≤
      ⟪(T - rankOneOp c w) (Φ x), Φ x⟫ - ‖Φ x‖ ^ 2 := by
    intro x
    rw [hΦ, form_sub_rankOneOp_shift hT hu]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h0
    have h1 := hE x x.2 (fun h => h0 (Subtype.ext h))
    have h2 := hle x
    rw [hx] at h2
    simp at h2
    linarith
  have hpos : IsPosSpace (T - rankOneOp c w) (LinearMap.range Φ) := by
    rintro _ ⟨x, rfl⟩ h0
    have hx0 : (x : L2) ≠ 0 := fun h => h0 (by rw [show x = 0 from Subtype.ext h, map_zero])
    linarith [hE x x.2 hx0, hle x]
  calc (Module.finrank ℝ E : ℕ∞) = Module.finrank ℝ (LinearMap.range Φ) := by
        rw [LinearMap.finrank_range_of_inj hinj]
    _ ≤ posDim (T - rankOneOp c w) ⊤ := le_posDim le_top hpos

/-- To bound `posDim T W + 1` it suffices to bound `dim E + 1` for the finite-dimensional
positive spaces `E ≤ W`. -/
private theorem posDim_add_one_le_of_finite {W : Submodule ℝ L2} {N : ℕ∞}
    (h : ∀ E : Submodule ℝ L2, E ≤ W → FiniteDimensional ℝ E → IsPosSpace T E →
      (Module.finrank ℝ E : ℕ∞) + 1 ≤ N) :
    posDim T W + 1 ≤ N := by
  have hbot : (1 : ℕ∞) ≤ N := by
    have := h ⊥ bot_le inferInstance fun x hx h0 => absurd ((Submodule.mem_bot ℝ).1 hx) h0
    simpa using this
  have h' : ∀ E : Submodule ℝ L2, E ≤ W → IsPosSpace T E →
      (Module.finrank ℝ E : ℕ∞) ≤ N - 1 := by
    intro E hEW hE
    refine ENat.le_sub_of_add_le_right ENat.one_ne_top ?_
    by_cases hfin : FiniteDimensional ℝ E
    · exact h E hEW hfin hE
    · rw [Module.finrank_of_not_finite hfin]; simpa using hbot
  calc posDim T W + 1 ≤ (N - 1) + 1 := add_le_add (posDim_le h') le_rfl
    _ = N := tsub_add_cancel_of_le hbot

/-- **A loss** if `X u = w`, `c ≥ 0` and `c ⟨w, u⟩ ≥ 1`. -/
theorem posDim_sub_rankOneOp_add_one_le (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {w u : L2}
    (hu : T u - u = w) {c : ℝ} (hc0 : 0 ≤ c) (hc : 1 ≤ c * ⟪w, u⟫) :
    posDim (T - rankOneOp c w) ⊤ + 1 ≤ posDim T ⊤ := by
  have hβ : 0 < ⟪w, u⟫ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0 h]
  have hcpos : 0 < c := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hc; linarith
  refine posDim_add_one_le_of_finite fun E _ hfin hE => ?_
  let Φ : E × ℝ →ₗ[ℝ] L2 := E.subtype.coprod (LinearMap.toSpanSingleton ℝ L2 u)
  have hΦ : ∀ p : E × ℝ, Φ p = (p.1 : L2) + p.2 • u := fun p => by simp [Φ]
  have key : ∀ p : E × ℝ, p ≠ 0 → ‖Φ p‖ ^ 2 < ⟪T (Φ p), Φ p⟫ := by
    rintro ⟨f, t⟩ hp
    rw [hΦ]
    dsimp only
    have hq := form_add_smul_of_sub_eq hT hu (f : L2) t
    by_cases hf : (f : L2) = 0
    · have ht : t ≠ 0 := by
        rintro rfl
        exact hp (Prod.ext (Subtype.ext hf) rfl)
      rw [hf, zero_add] at hq ⊢
      simp only [map_zero, inner_zero_right, norm_zero, mul_zero, add_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hq
      have : 0 < t ^ 2 * ⟪w, u⟫ := mul_pos (by positivity) hβ
      linarith
    · have h1 := hE f f.2 hf
      rw [inner_sub_rankOneOp_apply_self] at h1
      have h3 : c * (c * ⟪w, (f : L2)⟫ ^ 2 + 2 * t * ⟪w, (f : L2)⟫ + t ^ 2 * ⟪w, u⟫) =
          (c * ⟪w, (f : L2)⟫ + t) ^ 2 + t ^ 2 * (c * ⟪w, u⟫ - 1) := by ring
      have h4 : 0 ≤ c * (c * ⟪w, (f : L2)⟫ ^ 2 + 2 * t * ⟪w, (f : L2)⟫ + t ^ 2 * ⟪w, u⟫) := by
        rw [h3]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
      have h5 := (mul_nonneg_iff_of_pos_left hcpos).1 h4
      linarith
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra h0
    have := key p h0
    rw [hp] at this
    simp at this
  have hpos : IsPosSpace T (LinearMap.range Φ) := by
    rintro _ ⟨p, rfl⟩ h0
    exact key p (fun hp => h0 (by rw [hp, map_zero]))
  have h := le_posDim le_top hpos
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self] at h
  exact_mod_cast h

/-- **The sign of the Schur complement**: if `X u = w = Σ_{i ∈ J} β_i v_i` with `⟨w, u⟩ < 0`, the
`|J|` constraints `⟨v_i, ·⟩ = 0` lower the positive dimension by at most `|J| - 1`. -/
theorem posDim_add_one_le_neutral (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {ι : Type*} (v : ι → L2)
    (J : Finset ι) (β : ι → ℝ) {u : L2} (hu : T u - u = ∑ i ∈ J, β i • v i)
    (hneg : ⟪∑ i ∈ J, β i • v i, u⟫ < 0) :
    posDim T ⊤ + 1 ≤ posDim T (⨅ i ∈ J, (ℝ ∙ v i)ᗮ) + J.card := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = ∑ i ∈ J, β i • v i := ⟨_, rfl⟩
  rw [← hw] at hu hneg
  obtain ⟨j₀, hj₀, hβj₀⟩ : ∃ j ∈ J, β j ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : w = 0 := hw.trans (Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_smul])
    rw [hw0, inner_zero_left] at hneg
    exact lt_irrefl _ hneg
  have hJ : 1 ≤ J.card := Finset.card_pos.2 ⟨j₀, hj₀⟩
  have hb0 : ⟪w, u⟫ ≠ 0 := hneg.ne
  refine posDim_add_one_le_of_finite fun E _ hfin hE => ?_
  -- `Ψ x = x - (⟨w, x⟩ / ⟨w, u⟩) u` is orthogonal to `w` and raises the form of `T - 1`.
  let Ψ : E →ₗ[ℝ] L2 := E.subtype - (((⟪w, u⟫)⁻¹ • innerₛₗ ℝ w).comp E.subtype).smulRight u
  have hΨ : ∀ x : E, Ψ x = (x : L2) + (-((⟪w, u⟫)⁻¹ * ⟪w, (x : L2)⟫)) • u := fun x => by
    simp [Ψ, sub_eq_add_neg, neg_smul]
  have hle : ∀ x : E, ⟪T x, x⟫ - ‖(x : L2)‖ ^ 2 ≤ ⟪T (Ψ x), Ψ x⟫ - ‖Ψ x‖ ^ 2 := by
    intro x
    rw [hΨ, form_add_smul_of_sub_eq hT hu]
    have h1 : 2 * -((⟪w, u⟫)⁻¹ * ⟪w, (x : L2)⟫) * ⟪w, (x : L2)⟫ +
        (-((⟪w, u⟫)⁻¹ * ⟪w, (x : L2)⟫)) ^ 2 * ⟪w, u⟫ = -((⟪w, u⟫)⁻¹ * ⟪w, (x : L2)⟫ ^ 2) := by
      field_simp
      ring
    have h2 : 0 ≤ -((⟪w, u⟫)⁻¹ * ⟪w, (x : L2)⟫ ^ 2) :=
      neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.2 hneg).le (sq_nonneg _))
    linarith
  have hwΨ : ∀ x : E, ⟪w, Ψ x⟫ = 0 := by
    intro x
    rw [hΨ, inner_add_right, real_inner_smul_right]
    field_simp
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h0
    have h1 := hE x x.2 (fun h => h0 (Subtype.ext h))
    have h2 := hle x
    rw [hx] at h2
    simp at h2
    linarith
  -- Since `⟨w, Ψ x⟩ = 0` and `β_{j₀} ≠ 0`, the constraint at `j₀` follows from the others.
  let φ : E →ₗ[ℝ] (J.erase j₀ → ℝ) := LinearMap.pi fun i => (innerₛₗ ℝ (v i)).comp Ψ
  have hKN : (LinearMap.ker φ).map Ψ ≤ ⨅ i ∈ J, (ℝ ∙ v i)ᗮ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ∀ i ∈ J.erase j₀, ⟪v i, Ψ x⟫ = 0 := fun i hi => by
      simpa [φ] using congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
    have hj : ⟪v j₀, Ψ x⟫ = 0 := by
      have h := hwΨ x
      rw [hw, sum_inner, ← Finset.add_sum_erase J _ hj₀,
        Finset.sum_eq_zero (fun i hi => by rw [real_inner_smul_left, hx' i hi, mul_zero]),
        add_zero, real_inner_smul_left] at h
      exact (mul_eq_zero.1 h).resolve_left hβj₀
    simp only [Submodule.mem_iInf]
    intro i hi
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    by_cases hij : i = j₀
    · rw [hij]; exact hj
    · exact hx' i (Finset.mem_erase.2 ⟨hij, hi⟩)
  have hKpos : IsPosSpace T ((LinearMap.ker φ).map Ψ) := by
    rintro _ ⟨x, -, rfl⟩ h0
    have hx0 : (x : L2) ≠ 0 := fun h => h0 (by rw [show x = 0 from Subtype.ext h, map_zero])
    linarith [hE x x.2 hx0, hle x]
  have hrank : Module.finrank ℝ E + 1 ≤ Module.finrank ℝ (LinearMap.ker φ) + J.card := by
    rw [← LinearMap.finrank_range_add_finrank_ker φ]
    have : Module.finrank ℝ (LinearMap.range φ) ≤ J.card - 1 :=
      (Submodule.finrank_le _).trans (by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hj₀])
    omega
  have hKmap : Module.finrank ℝ ((LinearMap.ker φ).map Ψ) = Module.finrank ℝ (LinearMap.ker φ) :=
    ((Submodule.equivMapOfInjective Ψ hinj (LinearMap.ker φ)).finrank_eq).symm
  calc (Module.finrank ℝ E : ℕ∞) + 1 ≤ (Module.finrank ℝ (LinearMap.ker φ) : ℕ∞) + J.card := by
        exact_mod_cast hrank
    _ = (Module.finrank ℝ ((LinearMap.ker φ).map Ψ) : ℕ∞) + J.card := by rw [hKmap]
    _ ≤ posDim T (⨅ i ∈ J, (ℝ ∙ v i)ᗮ) + J.card := add_le_add (le_posDim hKN hKpos) le_rfl

/-- If `2sa + s²k ≥ 0` for all `s` then `a = 0`. -/
private theorem eq_zero_of_forall_quad_nonneg {a k : ℝ}
    (h : ∀ s : ℝ, 0 ≤ 2 * s * a + s ^ 2 * k) : a = 0 := by
  by_contra ha
  have hK : 0 < |k| + 1 := by positivity
  have h1 := h (-a / (|k| + 1))
  have h2 : 2 * (-a / (|k| + 1)) * a + (-a / (|k| + 1)) ^ 2 * k =
      a ^ 2 / (|k| + 1) ^ 2 * (k - 2 * (|k| + 1)) := by
    field_simp; ring
  rw [h2] at h1
  have h3 : 0 < a ^ 2 / (|k| + 1) ^ 2 :=
    div_pos (lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))) (by positivity)
  have h4 : k - 2 * (|k| + 1) < 0 := by linarith [le_abs_self k, abs_nonneg k]
  linarith [mul_neg_of_pos_of_neg h3 h4]

/-- **A degenerate direction**: if `X = T - 1` is invertible, `⟨w', X⁻¹ w'⟩ ≥ 0` on the span of
the `v_i` (`i ∈ J`) and `⟨w, X⁻¹ w⟩ = 0` for some `w ≠ 0` in the span, then `u = X⁻¹ w ≠ 0` lies in
the constrained space and `⟪X u, f⟫ = 0` for all `f` there. -/
theorem exists_degenerate_of_inner_eq_zero (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) {ι : Type*}
    (v : ι → L2) (J : Finset ι) (hX : IsUnit (T - 1))
    (hpsd : ∀ β : ι → ℝ,
      0 ≤ ⟪∑ i ∈ J, β i • v i, Ring.inverse (T - 1) (∑ i ∈ J, β i • v i)⟫)
    (β : ι → ℝ) (hw : ∑ i ∈ J, β i • v i ≠ 0)
    (h0 : ⟪∑ i ∈ J, β i • v i, Ring.inverse (T - 1) (∑ i ∈ J, β i • v i)⟫ = 0) :
    ∃ u ∈ ⨅ i ∈ J, (ℝ ∙ v i)ᗮ, u ≠ 0 ∧ ∀ f ∈ ⨅ i ∈ J, (ℝ ∙ v i)ᗮ, ⟪T u - u, f⟫ = 0 := by
  classical
  have hXR : ∀ x, T (Ring.inverse (T - 1) x) - Ring.inverse (T - 1) x = x := fun x => by
    have := congrArg (fun A : L2 →L[ℝ] L2 => A x) (Ring.mul_inverse_cancel _ hX)
    simpa [mul_apply_eq_comp] using this
  have hRsymm : ∀ x y, ⟪Ring.inverse (T - 1) x, y⟫ = ⟪x, Ring.inverse (T - 1) y⟫ := fun x y => by
    calc ⟪Ring.inverse (T - 1) x, y⟫
        = ⟪Ring.inverse (T - 1) x, T (Ring.inverse (T - 1) y) - Ring.inverse (T - 1) y⟫ := by
          rw [hXR]
      _ = ⟪T (Ring.inverse (T - 1) x) - Ring.inverse (T - 1) x, Ring.inverse (T - 1) y⟫ := by
          rw [inner_sub_right, inner_sub_left, hT]
      _ = ⟪x, Ring.inverse (T - 1) y⟫ := by rw [hXR]
  refine ⟨Ring.inverse (T - 1) (∑ i ∈ J, β i • v i), ?_, fun h => hw ?_, fun f hf => ?_⟩
  · -- Perturbing `β` in the direction `e_i` keeps the form nonnegative, so `⟨v_i, X⁻¹ w⟩ = 0`.
    simp only [Submodule.mem_iInf]
    intro i hi
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    refine eq_zero_of_forall_quad_nonneg (k := ⟪v i, Ring.inverse (T - 1) (v i)⟫) fun s => ?_
    have h := hpsd fun j => β j + s * if j = i then 1 else 0
    have hsum : ∑ j ∈ J, (β j + s * if j = i then 1 else 0) • v j =
        ∑ j ∈ J, β j • v j + s • v i := by
      simp [add_smul, Finset.sum_add_distrib, hi]
    rw [hsum] at h
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h
    rw [← hRsymm (∑ j ∈ J, β j • v j) (v i), h0,
      real_inner_comm (v i) (Ring.inverse (T - 1) (∑ j ∈ J, β j • v j))] at h
    nlinarith [h]
  · rw [← hXR (∑ i ∈ J, β i • v i), h, map_zero, sub_zero]
  · rw [hXR, sum_inner]
    simp only [Submodule.mem_iInf] at hf
    exact Finset.sum_eq_zero fun i hi => by
      rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hf i hi),
        mul_zero]

end LTSmallExp.Local
