import LTSmallExp.Basic.Defs

/-!
# Positive spaces and counts

For a bounded operator `T` on a real inner product space and `j ≥ 1`, the max–min value
`eig T j` exceeds one iff some `j`-dimensional subspace is *positive*, i.e. carries
`⟪T u, u⟫ > ‖u‖²` for `u ≠ 0` (the infimum of the Rayleigh quotient over the unit sphere of a
finite-dimensional space is attained). With the Birman–Schwinger principle this identifies the
count `N_X(k)` with the largest dimension of a positive space of `B_X(k)` (paper, line 172).
-/

open scoped RealInnerProductSpace ENNReal
open MeasureTheory

noncomputable section

namespace LTSmallExp

open LTFixedRank (eig minRayleigh rayleigh bsMul negCount momentum L2)

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subspace on which `⟪T u, u⟫ > ‖u‖²` for all `u ≠ 0`. -/
def IsPosSpace (T : H →L[ℝ] H) (E : Submodule ℝ H) : Prop :=
  ∀ u ∈ E, u ≠ 0 → ‖u‖ ^ 2 < ⟪T u, u⟫

theorem IsPosSpace.mono {T : H →L[ℝ] H} {E F : Submodule ℝ H} (hE : IsPosSpace T E)
    (hFE : F ≤ E) : IsPosSpace T F :=
  fun u hu h0 => hE u (hFE hu) h0

/-- On a positive space of positive finite dimension the Rayleigh quotient is bounded below by a
constant larger than one. -/
theorem IsPosSpace.exists_one_lt_le {T : H →L[ℝ] H} {E : Submodule ℝ H}
    (hE : IsPosSpace T E) (hpos : 0 < Module.finrank ℝ E) :
    ∃ m : ℝ, 1 < m ∧ ∀ u ∈ E, u ≠ 0 → m ≤ rayleigh T u := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos hpos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  have hcpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous fun v : E => ⟪T (v : H), (v : H)⟫ := by fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  have hv₀1 : ‖(v₀ : H)‖ = 1 := mem_sphere_zero_iff_norm.1 hv₀
  have hv₀0 : (v₀ : H) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv₀1; exact zero_ne_one hv₀1
  refine ⟨⟪T (v₀ : H), (v₀ : H)⟫, ?_, fun u hu h0 => ?_⟩
  · have := hE _ v₀.2 hv₀0
    rwa [hv₀1, one_pow] at this
  · have hun : 0 < ‖u‖ := norm_pos_iff.2 h0
    set w : E := ⟨‖u‖⁻¹ • u, E.smul_mem _ hu⟩
    have hw : w ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖‖u‖⁻¹ • u‖ = 1
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hun.ne'
    have h1 : ⟪T (v₀ : H), (v₀ : H)⟫ ≤ ⟪T (w : H), (w : H)⟫ := hmin hw
    simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
    rw [rayleigh]
    rw [le_div_iff₀ (by positivity)]
    have h2 : ‖u‖⁻¹ * (‖u‖⁻¹ * ⟪T u, u⟫) = ⟪T u, u⟫ / ‖u‖ ^ 2 := by
      field_simp
    rw [h2, le_div_iff₀ (by positivity)] at h1
    exact h1

/-- `1 < eig T j` iff there is a `j`-dimensional positive space (`j ≥ 1`). -/
theorem one_lt_eig_iff (T : H →L[ℝ] H) {j : ℕ} (hj : 1 ≤ j) :
    1 < eig T j ↔ ∃ E : Submodule ℝ H, Module.finrank ℝ E = j ∧ IsPosSpace T E := by
  constructor
  · intro h
    by_cases hne : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = j}
    · obtain ⟨⟨V, hV⟩, hlt⟩ := exists_lt_of_lt_ciSup h
      refine ⟨V, hV, fun u hu h0 => ?_⟩
      have h1 : 1 < rayleigh T u := hlt.trans_le (LTFixedRank.minRayleigh_le hu h0)
      rw [rayleigh, lt_div_iff₀ (by positivity), one_mul] at h1
      exact h1
    · rw [not_nonempty_iff] at hne
      have : eig T j = 0 := Real.iSup_of_isEmpty _
      rw [this] at h
      exact absurd h (by norm_num)
  · rintro ⟨E, hE, hpos⟩
    obtain ⟨m, hm, hle⟩ := hpos.exists_one_lt_le (by omega)
    refine hm.trans_le ((LTFixedRank.le_minRayleigh ?_ hle).trans
      (LTFixedRank.minRayleigh_le_eig T hE))
    exact LTFixedRank.exists_ne_zero_of_finrank hE hj

/-- An extended natural number is bounded by `B` if all its finite lower bounds are. -/
theorem coe_enat_le_of_forall {c : ℕ∞} {B : ℝ≥0∞}
    (h : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ c → (j : ℝ≥0∞) ≤ B) : (c : ℝ≥0∞) ≤ B := by
  induction c using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have h1 := h (n + 1) (by omega) le_top
    refine le_trans ?_ h1
    rw [← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.2 (hn.trans (by exact_mod_cast Nat.lt_succ_self n)).le
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simpa using h n hn le_rfl

end General

section Counts

variable {γ k : ℝ} {X : Plane → ℝ}

/-- `j ≤ N_X(k)` iff `B_X(k)` has a `j`-dimensional positive space (`j ≥ 1`). -/
theorem le_negCount_iff_posSpace (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {j : ℕ}
    (hj : 1 ≤ j) : (j : ℕ∞) ≤ negCount X k ↔
      ∃ E : Submodule ℝ L2, Module.finrank ℝ E = j ∧ IsPosSpace (bsMul X k) E := by
  rw [le_negCount_iff' hγ hX hk hj, lt_momentum_iff hγ hX hk hj, one_lt_eig_iff _ hj]

/-- The dimension of a positive space of `B_X(k)` is at most `N_X(k)`. -/
theorem finrank_le_negCount (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k)
    {E : Submodule ℝ L2} (hE : IsPosSpace (bsMul X k) E) :
    (Module.finrank ℝ E : ℕ∞) ≤ negCount X k := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h | h
  · simp [h]
  · exact (le_negCount_iff_posSpace hγ hX hk h).2 ⟨E, rfl, hE⟩

/-- A bound on the dimensions of all positive spaces bounds the count. -/
theorem negCount_le_of_posSpace (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {B : ℝ≥0∞}
    (h : ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E → 1 ≤ Module.finrank ℝ E →
      IsPosSpace (bsMul X k) E → (Module.finrank ℝ E : ℝ≥0∞) ≤ B) :
    (negCount X k : ℝ≥0∞) ≤ B := by
  refine coe_enat_le_of_forall fun j hj hjc => ?_
  obtain ⟨E, hE, hpos⟩ := (le_negCount_iff_posSpace hγ hX hk hj).1 hjc
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have := h E hfin (by omega) hpos
  rwa [hE] at this

end Counts

end LTSmallExp
