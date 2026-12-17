import LTFixedRank.Spectral.CompactMinMax

/-!
# Operator lemmas for the selection of charge cells

* `eig_smul`: `eig (t • T) j = t * eig T j` for `t ≥ 0`;
* `eig_pred_le_of_split`: the block argument of the selection. If, on the orthogonal complement of
  one vector `w`, the form of `T` is bounded by the form of an operator `T'` living on the range of
  a contraction `P`, plus `α` times the defect `‖f‖² - ‖P f‖²` and `δ ‖f‖²`, and
  `eig T n > α + δ`, then `eig T' (n - 1) ≥ eig T n - δ`.
-/

open scoped RealInnerProductSpace
open Filter Topology

noncomputable section

namespace LTFixedRank

namespace Cells

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rayleigh_smul_op (t : ℝ) (T : H →L[ℝ] H) (x : H) :
    rayleigh (t • T) x = t * rayleigh T x := by
  simp only [rayleigh, smul_apply, inner_smul_left, mul_div_assoc]
  rfl

theorem minRayleigh_smul {t : ℝ} (ht : 0 ≤ t) (T : H →L[ℝ] H) (V : Submodule ℝ H) :
    minRayleigh (t • T) V = t * minRayleigh T V := by
  simp only [minRayleigh, rayleigh_smul_op]
  rw [Real.mul_iInf_of_nonneg ht]

theorem eig_smul {t : ℝ} (ht : 0 ≤ t) (T : H →L[ℝ] H) (j : ℕ) :
    eig (t • T) j = t * eig T j := by
  simp only [eig, minRayleigh_smul ht]
  rw [Real.mul_iSup_of_nonneg ht]

/-- The Rayleigh quotient of a nonzero vector is below `eig T 1`. -/
theorem rayleigh_le_eig_one (T : H →L[ℝ] H) {x : H} (hx : x ≠ 0) : rayleigh T x ≤ eig T 1 := by
  have hV : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx
  refine le_trans ?_ (minRayleigh_le_eig T hV)
  refine le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx⟩ fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy0
  have : rayleigh T (c • x) = rayleigh T x := by
    simp only [rayleigh, map_smul, inner_smul_left, inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    simp only [RCLike.conj_to_real]
    field_simp
  rw [this]

/-- Max–min values are approached by subspaces. -/
theorem exists_minRayleigh_gt {T : H →L[ℝ] H} {n : ℕ} {l : ℝ} (hl : l < eig T n)
    (hne : ∃ V : Submodule ℝ H, Module.finrank ℝ V = n) :
    ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧ l < minRayleigh T V := by
  obtain ⟨V₀, hV₀⟩ := hne
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = n} := ⟨⟨V₀, hV₀⟩⟩
  obtain ⟨V, hV⟩ := exists_lt_of_lt_ciSup hl
  exact ⟨V.1, V.2, hV⟩

/-- The block argument: see the module docstring. -/
theorem eig_pred_le_of_split {T T' : H →L[ℝ] H} {P : H →ₗ[ℝ] H} (w : H) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hT'P : ∀ f, ⟪T' f, f⟫ = ⟪T' (P f), P f⟫) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (hsplit : ∀ f, ⟪w, f⟫ = 0 → ⟪T f, f⟫ ≤ ⟪T' f, f⟫ + α * (‖f‖ ^ 2 - ‖P f‖ ^ 2) + δ * ‖f‖ ^ 2)
    {n : ℕ} (hn : 2 ≤ n) (hgap : α + δ < eig T n) : eig T n - δ ≤ eig T' (n - 1) := by
  have hne : ∃ V : Submodule ℝ H, Module.finrank ℝ V = n := by
    by_contra h
    rw [eig_of_not_exists h] at hgap
    linarith
  refine le_of_forall_lt fun c hc => ?_
  set l := max ((c + δ + eig T n) / 2) ((α + δ + eig T n) / 2)
  have hl : l < eig T n := max_lt (by linarith) (by linarith)
  have hl' : α + δ < l := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨V, hV, hlV⟩ := exists_minRayleigh_gt hl hne
  have hVge : ∀ x ∈ V, l * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    exact le_inner_of_le_rayleigh h0 (hlV.le.trans (minRayleigh_le hx h0))
  obtain ⟨U, hUV, hU0, hU⟩ := exists_le_ker hV (innerSL ℝ w : H →L[ℝ] ℝ).toLinearMap
  rw [Module.finrank_self] at hU
  -- the key inequality on `U`
  have key : ∀ x ∈ U, (l - α - δ) * ‖x‖ ^ 2 + α * ‖P x‖ ^ 2 ≤ ⟪T' (P x), P x⟫ := by
    intro x hx
    have h1 := hVge x (hUV hx)
    have h2 := hsplit x (by simpa using hU0 x hx)
    rw [hT'P x] at h2
    nlinarith
  have hinj : Set.InjOn P U := by
    intro x hx y hy hxy
    have hz : x - y ∈ U := U.sub_mem hx hy
    have := key (x - y) hz
    rw [map_sub, hxy, sub_self, map_zero, inner_zero_left, norm_zero] at this
    have : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - y‖]
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  set G : Submodule ℝ H := U.map P
  have hG : Module.finrank ℝ G = n - 1 := by
    have hUfin : FiniteDimensional ℝ U := Module.finite_of_finrank_pos (by omega)
    have : Function.Injective (P.domRestrict U) := by
      intro x y hxy
      exact Subtype.ext (hinj x.2 y.2 hxy)
    rw [← hU]
    have hrange : LinearMap.range (P.domRestrict U) = G := by
      rw [LinearMap.range_domRestrict]
    rw [← hrange, LinearMap.finrank_range_of_inj this]
  have hGne : ∃ x ∈ G, x ≠ 0 := exists_ne_zero_of_finrank hG (by omega)
  have hmin : l - δ ≤ minRayleigh T' G := by
    refine le_minRayleigh hGne fun g hg hg0 => ?_
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hg
    refine le_rayleigh_of_le_inner hg0 ?_
    have h := key x hx
    have hPx := hP x
    have : (l - α - δ) * ‖P x‖ ^ 2 ≤ (l - α - δ) * ‖x‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hPx 2
    nlinarith
  have := (hmin.trans (minRayleigh_le_eig T' hG))
  linarith [le_max_left ((c + δ + eig T n) / 2) ((α + δ + eig T n) / 2)]

end Cells

end LTFixedRank
