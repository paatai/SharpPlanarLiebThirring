import LTSmallExp.Local.Separation.Drop
import LTSmallExp.Local.Separation.ResForm.Poles

/-!
# Degenerate momenta are countable (paper, lines 905–913)

For an admissible `Z` the Birman–Schwinger form `⟪B_Z(k) u, u⟫` decreases strictly in `k`
wherever it is positive (`ResForm.inner_bsMul_strictAnti`). Let `N` be a subspace of `L²` and call
`k > 0` degenerate for `N` if some `u ∈ N ∖ 0` satisfies `⟪B_Z(k) u - u, f⟫ = 0` for all `f ∈ N`.
Then `u` lies in no positive space `E ⊆ N` of `B_Z(k)`, the form of `B_Z(k) - 1` on `E ⊕ ℝu` is
the form on `E` (it vanishes on the cross terms and on `u`), and for `s < k` the space `E ⊕ ℝu`
is a positive space of `B_Z(s)` (`exists_posSpace_succ_of_degenerate`). So the antitone function
`k ↦ posDim (B_Z(k)) N`, which is finite, drops at every degenerate momentum: it is injective on
the degenerate momenta, which are therefore countable (`countable_degenerate`).

For `N = L²` a degenerate momentum is an eigenvalue `1` of the compact operator `B_Z(k)`, and in
every interval `(a, b)`, `a > 0`, there are finitely many momenta at which `B_Z(k) - 1` is not
invertible (`ResForm.finite_poles`); hence countably many in all (`countable_not_isUnit`).
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

/-- A degenerate vector `u ∈ N` of `B_Z(k)` enlarges every positive space `E ⊆ N` of `B_Z(k)` to a
positive space `E ⊕ ℝu ⊆ N` of `B_Z(s)`, `s < k`. -/
theorem exists_posSpace_succ_of_degenerate {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ}
    (hZ : Admissible γ Z) {s k : ℝ} (hs : 0 < s) (hsk : s < k) {N : Submodule ℝ L2} {u : L2}
    (huN : u ∈ N) (hu0 : u ≠ 0) (hdeg : ∀ f ∈ N, ⟪bsMul Z k u - u, f⟫ = 0)
    {E : Submodule ℝ L2} [FiniteDimensional ℝ E] (hEN : E ≤ N) (hE : IsPosSpace (bsMul Z k) E) :
    ∃ E' : Submodule ℝ L2, E' ≤ N ∧ IsPosSpace (bsMul Z s) E' ∧
      Module.finrank ℝ E' = Module.finrank ℝ E + 1 := by
  have hk : 0 < k := hs.trans hsk
  have hsymm := (LTFixedRank.bsMul_isPositive hγ hZ hk).isSymmetric
  have hdeg' : ∀ f ∈ N, ⟪bsMul Z k u, f⟫ = ⟪u, f⟫ := fun f hf => by
    have h := hdeg f hf
    rw [inner_sub_left] at h
    linarith
  have huE : u ∉ E := fun h => by
    have h1 := hE u h hu0
    rw [hdeg' u huN, real_inner_self_eq_norm_sq] at h1
    exact lt_irrefl _ h1
  refine ⟨E ⊔ ℝ ∙ u, sup_le hEN ((Submodule.span_singleton_le_iff_mem _ _).2 huN), ?_, ?_⟩
  · intro q hq hq0
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.1 hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hue : ⟪bsMul Z k u, e⟫ = ⟪u, e⟫ := hdeg' e (hEN he)
    have heu : ⟪bsMul Z k e, u⟫ = ⟪e, u⟫ := by
      have h := hsymm e u
      rw [ContinuousLinearMap.coe_coe] at h
      rw [h, real_inner_comm (bsMul Z k u) e, hue, real_inner_comm e u]
    have huu : ⟪bsMul Z k u, u⟫ = ⟪u, u⟫ := hdeg' u huN
    have hform : ⟪bsMul Z k (e + c • u), e + c • u⟫ - ‖e + c • u‖ ^ 2 =
        ⟪bsMul Z k e, e⟫ - ‖e‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, map_add, map_smul]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        heu, huu, hue, real_inner_comm e u]
      ring
    have hge : ‖e + c • u‖ ^ 2 ≤ ⟪bsMul Z k (e + c • u), e + c • u⟫ := by
      by_cases he0 : e = 0
      · subst he0
        rw [map_zero, inner_zero_left, norm_zero] at hform
        linarith
      · linarith [hE e he he0]
    have hpos : 0 < ‖e + c • u‖ ^ 2 := pow_pos (norm_pos_iff.2 hq0) 2
    exact hge.trans_lt (ResForm.inner_bsMul_strictAnti hγ (LTFixedRank.Admissible.bsData hZ) hs
      hsk (by linarith))
  · have hdisj : E ⊓ ℝ ∙ u = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxE, hxu⟩ := Submodule.mem_inf.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxu
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((Submodule.smul_mem_iff E hc).1 hxE) huE
    have h := Submodule.finrank_sup_add_finrank_inf_eq E (ℝ ∙ u)
    rwa [hdisj, finrank_bot, add_zero, finrank_span_singleton hu0] at h

/-- **Degenerate momenta are countable.** -/
theorem countable_degenerate {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    (N : Submodule ℝ L2) :
    {k : ℝ | 0 < k ∧ ∃ u ∈ N, u ≠ 0 ∧ ∀ f ∈ N, ⟪bsMul Z k u - u, f⟫ = 0}.Countable := by
  set D := {k : ℝ | 0 < k ∧ ∃ u ∈ N, u ≠ 0 ∧ ∀ f ∈ N, ⟪bsMul Z k u - u, f⟫ = 0} with hD
  have hfin : ∀ k, 0 < k → posDim (bsMul Z k) N ≠ ⊤ := fun k hk =>
    (posDim_lt_top (LTFixedRank.bsMul_isPositive hγ hZ hk)
      (LTFixedRank.bsMul_isCompact hγ hZ hk) N).ne
  have hstep : ∀ k ∈ D, ∀ s, 0 < s → s < k →
      (posDim (bsMul Z k) N).toNat + 1 ≤ (posDim (bsMul Z s) N).toNat := by
    rintro k ⟨hk, u, huN, hu0, hdeg⟩ s hs hsk
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin k hk)
    obtain ⟨E, hEN, hE, hEfd, hnE⟩ : ∃ E : Submodule ℝ L2, E ≤ N ∧ IsPosSpace (bsMul Z k) E ∧
        FiniteDimensional ℝ E ∧ n ≤ Module.finrank ℝ E := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact ⟨⊥, bot_le, fun v hv hv0 => absurd ((Submodule.mem_bot ℝ).1 hv) hv0,
          inferInstance, by rw [h0]; exact Nat.zero_le _⟩
      · have hlt : ((n - 1 : ℕ) : ℕ∞) < posDim (bsMul Z k) N := by
          rw [← hn]
          exact_mod_cast Nat.sub_lt hpos one_pos
        unfold posDim at hlt
        obtain ⟨E, hlt⟩ := lt_iSup_iff.1 hlt
        obtain ⟨hEN, hlt⟩ := lt_iSup_iff.1 hlt
        obtain ⟨hE, hlt⟩ := lt_iSup_iff.1 hlt
        have h1 : n - 1 < Module.finrank ℝ E := by exact_mod_cast hlt
        exact ⟨E, hEN, hE, Module.finite_of_finrank_pos (by omega), by omega⟩
    obtain ⟨E', hE'N, hE', hrank⟩ :=
      exists_posSpace_succ_of_degenerate hγ hZ hs hsk huN hu0 hdeg hEN hE
    have hle := le_posDim hE'N hE'
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hfin s hs)
    rw [← hm, hrank] at hle
    rw [← hn, ← hm, ENat.toNat_natCast, ENat.toNat_natCast]
    have h2 : Module.finrank ℝ E + 1 ≤ m := by exact_mod_cast hle
    omega
  refine Set.MapsTo.countable_of_injOn (f := fun k => (posDim (bsMul Z k) N).toNat)
    (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro k₁ hk₁ k₂ hk₂ h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hstep k₂ hk₂ k₁ hk₁.1 hlt
    simp only at h
    omega
  · have := hstep k₁ hk₁ k₂ hk₂.1 hlt
    simp only at h
    omega

/-- **`B_Z(k) - 1` is invertible at all but countably many momenta.** -/
theorem countable_not_isUnit {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z) :
    {k : ℝ | 0 < k ∧ ¬ IsUnit (bsMul Z k - 1)}.Countable := by
  have hcount : (⋃ n : ℕ, Real.sqrt '' {t ∈ Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) |
      ¬IsUnit (bsMul Z (Real.sqrt t) - 1)}).Countable :=
    Set.countable_iUnion fun n =>
      ((ResForm.finite_poles hγ hZ (by positivity) _).image _).countable
  refine hcount.mono fun k ⟨hk, hnu⟩ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k ^ 2) (1 / k ^ 2))
  have hk2 : 0 < k ^ 2 := by positivity
  have hn1 : 1 / k ^ 2 < (n : ℝ) + 1 := by linarith [le_max_right (k ^ 2) (1 / k ^ 2)]
  have hn2 : k ^ 2 < (n : ℝ) + 1 := by linarith [le_max_left (k ^ 2) (1 / k ^ 2)]
  refine Set.mem_iUnion.2 ⟨n, k ^ 2, ⟨⟨?_, hn2⟩, ?_⟩, Real.sqrt_sq hk.le⟩
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hk2] at hn1
    linarith
  · rwa [Real.sqrt_sq hk.le]

end LTSmallExp.Local
