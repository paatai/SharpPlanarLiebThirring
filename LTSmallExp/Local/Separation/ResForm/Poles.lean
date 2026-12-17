import LTSmallExp.Local.Separation.Drop

/-!
# Finitely many poles

For `0 < a`, the points `t ∈ (a, b)` at which `B_Z(√t) - 1` is not invertible are finite in
number (`finite_poles`); these are the only possible poles of `f` in `(a, b)` (paper, line 910).

At such a momentum `u` the compact operator `B_Z(u)` has the eigenvalue `1`. Adding the
eigenvector to a positive space of `B_Z(u)` gives a space on which `⟨B_Z(u) q, q⟩ ≥ ‖q‖²`, and since
the form of `B_Z` is strictly decreasing in the momentum wherever it is positive
(`inner_bsMul_strictAnti`), this is a positive space of `B_Z(s)` for every `s < u`. So `n` such
momenta above `s` give a positive space of `B_Z(s)` of dimension `n` (`exists_posSpace_card`),
while `B_Z(s)` is positive and compact.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (L2 bsMul BSData innerU riesz srcFun toL2)

variable {γ : ℝ} {Z : Plane → ℝ}

/-- Strict decrease of the Birman–Schwinger form where it is positive: with `ℓ = ⟨y, √Z ·⟩`,
`a = R_k ℓ`, `b = R_d ℓ`, the difference is `‖a - b‖_k² + (d² - k²)‖b‖²`, and `b ≠ 0`. -/
theorem inner_bsMul_strictAnti (hγ : 0 < γ) (hZ : BSData γ Z) {k d : ℝ} (hk : 0 < k)
    (hkd : k < d) {y : L2} (hy : 0 < ⟪bsMul Z d y, y⟫) : ⟪bsMul Z d y, y⟫ < ⟪bsMul Z k y, y⟫ := by
  have hd : 0 < d := hk.trans hkd
  set ℓ := srcFun Z y
  set a := riesz k ℓ
  set b := riesz d ℓ
  have ha : ℓ a = innerU k a a := (LTFixedRank.innerU_riesz hk.ne' ℓ a).symm
  have hb : ℓ b = innerU d b b := (LTFixedRank.innerU_riesz hd.ne' ℓ b).symm
  have hab : ℓ b = innerU k a b := (LTFixedRank.innerU_riesz hk.ne' ℓ b).symm
  have hBk : ⟪bsMul Z k y, y⟫ = ℓ a := (LTFixedRank.srcFun_riesz hγ hZ hk y).symm
  have hBd : ⟪bsMul Z d y, y⟫ = ℓ b := (LTFixedRank.srcFun_riesz hγ hZ hd y).symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [hBd, h, map_zero] at hy
    exact lt_irrefl _ hy
  have hpos := LTFixedRank.toL2_norm_sq_pos hb0
  have hsq : innerU k (a - b) (a - b) = innerU k a a - 2 * innerU k a b + innerU k b b := by
    simp only [map_sub, sub_apply]
    rw [LTFixedRank.innerU_comm k b a]
    ring
  have h0 : 0 ≤ innerU k (a - b) (a - b) := by
    rw [LTFixedRank.innerU_self]; positivity
  have hdk : innerU d b b - innerU k b b = (d ^ 2 - k ^ 2) * ‖toL2 b‖ ^ 2 := by
    rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]; ring
  have hc : 0 < d ^ 2 - k ^ 2 := by nlinarith
  rw [hBk, hBd]
  nlinarith [mul_pos hc hpos]

theorem exists_eigenvector_of_not_isUnit (hγ : 0 < γ) (hZ : Admissible γ Z) {u : ℝ} (hu : 0 < u)
    (h : ¬IsUnit (bsMul Z u - 1)) : ∃ v : L2, v ≠ 0 ∧ bsMul Z u v = v := by
  rcases (LTFixedRank.bsMul_isCompact hγ hZ hu).hasEigenvalue_or_mem_resolventSet
    (μ := (1 : ℝ)) one_ne_zero with h' | h'
  · obtain ⟨ψ, hψ⟩ := h'.exists_hasEigenvector
    exact ⟨ψ, hψ.2, by simpa using hψ.apply_eq_smul⟩
  · rw [spectrum.mem_resolventSet_iff] at h'
    exact absurd (by simpa using h'.neg) h

/-- An eigenvector of `B_Z(u)` with eigenvalue `1` enlarges every positive space of `B_Z(u)` to a
positive space of `B_Z(s)`, `s < u`. -/
theorem exists_posSpace_succ (hγ : 0 < γ) (hZ : Admissible γ Z) {s u : ℝ} (hs : 0 < s)
    (hsu : s < u) (hpole : ¬IsUnit (bsMul Z u - 1)) {E : Submodule ℝ L2} [FiniteDimensional ℝ E]
    (hE : IsPosSpace (bsMul Z u) E) :
    ∃ E' : Submodule ℝ L2, FiniteDimensional ℝ E' ∧ IsPosSpace (bsMul Z s) E' ∧
      Module.finrank ℝ E' = Module.finrank ℝ E + 1 := by
  have hu : 0 < u := hs.trans hsu
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_not_isUnit hγ hZ hu hpole
  have hsymm := (LTFixedRank.bsMul_isPositive hγ hZ hu).isSymmetric
  have hvE : v ∉ E := fun h ↦ by
    have := hE v h hv0
    rw [hv, real_inner_self_eq_norm_sq] at this
    exact lt_irrefl _ this
  refine ⟨E ⊔ ℝ ∙ v, inferInstance, ?_, ?_⟩
  · intro q hq hq0
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.1 hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hev : ⟪bsMul Z u e, v⟫ = ⟪e, v⟫ := by
      have h := hsymm e v
      rw [ContinuousLinearMap.coe_coe] at h
      rw [h, hv]
    have hform : ⟪bsMul Z u (e + c • v), e + c • v⟫ - ‖e + c • v‖ ^ 2 =
        ⟪bsMul Z u e, e⟫ - ‖e‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, map_add, map_smul, hv]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hev, real_inner_comm e v]
      ring
    have hge : ‖e + c • v‖ ^ 2 ≤ ⟪bsMul Z u (e + c • v), e + c • v⟫ := by
      by_cases he0 : e = 0
      · subst he0
        rw [map_zero, inner_zero_left, norm_zero] at hform
        linarith
      · linarith [hE e he he0]
    have hpos : 0 < ‖e + c • v‖ ^ 2 := pow_pos (norm_pos_iff.2 hq0) 2
    exact hge.trans_lt (inner_bsMul_strictAnti hγ (LTFixedRank.Admissible.bsData hZ) hs hsu
      (by linarith))
  · have hdisj : E ⊓ ℝ ∙ v = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxE, hxv⟩ := Submodule.mem_inf.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxv
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((Submodule.smul_mem_iff E hc).1 hxE) hvE
    have h := Submodule.finrank_sup_add_finrank_inf_eq E (ℝ ∙ v)
    rwa [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at h

/-- `n` non-invertibility points above `s` give a positive space of `B_Z(s)` of dimension `n`. -/
theorem exists_posSpace_card (hγ : 0 < γ) (hZ : Admissible γ Z) (S : Finset ℝ) :
    ∀ s : ℝ, 0 < s → (∀ u ∈ S, s < u ∧ ¬IsUnit (bsMul Z u - 1)) →
      ∃ E : Submodule ℝ L2, FiniteDimensional ℝ E ∧ IsPosSpace (bsMul Z s) E ∧
        S.card ≤ Module.finrank ℝ E := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro s _ _
    exact ⟨⊥, inferInstance, fun u hu h0 ↦ absurd ((Submodule.mem_bot ℝ).1 hu) h0, by simp⟩
  | insert a S haS ih =>
    intro s hs hS
    obtain ⟨hsa, hpole⟩ := hS a (Finset.mem_insert_self a S)
    obtain ⟨E, hEfd, hE, hcard⟩ := ih a (hs.trans hsa) fun u hu ↦
      ⟨haS u hu, (hS u (Finset.mem_insert_of_mem hu)).2⟩
    obtain ⟨E', hE'fd, hE', hrank⟩ := exists_posSpace_succ hγ hZ hs hsa hpole hE
    refine ⟨E', hE'fd, hE', ?_⟩
    rw [Finset.card_insert_of_notMem (fun h ↦ lt_irrefl a (haS a h)), hrank]
    omega

/-- **Finitely many poles** in `(a, b)` for `a > 0`. -/
theorem finite_poles (hγ : 0 < γ) (hZ : Admissible γ Z) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    {t ∈ Ioo a b | ¬IsUnit (bsMul Z (Real.sqrt t) - 1)}.Finite := by
  by_contra hinf
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (posDim_lt_top
    (LTFixedRank.bsMul_isPositive hγ hZ hs) (LTFixedRank.bsMul_isCompact hγ hZ hs) ⊤).ne
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hinj : Set.InjOn Real.sqrt S := fun t ht t' ht' h ↦ by
    have h1 := (hSsub ht).1.1
    have h2 := (hSsub ht').1.1
    rwa [Real.sqrt_inj (by linarith) (by linarith)] at h
  obtain ⟨E, -, hE, hcard⟩ := exists_posSpace_card hγ hZ (S.image Real.sqrt) (Real.sqrt a) hs
    (fun u hu ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨Real.sqrt_lt_sqrt ha.le (hSsub ht).1.1, (hSsub ht).2⟩)
  rw [Finset.card_image_of_injOn hinj, hScard] at hcard
  have hle := le_posDim (le_top : E ≤ ⊤) hE
  rw [← hN] at hle
  have : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := le_trans (by exact_mod_cast hcard) hle
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self N)

end LTSmallExp.Local.ResForm
