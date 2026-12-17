import LTFixedRank.Tree.Split.ChildFields.Defs

/-!
# The separate scalar of one block and its zero at the crossing

Paper, Section 6.3. For a unit charge vector `w`, a symmetric block `B` with `‖Q B‖ ≤ 1/2`
(`Q = I - |w⟩⟨w|`) and a weight `m`, the separate scalar is `m⁻¹ ⟨ζ, (1 - B) ζ⟩` with the
completed charge vector `ζ = compVec w B`. It is the minimum of `m⁻¹ ⟨v, (1 - B) v⟩` over
`⟨w, v⟩ = 1` (`inner_compVec_le`), so for `m > 0` it is `≤ 0` exactly when the top eigenvalue
of `B` is at least `1`, and it vanishes when `B` has the eigenvalue `1`.

`crossTime_spec`: the last time in `[a, b]` at which a continuous top eigenvalue is `≥ 1` is a
crossing (eigenvalue `1`) when the eigenvalue is `≥ 1` at `a` and `≤ 1` at `b`.

Applied to the boosted fast elimination `elimBlock_ii` this gives the scalar `f_i^{F,0}`
(`ChildData.markScalar`) and its zero at the mark `b_{i,G}` (`markScalar_mark_eq_zero`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The separate scalar `m⁻¹ ⟨ζ, (1 - B) ζ⟩`, `ζ = compVec w B`. -/
def compScalar (m : ℝ) (w : L2) (B : L2 →L[ℝ] L2) : ℝ :=
  m⁻¹ * ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ

namespace CompScalar

variable {w : L2} {B : L2 →L[ℝ] L2}

theorem isUnit_neutralOp (hw : ‖w‖ = 1) (hB : ‖neutralProj w ∘L B‖ ≤ 1 / 2) :
    IsUnit (neutralOp w B) := by
  rw [neutralOp_eq hw]
  exact isUnit_one_sub ((norm_QBQ_le hw B).trans_lt (by linarith))

/-- On neutral vectors, `⟨u, B u⟩ ≤ ‖u‖² / 2`. -/
theorem inner_B_le_of_neutral (hB : ‖neutralProj w ∘L B‖ ≤ 1 / 2) {u : L2}
    (hu : neutralProj w u = u) : ⟪u, B u⟫_ℝ ≤ ‖u‖ ^ 2 / 2 := by
  have e : ⟪u, B u⟫_ℝ = ⟪u, (neutralProj w ∘L B) u⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ← neutralProj_symm, hu]
  rw [e]
  calc _ ≤ ‖u‖ * ‖(neutralProj w ∘L B) u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (1 / 2 * ‖u‖) := by
        gcongr
        exact ((neutralProj w ∘L B).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    _ = _ := by ring

theorem neutralProj_of_inner_eq_zero {u : L2} (hu : ⟪w, u⟫_ℝ = 0) : neutralProj w u = u := by
  rw [neutralProj, sub_apply, rankOneOp_apply, hu, zero_smul, sub_zero]
  rfl

variable (hw : ‖w‖ = 1) (hBs : B.IsSymmetric) (hB : ‖neutralProj w ∘L B‖ ≤ 1 / 2)
include hw hBs hB

/-- Expansion about `ζ`: for `⟨w, v⟩ = 1`,
`⟨v, (1 - B) v⟩ = ⟨ζ, (1 - B) ζ⟩ + ⟨u, (1 - B) u⟩` with `u = v - ζ` neutral. -/
theorem inner_expand {v : L2} (hv : ⟪w, v⟫_ℝ = 1) :
    ⟪v, v - B v⟫_ℝ = ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ +
      ⟪v - compVec w B, (v - compVec w B) - B (v - compVec w B)⟫_ℝ := by
  have hD := isUnit_neutralOp hw hB
  set ζ := compVec w B
  obtain ⟨u, rfl⟩ : ∃ u, v = ζ + u := ⟨v - ζ, by abel⟩
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    rw [inner_add_right, inner_w_compVec hw hD] at hv; linarith
  have hQu := neutralProj_of_inner_eq_zero hwu
  have hst : ⟪u, ζ - B ζ⟫_ℝ = 0 := by
    rw [← hQu, neutralProj_symm, neutralProj_one_sub_compVec hw hD, inner_zero_right]
  have hsym : ⟪ζ, u - B u⟫_ℝ = ⟪u, ζ - B ζ⟫_ℝ := by
    have h := hBs ζ u
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [inner_sub_right, inner_sub_right, ← h, real_inner_comm ζ u, real_inner_comm (B ζ) u]
  rw [map_add, show ζ + u - (B ζ + B u) = (ζ - B ζ) + (u - B u) by abel,
    inner_add_left, inner_add_right, inner_add_right, hsym, hst, add_sub_cancel_left]
  ring

/-- `ζ` minimizes `⟨v, (1 - B) v⟩` over `⟨w, v⟩ = 1`. -/
theorem inner_compVec_le {v : L2} (hv : ⟪w, v⟫_ℝ = 1) :
    ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ ≤ ⟪v, v - B v⟫_ℝ := by
  have hD := isUnit_neutralOp hw hB
  rw [inner_expand hw hBs hB hv]
  set u := v - compVec w B
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    rw [inner_sub_right, hv, inner_w_compVec hw hD, sub_self]
  have h := inner_B_le_of_neutral hB (neutralProj_of_inner_eq_zero hwu)
  have : 0 ≤ ⟪u, u - B u⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖u‖]
  linarith

omit hw hBs in
/-- An eigenvector with eigenvalue `≥ 1` has a nonzero charge. -/
theorem inner_w_ne_zero_of_eigen {v : L2} (hv0 : v ≠ 0) {l : ℝ} (hl : 1 ≤ l)
    (hBv : B v = l • v) : ⟪w, v⟫_ℝ ≠ 0 := by
  intro h0
  have h := inner_B_le_of_neutral hB (neutralProj_of_inner_eq_zero h0)
  rw [hBv, inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

/-- At an eigenvector with eigenvalue `λ ≥ 1`: `⟨ζ, (1 - B) ζ⟩ ≤ 0`. -/
theorem inner_compVec_nonpos_of_eigen {v : L2} (hv0 : v ≠ 0) {l : ℝ} (hl : 1 ≤ l)
    (hBv : B v = l • v) : ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ ≤ 0 := by
  have hc := inner_w_ne_zero_of_eigen hB hv0 hl hBv
  set c := ⟪w, v⟫_ℝ
  set v' := c⁻¹ • v
  have hv' : ⟪w, v'⟫_ℝ = 1 := by rw [inner_smul_right]; exact inv_mul_cancel₀ hc
  refine (inner_compVec_le hw hBs hB hv').trans ?_
  have : v' - B v' = (1 - l) • v' := by
    rw [map_smul, hBv, smul_comm, sub_smul, one_smul]
  rw [this, inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖v'‖]

/-- If `B` has the eigenvalue `1`, then `⟨ζ, (1 - B) ζ⟩ = 0`. -/
theorem inner_compVec_eq_zero_of_fixed {v : L2} (hv0 : v ≠ 0) (hBv : B v = v) :
    ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ = 0 := by
  have hD := isUnit_neutralOp hw hB
  have hBv' : B v = (1 : ℝ) • v := by rw [one_smul]; exact hBv
  have hc := inner_w_ne_zero_of_eigen hB hv0 le_rfl hBv'
  set c := ⟪w, v⟫_ℝ
  set v' := c⁻¹ • v
  have hv' : ⟪w, v'⟫_ℝ = 1 := by rw [inner_smul_right]; exact inv_mul_cancel₀ hc
  have hfix : v' - B v' = 0 := by rw [map_smul, hBv, sub_self]
  have e := inner_expand hw hBs hB hv'
  rw [hfix, inner_zero_right] at e
  set ζ := compVec w B
  have hwu : ⟪w, v' - ζ⟫_ℝ = 0 := by
    rw [inner_sub_right, hv', inner_w_compVec hw hD, sub_self]
  have hu : ⟪v' - ζ, (v' - ζ) - B (v' - ζ)⟫_ℝ = 0 := by
    rw [map_sub, show v' - ζ - (B v' - B ζ) = (v' - B v') - (ζ - B ζ) by abel, hfix, zero_sub,
      inner_neg_right, ← neutralProj_of_inner_eq_zero hwu, neutralProj_symm,
      neutralProj_one_sub_compVec hw hD, inner_zero_right, neg_zero]
  linarith

/-- The separate scalar is `≤ 0` when the top eigenvalue is `≥ 1` (`m > 0`, `B` compact). -/
theorem compScalar_nonpos (hBc : IsCompactOperator B) {m : ℝ} (hm : 0 < m)
    (h1 : 1 ≤ eig B 1) : compScalar m w B ≤ 0 := by
  obtain ⟨D⟩ := exists_eigenData_of_eig_pos hBs hBc (n := 1) (by linarith)
  have hlam : D.lam 0 = eig B 1 := (D.eig_eq Nat.zero_lt_one).symm
  have hv0 : D.e 0 ≠ 0 := by
    intro h
    have := D.norm_e Nat.zero_lt_one
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h := inner_compVec_nonpos_of_eigen hw hBs hB hv0 (hlam ▸ h1) (D.eigen 0 Nat.zero_lt_one)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hm).le h

/-- The separate scalar vanishes when `B` has the eigenvalue `1`. -/
theorem compScalar_eq_zero_of_fixed {m : ℝ} {v : L2} (hv0 : v ≠ 0) (hBv : B v = v) :
    compScalar m w B = 0 := by
  rw [compScalar, inner_compVec_eq_zero_of_fixed hw hBs hB hv0 hBv, mul_zero]

/-- The separate scalar vanishes when the top eigenvalue is `1` (`B` compact). -/
theorem compScalar_eq_zero (hBc : IsCompactOperator B) (m : ℝ) (h1 : eig B 1 = 1) :
    compScalar m w B = 0 := by
  obtain ⟨D⟩ := exists_eigenData_of_eig_pos hBs hBc (n := 1) (by rw [h1]; exact one_pos)
  have hlam : D.lam 0 = 1 := by rw [← D.eig_eq Nat.zero_lt_one, h1]
  have hv : B (D.e 0) = D.e 0 := by rw [D.eigen 0 Nat.zero_lt_one, hlam, one_smul]
  have hv0 : D.e 0 ≠ 0 := by
    intro h
    have := D.norm_e Nat.zero_lt_one
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact compScalar_eq_zero_of_fixed hw hBs hB hv0 hv

omit hBs hB in
/-- Conversely, a nonpositive scalar forces the top eigenvalue to be `≥ 1`. -/
theorem one_le_eig_of_compScalar_nonpos (hD : IsUnit (neutralOp w B)) {m : ℝ} (hm : 0 < m)
    (h : compScalar m w B ≤ 0) : 1 ≤ eig B 1 := by
  set ζ := compVec w B
  have hζ : ⟪w, ζ⟫_ℝ = 1 := inner_w_compVec hw hD
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hζ; exact zero_ne_one hζ
  have hq : ⟪ζ, ζ - B ζ⟫_ℝ ≤ 0 := by
    have := (mul_nonpos_iff.1 h)
    rcases this with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 (not_le.2 (inv_pos.2 hm))
  have hn : 0 < ‖ζ‖ ^ 2 := by positivity
  have hr : 1 ≤ rayleigh B ζ := by
    rw [rayleigh, le_div_iff₀ hn, one_mul, ← real_inner_self_eq_norm_sq]
    rw [inner_sub_right] at hq; linarith [real_inner_comm ζ (B ζ)]
  exact hr.trans (rayleigh_le_eig_one B hζ0)

end CompScalar

namespace CompScalar

variable {w : L2}

/-- Scaling: `f(c B') ≤ c f(B') + (1 - c) ‖ζ'‖² / m` (test `ζ' = compVec w B'`). -/
theorem compScalar_smul_le (hw : ‖w‖ = 1) {B' : L2 →L[ℝ] L2} {c m : ℝ} (hm : 0 < m)
    (hBs : (c • B').IsSymmetric) (hB : ‖neutralProj w ∘L (c • B')‖ ≤ 1 / 2)
    (hD' : IsUnit (neutralOp w B')) :
    compScalar m w (c • B') ≤ c * compScalar m w B' + (1 - c) * ‖compVec w B'‖ ^ 2 / m := by
  have h := inner_compVec_le hw hBs hB (inner_w_compVec hw hD')
  set ζ := compVec w B'
  have e : ⟪ζ, ζ - (c • B') ζ⟫_ℝ = c * ⟪ζ, ζ - B' ζ⟫_ℝ + (1 - c) * ‖ζ‖ ^ 2 := by
    rw [ContinuousLinearMap.smul_apply, inner_sub_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [e] at h
  unfold compScalar
  have hm' := (inv_pos.2 hm).le
  have := mul_le_mul_of_nonneg_left h hm'
  rw [div_eq_mul_inv]
  nlinarith


end CompScalar

/-! ### Last crossings -/

section Cross

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem continuousOn_eig {B : ℝ → H →L[ℝ] H} {s : Set ℝ} (hB : ContinuousOn B s) (k : ℕ) :
    ContinuousOn (fun t => eig (B t) k) s := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hB t ht) ε hε
  refine ⟨δ, hδ, fun {t'} ht' hd => ?_⟩
  have e : B t' = B t + (B t' - B t) := by abel
  rw [Real.dist_eq, e]
  exact (abs_eig_add_sub_le _ _ k).trans_lt (by rw [← dist_eq_norm]; exact h ht' hd)

/-- The last crossing: for a continuous `k`-th eigenvalue with `1 ≤ eig (B a) k` and
`eig (B b) k ≤ 1`, the time `c = crossTime B k a b` lies in `[a, b]`, `eig (B c) k = 1`, and the
eigenvalue is `< 1` on `(c, b]`. -/
theorem crossTime_spec {B : ℝ → H →L[ℝ] H} {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hB : ContinuousOn (fun t => eig (B t) k) (Set.Icc a b)) (ha : 1 ≤ eig (B a) k)
    (hb : eig (B b) k ≤ 1) :
    ChildData.crossTime B k a b ∈ Set.Icc a b ∧ eig (B (ChildData.crossTime B k a b)) k = 1 ∧
      ∀ t ∈ Set.Ioc (ChildData.crossTime B k a b) b, eig (B t) k < 1 := by
  set S₀ := {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}
  set S := insert a S₀
  have hS : S₀ = Set.Icc a b ∩ (fun t => eig (B t) k) ⁻¹' Set.Ici 1 := rfl
  have hcl : IsClosed S := by
    have h0 : IsClosed S₀ := by
      rw [hS]; exact hB.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    show IsClosed (insert a S₀)
    rw [Set.insert_eq]; exact isClosed_singleton.union h0
  have hne : S.Nonempty := ⟨a, Set.mem_insert a _⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => by
    rcases ht with rfl | ht
    · exact hab
    · exact ht.1.2⟩
  have hmem : sSup S ∈ S₀ := by
    rcases hcl.csSup_mem hne hbdd with h | h
    · rw [h]; exact ⟨⟨le_rfl, hab⟩, ha⟩
    · exact h
  have hc : ChildData.crossTime B k a b = sSup S := by unfold ChildData.crossTime; rfl
  rw [hc]
  have hafter : ∀ t ∈ Set.Ioc (sSup S) b, eig (B t) k < 1 := by
    intro t ht
    by_contra hlt
    have htS : t ∈ S₀ := ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, not_lt.1 hlt⟩
    exact absurd (le_csSup hbdd (Set.mem_insert_of_mem a htS)) (not_le.2 ht.1)
  refine ⟨hmem.1, le_antisymm ?_ hmem.2, hafter⟩
  rcases hmem.1.2.lt_or_eq with hlt | heq
  · have hcont : ContinuousWithinAt (fun t => eig (B t) k) (Set.Ioc (sSup S) b) (sSup S) :=
      (hB _ hmem.1).mono fun t ht => ⟨hmem.1.1.trans ht.1.le, ht.2⟩
    have hcl' : sSup S ∈ closure (Set.Ioc (sSup S) b) := by
      rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩
    exact ContinuousWithinAt.closure_le (f := fun t => eig (B t) k) (g := fun _ => (1 : ℝ)) hcl'
      hcont continuousWithinAt_const fun t ht => (hafter t ht).le
  · rw [heq]; exact hb

/-- If the eigenvalue is `≥ 1` at some `t₀ ∈ [a, b]`, the last crossing time is `≥ t₀` and the
eigenvalue is `≥ 1` there. -/
theorem crossTime_one_le {B : ℝ → H →L[ℝ] H} {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hB : ContinuousOn (fun t => eig (B t) k) (Set.Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (h1 : 1 ≤ eig (B t₀) k) :
    ChildData.crossTime B k a b ∈ Set.Icc a b ∧ t₀ ≤ ChildData.crossTime B k a b ∧
      1 ≤ eig (B (ChildData.crossTime B k a b)) k := by
  set S₀ := {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}
  set S := insert a S₀
  have hS : S₀ = Set.Icc a b ∩ (fun t => eig (B t) k) ⁻¹' Set.Ici 1 := rfl
  have hcl : IsClosed S := by
    have h0 : IsClosed S₀ := by
      rw [hS]; exact hB.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    show IsClosed (insert a S₀)
    rw [Set.insert_eq]; exact isClosed_singleton.union h0
  have hne : S.Nonempty := ⟨a, Set.mem_insert a _⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => by
    rcases ht with rfl | ht
    · exact hab
    · exact ht.1.2⟩
  have hc : ChildData.crossTime B k a b = sSup S := by unfold ChildData.crossTime; rfl
  rw [hc]
  have ht₀S : t₀ ∈ S := Set.mem_insert_of_mem a ⟨ht₀, h1⟩
  have hle : t₀ ≤ sSup S := le_csSup hbdd ht₀S
  rcases hcl.csSup_mem hne hbdd with h | h
  · rw [h] at hle ⊢
    have : t₀ = a := le_antisymm hle ht₀.1
    exact ⟨⟨le_rfl, hab⟩, hle, this ▸ h1⟩
  · exact ⟨h.1, hle, h.2⟩

end Cross

/-! ### The scalar of the fast elimination -/

namespace ChildData

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}
variable (P : TreeNode C) (E : WideEq P) (y b₀ : ℝ)

/-- The separate scalar `f_i^{F,0}(t)` of the boosted fast elimination (before the slow
shift). -/
def markScalar (n : ℕ) (i : Fin F.q) (t : ℝ) : ℝ :=
  compScalar (chargeWeight (P.hyp.μ n) i i) (P.hyp.w n i) (elimBlock P E y b₀ n i i t)

variable {P E y b₀}

/-- The mark is a crossing of `elimBlock_ii` with `1` in the child window, and `f_i^{F,0}`
vanishes there: given continuity of `elimBlock_ii` on the window, symmetry, compactness,
`‖Q_i elimBlock_ii‖ ≤ 1/2` at the mark, and the endpoint conditions
`eig ≥ 1` at `lo`, `eig ≤ 1` at `hi`. -/
theorem markScalar_mark_eq_zero {n : ℕ} {i : Fin F.q}
    (hlohi : lo P E y n ≤ hi P E y n)
    (hcont : ContinuousOn (elimBlock P E y b₀ n i i) (Set.Icc (lo P E y n) (hi P E y n)))
    (hlo : 1 ≤ eig (elimBlock P E y b₀ n i i (lo P E y n)) 1)
    (hhi : eig (elimBlock P E y b₀ n i i (hi P E y n)) 1 ≤ 1)
    (hsymm : ∀ t, (elimBlock P E y b₀ n i i t).IsSymmetric)
    (hcpt : ∀ t, IsCompactOperator (elimBlock P E y b₀ n i i t))
    (hQ : ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      ‖neutralProj (P.hyp.w n i) ∘L elimBlock P E y b₀ n i i t‖ ≤ 1 / 2) :
    Real.log (mark P E y b₀ n i) ∈ Set.Icc (lo P E y n) (hi P E y n) ∧
      eig (elimBlock P E y b₀ n i i (Real.log (mark P E y b₀ n i))) 1 = 1 ∧
      markScalar P E y b₀ n i (Real.log (mark P E y b₀ n i)) = 0 := by
  obtain ⟨hmem, heig, -⟩ := crossTime_spec hlohi (continuousOn_eig hcont 1) hlo hhi
  rw [mark, Real.log_exp]
  exact ⟨hmem, heig, CompScalar.compScalar_eq_zero (P.hyp.norm_w n i) (hsymm _) (hQ _ hmem)
    (hcpt _) _ heig⟩

end ChildData

end LTFixedRank
