import LTFixedRank.Matrix.KyFan
import LTFixedRank.Matrix.Rayleigh
import LTFixedRank.Spectral.CompactMinMax

/-!
# Max–min eigenvalues of symmetric matrices agree with the sorted spectrum

For a real symmetric matrix `A` (Courant–Fischer):
`eig (toEuclideanCLM A) (k + 1) = eigDesc A k` for every `k`, where both sides vanish for
`k ≥ card ι` (`eig_toEuclideanCLM_succ`).
-/

open Matrix WithLp
open scoped RealInnerProductSpace

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace EigBridge

variable {A : Matrix ι ι ℝ} (hA : A.IsHermitian)

/-- The coefficient of `x` along the `i`-th eigenvector. -/
def coeff (x : EuclideanSpace ℝ ι) (i : ι) : ℝ := eigBasis hA i ⬝ᵥ ofLp x

include hA in
lemma inner_toEuclideanCLM (x : EuclideanSpace ℝ ι) :
    ⟪toEuclideanCLM (𝕜 := ℝ) A x, x⟫ = ∑ i, hA.eigenvalues i * coeff hA x i ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, star_trivial]
  rw [dotProduct_mulVec_eq_sum hA]
  rfl

include hA in
lemma norm_sq_eq (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ i, coeff hA x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_self_eq_sum hA]
  rfl

lemma coeff_eq_inner (x : EuclideanSpace ℝ ι) (i : ι) :
    coeff hA x i = ⟪hA.eigenvectorBasis i, x⟫ := by
  rw [coeff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, eigBasis_apply,
    dotProduct_comm]

/-- The eigenvector of rank `m` (`0` if `m ≥ card ι`). -/
def vec (m : ℕ) : EuclideanSpace ℝ ι :=
  if h : m < Fintype.card ι then
    hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨m, h⟩)
  else 0

lemma vec_rank (i : ι) : vec hA (KyFan.rank ι i) = hA.eigenvectorBasis i := by
  rw [vec, dite_eq_left (KyFan.rank_lt i)]
  congr 1
  simp [KyFan.rank]

end EigBridge

open EigBridge KyFan

/-- **Courant–Fischer.** For a real symmetric matrix, the `(k+1)`-st max–min value of the
associated operator on Euclidean space is the `k`-th largest eigenvalue (0-indexed), and both
vanish for `k ≥ card ι`. -/
theorem eig_toEuclideanCLM_succ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    eig (toEuclideanCLM (𝕜 := ℝ) A) (k + 1) = eigDesc A k := by
  set T := toEuclideanCLM (𝕜 := ℝ) A
  rcases lt_or_ge k (Fintype.card ι) with hk | hk
  swap
  · rw [eigDesc_of_le hk]
    refine eig_of_not_exists fun ⟨V, hV⟩ => ?_
    have := Submodule.finrank_le V
    rw [finrank_euclideanSpace] at this
    omega
  set μ := eigDesc A k
  have hge : ∀ i, rank ι i ≤ k → μ ≤ hA.eigenvalues i := fun i hi => by
    rw [KyFan.eigenvalues_eq_eigDesc hA]; exact eigDesc_antitone hA hi hk
  have hle : ∀ i, k ≤ rank ι i → hA.eigenvalues i ≤ μ := fun i hi => by
    rw [KyFan.eigenvalues_eq_eigDesc hA]; exact eigDesc_antitone hA hi (rank_lt i)
  apply le_antisymm
  · -- every `(k+1)`-dimensional subspace meets the orthogonal complement of the top `k`
    have hne : Nonempty {V : Submodule ℝ (EuclideanSpace ℝ ι) // Module.finrank ℝ V = k + 1} := by
      obtain ⟨U, -, hU⟩ := exists_le_finrank_eq (⊤ : Submodule ℝ (EuclideanSpace ℝ ι))
        (k := k + 1) (by rw [finrank_top, finrank_euclideanSpace]; omega)
      exact ⟨⟨U, hU⟩⟩
    refine ciSup_le fun V => ?_
    obtain ⟨x, hxV, hx0, horth⟩ := exists_ne_zero_orthogonal V.2 (Nat.lt_succ_self k) (vec hA)
    refine (minRayleigh_le hxV hx0).trans (rayleigh_le_of_inner_le hx0 ?_)
    rw [inner_toEuclideanCLM hA, norm_sq_eq hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : rank ι i < k
    · have : coeff hA x i = 0 := by rw [coeff_eq_inner, ← vec_rank]; exact horth _ hi
      simp [this]
    · exact mul_le_mul_of_nonneg_right (hle i (not_lt.1 hi)) (sq_nonneg _)
  · -- the span of the top `k + 1` eigenvectors
    set S := {i : ι // rank ι i ≤ k}
    set f : S → EuclideanSpace ℝ ι := fun i => hA.eigenvectorBasis i.1
    have hli : LinearIndependent ℝ f :=
      (hA.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective).linearIndependent
    set V := Submodule.span ℝ (Set.range f)
    have hV : Module.finrank ℝ V = k + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_subtype]
      have := card_rank_lt (ι := ι) (j := k + 1) (by omega)
      rw [← this]; congr 1
    have horth : ∀ x ∈ V, ∀ i, k < rank ι i → coeff hA x i = 0 := by
      intro x hx i hi
      rw [coeff_eq_inner]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        have hij : i ≠ j.1 := fun h => by subst h; exact absurd j.2 (not_le.2 hi)
        exact (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j.1).trans (ite_eq_right hij)
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
    refine le_trans ?_ (minRayleigh_le_eig T hV)
    refine le_minRayleigh (exists_ne_zero_of_finrank hV (by omega)) fun x hxV hx0 => ?_
    refine le_rayleigh_of_le_inner hx0 ?_
    rw [inner_toEuclideanCLM hA, norm_sq_eq hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : k < rank ι i
    · simp [horth x hxV i hi]
    · exact mul_le_mul_of_nonneg_right (hge i (not_lt.1 hi)) (sq_nonneg _)

/-- Rayleigh bound by the top eigenvalue. -/
theorem dotProduct_mulVec_le_eigDesc_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ eigDesc A 0 * (v ⬝ᵥ v) :=
  dotProduct_mulVec_le hA (fun i => by
    rw [KyFan.eigenvalues_eq_eigDesc hA]
    exact eigDesc_antitone hA (Nat.zero_le _) (KyFan.rank_lt i)) v

/-- Two functions with the same multiset of values differ by a permutation. -/
theorem exists_perm_of_map_eq {α : Type*} [Fintype α] [DecidableEq α] {f g : α → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm α, ∀ a, f (σ a) = g a := by
  have hcard : ∀ c, Fintype.card {a // g a = c} = Fintype.card {b // f b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card, Finset.card, Finset.filter_val,
      Finset.filter_val]
    convert this.symm using 3 <;> exact eq_comm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c),
    Equiv.ofFiberEquiv_map _⟩

open Polynomial in
/-- If the sorted eigenvalues of `diagonal e` are `y`, then `e ∘ σ = y` for a permutation `σ`. -/
theorem exists_perm_of_eigDesc_diagonal {N : ℕ} (e y : Fin N → ℝ)
    (h : ∀ a : Fin N, eigDesc (diagonal e) a = y a) : ∃ σ : Equiv.Perm (Fin N), ∀ a, e (σ a) = y a := by
  have hA : (diagonal e).IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  apply exists_perm_of_map_eq
  have h1 := hA.roots_charpoly_eq_eigenvalues₀
  rw [charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show (fun i => X - C (e i)) = (fun a => X - C a) ∘ e from rfl, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C, RCLike.ofReal_real_eq_id, Function.id_comp] at h1
  rw [h1]
  have hc : Fintype.card (Fin N) = N := Fintype.card_fin N
  have h2 : ∀ k : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ k = y (finCongr hc k) := fun k => by
    rw [← eigDesc_eq hA k.isLt, ← h]; rfl
  rw [show hA.eigenvalues₀ = y ∘ finCongr hc from funext h2, ← Multiset.map_map]
  congr 1
  have := Finset.univ_map_equiv_to_embedding (finCongr hc)
  rw [← this]; rfl

/-! ### Scaling, reindexing and continuity of `eigDesc` -/

theorem eigDesc_smul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    eigDesc (c • A) k = c * eigDesc A k := by
  rcases lt_or_ge k (Fintype.card ι) with hk | hk
  · have h1 := kyFan_succ (c • A) k
    have h2 := kyFan_succ A k
    rw [kyFan_smul hA hc.le, kyFan_smul hA hc.le] at h1
    rw [h2] at h1
    linarith
  · rw [eigDesc_of_le hk, eigDesc_of_le hk, mul_zero]

omit [DecidableEq ι] in
lemma trace_submatrix_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (P : Matrix κ κ ℝ) :
    (P.submatrix e e).trace = P.trace := by
  simp only [trace, diag, Matrix.submatrix_apply]
  exact e.sum_comp fun k => P k k

lemma mem_kyFanSet_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (f : ι ≃ κ) {j : ℕ}
    {P : Matrix κ κ ℝ} (hP : P ∈ kyFanSet κ j) : P.submatrix f f ∈ kyFanSet ι j := by
  refine ⟨hP.1.submatrix f, ?_, ?_⟩
  · have : 1 - P.submatrix f f = (1 - P).submatrix f f := by
      ext i k; simp [Matrix.one_apply, f.injective.eq_iff]
    rw [this]; exact hP.2.1.submatrix f
  · rw [trace_submatrix_equiv]; exact hP.2.2

omit [DecidableEq ι] in
lemma trace_submatrix_mul {κ : Type*} [Fintype κ] (f : ι ≃ κ) (P B : Matrix κ κ ℝ) :
    (P.submatrix f f * B.submatrix f f).trace = (P * B).trace := by
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]

theorem kyFan_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {A : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (j : ℕ) : kyFan (A.submatrix e e) j = kyFan A j := by
  have hAe : (A.submatrix e e).IsHermitian := hA.submatrix e
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · apply le_antisymm
    · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hAe hj
      rw [← hPA, ← trace_submatrix_mul e.symm]
      have : (A.submatrix e e).submatrix e.symm e.symm = A := by ext; simp
      rw [this]; exact trace_mul_le_kyFan hA (mem_kyFanSet_submatrix e.symm hP)
    · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hA (hcard ▸ hj)
      rw [← hPA, ← trace_submatrix_mul e]
      exact trace_mul_le_kyFan hAe (mem_kyFanSet_submatrix e hP)
  · rw [kyFan_of_le hj.le, kyFan_of_le (A := A) (hcard ▸ hj.le), kyFan_card hAe, kyFan_card hA,
      trace_submatrix_equiv]

theorem eigDesc_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {A : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (k : ℕ) : eigDesc (A.submatrix e e) k = eigDesc A k := by
  have h1 := kyFan_succ (A.submatrix e e) k
  have h2 := kyFan_succ A k
  rw [kyFan_reindex e hA, kyFan_reindex e hA] at h1
  linarith

/-- Every sorted eigenvalue is bounded by the entrywise `ℓ¹` norm. -/
theorem abs_eigDesc_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    |eigDesc A k| ≤ ∑ i, ∑ j, |A i j| := by
  rcases lt_or_ge k (Fintype.card ι) with hk | hk
  swap
  · rw [eigDesc_of_le hk, abs_zero]; positivity
  set i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨k, hk⟩
  have hri : KyFan.rank ι i = k := by simp [KyFan.rank, i]
  rw [← hri, ← KyFan.eigenvalues_eq_eigDesc hA i]
  set v := eigBasis hA i
  have hvv : v ⬝ᵥ v = 1 := by simpa using eigBasis_dotProduct hA i i
  have hv1 : ∀ m, |v m| ≤ 1 := fun m => by
    have : v m ^ 2 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, ← sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ m)
    rw [hvv] at this
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hev : hA.eigenvalues i = v ⬝ᵥ (A *ᵥ v) := by
    rw [mulVec_eigBasis, dotProduct_smul, hvv, smul_eq_mul, mul_one]
  rw [hev]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := hv1 a
  have h2 := hv1 b
  have h3 := abs_nonneg (A a b)
  calc |v a| * (|A a b| * |v b|) ≤ 1 * (|A a b| * 1) := by gcongr
    _ = |A a b| := by ring

theorem abs_kyFan_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ℕ) :
    |kyFan A j| ≤ j * ∑ i, ∑ k, |A i k| := by
  rw [kyFan]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range j, |eigDesc A m| ≤ ∑ m ∈ Finset.range j, ∑ i, ∑ k, |A i k| :=
        Finset.sum_le_sum fun m _ => abs_eigDesc_le hA m
    _ = j * ∑ i, ∑ k, |A i k| := by simp

theorem abs_kyFan_sub_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (j : ℕ) :
    |kyFan A j - kyFan B j| ≤ j * ∑ i, ∑ k, |A i k - B i k| := by
  have hAB : (A - B).IsHermitian := hA.sub hB
  have hBA : (B - A).IsHermitian := hB.sub hA
  have h1 := kyFan_add_le hB hAB j
  have h2 := kyFan_add_le hA hBA j
  rw [add_sub_cancel] at h1 h2
  have h3 := abs_kyFan_le hAB j
  have h4 := abs_kyFan_le hBA j
  have e : ∑ i, ∑ k, |(B - A) i k| = ∑ i, ∑ k, |A i k - B i k| := by
    simp only [Matrix.sub_apply, abs_sub_comm]
  simp only [Matrix.sub_apply] at h3 h4 e
  rw [e] at h4
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

/-- Lipschitz continuity of the sorted eigenvalues (in the entrywise `ℓ¹` norm). -/
theorem abs_eigDesc_sub_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : ℕ) : |eigDesc A k - eigDesc B k| ≤ (2 * k + 1) * ∑ i, ∑ j, |A i j - B i j| := by
  have h1 := abs_kyFan_sub_le hA hB (k + 1)
  have h2 := abs_kyFan_sub_le hA hB k
  rw [kyFan_succ, kyFan_succ] at h1
  have : eigDesc A k - eigDesc B k =
      (kyFan A k + eigDesc A k - (kyFan B k + eigDesc B k)) - (kyFan A k - kyFan B k) := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  push_cast at h1
  nlinarith [abs_nonneg (kyFan A k - kyFan B k)]

/-- Loewner monotonicity of the sorted eigenvalues. -/
theorem eigDesc_mono {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) (k : ℕ) : eigDesc A k ≤ eigDesc B k := by
  rw [← eig_toEuclideanCLM_succ hA, ← eig_toEuclideanCLM_succ hB]
  refine eig_mono (fun x => ?_) (k + 1)
  have e : ∀ M : Matrix ι ι ℝ, ⟪toEuclideanCLM (𝕜 := ℝ) M x, x⟫ = ofLp x ⬝ᵥ (M *ᵥ ofLp x) := by
    intro M
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, star_trivial,
      dotProduct_comm]
  rw [e, e]; exact h _

omit [DecidableEq ι] in
lemma card_rank_filter {A : Matrix ι ι ℝ} [DecidableEq ι] (hA : A.IsHermitian) :
    Fintype.card {i // hA.eigenvalues i = 0} =
      ((Finset.range (Fintype.card ι)).filter fun k => eigDesc A k = 0).card := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun i _ => KyFan.rank ι i) (fun i hi => ?_) (fun i _ j _ h => ?_)
    (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨KyFan.rank_lt i, by rw [← KyFan.eigenvalues_eq_eigDesc hA]; exact hi⟩
  · have : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i =
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm j := Fin.ext h
    exact (Fintype.equivOfCardEq _).symm.injective this
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨k, hk.1⟩, ?_, ?_⟩
    · have hr : KyFan.rank ι (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨k, hk.1⟩)
          = k := by simp [KyFan.rank]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [KyFan.eigenvalues_eq_eigDesc hA, hr]; exact hk.2
    · simp [KyFan.rank]

/-- The nullity of a symmetric matrix is the number of vanishing sorted eigenvalues. -/
theorem finrank_ker_eq_card {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) =
      ((Finset.range (Fintype.card ι)).filter fun k => eigDesc A k = 0).card := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  have h2 : Module.finrank ℝ (LinearMap.range (Matrix.toLin' A)) =
      Fintype.card {i // hA.eigenvalues i ≠ 0} := by
    rw [← hA.rank_eq_card_non_zero_eigs]; rfl
  have h3 := Fintype.card_subtype_compl (fun i => hA.eigenvalues i = 0)
  rw [← card_rank_filter hA]
  have h4 : Fintype.card {i // ¬hA.eigenvalues i = 0} = Fintype.card ι -
      Fintype.card {i // hA.eigenvalues i = 0} := h3
  have h5 : Fintype.card {i // hA.eigenvalues i = 0} ≤ Fintype.card ι := Fintype.card_subtype_le _
  rw [Module.finrank_pi] at h1
  rw [h2, h4] at h1
  omega

/-- Strict Loewner comparison: if `A − B` is positive definite then every sorted eigenvalue of
`B` is strictly below the corresponding one of `A`. -/
theorem eigDesc_lt_of_posDef {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : ι → ℝ, v ≠ 0 → v ⬝ᵥ (B *ᵥ v) < v ⬝ᵥ (A *ᵥ v)) {k : ℕ}
    (hk : k < Fintype.card ι) : eigDesc B k < eigDesc A k := by
  have hD : (A - B).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (hA.sub hB) fun v hv => ?_
    simp only [star_trivial, sub_mulVec, dotProduct_sub]
    linarith [h v hv]
  set c := eigDesc (A - B) (Fintype.card ι - 1)
  have hcpos : 0 < c := by
    set i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      ⟨Fintype.card ι - 1, by omega⟩
    have hri : KyFan.rank ι i = Fintype.card ι - 1 := by simp [KyFan.rank, i]
    have := hD.eigenvalues_pos i
    rw [KyFan.eigenvalues_eq_eigDesc hD.1, hri] at this
    exact this
  have hlow : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((A - B) *ᵥ v) := fun v =>
    le_dotProduct_mulVec hD.1 (fun i => by
      rw [KyFan.eigenvalues_eq_eigDesc hD.1]
      exact eigDesc_antitone hD.1 (by have := KyFan.rank_lt i; omega) (by omega)) v
  have hmono := eigDesc_mono (isHermitian_add_smul_one hB c) hA (fun v => by
    have := hlow v
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      sub_mulVec, dotProduct_sub] at this ⊢
    linarith) k
  rw [eigDesc_add_smul_one hB c hk] at hmono
  linarith

end LTFixedRank
