import Mathlib

/-!
# Ordered eigenvalues of compact positive operators (max–min)

For a continuous linear operator `T` on a real inner product space `H`, `eig T j` is the
max–min value
`eig T j = sup_{dim V = j} inf_{0 ≠ x ∈ V} ⟪T x, x⟫ / ‖x‖²`,
indexed from `j = 1` (largest eigenvalue first), and `count T a` is the number of indices
`j ≥ 1` with `a ≤ eig T j`. Empty suprema and infima take the value `0`, so for a positive
operator on a finite-dimensional space the sequence is completed by zeros. The value at
`j = 0` is not meaningful.

For a compact positive `T` (completeness of `H` is not needed) the max–min values are
attained, carry orthonormal eigenvectors, are antitone, and tend to `0`. For any bounded `T`
they are monotone in the form order and satisfy Weyl's perturbation bound; for positive `T`
they are antitone and interlace under codimension-one restrictions.
-/

open scoped RealInnerProductSpace
open Filter Topology

noncomputable section

namespace LTFixedRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Rayleigh quotient `⟪T x, x⟫ / ‖x‖²`. -/
def rayleigh (T : H →L[ℝ] H) (x : H) : ℝ :=
  ⟪T x, x⟫ / ‖x‖ ^ 2

/-- The infimum of the Rayleigh quotient over the nonzero vectors of a subspace
(`0` for the zero subspace). -/
def minRayleigh (T : H →L[ℝ] H) (V : Submodule ℝ H) : ℝ :=
  ⨅ x : {x : H // x ∈ V ∧ x ≠ 0}, rayleigh T x

/-- The `j`-th max–min value of `T` (`j ≥ 1`): the supremum over `j`-dimensional subspaces of
the infimum of the Rayleigh quotient. -/
def eig (T : H →L[ℝ] H) (j : ℕ) : ℝ :=
  ⨆ V : {V : Submodule ℝ H // Module.finrank ℝ V = j}, minRayleigh T V

/-- The number of indices `j ≥ 1` with `a ≤ eig T j`. -/
def count (T : H →L[ℝ] H) (a : ℝ) : ℕ∞ :=
  {j : ℕ | 1 ≤ j ∧ a ≤ eig T j}.encard

/-! ### Elementary bounds and comparison (any bounded operator) -/

theorem inner_le_norm_mul_sq (T : H →L[ℝ] H) (x : H) : ⟪T x, x⟫ ≤ ‖T‖ * ‖x‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm (T x) x
  have h2 := T.le_opNorm x
  have := le_abs_self ⟪T x, x⟫
  nlinarith [norm_nonneg x]

theorem neg_norm_mul_sq_le_inner (T : H →L[ℝ] H) (x : H) : -(‖T‖ * ‖x‖ ^ 2) ≤ ⟪T x, x⟫ := by
  have h1 := abs_real_inner_le_norm (T x) x
  have h2 := T.le_opNorm x
  have := neg_abs_le ⟪T x, x⟫
  nlinarith [norm_nonneg x]

theorem rayleigh_le_of_inner_le {T : H →L[ℝ] H} {x : H} {c : ℝ} (hx : x ≠ 0)
    (h : ⟪T x, x⟫ ≤ c * ‖x‖ ^ 2) : rayleigh T x ≤ c :=
  (div_le_iff₀ (by positivity)).2 h

theorem le_rayleigh_of_le_inner {T : H →L[ℝ] H} {x : H} {c : ℝ} (hx : x ≠ 0)
    (h : c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫) : c ≤ rayleigh T x :=
  (le_div_iff₀ (by positivity)).2 h

theorem inner_le_of_rayleigh_le {T : H →L[ℝ] H} {x : H} {c : ℝ} (hx : x ≠ 0)
    (h : rayleigh T x ≤ c) : ⟪T x, x⟫ ≤ c * ‖x‖ ^ 2 :=
  (div_le_iff₀ (by positivity)).1 h

theorem le_inner_of_le_rayleigh {T : H →L[ℝ] H} {x : H} {c : ℝ} (hx : x ≠ 0)
    (h : c ≤ rayleigh T x) : c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ :=
  (le_div_iff₀ (by positivity)).1 h

theorem rayleigh_le_norm (T : H →L[ℝ] H) (x : H) : rayleigh T x ≤ ‖T‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rayleigh]
  · exact rayleigh_le_of_inner_le hx (inner_le_norm_mul_sq T x)

theorem neg_norm_le_rayleigh (T : H →L[ℝ] H) (x : H) : -‖T‖ ≤ rayleigh T x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rayleigh]
  · exact le_rayleigh_of_le_inner hx (by linarith [neg_norm_mul_sq_le_inner T x])

theorem rayleigh_nonneg {T : H →L[ℝ] H} (hT : T.IsPositive) (x : H) : 0 ≤ rayleigh T x :=
  div_nonneg (hT.inner_nonneg_left x) (sq_nonneg _)

theorem bddBelow_rayleigh (T : H →L[ℝ] H) (V : Submodule ℝ H) :
    BddBelow (Set.range fun x : {x : H // x ∈ V ∧ x ≠ 0} => rayleigh T x) :=
  ⟨-‖T‖, by rintro _ ⟨x, rfl⟩; exact neg_norm_le_rayleigh T x⟩

theorem minRayleigh_le {T : H →L[ℝ] H} {V : Submodule ℝ H} {x : H} (hx : x ∈ V) (h0 : x ≠ 0) :
    minRayleigh T V ≤ rayleigh T x :=
  ciInf_le (bddBelow_rayleigh T V) ⟨x, hx, h0⟩

theorem le_minRayleigh {T : H →L[ℝ] H} {V : Submodule ℝ H} {c : ℝ}
    (hne : ∃ x ∈ V, x ≠ 0) (h : ∀ x ∈ V, x ≠ 0 → c ≤ rayleigh T x) : c ≤ minRayleigh T V := by
  obtain ⟨x, hx, h0⟩ := hne
  have : Nonempty {x : H // x ∈ V ∧ x ≠ 0} := ⟨⟨x, hx, h0⟩⟩
  exact le_ciInf fun y => h y.1 y.2.1 y.2.2

theorem minRayleigh_of_not_exists {T : H →L[ℝ] H} {V : Submodule ℝ H}
    (hne : ¬ ∃ x ∈ V, x ≠ 0) : minRayleigh T V = 0 := by
  have : IsEmpty {x : H // x ∈ V ∧ x ≠ 0} := ⟨fun x => hne ⟨x.1, x.2.1, x.2.2⟩⟩
  exact Real.iInf_of_isEmpty _

theorem minRayleigh_le_norm (T : H →L[ℝ] H) (V : Submodule ℝ H) : minRayleigh T V ≤ ‖T‖ := by
  by_cases hne : ∃ x ∈ V, x ≠ 0
  · obtain ⟨x, hx, h0⟩ := hne
    exact (minRayleigh_le hx h0).trans (rayleigh_le_norm T x)
  · rw [minRayleigh_of_not_exists hne]; exact norm_nonneg _

theorem neg_norm_le_minRayleigh (T : H →L[ℝ] H) (V : Submodule ℝ H) :
    -‖T‖ ≤ minRayleigh T V :=
  Real.le_iInf (fun x => neg_norm_le_rayleigh T x) (neg_nonpos.2 (norm_nonneg _))

theorem minRayleigh_nonneg {T : H →L[ℝ] H} (hT : T.IsPositive) (V : Submodule ℝ H) :
    0 ≤ minRayleigh T V :=
  Real.iInf_nonneg fun x => rayleigh_nonneg hT x

/-- The infimum over a smaller (nonzero) subspace is larger. -/
theorem minRayleigh_anti {T : H →L[ℝ] H} {U V : Submodule ℝ H} (hUV : U ≤ V)
    (hne : ∃ x ∈ U, x ≠ 0) : minRayleigh T V ≤ minRayleigh T U :=
  le_minRayleigh hne fun _ hx h0 => minRayleigh_le (hUV hx) h0

theorem minRayleigh_le_add {S T : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c) (V : Submodule ℝ H)
    (h : ∀ x ∈ V, ⟪S x, x⟫ ≤ ⟪T x, x⟫ + c * ‖x‖ ^ 2) :
    minRayleigh S V ≤ minRayleigh T V + c := by
  by_cases hne : ∃ x ∈ V, x ≠ 0
  · rw [← sub_le_iff_le_add]
    refine le_minRayleigh hne fun x hx h0 => ?_
    rw [sub_le_iff_le_add]
    refine (minRayleigh_le hx h0).trans (rayleigh_le_of_inner_le h0 ?_)
    have : rayleigh T x * ‖x‖ ^ 2 = ⟪T x, x⟫ := div_mul_cancel₀ _ (by positivity)
    nlinarith [h x hx]
  · rw [minRayleigh_of_not_exists hne, minRayleigh_of_not_exists hne]; linarith

theorem exists_ne_zero_of_finrank {V : Submodule ℝ H} {j : ℕ} (hV : Module.finrank ℝ V = j)
    (hj : 1 ≤ j) : ∃ x ∈ V, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  rintro rfl
  simp at hV
  omega

theorem bddAbove_minRayleigh (T : H →L[ℝ] H) (j : ℕ) :
    BddAbove (Set.range fun V : {V : Submodule ℝ H // Module.finrank ℝ V = j} =>
      minRayleigh T V) :=
  ⟨‖T‖, by rintro _ ⟨V, rfl⟩; exact minRayleigh_le_norm T V⟩

theorem minRayleigh_le_eig (T : H →L[ℝ] H) {V : Submodule ℝ H} {j : ℕ}
    (hV : Module.finrank ℝ V = j) : minRayleigh T V ≤ eig T j :=
  le_ciSup (bddAbove_minRayleigh T j) ⟨V, hV⟩

theorem eig_of_not_exists {T : H →L[ℝ] H} {j : ℕ}
    (hne : ¬ ∃ V : Submodule ℝ H, Module.finrank ℝ V = j) : eig T j = 0 := by
  have : IsEmpty {V : Submodule ℝ H // Module.finrank ℝ V = j} := ⟨fun V => hne ⟨V.1, V.2⟩⟩
  exact Real.iSup_of_isEmpty _

theorem eig_le_of_forall {T : H →L[ℝ] H} {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ V : Submodule ℝ H, Module.finrank ℝ V = j → minRayleigh T V ≤ c) : eig T j ≤ c :=
  Real.iSup_le (fun V => h V.1 V.2) hc

theorem eig_le_norm (T : H →L[ℝ] H) (j : ℕ) : eig T j ≤ ‖T‖ :=
  eig_le_of_forall (norm_nonneg _) fun V _ => minRayleigh_le_norm T V

theorem neg_norm_le_eig (T : H →L[ℝ] H) (j : ℕ) : -‖T‖ ≤ eig T j := by
  by_cases hne : ∃ V : Submodule ℝ H, Module.finrank ℝ V = j
  · obtain ⟨V, hV⟩ := hne
    exact (neg_norm_le_minRayleigh T V).trans (minRayleigh_le_eig T hV)
  · rw [eig_of_not_exists hne]; exact neg_nonpos.2 (norm_nonneg _)

theorem exists_finrank_of_eig_pos {T : H →L[ℝ] H} {n : ℕ} (hn : 0 < eig T n) :
    ∃ V : Submodule ℝ H, Module.finrank ℝ V = n := by
  by_contra hne
  rw [eig_of_not_exists hne] at hn
  exact lt_irrefl _ hn

/-- Comparison: if `⟪S x, x⟫ ≤ ⟪T x, x⟫ + c ‖x‖²` for all `x`, with `c ≥ 0`, then
`eig S j ≤ eig T j + c`. -/
theorem eig_le_eig_add {S T : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ⟪S x, x⟫ ≤ ⟪T x, x⟫ + c * ‖x‖ ^ 2) (j : ℕ) : eig S j ≤ eig T j + c := by
  by_cases hne : ∃ V : Submodule ℝ H, Module.finrank ℝ V = j
  · obtain ⟨V₀, hV₀⟩ := hne
    have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = j} := ⟨⟨V₀, hV₀⟩⟩
    exact ciSup_le fun V => (minRayleigh_le_add hc V.1 fun x _ => h x).trans
      (add_le_add_left (minRayleigh_le_eig T V.2) c)
  · rw [eig_of_not_exists hne, eig_of_not_exists hne]; linarith

/-- Loewner monotonicity. -/
theorem eig_mono {S T : H →L[ℝ] H} (h : ∀ x, ⟪S x, x⟫ ≤ ⟪T x, x⟫) (j : ℕ) :
    eig S j ≤ eig T j := by
  simpa using eig_le_eig_add le_rfl (fun x => by simpa using h x) j

/-- Weyl's perturbation bound. -/
theorem abs_eig_add_sub_le (T S : H →L[ℝ] H) (j : ℕ) : |eig (T + S) j - eig T j| ≤ ‖S‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have := eig_le_eig_add (S := T + S) (T := T) (norm_nonneg S) (fun x => by
      simp only [add_apply, inner_add_left]
      linarith [inner_le_norm_mul_sq S x]) j
    linarith
  · have := eig_le_eig_add (S := T) (T := T + S) (norm_nonneg S) (fun x => by
      simp only [add_apply, inner_add_left]
      linarith [neg_norm_mul_sq_le_inner S x]) j
    linarith

theorem eig_nonneg {T : H →L[ℝ] H} (hT : T.IsPositive) (j : ℕ) : 0 ≤ eig T j :=
  Real.iSup_nonneg fun V => minRayleigh_nonneg hT V

/-- A finite-dimensional subspace contains subspaces of every smaller dimension. -/
theorem exists_le_finrank_eq (W : Submodule ℝ H) [FiniteDimensional ℝ W] {k : ℕ}
    (hk : k ≤ Module.finrank ℝ W) : ∃ U ≤ W, Module.finrank ℝ U = k := by
  let b := Module.finBasis ℝ W
  let v : Fin k → H := fun i => (b (Fin.castLE hk i) : H)
  have hv : LinearIndependent ℝ v :=
    (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)).comp _
      (Fin.castLE_injective hk)
  refine ⟨Submodule.span ℝ (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk i)).2
  · rw [finrank_span_eq_card hv, Fintype.card_fin]

/-- Dimension count: an `n`-dimensional subspace contains an `(n - m)`-dimensional subspace
on which a given linear map to an `m`-dimensional space vanishes. -/
theorem exists_le_ker {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ H} {n : ℕ} (hV : Module.finrank ℝ V = n) (g : H →ₗ[ℝ] E) :
    ∃ U ≤ V, (∀ x ∈ U, g x = 0) ∧ Module.finrank ℝ U = n - Module.finrank ℝ E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, bot_le, by simp, by simp⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let f : V →ₗ[ℝ] E := g ∘ₗ V.subtype
  let K : Submodule ℝ H := (LinearMap.ker f).map V.subtype
  have hKV : K ≤ V := Submodule.map_subtype_le _ _
  have : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le hKV
  have hK : n - Module.finrank ℝ E ≤ Module.finrank ℝ K := by
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range f).finrank_le
    rw [Submodule.finrank_map_subtype_eq]
    omega
  obtain ⟨U, hUK, hU⟩ := exists_le_finrank_eq K hK
  refine ⟨U, hUK.trans hKV, fun x hx => ?_, hU⟩
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 (hUK hx)
  simpa [f] using hy

/-- The orthogonality functionals `x ↦ (⟪e i, x⟫)ᵢ` for `i < k`. -/
def innerFun (e : ℕ → H) (k : ℕ) : H →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => (innerSL ℝ (e i) : H →L[ℝ] ℝ).toLinearMap

@[simp] theorem innerFun_apply (e : ℕ → H) (k : ℕ) (x : H) (i : Fin k) :
    innerFun e k x i = ⟪e i, x⟫ := by
  simp [innerFun]

/-- An `n`-dimensional subspace contains a nonzero vector orthogonal to any `k < n` vectors. -/
theorem exists_ne_zero_orthogonal {V : Submodule ℝ H} {n k : ℕ} (hV : Module.finrank ℝ V = n)
    (hk : k < n) (e : ℕ → H) : ∃ x ∈ V, x ≠ 0 ∧ ∀ i < k, ⟪e i, x⟫ = 0 := by
  obtain ⟨U, hUV, hU0, hU⟩ := exists_le_ker hV (innerFun e k)
  rw [Module.finrank_fin_fun] at hU
  obtain ⟨x, hx, h0⟩ := exists_ne_zero_of_finrank hU (by omega)
  refine ⟨x, hUV hx, h0, fun i hi => ?_⟩
  simpa using congrFun (hU0 x hx) ⟨i, hi⟩

/-- Codimension-one interlacing: if `⟪T x, x⟫ ≤ ⟪T' x, x⟫` for all `x ⊥ v`, then
`eig T (j + 1) ≤ eig T' j`. -/
theorem eig_succ_le_of_orthogonal {T T' : H →L[ℝ] H} (hT' : T'.IsPositive) (v : H)
    (h : ∀ x, ⟪v, x⟫ = 0 → ⟪T x, x⟫ ≤ ⟪T' x, x⟫) {j : ℕ} (hj : 1 ≤ j) :
    eig T (j + 1) ≤ eig T' j := by
  refine eig_le_of_forall (eig_nonneg hT' j) fun V hV => ?_
  obtain ⟨U, hUV, hU0, hU⟩ := exists_le_ker hV (innerSL ℝ v : H →L[ℝ] ℝ).toLinearMap
  rw [Module.finrank_self, Nat.add_sub_cancel] at hU
  have hne := exists_ne_zero_of_finrank hU hj
  refine (minRayleigh_anti hUV hne).trans (le_trans ?_ (minRayleigh_le_eig T' hU))
  simpa using minRayleigh_le_add le_rfl U fun x hx => by simpa using h x (by simpa using hU0 x hx)

theorem eig_succ_le {T : H →L[ℝ] H} (hT : T.IsPositive) {j : ℕ} (hj : 1 ≤ j) :
    eig T (j + 1) ≤ eig T j :=
  eig_succ_le_of_orthogonal hT 0 (fun _ _ => le_rfl) hj

theorem eig_antitone {T : H →L[ℝ] H} (hT : T.IsPositive) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    eig T j ≤ eig T i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (eig_succ_le hT (hi.trans hik)).trans ih

theorem le_count_iff {T : H →L[ℝ] H} (hT : T.IsPositive) (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ count T a ↔ a ≤ eig T n := by
  constructor
  · intro h
    by_contra ha
    push Not at ha
    have hsub : {j : ℕ | 1 ≤ j ∧ a ≤ eig T j} ⊆ ((Finset.Icc 1 (n - 1) : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjn
      have := eig_antitone hT hn (show n ≤ j by omega)
      linarith
    have := (Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard _)
    rw [Nat.card_Icc] at this
    have := h.trans this
    norm_cast at this
    omega
  · intro ha
    have hsub : ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) ⊆ {j : ℕ | 1 ≤ j ∧ a ≤ eig T j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      exact ⟨hj.1, ha.trans (eig_antitone hT hj.1 hj.2)⟩
    have := (Set.encard_coe_eq_coe_finsetCard _).symm.trans_le (Set.encard_le_encard hsub)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this

theorem rayleighQuotient_eq_rayleigh (T : H →L[ℝ] H) (x : H) :
    T.rayleighQuotient x = rayleigh T x := by
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf, rayleigh]

/-- The top max–min value of a positive operator is its norm. -/
theorem eig_one_eq_norm {T : H →L[ℝ] H} (hT : T.IsPositive) : eig T 1 = ‖T‖ := by
  refine le_antisymm (eig_le_norm T 1) ?_
  have h := ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (T := T) hT.isSymmetric
  refine h.le.trans (ciSup_le fun x => ?_)
  rw [rayleighQuotient_eq_rayleigh, abs_of_nonneg (rayleigh_nonneg hT x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [rayleigh] using eig_nonneg hT 1
  have hV : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx
  refine le_trans ?_ (minRayleigh_le_eig T hV)
  refine le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx⟩ fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy0
  rw [← rayleighQuotient_eq_rayleigh, ← rayleighQuotient_eq_rayleigh,
    ContinuousLinearMap.rayleigh_smul T x hc]

/-! ### Positive operators: Cauchy–Schwarz -/

theorem inner_sq_le_of_isPositive {T : H →L[ℝ] H} (hT : T.IsPositive) (x y : H) :
    ⟪T x, y⟫ ^ 2 ≤ ⟪T x, x⟫ * ⟪T y, y⟫ := by
  have hsym : ⟪T y, x⟫ = ⟪T x, y⟫ := by
    rw [hT.inner_left_eq_inner_right]; exact real_inner_comm _ _
  have key : ∀ t : ℝ, 0 ≤ ⟪T y, y⟫ * (t * t) + (2 * ⟪T x, y⟫) * t + ⟪T x, x⟫ := by
    intro t
    have := hT.inner_nonneg_left (x + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym] at this
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

theorem apply_eq_zero_of_isPositive {T : H →L[ℝ] H} (hT : T.IsPositive) {x : H}
    (h : ⟪T x, x⟫ = 0) : T x = 0 := by
  have h1 := inner_sq_le_of_isPositive hT x (T x)
  rw [h, zero_mul] at h1
  have h2 : ⟪T x, T x⟫ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  exact inner_self_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-! ### Finite eigenvector data and Courant–Fischer -/

/-- The subspace of vectors orthogonal to `e 0, …, e (n - 1)`. -/
def orthSub (e : ℕ → H) (n : ℕ) : Submodule ℝ H where
  carrier := {x | ∀ j < n, ⟪e j, x⟫ = 0}
  add_mem' ha hb j hj := by rw [inner_add_right, ha j hj, hb j hj, add_zero]
  zero_mem' _ _ := inner_zero_right _
  smul_mem' c x hx j hj := by rw [real_inner_smul_right, hx j hj, mul_zero]

theorem mem_orthSub {e : ℕ → H} {n : ℕ} {x : H} : x ∈ orthSub e n ↔ ∀ j < n, ⟪e j, x⟫ = 0 :=
  Iff.rfl

theorem isClosed_orthSub (e : ℕ → H) (n : ℕ) : IsClosed (orthSub e n : Set H) := by
  have : (orthSub e n : Set H) = ⋂ j ∈ Set.Iio n, {x | ⟪e j, x⟫ = 0} := by
    ext x; simp [orthSub]
  rw [this]
  exact isClosed_biInter fun j _ => isClosed_eq (continuous_const.inner continuous_id)
    continuous_const

/-- Orthonormal eigenvectors `e 0, …, e (n - 1)` with eigenvalues `lam i`, each `lam i` being
the maximum of the form on the orthogonal complement of the previous ones. -/
structure EigenData (T : H →L[ℝ] H) (n : ℕ) where
  e : ℕ → H
  lam : ℕ → ℝ
  inner_eq : ∀ i < n, ∀ j < n, ⟪e i, e j⟫ = if i = j then 1 else 0
  eigen : ∀ i < n, T (e i) = lam i • e i
  maxi : ∀ i < n, ∀ x, (∀ j < i, ⟪e j, x⟫ = 0) → ⟪T x, x⟫ ≤ lam i * ‖x‖ ^ 2
  lam_nonneg' : ∀ i < n, 0 ≤ lam i

namespace EigenData

variable {T : H →L[ℝ] H} {n : ℕ} (D : EigenData T n)

theorem inner_self_e {i : ℕ} (hi : i < n) : ⟪D.e i, D.e i⟫ = 1 := by
  simpa using D.inner_eq i hi i hi

theorem norm_e {i : ℕ} (hi : i < n) : ‖D.e i‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (by rw [← real_inner_self_eq_norm_sq, D.inner_self_e hi])

theorem lam_eq_inner {i : ℕ} (hi : i < n) : D.lam i = ⟪T (D.e i), D.e i⟫ := by
  rw [D.eigen i hi, real_inner_smul_left, D.inner_self_e hi, mul_one]

theorem lam_nonneg {i : ℕ} (hi : i < n) : 0 ≤ D.lam i := D.lam_nonneg' i hi

theorem lam_anti {i k : ℕ} (hik : i ≤ k) (hk : k < n) : D.lam k ≤ D.lam i := by
  have h := D.maxi i (lt_of_le_of_lt hik hk) (D.e k) fun j hj => by
    rw [D.inner_eq j (by omega) k hk, ite_eq_right (by omega)]
  have hn : ‖D.e k‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, D.inner_self_e hk]
  rwa [← D.lam_eq_inner hk, hn, mul_one] at h

theorem orthonormal {m : ℕ} (hm : m ≤ n) : Orthonormal ℝ (fun i : Fin m => D.e i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [D.inner_eq i (by omega) j (by omega)]
  simp [Fin.ext_iff]

theorem le_inner_of_mem_span {m : ℕ} (hm : m ≤ n) {c : ℝ} (hc : ∀ k < m, c ≤ D.lam k) {x : H}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : Fin m => D.e i)) :
    c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  have hTx : T (∑ i, a i • D.e i) = ∑ i : Fin m, (a i * D.lam i) • D.e i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, D.eigen i (lt_of_lt_of_le i.2 hm), smul_smul]
  rw [hTx, ← real_inner_self_eq_norm_sq, (D.orthonormal hm).inner_sum,
    (D.orthonormal hm).inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [conj_trivial]
  nlinarith [hc i i.2, mul_self_nonneg (a i)]

/-- Courant–Fischer: the inductive eigenvalues are the max–min values. -/
theorem eig_eq {i : ℕ} (hi : i < n) : eig T (i + 1) = D.lam i := by
  apply le_antisymm
  · refine eig_le_of_forall (D.lam_nonneg hi) fun V hV => ?_
    obtain ⟨x, hxV, hx0, hxe⟩ := exists_ne_zero_orthogonal hV (Nat.lt_succ_self i) D.e
    exact (minRayleigh_le hxV hx0).trans (rayleigh_le_of_inner_le hx0 (D.maxi i hi x hxe))
  · have hV : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin (i + 1) => D.e k)) =
        i + 1 := by
      rw [finrank_span_eq_card (D.orthonormal (by omega)).linearIndependent, Fintype.card_fin]
    refine le_trans ?_ (minRayleigh_le_eig T hV)
    refine le_minRayleigh (exists_ne_zero_of_finrank hV (by omega)) fun x hx h0 =>
      le_rayleigh_of_le_inner h0 ?_
    exact D.le_inner_of_mem_span (by omega) (fun k hk => D.lam_anti (by omega) hi) hx

theorem mapsTo (hT : T.IsSymmetric) : ∀ x ∈ orthSub D.e n, T x ∈ orthSub D.e n :=
  fun x hx j hj => by
    have h := hT (D.e j) x
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h, D.eigen j hj, real_inner_smul_left, hx j hj, mul_zero]

/-- Append a vector maximizing the form on the orthogonal complement. -/
def extend (x : H) (μ : ℝ) (hxW : x ∈ orthSub D.e n) (hx1 : ‖x‖ = 1) (hTx : T x = μ • x)
    (hmax : ∀ y ∈ orthSub D.e n, ⟪T y, y⟫ ≤ μ * ‖y‖ ^ 2) (hμ : 0 ≤ μ) :
    EigenData T (n + 1) where
  e i := if i < n then D.e i else x
  lam i := if i < n then D.lam i else μ
  inner_eq i hi j hj := by
    by_cases hin : i < n <;> by_cases hjn : j < n <;> simp only [hin, hjn, ↓reduceIte]
    · exact D.inner_eq i hin j hjn
    · rw [hxW i hin, ite_eq_right (by omega)]
    · rw [real_inner_comm, hxW j hjn, ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega), real_inner_self_eq_norm_sq, hx1, one_pow]
  eigen i hi := by
    by_cases hin : i < n <;> simp only [hin, ↓reduceIte]
    · exact D.eigen i hin
    · exact hTx
  maxi i hi y hy := by
    by_cases hin : i < n
    · simp only [hin, ↓reduceIte]
      exact D.maxi i hin y fun j hj => by simpa [show j < n by omega] using hy j hj
    · simp only [hin, ↓reduceIte]
      obtain rfl : i = n := by omega
      exact hmax y fun j hj => by simpa [hj] using hy j hj
  lam_nonneg' i hi := by
    by_cases hin : i < n <;> simp only [hin, ↓reduceIte]
    · exact D.lam_nonneg' i hin
    · exact hμ

/-- The empty eigenvector data. -/
def zero (T : H →L[ℝ] H) : EigenData T 0 where
  e _ := 0
  lam _ := 0
  inner_eq _ hi := absurd hi (Nat.not_lt_zero _)
  eigen _ hi := absurd hi (Nat.not_lt_zero _)
  maxi _ hi := absurd hi (Nat.not_lt_zero _)
  lam_nonneg' _ hi := absurd hi (Nat.not_lt_zero _)

end EigenData

/-! ### Compact positive operators: attainment and eigenvectors -/

section Compact

/-- On a closed invariant subspace `W ≠ 0`, a compact positive operator has a unit eigenvector
whose eigenvalue is the maximum of the form on `W`. -/
theorem exists_max_eigenvector {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T)
    (W : Submodule ℝ H) (hW : IsClosed (W : Set H)) (hTW : ∀ x ∈ W, T x ∈ W) {x₀ : H}
    (hx₀ : x₀ ∈ W) (h₀ : x₀ ≠ 0) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ∃ μ : ℝ, T x = μ • x ∧ ∀ y ∈ W, ⟪T y, y⟫ ≤ μ * ‖y‖ ^ 2 := by
  set μ := ⨆ y : {y : H // y ∈ W ∧ y ≠ 0}, rayleigh T y with hμdef
  have hbdd : BddAbove (Set.range fun y : {y : H // y ∈ W ∧ y ≠ 0} => rayleigh T y) :=
    ⟨‖T‖, by rintro _ ⟨y, rfl⟩; exact rayleigh_le_norm T y⟩
  have hne : Nonempty {y : H // y ∈ W ∧ y ≠ 0} := ⟨⟨x₀, hx₀, h₀⟩⟩
  have hμ : ∀ y ∈ W, ⟪T y, y⟫ ≤ μ * ‖y‖ ^ 2 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    exact inner_le_of_rayleigh_le hy0 (le_ciSup hbdd ⟨y, hy, hy0⟩)
  have hμ0 : 0 ≤ μ := (rayleigh_nonneg hT x₀).trans (le_ciSup hbdd ⟨x₀, hx₀, h₀⟩)
  have hnorm : ∀ y ∈ W, ‖T y‖ ^ 2 ≤ μ * ⟪T y, y⟫ := by
    intro y hy
    have h1 := inner_sq_le_of_isPositive hT y (T y)
    have h2 := hμ (T y) (hTW y hy)
    have h3 := hT.inner_nonneg_left y
    rw [real_inner_self_eq_norm_sq] at h1
    rcases eq_or_lt_of_le (sq_nonneg ‖T y‖) with h | h
    · rw [← h]; exact mul_nonneg hμ0 h3
    · have h4 := mul_le_mul_of_nonneg_left h2 h3
      refine le_of_mul_le_mul_right ?_ h
      nlinarith
  rcases eq_or_lt_of_le hμ0 with hμz | hμpos
  · refine ⟨‖x₀‖⁻¹ • x₀, W.smul_mem _ hx₀, norm_smul_inv_norm h₀, 0, ?_,
      fun y hy => by simpa [← hμz] using hμ y hy⟩
    have hle := hμ _ (W.smul_mem (‖x₀‖⁻¹) hx₀)
    rw [← hμz, zero_mul] at hle
    rw [zero_smul]
    exact apply_eq_zero_of_isPositive hT (le_antisymm hle (hT.inner_nonneg_left _))
  have hseq : ∀ k : ℕ, ∃ u : H, u ∈ W ∧ ‖u‖ = 1 ∧ μ - 1 / ((k : ℝ) + 1) < ⟪T u, u⟫ := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨⟨y, hy, hy0⟩, hlt⟩ := exists_lt_of_lt_ciSup (show μ - 1 / ((k : ℝ) + 1) < μ by linarith)
    refine ⟨‖y‖⁻¹ • y, W.smul_mem _ hy, norm_smul_inv_norm hy0, ?_⟩
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    have : ⟪T (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫ = rayleigh T y := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right, rayleigh]
      field_simp
    rw [this]; exact hlt
  choose u huW hu1 hulow using hseq
  have hdist : ∀ k : ℕ, ‖T (u k) - μ • u k‖ ^ 2 ≤ μ * (1 / ((k : ℝ) + 1)) := by
    intro k
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hu1 k, Real.norm_eq_abs,
      abs_of_pos hμpos]
    have h1 := hnorm (u k) (huW k)
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt (sub_lt_comm.1 (hulow k))) hμ0
    nlinarith
  have htend0 : Tendsto (fun k => T (u k) - μ • u k) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => μ * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul μ
    have h1 : Tendsto (fun k => ‖T (u k) - μ • u k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => sq_nonneg _) hdist hsq
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.2 h2
  have hK := hc.isCompact_closure_image_closedBall 1
  have hmem : ∀ k, T (u k) ∈ closure (T '' Metric.closedBall 0 1) := fun k =>
    subset_closure ⟨u k, by simp [hu1 k], rfl⟩
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq hmem
  have hμu : Tendsto (fun k => μ • u (φ k)) atTop (𝓝 y) := by
    have := hy.sub (htend0.comp hφ.tendsto_atTop)
    simpa [Function.comp_def] using this
  have hu : Tendsto (fun k => u (φ k)) atTop (𝓝 (μ⁻¹ • y)) := by
    have := hμu.const_smul μ⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hμpos.ne'] using this
  refine ⟨μ⁻¹ • y, hW.mem_of_tendsto hu (Eventually.of_forall fun k => huW _), ?_, μ, ?_, hμ⟩
  · have h1 := hu.norm
    simp only [hu1] at h1
    exact (tendsto_const_nhds_iff.1 h1).symm
  · have h1 : Tendsto ((fun k => T (u k)) ∘ φ) atTop (𝓝 (T (μ⁻¹ • y))) :=
      (T.continuous.tendsto _).comp hu
    rw [smul_smul, mul_inv_cancel₀ hμpos.ne', one_smul]
    exact tendsto_nhds_unique h1 hy

/-- On a closed invariant subspace containing a vector with positive Rayleigh quotient, a
compact symmetric operator has a unit eigenvector whose eigenvalue `μ > 0` is the maximum of the
form on the subspace. -/
theorem exists_max_eigenvector_of_pos {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    (hc : IsCompactOperator T) (W : Submodule ℝ H) (hW : IsClosed (W : Set H))
    (hTW : ∀ x ∈ W, T x ∈ W) {x₀ : H} (hx₀ : x₀ ∈ W) (hpos : 0 < rayleigh T x₀) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ∃ μ : ℝ, 0 < μ ∧ T x = μ • x ∧ ∀ y ∈ W, ⟪T y, y⟫ ≤ μ * ‖y‖ ^ 2 := by
  have h₀ : x₀ ≠ 0 := by rintro rfl; simp [rayleigh] at hpos
  set μ := ⨆ y : {y : H // y ∈ W ∧ y ≠ 0}, rayleigh T y with hμdef
  have hbdd : BddAbove (Set.range fun y : {y : H // y ∈ W ∧ y ≠ 0} => rayleigh T y) :=
    ⟨‖T‖, by rintro _ ⟨y, rfl⟩; exact rayleigh_le_norm T y⟩
  have hne : Nonempty {y : H // y ∈ W ∧ y ≠ 0} := ⟨⟨x₀, hx₀, h₀⟩⟩
  have hμ : ∀ y ∈ W, ⟪T y, y⟫ ≤ μ * ‖y‖ ^ 2 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    exact inner_le_of_rayleigh_le hy0 (le_ciSup hbdd ⟨y, hy, hy0⟩)
  have hμpos : 0 < μ := hpos.trans_le (le_ciSup hbdd ⟨x₀, hx₀, h₀⟩)
  -- the shifted operator `T' = T + ‖T‖` is positive
  set c := ‖T‖
  set T' : H →L[ℝ] H := T + c • ContinuousLinearMap.id ℝ H
  have hT'apply : ∀ y, T' y = T y + c • y := fun y => rfl
  have hT'in : ∀ y, ⟪T' y, y⟫ = ⟪T y, y⟫ + c * ‖y‖ ^ 2 := fun y => by
    rw [hT'apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hT'pos : T'.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have h := hT x y
      simp only [ContinuousLinearMap.coe_coe] at h ⊢
      rw [hT'apply, hT'apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, hT'in]
      linarith [neg_norm_mul_sq_le_inner T x]
  set μ' := μ + c
  have hμ'0 : 0 ≤ μ' := by have := norm_nonneg T; linarith
  have hTW' : ∀ y ∈ W, T' y ∈ W := fun y hy => W.add_mem (hTW y hy) (W.smul_mem c hy)
  have hμ' : ∀ y ∈ W, ⟪T' y, y⟫ ≤ μ' * ‖y‖ ^ 2 := fun y hy => by
    rw [hT'in]; nlinarith [hμ y hy]
  have hnorm : ∀ y ∈ W, ‖T' y‖ ^ 2 ≤ μ' * ⟪T' y, y⟫ := by
    intro y hy
    have h1 := inner_sq_le_of_isPositive hT'pos y (T' y)
    have h2 := hμ' (T' y) (hTW' y hy)
    have h3 := hT'pos.inner_nonneg_left y
    rw [real_inner_self_eq_norm_sq] at h1
    rcases eq_or_lt_of_le (sq_nonneg ‖T' y‖) with h | h
    · rw [← h]; exact mul_nonneg hμ'0 h3
    · have h4 := mul_le_mul_of_nonneg_left h2 h3
      refine le_of_mul_le_mul_right ?_ h
      nlinarith
  have hseq : ∀ k : ℕ, ∃ u : H, u ∈ W ∧ ‖u‖ = 1 ∧ μ - 1 / ((k : ℝ) + 1) < ⟪T u, u⟫ := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨⟨y, hy, hy0⟩, hlt⟩ := exists_lt_of_lt_ciSup (show μ - 1 / ((k : ℝ) + 1) < μ by linarith)
    refine ⟨‖y‖⁻¹ • y, W.smul_mem _ hy, norm_smul_inv_norm hy0, ?_⟩
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    have : ⟪T (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫ = rayleigh T y := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right, rayleigh]
      field_simp
    rw [this]; exact hlt
  choose u huW hu1 hulow using hseq
  have hdist : ∀ k : ℕ, ‖T (u k) - μ • u k‖ ^ 2 ≤ μ' * (1 / ((k : ℝ) + 1)) := by
    intro k
    have heq : T (u k) - μ • u k = T' (u k) - μ' • u k := by
      rw [hT'apply, add_smul]; abel
    rw [heq, norm_sub_sq_real, norm_smul, real_inner_smul_right, hu1 k, Real.norm_eq_abs,
      abs_of_nonneg hμ'0]
    have h1 := hnorm (u k) (huW k)
    have h5 : ⟪T' (u k), u k⟫ = ⟪T (u k), u k⟫ + c := by rw [hT'in, hu1 k]; ring
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt (sub_lt_comm.1 (hulow k))) hμ'0
    rw [h5] at h1 ⊢
    nlinarith
  have htend0 : Tendsto (fun k => T (u k) - μ • u k) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => μ' * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul μ'
    have h1 : Tendsto (fun k => ‖T (u k) - μ • u k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => sq_nonneg _) hdist hsq
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.2 h2
  have hK := hc.isCompact_closure_image_closedBall 1
  have hmem : ∀ k, T (u k) ∈ closure (T '' Metric.closedBall 0 1) := fun k =>
    subset_closure ⟨u k, by simp [hu1 k], rfl⟩
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq hmem
  have hμu : Tendsto (fun k => μ • u (φ k)) atTop (𝓝 y) := by
    have := hy.sub (htend0.comp hφ.tendsto_atTop)
    simpa [Function.comp_def] using this
  have hu : Tendsto (fun k => u (φ k)) atTop (𝓝 (μ⁻¹ • y)) := by
    have := hμu.const_smul μ⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hμpos.ne'] using this
  refine ⟨μ⁻¹ • y, hW.mem_of_tendsto hu (Eventually.of_forall fun k => huW _), ?_, μ, hμpos, ?_,
    hμ⟩
  · have h1 := hu.norm
    simp only [hu1] at h1
    exact (tendsto_const_nhds_iff.1 h1).symm
  · have h1 : Tendsto ((fun k => T (u k)) ∘ φ) atTop (𝓝 (T (μ⁻¹ • y))) :=
      (T.continuous.tendsto _).comp hu
    rw [smul_smul, mul_inv_cancel₀ hμpos.ne', one_smul]
    exact tendsto_nhds_unique h1 hy

theorem EigenData.exists_extend {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T)
    {n : ℕ} (D : EigenData T n) {x₀ : H} (hx₀ : x₀ ∈ orthSub D.e n) (h₀ : x₀ ≠ 0) :
    ∃ D' : EigenData T (n + 1), ∀ i < n, D'.e i = D.e i ∧ D'.lam i = D.lam i := by
  obtain ⟨x, hxW, hx1, μ, hTx, hmax⟩ :=
    exists_max_eigenvector hT hc _ (isClosed_orthSub _ _) (D.mapsTo hT.isSymmetric) hx₀ h₀
  have hμ : 0 ≤ μ := by
    have h := hT.inner_nonneg_left x
    rwa [hTx, real_inner_smul_left, real_inner_self_eq_norm_sq, hx1, one_pow, mul_one] at h
  exact ⟨D.extend x μ hxW hx1 hTx hmax hμ, fun i hi => by simp [EigenData.extend, hi]⟩

theorem exists_eigenData {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T)
    {n : ℕ} (hn : ∃ V : Submodule ℝ H, Module.finrank ℝ V = n) : Nonempty (EigenData T n) := by
  obtain ⟨V, hV⟩ := hn
  suffices ∀ k ≤ n, Nonempty (EigenData T k) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨EigenData.zero T⟩
  | succ k ih =>
    intro hk
    obtain ⟨D⟩ := ih (by omega)
    obtain ⟨x₀, -, h₀, hx₀⟩ := exists_ne_zero_orthogonal hV (by omega : k < n) D.e
    obtain ⟨D', -⟩ := D.exists_extend hT hc (mem_orthSub.2 hx₀) h₀
    exact ⟨D'⟩

/-- Orthonormal eigenvectors for the first `n` max–min values, as soon as `H` has an
`n`-dimensional subspace; the form on their orthogonal complement is at most
`eig T (n + 1)`. -/
theorem exists_orthonormal_eigenvectors {T : H →L[ℝ] H} (hT : T.IsPositive)
    (hc : IsCompactOperator T) {n : ℕ} (hn : ∃ V : Submodule ℝ H, Module.finrank ℝ V = n) :
    ∃ e : Fin n → H, Orthonormal ℝ e ∧ (∀ i, T (e i) = eig T (i + 1) • e i) ∧
      ∀ x, (∀ i, ⟪e i, x⟫ = 0) → ⟪T x, x⟫ ≤ eig T (n + 1) * ‖x‖ ^ 2 := by
  obtain ⟨D⟩ := exists_eigenData hT hc hn
  refine ⟨fun i => D.e i, D.orthonormal le_rfl, fun i => ?_, fun x hx => ?_⟩
  · rw [D.eig_eq i.2]; exact D.eigen i i.2
  rcases eq_or_ne x 0 with rfl | h₀
  · simp
  obtain ⟨D', hD'⟩ := D.exists_extend hT hc (x₀ := x) (mem_orthSub.2 fun j hj => hx ⟨j, hj⟩) h₀
  rw [D'.eig_eq (Nat.lt_succ_self n)]
  exact D'.maxi n (Nat.lt_succ_self n) x fun j hj => by rw [(hD' j hj).1]; exact hx ⟨j, hj⟩

theorem exists_orthonormal_eigenvectors_of_pos {T : H →L[ℝ] H} (hT : T.IsPositive)
    (hc : IsCompactOperator T) {n : ℕ} (hn : 0 < eig T n) :
    ∃ e : Fin n → H, Orthonormal ℝ e ∧ (∀ i, T (e i) = eig T (i + 1) • e i) ∧
      ∀ x, (∀ i, ⟪e i, x⟫ = 0) → ⟪T x, x⟫ ≤ eig T (n + 1) * ‖x‖ ^ 2 :=
  exists_orthonormal_eigenvectors hT hc (exists_finrank_of_eig_pos hn)

/-- The max–min value is attained, by the span of the first `n` eigenvectors. -/
theorem eig_attained {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) {n : ℕ}
    (hn : ∃ V : Submodule ℝ H, Module.finrank ℝ V = n) :
    ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧ ∀ x ∈ V, eig T n * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  obtain ⟨D⟩ := exists_eigenData hT hc hn
  refine ⟨Submodule.span ℝ (Set.range fun i : Fin n => D.e i), ?_, fun x hx => ?_⟩
  · rw [finrank_span_eq_card (D.orthonormal le_rfl).linearIndependent, Fintype.card_fin]
  refine D.le_inner_of_mem_span le_rfl (fun k hk => ?_) hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [D.eig_eq (Nat.lt_succ_self m)]
  exact D.lam_anti (by omega) (Nat.lt_succ_self m)

/-- Eigenvector data for a compact symmetric operator, as long as the max–min value is
positive. -/
theorem exists_eigenData_of_eig_pos {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    (hc : IsCompactOperator T) {n : ℕ} (hn : 0 < eig T n) : Nonempty (EigenData T n) := by
  obtain ⟨V₀, hV₀⟩ := exists_finrank_of_eig_pos hn
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = n} := ⟨⟨V₀, hV₀⟩⟩
  obtain ⟨⟨V, hV⟩, hVpos⟩ := exists_lt_of_lt_ciSup hn
  suffices ∀ k ≤ n, Nonempty (EigenData T k) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨EigenData.zero T⟩
  | succ k ih =>
    intro hk
    obtain ⟨D⟩ := ih (by omega)
    obtain ⟨x₀, hx₀V, h₀, hx₀⟩ := exists_ne_zero_orthogonal hV (by omega : k < n) D.e
    have hR : 0 < rayleigh T x₀ := hVpos.trans_le (minRayleigh_le hx₀V h₀)
    obtain ⟨x, hxW, hx1, μ, hμ, hTx, hmax⟩ := exists_max_eigenvector_of_pos hT hc _
      (isClosed_orthSub _ _) (D.mapsTo hT) (mem_orthSub.2 hx₀) hR
    exact ⟨D.extend x μ hxW hx1 hTx hmax hμ.le⟩

/-- Attainment of a positive max–min value of a compact symmetric operator. -/
theorem eig_attained_of_isSymmetric {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    (hc : IsCompactOperator T) {n : ℕ} (hn : 0 < eig T n) :
    ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧ ∀ x ∈ V, eig T n * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  obtain ⟨D⟩ := exists_eigenData_of_eig_pos hT hc hn
  refine ⟨Submodule.span ℝ (Set.range fun i : Fin n => D.e i), ?_, fun x hx => ?_⟩
  · rw [finrank_span_eq_card (D.orthonormal le_rfl).linearIndependent, Fintype.card_fin]
  refine D.le_inner_of_mem_span le_rfl (fun k hk => ?_) hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [D.eig_eq (Nat.lt_succ_self m)]
  exact D.lam_anti (by omega) (Nat.lt_succ_self m)

theorem tendsto_eig {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) :
    Tendsto (eig T) atTop (𝓝 0) := by
  have hanti : Antitone fun j => eig T (j + 1) :=
    antitone_nat_of_succ_le fun j => eig_succ_le hT (by omega)
  have hbdd : BddBelow (Set.range fun j => eig T (j + 1)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact eig_nonneg hT _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ j, eig T (j + 1)
  have hL0 : 0 ≤ L := le_ciInf fun j => eig_nonneg hT _
  suffices hL : L = 0 by
    rw [hL] at hlim
    exact (tendsto_add_atTop_iff_nat 1).1 hlim
  by_contra hL
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
  have hge : ∀ j, L ≤ eig T (j + 1) := fun j => ciInf_le hbdd j
  obtain ⟨t, -, htf, hcover⟩ :=
    finite_cover_balls_of_compact (hc.isCompact_closure_image_closedBall 1) (half_pos hLpos)
  set N := htf.toFinset.card
  obtain ⟨D⟩ := exists_eigenData hT hc (exists_finrank_of_eig_pos
    (lt_of_lt_of_le hLpos (hge N) : 0 < eig T (N + 1)))
  have hmem : ∀ i : Fin (N + 1), T (D.e i) ∈ ⋃ x ∈ t, Metric.ball x (L / 2) := fun i =>
    hcover (subset_closure ⟨D.e i, by simp [D.norm_e i.2], rfl⟩)
  choose c hct hcball using fun i => Set.mem_iUnion₂.1 (hmem i)
  obtain ⟨i, -, j, -, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := htf.toFinset) (f := c) (by simp [N])
    (fun i _ => by simpa using hct i)
  have hd : dist (T (D.e i)) (T (D.e j)) < L :=
    calc dist (T (D.e i)) (T (D.e j)) ≤ dist (T (D.e i)) (c i) + dist (T (D.e j)) (c j) := by
          rw [hcij]; exact dist_triangle_right _ _ _
      _ < L / 2 + L / 2 := add_lt_add (hcball i) (hcball j)
      _ = L := add_halves L
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hsq : ‖T (D.e i) - T (D.e j)‖ ^ 2 = D.lam i ^ 2 + D.lam j ^ 2 := by
    rw [D.eigen i i.2, D.eigen j j.2, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, D.inner_eq i i.2 j j.2, ite_eq_right hij', norm_smul, norm_smul,
      D.norm_e i.2, D.norm_e j.2]
    simp [sq_abs, Real.norm_eq_abs]
  have hli : L ≤ D.lam i := (D.eig_eq i.2) ▸ hge i
  have hlj : L ≤ D.lam j := (D.eig_eq j.2) ▸ hge j
  rw [dist_eq_norm] at hd
  have : ‖T (D.e i) - T (D.e j)‖ ^ 2 < L ^ 2 := by
    exact pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
  nlinarith

theorem count_lt_top {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) {a : ℝ}
    (ha : 0 < a) : count T a < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_eig hT hc)).2 a ha)
  refine Set.Finite.encard_lt_top ((Set.finite_Iio (N + 1)).subset ?_)
  rintro j ⟨hj1, hj⟩
  by_contra hjN
  simp only [Set.mem_Iio, not_lt] at hjN
  have := eig_antitone hT (show 1 ≤ N + 1 by omega) hjN
  linarith [hN (N + 1) (by omega)]

end Compact

end LTFixedRank
