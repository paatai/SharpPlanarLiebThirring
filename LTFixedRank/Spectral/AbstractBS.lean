import LTFixedRank.Spectral.FormSpace

/-!
# Abstract Birman–Schwinger layer

For a bounded operator `S : H →L[ℝ] K` between real Hilbert spaces:

* `eig_adjoint_comp_self`: `S† S` and `S S†` have the same max–min values `eig _ j`, `j ≥ 1`
  (no compactness needed);
* `isCompactOperator_of_adjoint_comp_self`: `S† S` compact ⇒ `S` compact, and the converse
  directions, so `S† S`, `S S†`, `S` and `S†` are compact together.

Counting (`count T 1` as the largest dimension of a subspace with `⟪T x, x⟫ ≥ ‖x‖²`, and the
strict version) and relative max–min values of forms (`eig (FormSpace.rep A b)`) are also here.
-/

open scoped RealInnerProductSpace
open Filter Topology ContinuousLinearMap

noncomputable section

namespace LTFixedRank

section Adjoint

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem inner_adjoint_comp_self (S : H →L[ℝ] K) (x : H) :
    ⟪(adjoint S ∘L S) x, x⟫ = ‖S x‖ ^ 2 := by
  rw [comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem eig_adjoint_comp_self_le (S : H →L[ℝ] K) (j : ℕ) :
    eig (adjoint S ∘L S) j ≤ eig (S ∘L adjoint S) j := by
  have hpos' : (S ∘L adjoint S).IsPositive := by
    simpa using isPositive_adjoint_comp_self (adjoint S)
  refine eig_le_of_forall (eig_nonneg hpos' j) fun V hV => ?_
  set c := minRayleigh (adjoint S ∘L S) V
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (eig_nonneg hpos' j)
  have hV' : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    rw [← inner_adjoint_comp_self]
    exact le_inner_of_le_rayleigh h0 (minRayleigh_le hx h0)
  let f : V →ₗ[ℝ] K := (S : H →ₗ[ℝ] K) ∘ₗ V.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := hV' x x.2
    have h2 : S x = 0 := hx
    rw [h2, norm_zero] at h1
    have : ‖(x : H)‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact Subtype.ext (by simpa using this)
  have hW : Module.finrank ℝ (LinearMap.range f) = j := by
    rw [LinearMap.finrank_range_of_inj hf, hV]
  refine le_trans ?_ (minRayleigh_le_eig _ hW)
  have hne : ∃ y ∈ LinearMap.range f, y ≠ 0 := by
    by_contra hne'
    have hV0 : ∃ x ∈ V, x ≠ 0 := by
      by_contra h'
      exact lt_irrefl _ (hc.trans_eq (minRayleigh_of_not_exists h'))
    obtain ⟨x, hx, hx0⟩ := hV0
    refine hne' ⟨f ⟨x, hx⟩, LinearMap.mem_range_self f _, fun h => hx0 ?_⟩
    have := hf (h.trans (map_zero f).symm)
    simpa using congrArg Subtype.val this
  refine le_minRayleigh hne fun y hy h0 => ?_
  obtain ⟨x, rfl⟩ := hy
  refine le_rayleigh_of_le_inner h0 ?_
  rw [comp_apply, ← adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h1 := hV' x x.2
  have h2 : ‖f x‖ ^ 2 ≤ ‖adjoint S (f x)‖ * ‖(x : H)‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪f x, f x⟫ = ⟪adjoint S (f x), (x : H)⟫ := by
          rw [adjoint_inner_left]; rfl
      _ ≤ ‖adjoint S (f x)‖ * ‖(x : H)‖ := real_inner_le_norm _ _
  have hfx : S x = f x := rfl
  rw [hfx] at h1
  have hn : 0 < ‖f x‖ := norm_pos_iff.2 h0
  have hx0 : 0 < ‖(x : H)‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (x : H)) with h | h
    · rw [← h] at h2; nlinarith
    · exact h
  -- `‖f x‖⁴ ≤ ‖S† f x‖² ‖x‖² ≤ ‖S† f x‖² ‖f x‖² / c`
  have h3 : (‖f x‖ ^ 2) ^ 2 ≤ ‖adjoint S (f x)‖ ^ 2 * ‖(x : H)‖ ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith
  have h4 : c * (‖f x‖ ^ 2) ^ 2 ≤ ‖adjoint S (f x)‖ ^ 2 * ‖f x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖adjoint S (f x)‖]
  have hn2 : 0 < ‖f x‖ ^ 2 := by positivity
  nlinarith

/-- `S† S` and `S S†` have the same max–min values. -/
theorem eig_adjoint_comp_self (S : H →L[ℝ] K) (j : ℕ) :
    eig (adjoint S ∘L S) j = eig (S ∘L adjoint S) j := by
  refine le_antisymm (eig_adjoint_comp_self_le S j) ?_
  simpa using eig_adjoint_comp_self_le (adjoint S) j

/-- In a complete metric space, a set all of whose sequences have Cauchy subsequences has
compact closure. -/
theorem isCompact_closure_of_cauchySeq {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {s : Set Y}
    (h : ∀ z : ℕ → Y, (∀ n, z n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (z ∘ φ)) :
    IsCompact (closure s) := by
  refine IsSeqCompact.isCompact fun w hw => ?_
  have hz : ∀ n, ∃ z ∈ s, dist (w n) z < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.1 (hw n) _ (by positivity)
  choose z hzs hzd using hz
  obtain ⟨φ, hφ, hc⟩ := h z hzs
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, mem_closure_of_tendsto ha (Eventually.of_forall fun n => hzs _),
    φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at ha ⊢
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + dist ((z ∘ φ) k) a) atTop (𝓝 0) := by
    simpa using h0.add ha
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
  calc dist ((w ∘ φ) k) a ≤ dist (w (φ k)) (z (φ k)) + dist (z (φ k)) a := dist_triangle _ _ _
    _ ≤ 1 / ((k : ℝ) + 1) + dist ((z ∘ φ) k) a := by
      refine add_le_add ((hzd _).le.trans ?_) le_rfl
      have : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- If `S† S` is compact, so is `S`. -/
theorem isCompactOperator_of_adjoint_comp_self {S : H →L[ℝ] K}
    (h : IsCompactOperator (adjoint S ∘L S)) : IsCompactOperator S := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (S : H →ₗ[ℝ] K)
    zero_lt_one).2 (isCompact_closure_of_cauchySeq fun z hz => ?_)
  choose x hx hxz using hz
  have hK := h.isCompact_closure_image_closedBall 1
  obtain ⟨a, -, φ, hφ, hconv⟩ := hK.tendsto_subseq fun n =>
    subset_closure (Set.mem_image_of_mem _ (hx n))
  refine ⟨φ, hφ, ?_⟩
  have hc := hconv.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε ^ 2 / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hxm : ‖x (φ m)‖ ≤ 1 := by simpa using hx (φ m)
  have hxn : ‖x (φ n)‖ ≤ 1 := by simpa using hx (φ n)
  have hd := hN m hm n hn
  simp only [Function.comp_apply, dist_eq_norm, ← hxz] at hd ⊢
  set d := x (φ m) - x (φ n)
  have hdn : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hsq : ‖S d‖ ^ 2 ≤ ‖(adjoint S ∘L S) d‖ * ‖d‖ := by
    rw [← inner_adjoint_comp_self]; exact real_inner_le_norm _ _
  have hSd : S (x (φ m)) - S (x (φ n)) = S d := (map_sub S _ _).symm
  have hTd : (adjoint S ∘L S) (x (φ m)) - (adjoint S ∘L S) (x (φ n)) = (adjoint S ∘L S) d :=
    (map_sub _ _ _).symm
  change ‖S (x (φ m)) - S (x (φ n))‖ < ε
  change ‖(adjoint S ∘L S) (x (φ m)) - (adjoint S ∘L S) (x (φ n))‖ < ε ^ 2 / 3 at hd
  rw [hSd]
  rw [hTd] at hd
  have : ‖S d‖ ^ 2 < ε ^ 2 := by
    nlinarith [norm_nonneg ((adjoint S ∘L S) d), norm_nonneg d]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 this

theorem isCompactOperator_adjoint_of_comp_adjoint {S : H →L[ℝ] K}
    (h : IsCompactOperator (S ∘L adjoint S)) : IsCompactOperator (adjoint S) :=
  isCompactOperator_of_adjoint_comp_self (by simpa using h)

theorem isCompactOperator_adjoint_comp_self {S : H →L[ℝ] K} (h : IsCompactOperator S) :
    IsCompactOperator (adjoint S ∘L S) := by
  rw [coe_comp]; exact h.clm_comp _

theorem isCompactOperator_comp_adjoint {S : H →L[ℝ] K} (h : IsCompactOperator S) :
    IsCompactOperator (S ∘L adjoint S) := by
  rw [coe_comp]; exact h.comp_clm _

/-- `S` compact ⇒ `S†` compact. -/
theorem isCompactOperator_adjoint {S : H →L[ℝ] K} (h : IsCompactOperator S) :
    IsCompactOperator (adjoint S) :=
  isCompactOperator_adjoint_of_comp_adjoint (isCompactOperator_comp_adjoint h)

end Adjoint

section Count

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rayleigh_smul (T : H →L[ℝ] H) {c : ℝ} (hc : c ≠ 0) (x : H) :
    rayleigh T (c • x) = rayleigh T x := by
  unfold rayleigh
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp

theorem continuousOn_rayleigh (T : H →L[ℝ] H) : ContinuousOn (rayleigh T) {x | x ≠ 0} := by
  refine ContinuousOn.div (T.continuous.inner continuous_id).continuousOn
    (continuous_norm.pow 2).continuousOn fun x hx => ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)

/-- On a nonzero finite-dimensional subspace the infimum of the Rayleigh quotient is attained. -/
theorem exists_minRayleigh_eq (T : H →L[ℝ] H) {V : Submodule ℝ H} [FiniteDimensional ℝ V]
    (hne : ∃ x ∈ V, x ≠ 0) : ∃ x ∈ V, x ≠ 0 ∧ rayleigh T x = minRayleigh T V := by
  obtain ⟨x₀, hx₀, h₀⟩ := hne
  let g : V → ℝ := fun y => rayleigh T y
  have hS : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : V) 1).Nonempty := by
    refine ⟨‖x₀‖⁻¹ • ⟨x₀, hx₀⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    have : ‖(⟨x₀, hx₀⟩ : V)‖ = ‖x₀‖ := rfl
    rw [this, inv_mul_cancel₀ (norm_ne_zero_iff.2 h₀)]
  have hg : ContinuousOn g (Metric.sphere (0 : V) 1) := by
    refine (continuousOn_rayleigh T).comp continuous_subtype_val.continuousOn fun y hy => ?_
    have : ‖(y : H)‖ = 1 := by simpa using hy
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn hSne hg
  have hy1 : ‖(y : H)‖ = 1 := by simpa using hy
  have hy0 : (y : H) ≠ 0 := norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero)
  refine ⟨y, y.2, hy0, le_antisymm ?_ (minRayleigh_le y.2 hy0)⟩
  refine le_minRayleigh ⟨x₀, hx₀, h₀⟩ fun z hz hz0 => ?_
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have hmem : ‖z‖⁻¹ • (⟨z, hz⟩ : V) ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    have : ‖(⟨z, hz⟩ : V)‖ = ‖z‖ := rfl
    rw [this, inv_mul_cancel₀ hzn]
  have := hmin hmem
  simp only [Set.mem_ofPred_eq, g] at this
  rwa [Submodule.coe_smul, rayleigh_smul T (inv_ne_zero hzn)] at this

/-- Strict count: `1 < eig T n` iff some `n`-dimensional subspace has `‖x‖² < ⟪T x, x⟫` for
all `x ≠ 0` (compact positive `T`, `n ≥ 1`). -/
theorem one_lt_eig_iff {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) {n : ℕ}
    (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    a < eig T n ↔ ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧
      ∀ x ∈ V, x ≠ 0 → a * ‖x‖ ^ 2 < ⟪T x, x⟫ := by
  constructor
  · intro h
    obtain ⟨V, hV, hVx⟩ := eig_attained hT hc (exists_finrank_of_eig_pos (ha.trans_lt h))
    refine ⟨V, hV, fun x hx h0 => ?_⟩
    have : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith [hVx x hx]
  · rintro ⟨V, hV, hVx⟩
    have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    obtain ⟨x, hx, h0, hxeq⟩ := exists_minRayleigh_eq T (exists_ne_zero_of_finrank hV hn)
    refine lt_of_lt_of_le ?_ (minRayleigh_le_eig T hV)
    rw [← hxeq]
    exact (lt_div_iff₀ (by positivity)).2 (hVx x hx h0)

/-- Non-strict count: `a ≤ eig T n` iff some `n`-dimensional subspace has
`a ‖x‖² ≤ ⟪T x, x⟫` (compact positive `T`, `n ≥ 1`, `a > 0`). -/
theorem le_eig_iff {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) {n : ℕ}
    (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    a ≤ eig T n ↔ ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧
      ∀ x ∈ V, a * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  constructor
  · intro h
    obtain ⟨V, hV, hVx⟩ := eig_attained hT hc (exists_finrank_of_eig_pos (ha.trans_le h))
    exact ⟨V, hV, fun x hx => le_trans (by gcongr) (hVx x hx)⟩
  · rintro ⟨V, hV, hVx⟩
    refine le_trans ?_ (minRayleigh_le_eig T hV)
    exact le_minRayleigh (exists_ne_zero_of_finrank hV hn) fun x hx h0 =>
      le_rayleigh_of_le_inner h0 (hVx x hx)

/-- `a ≤ eig T n` iff some `n`-dimensional subspace has `a ‖x‖² ≤ ⟪T x, x⟫` (compact symmetric
`T`, `n ≥ 1`, `a > 0`). -/
theorem le_eig_iff_of_isSymmetric {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    (hc : IsCompactOperator T) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    a ≤ eig T n ↔ ∃ V : Submodule ℝ H, Module.finrank ℝ V = n ∧
      ∀ x ∈ V, a * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  constructor
  · intro h
    obtain ⟨V, hV, hVx⟩ := eig_attained_of_isSymmetric hT hc (ha.trans_le h)
    exact ⟨V, hV, fun x hx => le_trans (by gcongr) (hVx x hx)⟩
  · rintro ⟨V, hV, hVx⟩
    refine le_trans ?_ (minRayleigh_le_eig T hV)
    exact le_minRayleigh (exists_ne_zero_of_finrank hV hn) fun x hx h0 =>
      le_rayleigh_of_le_inner h0 (hVx x hx)

/-- A set of indices `j ≥ 1` characterized by `n ≤ x ↔ P n` has cardinality `x`. -/
theorem encard_eq_of_forall_le_iff {x : ℕ∞} {P : ℕ → Prop}
    (h : ∀ n : ℕ, 1 ≤ n → ((n : ℕ∞) ≤ x ↔ P n)) : {j : ℕ | 1 ≤ j ∧ P j}.encard = x := by
  have hset : {j : ℕ | 1 ≤ j ∧ P j} = {j : ℕ | 1 ≤ j ∧ (j : ℕ∞) ≤ x} := by
    ext j; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, hj⟩ => ⟨h1, (h j h1).2 hj⟩, fun ⟨h1, hj⟩ => ⟨h1, (h j h1).1 hj⟩⟩
  rw [hset]
  induction x using ENat.recTopCoe with
  | top =>
    simp only [le_top, and_true]
    exact Set.Infinite.encard_eq ((Set.Ici_infinite 1).mono fun j hj => hj)
  | coe m =>
    have : {j : ℕ | 1 ≤ j ∧ (j : ℕ∞) ≤ m} = ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      ext j; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

end Count

section Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (A : CoerciveForm E)

/-- The max–min values of `b x x / A x x` over subspaces of `E`. -/
def relEig (b : E →L[ℝ] E →L[ℝ] ℝ) (j : ℕ) : ℝ :=
  ⨆ V : {V : Submodule ℝ E // Module.finrank ℝ V = j},
    ⨅ x : {x : E // x ∈ V.1 ∧ x ≠ 0}, b x x / A.form x x

theorem rayleigh_rep (b : E →L[ℝ] E →L[ℝ] ℝ) (x : FormSpace A) :
    rayleigh (FormSpace.rep A b) x =
      b (FormSpace.equiv A x) (FormSpace.equiv A x) /
        A.form (FormSpace.equiv A x) (FormSpace.equiv A x) := by
  rw [rayleigh, FormSpace.inner_rep, FormSpace.norm_sq]

theorem eig_rep (b : E →L[ℝ] E →L[ℝ] ℝ) (j : ℕ) :
    eig (FormSpace.rep A b) j = relEig A b j := by
  unfold eig minRayleigh relEig
  exact iSup_congr fun V => iInf_congr fun x => rayleigh_rep A b x

theorem rep_isPositive {b : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ x y, b x y = b y x)
    (hpos : ∀ x, 0 ≤ b x x) : (FormSpace.rep A b).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪FormSpace.rep A b x, y⟫ = ⟪x, FormSpace.rep A b y⟫
    rw [FormSpace.inner_rep, real_inner_comm, FormSpace.inner_rep, hsymm]
  · change 0 ≤ RCLike.re ⟪FormSpace.rep A b x, x⟫
    rw [FormSpace.inner_rep]; exact hpos _

theorem rep_add (b b' : E →L[ℝ] E →L[ℝ] ℝ) :
    FormSpace.rep A (b + b') = FormSpace.rep A b + FormSpace.rep A b' := by
  ext x
  refine ext_inner_right ℝ fun y => ?_
  simp only [FormSpace.inner_rep, add_apply, inner_add_left]

omit [CompleteSpace E] in
theorem CoerciveForm.form_pos (A : CoerciveForm E) {x : E} (hx : x ≠ 0) : 0 < A.form x x := by
  obtain ⟨c, hc, h⟩ := A.coercive
  have : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith [h x]

theorem bddAbove_relEig (b : E →L[ℝ] E →L[ℝ] ℝ) (j : ℕ) :
    BddAbove (Set.range fun V : {V : Submodule ℝ E // Module.finrank ℝ V = j} =>
      ⨅ x : {x : E // x ∈ V.1 ∧ x ≠ 0}, b x x / A.form x x) := by
  refine ⟨‖FormSpace.rep A b‖, ?_⟩
  rintro _ ⟨V, rfl⟩
  have h := minRayleigh_le_norm (FormSpace.rep A b) V.1
  unfold minRayleigh at h
  have he : (⨅ x : {x : FormSpace A // x ∈ V.1 ∧ x ≠ 0}, rayleigh (FormSpace.rep A b) x) =
      ⨅ x : {x : E // x ∈ V.1 ∧ x ≠ 0}, b x x / A.form x x :=
    iInf_congr fun x => rayleigh_rep A b x
  show (⨅ x : {x : E // x ∈ V.1 ∧ x ≠ 0}, b x x / A.form x x) ≤ _
  rw [← he]; exact h

/-- Scaling: if `c A' ≤ A` and `b ≥ 0`, then `c · relEig A b ≤ relEig A' b`. -/
theorem relEig_scale {A' : CoerciveForm E} {b : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ x, 0 ≤ b x x) (hAA : ∀ x, c * A'.form x x ≤ A.form x x) (j : ℕ) :
    c * relEig A b j ≤ relEig A' b j := by
  unfold relEig
  rw [Real.mul_iSup_of_nonneg hc.le]
  refine ciSup_mono (bddAbove_relEig A' b j) fun V => ?_
  rw [Real.mul_iInf_of_nonneg hc.le]
  refine ciInf_mono ⟨0, ?_⟩ fun x => ?_
  · rintro _ ⟨x, rfl⟩
    exact mul_nonneg hc.le (div_nonneg (hb x) (A.form_pos x.2.2).le)
  · have h1 := A.form_pos x.2.2
    have h2 := A'.form_pos x.2.2
    rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
    nlinarith [hb x, hAA x]

/-- Antitonicity in the inner product: `A ≤ A'` and `b ≥ 0` give `relEig A' b ≤ relEig A b`. -/
theorem relEig_anti {A' : CoerciveForm E} {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ x, 0 ≤ b x x)
    (hAA : ∀ x, A.form x x ≤ A'.form x x) (j : ℕ) : relEig A' b j ≤ relEig A b j := by
  simpa using relEig_scale A' one_pos hb (fun x => by simpa using hAA x) j

end Rep

section Gap

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A continuous function, homogeneous of degree two and negative on the nonzero vectors of a
finite-dimensional subspace, is uniformly negative there: `φ x ≤ -δ ‖x‖²`. -/
theorem exists_gap (W : Submodule ℝ H) [FiniteDimensional ℝ W] {φ : H → ℝ} (hφ : Continuous φ)
    (hhom : ∀ (c : ℝ) x, φ (c • x) = c ^ 2 * φ x) (hneg : ∀ x ∈ W, x ≠ 0 → φ x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, φ x ≤ -δ * ‖x‖ ^ 2 := by
  have hφ0 : φ 0 = 0 := by simpa using hhom 0 0
  by_cases hne : ∃ x ∈ W, x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := hne
    have hS : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
    have hSne : (Metric.sphere (0 : W) 1).Nonempty := by
      refine ⟨‖x₀‖⁻¹ • ⟨x₀, hx₀⟩, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      have : ‖(⟨x₀, hx₀⟩ : W)‖ = ‖x₀‖ := rfl
      rw [this, inv_mul_cancel₀ (norm_ne_zero_iff.2 h₀)]
    obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hSne
      (hφ.comp continuous_subtype_val).continuousOn
    have hy1 : ‖(y : H)‖ = 1 := by simpa using hy
    have hy0 : (y : H) ≠ 0 := norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero)
    have hyneg := hneg y y.2 hy0
    refine ⟨-φ y, by linarith, fun x hx => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hφ0]
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hmem : ‖x‖⁻¹ • (⟨x, hx⟩ : W) ∈ Metric.sphere (0 : W) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      have : ‖(⟨x, hx⟩ : W)‖ = ‖x‖ := rfl
      rw [this, inv_mul_cancel₀ hxn]
    have h1 : φ (‖x‖⁻¹ • x) ≤ φ y := hmax hmem
    have h2 : φ x = ‖x‖ ^ 2 * φ (‖x‖⁻¹ • x) := by
      rw [hhom, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxn, one_pow, one_mul]
    rw [h2]
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    nlinarith
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have : x = 0 := by by_contra h; exact hne ⟨x, hx, h⟩
    simp [this, hφ0]

end Gap

/-- A finite-dimensional submodule of any real vector space contains submodules of every
smaller dimension. -/
theorem exists_le_finrank_eq' {M : Type*} [AddCommGroup M] [Module ℝ M] (W : Submodule ℝ M)
    [FiniteDimensional ℝ W] {k : ℕ} (hk : k ≤ Module.finrank ℝ W) :
    ∃ U ≤ W, Module.finrank ℝ U = k := by
  let b := Module.finBasis ℝ W
  let v : Fin k → M := fun i => (b (Fin.castLE hk i) : M)
  have hv : LinearIndependent ℝ v :=
    (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)).comp _
      (Fin.castLE_injective hk)
  refine ⟨Submodule.span ℝ (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk i)).2
  · rw [finrank_span_eq_card hv, Fintype.card_fin]

end LTFixedRank
