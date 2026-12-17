import LTFixedRank.Tree.PointMatrix
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# Block point-interaction matrices

Paper, Section 6.2, bounded width. The limiting matrix of a node of bounded width is the direct sum
over the classes of finite limiting distance of logarithmic point-interaction matrices. If its
ordered eigenvalues cross the diagonal at `τ_1 ≥ ⋯ ≥ τ_n`, then each class matrix crosses at its
own values, the union of these (with multiplicity) is the list `τ`, and `point_matrix_ineq` on each
class gives `Σ τ ≤ Σ ℓ`, strictly if some class has two points.
-/

open Matrix Finset

noncomputable section

namespace LTFixedRank

namespace BlockPoint

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma mulVec_eq_sum_class (cls : ι → κ) (A : Matrix ι ι ℝ)
    (hA : ∀ a b, cls a ≠ cls b → A a b = 0) (v : ι → ℝ) (a : ι) :
    (A *ᵥ v) a = ∑ b : {b // cls b = cls a}, A a b * v b := by
  simp only [mulVec, dotProduct]
  calc ∑ b, A a b * v b = ∑ b ∈ Finset.univ.filter (fun b => cls b = cls a), A a b * v b :=
        (Finset.sum_filter_of_ne fun b _ h => by
          by_contra hc; exact h (by rw [hA a b (Ne.symm hc), zero_mul])).symm
    _ = _ := Finset.sum_subtype _ (fun b => by simp) (fun b => A a b * v b)

/-- The quadratic form of a matrix that vanishes across classes splits over the classes. -/
theorem quad_eq_sum (cls : ι → κ) (A : Matrix ι ι ℝ)
    (hA : ∀ a b, cls a ≠ cls b → A a b = 0) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ c : κ, (fun a : {a // cls a = c} => v a) ⬝ᵥ
      ((A.submatrix (fun a : {a // cls a = c} => a.1) (fun a : {a // cls a = c} => a.1)) *ᵥ
        (fun a : {a // cls a = c} => v a)) := by
  rw [dotProduct, ← Fintype.sum_fiberwise cls]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_eq_sum_class cls A hA v a]
  simp only [mulVec, dotProduct, Matrix.submatrix_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun b => by rw [a.2]) _ _ fun b => rfl

/-- The kernel of a matrix that vanishes across classes splits over the classes. -/
theorem finrank_ker_eq_sum (cls : ι → κ) (A : Matrix ι ι ℝ)
    (hA : ∀ a b, cls a ≠ cls b → A a b = 0) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) = ∑ c : κ,
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        (A.submatrix (fun a : {a // cls a = c} => a.1) (fun a : {a // cls a = c} => a.1)))) := by
  have hrow := mulVec_eq_sum_class cls A hA
  let e : LinearMap.ker (Matrix.toLin' A) ≃ₗ[ℝ] ((c : κ) → LinearMap.ker (Matrix.toLin'
      (A.submatrix (fun a : {a // cls a = c} => a.1) (fun a : {a // cls a = c} => a.1)))) :=
    { toFun := fun v c => ⟨fun a => (v : ι → ℝ) a.1, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        funext a
        have hv : (A *ᵥ (v : ι → ℝ)) a.1 = 0 := by
          have := v.2; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at this
          exact congrFun this a.1
        rw [hrow] at hv
        simp only [mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
        rw [← hv]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun b => by rw [a.2]) _ _
          fun b => rfl⟩
      invFun := fun w => ⟨fun a => (w (cls a) : {a' // cls a' = cls a} → ℝ) ⟨a, rfl⟩, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        funext a
        rw [hrow, Pi.zero_apply]
        have hw := (w (cls a)).2
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw
        have := congrFun hw ⟨a, rfl⟩
        simp only [mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        have hb : cls b.1 = cls a := b.2
        have key : ∀ (c : κ) (hc : cls b.1 = c),
            (w (cls b.1) : {a' // cls a' = cls b.1} → ℝ) ⟨b.1, rfl⟩ =
              (w c : {a' // cls a' = c} → ℝ) ⟨b.1, hc⟩ := by
          intro c hc; subst hc; rfl
        exact key (cls a) hb⟩
      map_add' := fun v w => by ext c a; rfl
      map_smul' := fun r v => by ext c a; rfl
      left_inv := fun v => by ext a; rfl
      right_inv := fun w => by
        ext c a
        have key : ∀ (c' : κ) (hc : cls a.1 = c'),
            (w (cls a.1) : {a' // cls a' = cls a.1} → ℝ) ⟨a.1, rfl⟩ =
              (w c' : {a' // cls a' = c'} → ℝ) ⟨a.1, hc⟩ := by
          intro c' hc; subst hc; rfl
        exact key c a.2 }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-! ### Block point matrices and their strict decrease -/

variable (cls : ι → κ) (ℓ : ι → ℝ) (y : ι → Plane)

/-- The block point-interaction matrix: `ℓ_a` on the diagonal, `K₀(e^θ |y_a − y_b|)` within a
class, `0` across classes. -/
def mat (θ : ℝ) : Matrix ι ι ℝ :=
  of fun a b => if a = b then ℓ a else
    if cls a = cls b then besselK0 (Real.exp θ * ‖y a - y b‖) else 0

/-- `C(θ) − θ`. -/
def shift (θ : ℝ) : Matrix ι ι ℝ := mat cls ℓ y θ - θ • (1 : Matrix ι ι ℝ)

/-- The block Gram matrix `−∂_θ (C(θ) − θ)`. -/
def gram (θ : ℝ) : Matrix ι ι ℝ :=
  of fun a b => if cls a = cls b then besselPInt (Real.exp θ * ‖y a - y b‖) else 0

/-- Distinct points within each class. -/
def Sep : Prop := ∀ a b, cls a = cls b → a ≠ b → y a ≠ y b

lemma mat_isHermitian (θ : ℝ) : (mat cls ℓ y θ).IsHermitian := by
  ext a b
  by_cases h : a = b
  · subst h; simp [mat]
  · simp [mat, h, Ne.symm h, eq_comm (a := cls a), norm_sub_rev]

lemma shift_isHermitian (θ : ℝ) : (shift cls ℓ y θ).IsHermitian := by
  rw [shift, sub_eq_add_neg, ← neg_smul]; exact isHermitian_add_smul_one (mat_isHermitian _ _ _ θ) _

lemma shift_apply (θ : ℝ) (a b : ι) : shift cls ℓ y θ a b =
    if a = b then ℓ a - θ else if cls a = cls b then besselK0 (Real.exp θ * ‖y a - y b‖) else 0 := by
  by_cases h : a = b
  · subst h; simp [shift, mat]
  · simp [shift, mat, h]

lemma shift_cross (θ : ℝ) {a b : ι} (h : cls a ≠ cls b) : shift cls ℓ y θ a b = 0 := by
  rw [shift_apply]
  have : a ≠ b := fun e => h (e ▸ rfl)
  simp [this, h]

lemma gram_cross (θ : ℝ) {a b : ι} (h : cls a ≠ cls b) : gram cls y θ a b = 0 := by
  simp [gram, h]

variable {cls y}

lemma hasDerivAt_shift (hsep : Sep cls y) (a b : ι) (θ : ℝ) :
    HasDerivAt (fun θ => shift cls ℓ y θ a b) (-gram cls y θ a b) θ := by
  have e : (fun θ => shift cls ℓ y θ a b) = fun θ => if a = b then ℓ a - θ else
      if cls a = cls b then besselK0 (Real.exp θ * ‖y a - y b‖) else 0 := by
    funext θ; exact shift_apply cls ℓ y θ a b
  rw [e]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    have : gram cls y θ a a = 1 := by simp [gram, besselPInt_zero]
    rw [this]
    simpa using (hasDerivAt_id θ).const_sub (ℓ a)
  · simp only [if_neg hab]
    by_cases hc : cls a = cls b
    · simp only [if_pos hc]
      have hD : 0 < ‖y a - y b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hsep a b hc hab))
      have hz : 0 < Real.exp θ * ‖y a - y b‖ := mul_pos (Real.exp_pos θ) hD
      have h1 : HasDerivAt (fun θ => Real.exp θ * ‖y a - y b‖) (Real.exp θ * ‖y a - y b‖) θ :=
        (Real.hasDerivAt_exp θ).mul_const _
      have h2 := (hasDerivAt_besselK0_P hz).comp θ h1
      have hg : gram cls y θ a b = besselPInt (Real.exp θ * ‖y a - y b‖) := by simp [gram, hc]
      rw [hg, ← besselP_eq_integral hz]
      exact h2.congr_deriv (by field_simp)
    · simp only [if_neg hc]
      rw [gram_cross cls y θ hc, neg_zero]
      exact hasDerivAt_const θ 0

lemma gram_quad_pos (hsep : Sep cls y) (θ : ℝ) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (gram cls y θ *ᵥ v) := by
  rw [quad_eq_sum cls _ (fun a b h => gram_cross cls y θ h)]
  have hpd : ∀ c : κ, (gram cls y θ).submatrix (fun a : {a // cls a = c} => a.1)
      (fun a : {a // cls a = c} => a.1) |>.PosDef := by
    intro c
    set e := (Fintype.equivFin {a // cls a = c}).symm
    have hy' : Function.Injective fun i => y (e i).1 := by
      intro i j h
      by_contra hij
      have hne : (e i).1 ≠ (e j).1 := fun h' => hij (e.injective (Subtype.ext h'))
      exact hsep _ _ ((e i).2.trans (e j).2.symm) hne h
    have h1 := besselPInt_posDef hy' (Real.exp_pos θ)
    have h2 : (Matrix.of fun i j => besselPInt (Real.exp θ * ‖y (e i).1 - y (e j).1‖)) =
        ((gram cls y θ).submatrix (fun a : {a // cls a = c} => a.1)
          (fun a : {a // cls a = c} => a.1)).submatrix e e := by
      ext i j
      simp [gram, (e i).2, (e j).2]
    rw [h2] at h1
    have h3 := h1.submatrix (e := e.symm) e.symm.injective
    rw [Matrix.submatrix_submatrix] at h3
    have hc : (e ∘ e.symm) = id := by funext a; simp
    rwa [hc, Matrix.submatrix_id_id] at h3
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  refine Finset.sum_pos' (fun c _ => (hpd c).posSemidef.dotProduct_mulVec_nonneg _) ⟨cls a,
    Finset.mem_univ _, ?_⟩
  have := (hpd (cls a)).dotProduct_mulVec_pos (x := fun b : {b // cls b = cls a} => v b)
    (fun h => ha (by simpa using congrFun h ⟨a, rfl⟩))
  simpa using this

/-- The sorted eigenvalues of `C(θ) − θ` are strictly decreasing in `θ`. -/
theorem eigDesc_shift_lt (hsep : Sep cls y) {θ₁ θ₂ : ℝ} (h : θ₁ < θ₂) {k : ℕ}
    (hk : k < Fintype.card ι) : eigDesc (shift cls ℓ y θ₂) k < eigDesc (shift cls ℓ y θ₁) k := by
  refine eigDesc_lt_of_posDef (shift_isHermitian _ _ _ _) (shift_isHermitian _ _ _ _)
    (fun v hv => ?_) hk
  set φ : ℝ → ℝ := fun θ => ∑ a, ∑ b, v a * shift cls ℓ y θ a b * v b
  have hφ : ∀ θ, v ⬝ᵥ (shift cls ℓ y θ *ᵥ v) = φ θ := fun θ => by
    simp only [φ, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hφd : ∀ θ, HasDerivAt φ (-(v ⬝ᵥ (gram cls y θ *ᵥ v))) θ := fun θ => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum (u := Finset.univ)
      fun b _ => ((hasDerivAt_shift ℓ hsep a b θ).const_mul (v a)).mul_const (v b)
    convert this using 1
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hanti : StrictAntiOn φ (Set.Icc θ₁ θ₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun θ _ => (hφd θ).continuousAt.continuousWithinAt) fun θ _ => ?_
    rw [(hφd θ).deriv]
    exact neg_lt_zero.2 (gram_quad_pos hsep θ hv)
  rw [hφ, hφ]
  exact hanti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

/-! ### Crossings of the blocks and the inequality -/

variable {ℓ}

lemma shift_submatrix (c : κ) (θ : ℝ) :
    (shift cls ℓ y θ).submatrix (fun a : {a // cls a = c} => a.1) (fun a : {a // cls a = c} => a.1) =
      shift (fun a : {a // cls a = c} => cls a.1) (fun a => ℓ a.1) (fun a => y a.1) θ := by
  ext a b
  rw [Matrix.submatrix_apply, shift_apply, shift_apply]
  simp [Subtype.ext_iff]

lemma Sep.restrict (hsep : Sep cls y) (c : κ) :
    Sep (fun a : {a // cls a = c} => cls a.1) (fun a => y a.1) := fun a b h hab =>
  hsep a.1 b.1 h (fun e => hab (Subtype.ext e))

lemma eigDesc_shift_eq (θ : ℝ) {k : ℕ} (hk : k < Fintype.card ι) :
    eigDesc (shift cls ℓ y θ) k = eigDesc (mat cls ℓ y θ) k - θ := by
  rw [shift, sub_eq_add_neg, ← neg_smul, eigDesc_add_smul_one (mat_isHermitian _ _ _ θ) _ hk]; ring

/-- **Block point-interaction inequality.** If the ordered eigenvalues of a block point matrix
cross the diagonal at the antitone list `τ`, then `Σ τ ≤ Σ ℓ`, strictly if some class has two
points. -/
theorem block_ineq {n : ℕ} {cls : Fin n → κ} {y : Fin n → Plane} (ℓ : Fin n → ℝ)
    (hsep : Sep cls y) (τ : Fin n → ℝ) (hτ : Antitone τ)
    (hcr : ∀ a : Fin n, eigDesc (mat cls ℓ y (τ a)) a = τ a) :
    ∑ a, τ a ≤ ∑ a, ℓ a ∧ ((∃ a b, a ≠ b ∧ cls a = cls b) → ∑ a, τ a < ∑ a, ℓ a) := by
  classical
  set Λ := shift cls ℓ y
  set τ' : ℕ → ℝ := fun i => if h : i < n then τ ⟨i, h⟩ else 0
  have hτ' : ∀ i (h : i < n), τ' i = τ ⟨i, h⟩ := fun i h => by simp only [τ']; rw [dite_eq_left h]
  -- global crossings
  have hμ0 : ∀ k (hk : k < n), eigDesc (Λ (τ' k)) k = 0 := fun k hk => by
    rw [eigDesc_shift_eq _ (by simp; omega), hτ' k hk]
    have := hcr ⟨k, hk⟩; simp only at this; rw [this]; ring
  have hμiff : ∀ k (hk : k < n) θ, eigDesc (Λ θ) k = 0 ↔ θ = τ' k := by
    intro k hk θ
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := eigDesc_shift_lt ℓ hsep hlt (k := k) (by simp; omega)
        rw [hμ0 k hk, h] at this; exact lt_irrefl _ this
      · have := eigDesc_shift_lt ℓ hsep hgt (k := k) (by simp; omega)
        rw [hμ0 k hk, h] at this; exact lt_irrefl _ this
    · rintro rfl; exact hμ0 k hk
  -- global and block zero counts
  set m : κ → ℕ := fun c => Fintype.card {a // cls a = c}
  set Z : κ → ℝ → Finset ℕ := fun c θ =>
    (Finset.range (m c)).filter fun i => eigDesc ((Λ θ).submatrix (fun a : {a // cls a = c} => a.1)
      (fun a : {a // cls a = c} => a.1)) i = 0
  have hcount : ∀ θ, ((Finset.range n).filter fun k => τ' k = θ).card = ∑ c, (Z c θ).card := by
    intro θ
    have h1 := finrank_ker_eq_card (shift_isHermitian cls ℓ y θ)
    rw [Fintype.card_fin] at h1
    have h2 := finrank_ker_eq_sum cls (Λ θ) (fun a b h => shift_cross cls ℓ y θ h)
    have e1 : ((Finset.range n).filter fun k => τ' k = θ) =
        (Finset.range n).filter fun k => eigDesc (Λ θ) k = 0 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, h⟩; exact ⟨hk, (hμiff k hk θ).2 h.symm⟩
      · rintro ⟨hk, h⟩; exact ⟨hk, ((hμiff k hk θ).1 h).symm⟩
    rw [e1, ← h1, h2]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := finrank_ker_eq_card ((shift_isHermitian cls ℓ y θ).submatrix
      (fun a : {a // cls a = c} => a.1))
    rw [this]
  -- block eigenvalues are strictly decreasing
  have hblk : ∀ c, ∀ i < m c, ∀ θ₁ θ₂, θ₁ < θ₂ →
      eigDesc ((Λ θ₂).submatrix (fun a : {a // cls a = c} => a.1) (fun a : {a // cls a = c} => a.1)) i <
        eigDesc ((Λ θ₁).submatrix (fun a : {a // cls a = c} => a.1)
          (fun a : {a // cls a = c} => a.1)) i := by
    intro c i hi θ₁ θ₂ h
    simp only [Λ, shift_submatrix]
    exact eigDesc_shift_lt _ (hsep.restrict c) h hi
  have huniq : ∀ c, ∀ i < m c, ∀ θ₁ θ₂, i ∈ Z c θ₁ → i ∈ Z c θ₂ → θ₁ = θ₂ := by
    intro c i hi θ₁ θ₂ h1 h2
    have z1 := (Finset.mem_filter.1 h1).2
    have z2 := (Finset.mem_filter.1 h2).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hblk c i hi θ₁ θ₂ hlt; rw [z1, z2] at this; exact lt_irrefl _ this
    · have := hblk c i hi θ₂ θ₁ hgt; rw [z1, z2] at this; exact lt_irrefl _ this
  -- every block eigenvalue crosses at a root value
  set R : Finset ℝ := (Finset.range n).image τ'
  have hm : ∑ c, m c = n := by
    have := Fintype.card_congr (Equiv.sigmaFiberEquiv cls)
    rw [Fintype.card_sigma, Fintype.card_fin] at this
    exact this
  have hdisj : ∀ c, (R : Set ℝ).PairwiseDisjoint (Z c) := fun c θ₁ _ θ₂ _ hne => by
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    exact hne (huniq c i (Finset.mem_range.1 (Finset.mem_filter.1 h1).1) θ₁ θ₂ h1 h2)
  have hcover : ∀ c, R.biUnion (Z c) = Finset.range (m c) := by
    have hle : ∀ c, (R.biUnion (Z c)).card ≤ m c := fun c => by
      have := Finset.card_le_card (Finset.biUnion_subset.2 fun θ _ => Finset.filter_subset _ _ :
        R.biUnion (Z c) ⊆ Finset.range (m c))
      simpa using this
    have htot : ∑ c, (R.biUnion (Z c)).card = n := by
      simp only [Finset.card_biUnion (hdisj _)]
      rw [Finset.sum_comm]
      simp only [← hcount]
      rw [← Finset.card_eq_sum_card_fiberwise (fun k hk => Finset.mem_image_of_mem τ' hk)]
      simp
    have heq : ∀ c, (R.biUnion (Z c)).card = m c := by
      by_contra h
      push Not at h
      obtain ⟨c, hc⟩ := h
      have hlt : (R.biUnion (Z c)).card < m c := lt_of_le_of_ne (hle c) hc
      have := Finset.sum_lt_sum (fun c _ => hle c) ⟨c, Finset.mem_univ _, hlt⟩
      omega
    intro c
    exact Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 fun θ _ => Finset.filter_subset _ _)
      (by rw [heq c, Finset.card_range])
  have hzero : ∀ c, ∀ i < m c, ∃ θ ∈ R, i ∈ Z c θ := fun c i hi => by
    have : i ∈ R.biUnion (Z c) := (hcover c) ▸ Finset.mem_range.2 hi
    obtain ⟨θ, hθ, h⟩ := Finset.mem_biUnion.1 this
    exact ⟨θ, hθ, h⟩
  choose! t htR htZ using hzero
  -- block crossings are ordered
  have ht_anti : ∀ c, ∀ i j, i ≤ j → j < m c → t c j ≤ t c i := by
    intro c i j hij hj
    by_contra hlt
    push Not at hlt
    have hzi := (Finset.mem_filter.1 (htZ c i (by omega))).2
    have hzj := (Finset.mem_filter.1 (htZ c j hj)).2
    have hherm := (shift_isHermitian cls ℓ y (t c j)).submatrix (fun a : {a // cls a = c} => a.1)
    have h1 := hblk c i (by omega) _ _ hlt
    have h2 := eigDesc_antitone hherm hij hj
    rw [hzi] at h1
    rw [hzj] at h2
    have hz : i ∈ Z c (t c j) := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_antisymm h1.le h2⟩
    exact (ne_of_lt hlt) (huniq c i (by omega) _ _ (htZ c i (by omega)) hz)
  -- the sum identity
  have hfib : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ S, f i ∈ R) →
      ∑ i ∈ S, f i = ∑ θ ∈ R, (S.filter fun i => f i = θ).card * θ := by
    intro S f hf
    rw [← Finset.sum_fiberwise_of_maps_to hf]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2, Finset.sum_const, nsmul_eq_mul]
  have hsum : ∑ a, τ a = ∑ c, ∑ i ∈ Finset.range (m c), t c i := by
    have e1 : ∑ a, τ a = ∑ i ∈ Finset.range n, τ' i := by
      rw [← Fin.sum_univ_eq_sum_range τ' n]
      exact Finset.sum_congr rfl fun a _ => (hτ' a a.isLt).symm
    have e2 : ∀ c, ∑ i ∈ Finset.range (m c), t c i = ∑ θ ∈ R, (Z c θ).card * θ := by
      intro c
      rw [hfib _ _ fun i hi => htR c i (Finset.mem_range.1 hi)]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hset : (Finset.range (m c)).filter (fun i => t c i = θ) = Z c θ := by
        ext i
        constructor
        · intro hi
          obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
          rw [← hi2]; exact htZ c i (Finset.mem_range.1 hi1)
        · intro hi
          have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi1,
            huniq c i hi1 _ _ (htZ c i hi1) hi⟩
      rw [hset]
    rw [e1, hfib _ _ fun i hi => Finset.mem_image_of_mem τ' hi, Finset.sum_congr rfl fun c _ => e2 c,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [hcount θ, Nat.cast_sum, Finset.sum_mul]
  -- `point_matrix_ineq` on each class
  have hclass : ∀ c, ∑ i ∈ Finset.range (m c), t c i ≤ ∑ a : {a // cls a = c}, ℓ a ∧
      (2 ≤ m c → ∑ i ∈ Finset.range (m c), t c i < ∑ a : {a // cls a = c}, ℓ a) := by
    intro c
    set e := (Fintype.equivFin {a // cls a = c}).symm
    have hinj : Function.Injective fun i : Fin (m c) => y (e i).1 := by
      intro i j h
      by_contra hij
      have hne : (e i).1 ≠ (e j).1 := fun h' => hij (e.injective (Subtype.ext h'))
      exact hsep _ _ ((e i).2.trans (e j).2.symm) hne h
    have hpm : ∀ θ, pointMatrix (fun i : Fin (m c) => ℓ (e i).1) (fun i => y (e i).1) θ =
        ((mat cls ℓ y θ).submatrix (fun a : {a // cls a = c} => a.1)
          (fun a : {a // cls a = c} => a.1)).submatrix e e := by
      intro θ
      ext i j
      have hij : ((e i).1 = (e j).1) ↔ i = j := ⟨fun h => e.injective (Subtype.ext h),
        fun h => h ▸ rfl⟩
      by_cases h : i = j
      · subst h; simp [pointMatrix, mat]
      · simp [pointMatrix, mat, h, hij, (e i).2, (e j).2]
    have hshift : ∀ θ, (Λ θ).submatrix (fun a : {a // cls a = c} => a.1)
        (fun a : {a // cls a = c} => a.1) = (mat cls ℓ y θ).submatrix (fun a : {a // cls a = c} => a.1)
          (fun a : {a // cls a = c} => a.1) - θ • (1 : Matrix {a // cls a = c} {a // cls a = c} ℝ) := by
      intro θ
      ext a b
      simp [Λ, shift, Matrix.one_apply, Subtype.ext_iff]
    have hcr' : ∀ i : Fin (m c), matEig (pointMatrix (fun i : Fin (m c) => ℓ (e i).1)
        (fun i => y (e i).1) (t c i)) ((i : ℕ) + 1) = t c i := by
      intro i
      have hH := (mat_isHermitian cls ℓ y (t c i)).submatrix (fun a : {a // cls a = c} => a.1)
      rw [matEig_succ (pointMatrix_isHermitian _ _ _), hpm, eigDesc_reindex e hH]
      have hz := (Finset.mem_filter.1 (htZ c i i.isLt)).2
      rw [hshift, sub_eq_add_neg, ← neg_smul, eigDesc_add_smul_one hH _ (by simp [m])] at hz
      linarith
    have hta : Antitone fun i : Fin (m c) => t c i := fun i j hij =>
      ht_anti c i j hij j.isLt
    have hpmi := point_matrix_ineq _ _ hinj (fun i : Fin (m c) => t c i) hta hcr'
    have es : ∑ i : Fin (m c), t c i = ∑ i ∈ Finset.range (m c), t c i :=
      Fin.sum_univ_eq_sum_range (t c) (m c)
    have el : ∑ i : Fin (m c), ℓ (e i).1 = ∑ a : {a // cls a = c}, ℓ a :=
      e.sum_comp (fun a => ℓ a.1)
    rw [es, el] at hpmi
    exact hpmi
  have hl : ∑ a, ℓ a = ∑ c, ∑ a : {a // cls a = c}, ℓ a := (Fintype.sum_fiberwise cls ℓ).symm
  refine ⟨?_, fun ⟨a, b, hab, hc⟩ => ?_⟩
  · rw [hsum, hl]; exact Finset.sum_le_sum fun c _ => (hclass c).1
  · rw [hsum, hl]
    refine Finset.sum_lt_sum (fun c _ => (hclass c).1) ⟨cls a, Finset.mem_univ _, (hclass _).2 ?_⟩
    have : ({⟨a, rfl⟩, ⟨b, hc.symm⟩} : Finset {x // cls x = cls a}).card = 2 :=
      Finset.card_pair (fun h => hab (congrArg Subtype.val h))
    have := Finset.card_le_univ ({⟨a, rfl⟩, ⟨b, hc.symm⟩} : Finset {x // cls x = cls a})
    simp only [m]; omega

end BlockPoint

end LTFixedRank
