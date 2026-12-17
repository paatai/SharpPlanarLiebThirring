import LTFixedRank.Spectral.BirmanSchwinger

/-!
# Eigenfunctions from the variational definition (interfaces)

The Challenge `kSq V j` is a min–max value. For admissible `V` the values `k_j² > 0` are
eigenvalues `-k_j²` of `-Δ - V`, with `L²`-orthonormal eigenfunctions in `H¹` satisfying the weak
eigenvalue equation (`minmax_attained`), and the max–min over a span of eigenfunctions is
attained (`kSq_ge_of_span`, Rayleigh–Ritz in the other direction is the definition of `kSq`).
Proofs owned by milestone I07.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- `e` is a weak eigenfunction of `-Δ - V` with eigenvalue `-κ²`. -/
def IsEigenfunction (V : Plane → ℝ) (κ : ℝ) (e : H1) : Prop :=
  ∀ v : H1, ⟪grad e, grad v⟫_ℝ - formV V e v = -(κ ^ 2) * ⟪toL2 e, toL2 v⟫_ℝ

variable {γ : ℝ} {V : Plane → ℝ}

/-- The bilinear form `⟪∇f, ∇g⟫ - ∫ V f g` of `-Δ - V`. -/
def eigForm (V : Plane → ℝ) (f g : H1) : ℝ := ⟪grad f, grad g⟫_ℝ - formV V f g

theorem eigForm_comm (f g : H1) : eigForm V f g = eigForm V g f := by
  rw [eigForm, eigForm, real_inner_comm, formV_comm]

theorem eigForm_self (f : H1) : eigForm V f f = energyH1 V f := by
  rw [eigForm, energyH1, real_inner_self_eq_norm_sq]

theorem eigForm_sum_left {ι : Type*} (s : Finset ι) (a : ι → ℝ) (e : ι → H1) (g : H1) :
    eigForm V (∑ i ∈ s, a i • e i) g = ∑ i ∈ s, a i * eigForm V (e i) g := by
  simp only [eigForm, map_sum, map_smul, sum_inner, real_inner_smul_left,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

theorem IsEigenfunction.eigForm {κ : ℝ} {e : H1} (he : IsEigenfunction V κ e) (v : H1) :
    eigForm V e v = -(κ ^ 2) * ⟪toL2 e, toL2 v⟫_ℝ := he v

/-- Eigenfunctions of different eigenvalues are `L²`-orthogonal. -/
theorem IsEigenfunction.inner_eq_zero {κ κ' : ℝ} {e e' : H1} (he : IsEigenfunction V κ e)
    (he' : IsEigenfunction V κ' e') (hκ : κ ^ 2 ≠ κ' ^ 2) : ⟪toL2 e, toL2 e'⟫_ℝ = 0 := by
  have h1 := he.eigForm e'
  have h2 := he'.eigForm e
  rw [eigForm_comm, h1, real_inner_comm (toL2 e) (toL2 e')] at h2
  have : (κ' ^ 2 - κ ^ 2) * ⟪toL2 e, toL2 e'⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hκ.symm)

/-- The eigenfunctions of `-Δ - V` with eigenvalue `-κ²`, as a subspace. -/
def eigenspace (V : Plane → ℝ) (κ : ℝ) : Submodule ℝ H1 where
  carrier := {e | IsEigenfunction V κ e}
  add_mem' {a b} ha hb v := by
    have := eigForm_sum_left (V := V) Finset.univ ![1, 1] ![a, b] v
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      one_mul] at this
    rw [show ⟪grad (a + b), grad v⟫_ℝ - formV V (a + b) v = eigForm V (a + b) v from rfl, this,
      ha.eigForm, hb.eigForm, map_add, inner_add_left]
    ring
  zero_mem' v := by simp
  smul_mem' c a ha v := by
    have := eigForm_sum_left (V := V) Finset.univ ![c] ![a] v
    simp only [Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_zero,
      Finset.sum_singleton] at this
    rw [show ⟪grad (c • a), grad v⟫_ℝ - formV V (c • a) v = eigForm V (c • a) v from rfl, this,
      ha.eigForm, map_smul, real_inner_smul_left]
    ring

theorem mem_eigenspace {κ : ℝ} {e : H1} : e ∈ eigenspace V κ ↔ IsEigenfunction V κ e := Iff.rfl

/-- At `u = κ ≠ 0`, the fixed points of `bsAdd V κ` are the eigenfunctions with eigenvalue
`-κ²`. -/
theorem isEigenfunction_of_bsAdd {κ : ℝ} (hκ : κ ≠ 0) {x : H1u κ} (hx : bsAdd V κ x = x) :
    IsEigenfunction V κ (toH1 κ x) := by
  intro v
  have h := bsAdd_spec (Y := V) (u := κ) x ((toH1 κ).symm v)
  rw [hx, inner_H1u hκ, ContinuousLinearEquiv.apply_symm_apply, innerU_apply] at h
  linarith


/-- The first `n` min–max values, when positive, are eigenvalues with `L²`-orthonormal
eigenfunctions. -/
theorem minmax_attained (hγ : 0 < γ) (hV : Admissible γ V) {n : ℕ} (hn : 0 < kSq V n) :
    ∃ e : Fin n → H1, Orthonormal ℝ (fun i => toL2 (e i)) ∧
      ∀ i : Fin n, IsEigenfunction V (kSq V ((i : ℕ) + 1)).toReal.sqrt (e i) := by
  set κ : ℕ → ℝ := fun j => (kSq V j).toReal.sqrt with hκdef
  have hanti : Antitone (kSq V) := antitone_nat_of_succ_le (kSq_succ_le V)
  have hκsq : ∀ j, 1 ≤ j → κ j ^ 2 = (kSq V j).toReal := fun j _ =>
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hofκ : ∀ j, 1 ≤ j → ENNReal.ofReal (κ j ^ 2) = kSq V j := fun j hj => by
    rw [hκsq j hj, ENNReal.ofReal_toReal (kSq_ne_top hγ hV hj)]
  have hκpos : ∀ j, 1 ≤ j → j ≤ n → 0 < κ j := fun j hj hjn => by
    refine Real.sqrt_pos.2 (ENNReal.toReal_pos ?_ (kSq_ne_top hγ hV hj))
    exact (lt_of_lt_of_le hn (hanti hjn)).ne'
  suffices claim : ∀ m ≤ n, ∃ e : ℕ → H1,
      (∀ i < m, ∀ j < m, ⟪toL2 (e i), toL2 (e j)⟫_ℝ = if i = j then 1 else 0) ∧
      ∀ i < m, IsEigenfunction V (κ (i + 1)) (e i) by
    obtain ⟨e, horth, heig⟩ := claim n le_rfl
    refine ⟨fun i => e i, ?_, fun i => heig i i.2⟩
    rw [orthonormal_iff_ite]
    intro i j
    rw [horth i i.2 j j.2]
    simp [Fin.ext_iff]
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, horth, heig⟩ := ih (by omega)
    set u := κ (m + 1) with hu_def
    have hu : 0 < u := hκpos (m + 1) (by omega) hm
    have hD := hV.bsData
    have hT := bsAdd_isPositive (u := u) (hV.sqrtMulOK hγ)
    have hc := bsAdd_isCompact hγ hD hu
    have heigeq := eig_bsMul_eq_eig_bsAdd hγ hD hu
    -- the levels above `u²`
    let P : ℕ → Prop := fun i => ENNReal.ofReal (u ^ 2) < kSq V (i + 1)
    have h1 : 1 ≤ eig (bsAdd V u) (m + 1) := by
      rw [← heigeq]
      exact (bs_count hγ hV hu (by omega)).1 (by rw [hofκ (m + 1) (by omega)])
    obtain ⟨f, hfo, hfe, -⟩ :=
      exists_orthonormal_eigenvectors_of_pos hT hc (n := m + 1) (by linarith)
    have hfix : ∀ i : Fin (m + 1), ¬ P i → bsAdd V u (f i) = f i := by
      intro i hPi
      have hle : eig (bsAdd V u) (i + 1) ≤ 1 := by
        rw [← heigeq]
        exact not_lt.1 fun h => hPi ((bs_count_lt hγ hV hu (by omega)).2 h)
      have hge : 1 ≤ eig (bsAdd V u) (i + 1) :=
        h1.trans (eig_antitone hT (by omega) (by omega))
      rw [hfe i, le_antisymm hle hge, one_smul]
    classical
    set S := (Finset.range m).filter fun i => ¬ P i
    set A := (Finset.range (m + 1)).filter fun i => ¬ P i
    have hPm : ¬ P m := by
      simp only [P, hu_def, hofκ (m + 1) (by omega), lt_irrefl, not_false_eq_true]
    have hA : A = insert m S := by
      simp only [A, S, Finset.range_add_one, Finset.filter_insert, hPm, not_false_eq_true,
        ite_true]
    have hAcard : A.card = S.card + 1 := by
      rw [hA, Finset.card_insert_of_notMem (by simp [S])]
    -- the eigenvalue-one eigenvectors, as eigenfunctions in `H¹`
    let w : A → H1 := fun i => toH1 u (f ⟨i, by
      have := (Finset.mem_filter.1 i.2).1; simpa using this⟩)
    have hw_eig : ∀ i : A, w i ∈ eigenspace V u := fun i => by
      apply isEigenfunction_of_bsAdd hu.ne'
      exact hfix _ (Finset.mem_filter.1 i.2).2
    have hw_li : LinearIndependent ℝ w := by
      have hinj : Function.Injective fun i : A => (⟨i, by
          have := (Finset.mem_filter.1 i.2).1; simpa using this⟩ : Fin (m + 1)) := by
        intro i j hij
        exact Subtype.ext (by simpa using congrArg Fin.val hij)
      have := (hfo.comp _ hinj).linearIndependent
      exact this.map' ((toH1 u).toLinearEquiv : H1u u →ₗ[ℝ] H1)
        (LinearEquiv.ker _)
    set U := Submodule.span ℝ (Set.range w)
    have hUn : Module.finrank ℝ U = A.card := by
      rw [finrank_span_eq_card hw_li, Fintype.card_coe]
    have hUE : U ≤ eigenspace V u := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hw_eig i)
    -- orthogonality to the previous eigenfunctions at the same level
    let g : H1 →ₗ[ℝ] (S → ℝ) :=
      LinearMap.pi fun i : S => ((innerSL ℝ (toL2 (e i))).comp (toL2 : H1 →L[ℝ] L2)).toLinearMap
    obtain ⟨U', hU'U, hU'0, hU'n⟩ := exists_le_ker hUn g
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hAcard, Nat.add_sub_cancel_left]
      at hU'n
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_finrank hU'n le_rfl
    have hxE : IsEigenfunction V u x := hUE (hU'U hx)
    have hxorth : ∀ i < m, ⟪toL2 (e i), toL2 x⟫_ℝ = 0 := by
      intro i hi
      by_cases hPi : P i
      · refine (heig i hi).inner_eq_zero hxE fun h => ?_
        have : kSq V (i + 1) = kSq V (m + 1) := by
          rw [← hofκ (i + 1) (by omega), ← hofκ (m + 1) (by omega), h]
        simp only [P, hu_def, hofκ (m + 1) (by omega), this, lt_irrefl] at hPi
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hPi⟩
        have := congrFun (hU'0 x hx) ⟨i, hiS⟩
        simpa [g] using this
    -- normalize
    have hxn : 0 < ‖toL2 x‖ ^ 2 := toL2_norm_sq_pos hx0
    have hxn' : ‖toL2 x‖ ≠ 0 := fun h => by rw [h] at hxn; simp at hxn
    set y := ‖toL2 x‖⁻¹ • x
    have hyE : IsEigenfunction V u y := (eigenspace V u).smul_mem _ hxE
    have hyorth : ∀ i < m, ⟪toL2 (e i), toL2 y⟫_ℝ = 0 := fun i hi => by
      rw [map_smul, real_inner_smul_right, hxorth i hi, mul_zero]
    have hyy : ⟪toL2 y, toL2 y⟫_ℝ = 1 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    refine ⟨fun i => if i < m then e i else y, fun i hi j hj => ?_, fun i hi => ?_⟩
    · by_cases him : i < m <;> by_cases hjm : j < m <;> simp only [him, hjm, ↓reduceIte]
      · exact horth i him j hjm
      · rw [hyorth i him, ite_eq_right (by omega)]
      · rw [real_inner_comm, hyorth j hjm, ite_eq_right (by omega)]
      · rw [hyy, ite_eq_left (by omega)]
    · by_cases him : i < m
      · simp only [him, ↓reduceIte]; exact heig i him
      · obtain rfl : i = m := by omega
        simp only [lt_irrefl, ↓reduceIte]; exact hyE

/-- Eigenfunctions of an eigenvalue `-κ²` with `κ > 0` are counted by the min–max values:
`m` orthonormal eigenfunctions at levels `≤ -κ²` give `k_m² ≥ κ²`. -/
theorem kSq_ge_of_eigenfunctions (hγ : 0 < γ) (hV : Admissible γ V) {m : ℕ} (e : Fin m → H1)
    (κ : Fin m → ℝ) (he : Orthonormal ℝ fun i => toL2 (e i)) (hκ : ∀ i, IsEigenfunction V (κ i) (e i))
    {c : ℝ} (hc : ∀ i, c ≤ κ i ^ 2) : ENNReal.ofReal c ≤ kSq V m := by
  rw [kSq_eq_H1 hγ hV]
  have hli : LinearIndependent ℝ e :=
    LinearIndependent.of_comp (toL2 : H1 →L[ℝ] L2).toLinearMap he.linearIndependent
  have hF : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine le_kSqH1_of _ hF fun f hf h0 => ENNReal.ofReal_le_ofReal ?_
  have hm := toL2_norm_sq_pos h0
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  have hL2 : toL2 (∑ i, a i • e i) = ∑ i, a i • toL2 (e i) := by simp [map_sum, map_smul]
  have hcoef : ∀ i, ⟪toL2 (e i), toL2 (∑ j, a j • e j)⟫_ℝ = a i := fun i => by
    rw [hL2]; exact he.inner_right_fintype a i
  have hE : energyH1 V (∑ i, a i • e i) = ∑ i, a i * (-(κ i ^ 2) * a i) := by
    rw [← eigForm_self, eigForm_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [(hκ i).eigForm, hcoef]
  have hN : ‖toL2 (∑ i, a i • e i)‖ ^ 2 = ∑ i, a i * a i := by
    rw [← real_inner_self_eq_norm_sq, hL2, he.inner_sum]
    simp
  rw [← neg_div, le_div_iff₀ hm, hE, hN, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [hc i, mul_self_nonneg (a i)]

end LTFixedRank
