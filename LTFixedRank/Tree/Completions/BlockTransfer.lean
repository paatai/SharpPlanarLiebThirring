import LTFixedRank.Tree.Split.Node
import LTFixedRank.Spectral.EigK
import LTFixedRank.Spectral.Resolvent.Extensions.Compose

/-!
# Block operators of cells with disjoint supports

For cells `Y_i ≥ 0` with pairwise disjoint supports `S_i = {Y_i ≠ 0}` and a kernel `Γ`, the
blocks `A_{ik} = √Y_i Γ √Y_k` and the operator `B = √Y Γ √Y` of `Y = Σ Y_i` have the same
positive max–min values: the contractions `Φ₁ y = (𝟙_{S_i} y)_i` and `Φ₂ x = Σ_i 𝟙_{S_i} x_i`
intertwine the quadratic forms (`eig_blockOp_eq`).
-/

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace BlockTransfer

variable {q : ℕ} (Y : Fin q → Plane → ℝ) (Γ : Plane → Plane → ℝ)

/-- The block kernels `√Y_i(x) Γ(x, z) √Y_k(z)`. -/
def blkKer (i k : Fin q) : Plane → Plane → ℝ := fun x z => Real.sqrt (Y i x) * Γ x z * Real.sqrt (Y k z)

/-- The kernel of the sum `√Y(x) Γ(x, z) √Y(z)`, `Y = Σ Y_i`. -/
def sumKer : Plane → Plane → ℝ :=
  fun x z => Real.sqrt (∑ i, Y i x) * Γ x z * Real.sqrt (∑ i, Y i z)

/-- The indicator of the support of `Y_i`. -/
def ind (i : Fin q) : Plane → ℝ := {x | Y i x ≠ 0}.indicator 1

variable {Y Γ}
variable (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i x, 0 ≤ Y i x)
  (hdisj : ∀ x i k, i ≠ k → Y i x = 0 ∨ Y k x = 0)

include hYm in
theorem ind_measurable (i : Fin q) : Measurable (ind Y i) :=
  measurable_one.indicator ((hYm i) (measurableSet_singleton 0)).compl

theorem abs_ind_le (i : Fin q) (x : Plane) : |ind Y i x| ≤ 1 := by
  simp only [ind, Set.indicator]
  split_ifs <;> simp

/-- Multiplication by `𝟙_{S_i}`. -/
def M (i : Fin q) : L2 →L[ℝ] L2 := mulL2 (ind Y i) (ind_measurable hYm i) (abs_ind_le i)

include hdisj in
theorem sqrt_mul_ind (i l : Fin q) (x : Plane) :
    Real.sqrt (Y i x) * ind Y l x = if l = i then Real.sqrt (Y i x) else 0 := by
  by_cases hY : Y i x = 0
  · simp [hY]
  · split_ifs with h
    · subst h; simp [ind, hY]
    · rcases hdisj x l i h with h' | h'
      · simp [ind, h']
      · exact absurd h' hY

include hdisj in
theorem sqrt_sum (x : Plane) : Real.sqrt (∑ i, Y i x) = ∑ i, Real.sqrt (Y i x) := by
  by_cases h : ∃ i, Y i x ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    have hz : ∀ k, k ≠ i₀ → Y k x = 0 := fun k hk =>
      (hdisj x k i₀ hk).resolve_right hi₀
    rw [Finset.sum_eq_single i₀ (fun k _ hk => hz k hk) (by simp),
      Finset.sum_eq_single i₀ (fun k _ hk => by rw [hz k hk, Real.sqrt_zero]) (by simp)]
  · push Not at h
    simp [h]

include hdisj in
theorem ind_mul_ind (m i : Fin q) (x : Plane) :
    ind Y m x * ind Y i x = if m = i then ind Y i x else 0 := by
  split_ifs with h
  · subst h; simp only [ind, Set.indicator]; split_ifs <;> simp
  · rcases hdisj x m i h with h' | h'
    · simp [ind, h']
    · simp [ind, h']

theorem coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ i ∈ s, f i : L2) : Plane → ℝ) =ᵐ[volume] fun x => ∑ i ∈ s, (f i : Plane → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

theorem M_symm (i : Fin q) (f g : L2) : ⟪M hYm i f, g⟫_ℝ = ⟪f, M hYm i g⟫_ℝ := by
  rw [M, inner_mulL2]
  conv_rhs => rw [real_inner_comm, inner_mulL2]
  congr 1; funext x; ring

include hdisj in
theorem M_comp_M (m i : Fin q) (f : L2) :
    M hYm m (M hYm i f) = if m = i then M hYm i f else 0 := by
  have hMM : (M hYm m (M hYm i f) : Plane → ℝ) =ᵐ[volume]
      fun x => (if m = i then ind Y i x else 0) * f x := by
    filter_upwards [coeFn_mulL2 (ind_measurable hYm m) (abs_ind_le m) (M hYm i f),
      coeFn_mulL2 (ind_measurable hYm i) (abs_ind_le i) f] with x h1 h2
    simp only [M] at h1 ⊢
    rw [h1, h2, ← mul_assoc, ind_mul_ind hdisj]
  split_ifs with h
  · apply Lp.ext
    filter_upwards [hMM, coeFn_mulL2 (ind_measurable hYm i) (abs_ind_le i) f] with x h1 h2
    rw [h1, if_pos h]; simp only [M] at h2 ⊢; rw [h2]
  · apply Lp.ext
    filter_upwards [hMM, Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x h1 h0
    rw [h1, if_neg h, h0]; simp

variable (hbk : ∀ i k, IsBoundedKernel volume (blkKer Y Γ i k))

include hdisj hbk in
theorem A_comp_M (i k l : Fin q) (f : L2) :
    kernelOp volume (blkKer Y Γ i k) (M hYm l f) =
      if l = k then kernelOp volume (blkKer Y Γ i k) f else 0 := by
  apply Lp.ext
  filter_upwards [kernelOp_ae_eq (hbk i k) (M hYm l f), kernelOp_ae_eq (hbk i k) f,
    Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x h1 h2 h0
  rw [h1]
  have hM := coeFn_mulL2 (ind_measurable hYm l) (abs_ind_le l) f
  have e : kernelApply volume (blkKer Y Γ i k) (M hYm l f) x =
      ∫ z, Real.sqrt (Y i x) * Γ x z * (Real.sqrt (Y k z) * ind Y l z) * f z := by
    simp only [kernelApply, M]
    refine integral_congr_ae ?_
    filter_upwards [hM] with z hz
    rw [hz]; simp only [blkKer]; ring
  rw [e]
  simp_rw [sqrt_mul_ind hdisj k l]
  split_ifs with h
  · rw [h2]; simp only [kernelApply, blkKer]
  · rw [h0]; simp

include hdisj hbk in
theorem M_comp_A (m i k : Fin q) (f : L2) :
    M hYm m (kernelOp volume (blkKer Y Γ i k) f) =
      if m = i then kernelOp volume (blkKer Y Γ i k) f else 0 := by
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (ind_measurable hYm m) (abs_ind_le m)
      (kernelOp volume (blkKer Y Γ i k) f), kernelOp_ae_eq (hbk i k) f,
    Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x h1 h2 h0
  simp only [M] at h1 ⊢
  rw [h1, h2]
  have e : ind Y m x * kernelApply volume (blkKer Y Γ i k) f x =
      ∫ z, (Real.sqrt (Y i x) * ind Y m x) * Γ x z * Real.sqrt (Y k z) * f z := by
    simp only [kernelApply, blkKer, ← integral_const_mul]
    congr 1; funext z; ring
  rw [e, sqrt_mul_ind hdisj i m]
  split_ifs with h
  · rw [h2]; rfl
  · rw [h0]; simp

include hdisj hbk in
theorem sumKer_eq :
    kernelOp volume (sumKer Y Γ) = ∑ i, ∑ k, kernelOp volume (blkKer Y Γ i k) := by
  refine kernelOp_eq_of_ae_eq _ fun f => ?_
  have hint : ∀ i k, ∀ᵐ x ∂volume, Integrable (fun z => blkKer Y Γ i k x z * f z) volume :=
    fun i k => by
      obtain ⟨C, hC⟩ := (hbk i k).exists_bound
      exact ae_integrable_kernel (hbk i k).aestronglyMeasurable hC (Lp.memLp f)
  have hint' : ∀ᵐ x ∂volume, ∀ i k, Integrable (fun z => blkKer Y Γ i k x z * f z) volume :=
    eventually_all.2 fun i => eventually_all.2 fun k => hint i k
  have hsum := coeFn_finset_sum Finset.univ fun i =>
    ∑ k, kernelOp volume (blkKer Y Γ i k) f
  have hsum' : ∀ i, ((∑ k, kernelOp volume (blkKer Y Γ i k) f : L2) : Plane → ℝ) =ᵐ[volume]
      fun x => ∑ k, (kernelOp volume (blkKer Y Γ i k) f : Plane → ℝ) x := fun i =>
    coeFn_finset_sum Finset.univ _
  have hall := eventually_all.2 hsum'
  have hker : ∀ᵐ x ∂volume, ∀ i k, (kernelOp volume (blkKer Y Γ i k) f : Plane → ℝ) x =
      kernelApply volume (blkKer Y Γ i k) f x :=
    eventually_all.2 fun i => eventually_all.2 fun k => kernelOp_ae_eq (hbk i k) f
  have happ : ((∑ i, ∑ k, kernelOp volume (blkKer Y Γ i k)) f : Plane → ℝ) =
      ((∑ i, ∑ k, kernelOp volume (blkKer Y Γ i k) f : L2) : Plane → ℝ) := by
    simp only [ContinuousLinearMap.sum_apply]
  rw [happ]
  filter_upwards [hsum, hall, hker, hint'] with x h1 h2 h3 h4
  rw [h1]
  simp only [h2, h3, kernelApply]
  have e1 : ∀ i, ∑ k, ∫ z, blkKer Y Γ i k x z * f z = ∫ z, ∑ k, blkKer Y Γ i k x z * f z :=
    fun i => (integral_finsetSum Finset.univ fun k _ => h4 i k).symm
  rw [Finset.sum_congr rfl fun i _ => e1 i,
    ← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun k _ => h4 i k]
  congr 1; funext z
  have e2 : sumKer Y Γ x z * f z =
      (∑ i, Real.sqrt (Y i x)) * (∑ k, Real.sqrt (Y k z)) * (Γ x z * f z) := by
    simp only [sumKer, sqrt_sum hdisj]; ring
  rw [e2, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blkKer]; ring

/-! ### The two contractions -/

/-- `Φ₁ y = (𝟙_{S_i} y)_i`. -/
def Φ₁ : L2 →L[ℝ] SiteSpace q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => M hYm i

/-- `Φ₂ x = Σ_i 𝟙_{S_i} x_i`. -/
def Φ₂ : SiteSpace q →L[ℝ] L2 := ∑ i, M hYm i ∘L PiLp.proj 2 (fun _ : Fin q => L2) i

theorem Φ₁_apply (y : L2) (i : Fin q) : Φ₁ hYm y i = M hYm i y := rfl

theorem Φ₂_apply (x : SiteSpace q) : Φ₂ hYm x = ∑ i, M hYm i (x i) := by
  simp [Φ₂]

theorem blockOp_univ_apply' (A : Fin q → Fin q → L2 →L[ℝ] L2) (ψ : SiteSpace q) (i : Fin q) :
    blockOp A Finset.univ ψ i = ∑ k, A i k (ψ k) := by
  simp [blockOp, Pi.single_apply]

theorem inner_M_self_le (i : Fin q) (v : L2) : ⟪M hYm i v, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  have h1 := real_inner_le_norm (M hYm i v) v
  have h2 : ‖M hYm i v‖ ≤ ‖v‖ := by
    have := (M hYm i).le_opNorm v
    have hn : ‖M hYm i‖ ≤ 1 := norm_mulL2_le _ _ zero_le_one
    nlinarith [norm_nonneg v, norm_nonneg (M hYm i v)]
  nlinarith [norm_nonneg v]

include hdisj in
/-- The sum of the indicator multiplications is multiplication by `Σ 𝟙_{S_i} ≤ 1`. -/
theorem norm_sum_M_apply_le (v : L2) : ‖∑ i, M hYm i v‖ ≤ ‖v‖ := by
  have hmeas : Measurable fun x => ∑ i, ind Y i x :=
    Finset.measurable_sum _ fun i _ => ind_measurable hYm i
  have hb : ∀ x, |∑ i, ind Y i x| ≤ 1 := by
    intro x
    by_cases h : ∃ i, Y i x ≠ 0
    · obtain ⟨i₀, hi₀⟩ := h
      rw [Finset.sum_eq_single i₀ (fun k _ hk => by
        simp [ind, (hdisj x k i₀ hk).resolve_right hi₀]) (by simp)]
      exact abs_ind_le i₀ x
    · push Not at h
      simp [ind, h]
  have he : ∑ i, M hYm i v = mulL2 _ hmeas hb v := by
    apply Lp.ext
    filter_upwards [coeFn_finset_sum Finset.univ fun i => M hYm i v,
      coeFn_mulL2 hmeas hb v,
      eventually_all.2 fun i => coeFn_mulL2 (ind_measurable hYm i) (abs_ind_le i) v]
      with x h1 h2 h3
    rw [h1, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => h3 i
  rw [he]
  have := (mulL2 _ hmeas hb).le_opNorm v
  have hn := norm_mulL2_le hmeas hb zero_le_one
  nlinarith [norm_nonneg v]

include hdisj in
theorem norm_Φ₁_le (y : L2) : ‖Φ₁ hYm y‖ ≤ ‖y‖ := by
  have h : ‖Φ₁ hYm y‖ ^ 2 = ⟪∑ i, M hYm i y, y⟫_ℝ := by
    rw [PiLp.norm_sq_eq_of_L2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Φ₁_apply, ← real_inner_self_eq_norm_sq, M_symm, M_comp_M hYm hdisj, if_pos rfl,
      real_inner_comm]
  have h2 := real_inner_le_norm (∑ i, M hYm i y) y
  have h3 := norm_sum_M_apply_le hYm hdisj y
  have : ‖Φ₁ hYm y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [h]; nlinarith [norm_nonneg y, norm_nonneg (∑ i, M hYm i y)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

include hdisj in
theorem norm_Φ₂_le (x : SiteSpace q) : ‖Φ₂ hYm x‖ ≤ ‖x‖ := by
  have h : ‖Φ₂ hYm x‖ ^ 2 = ∑ i, ⟪M hYm i (x i), x i⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Φ₂_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun m _ hm => by
      rw [← M_symm hYm m, M_comp_M hYm hdisj, if_neg hm, inner_zero_left]) (by simp),
      M_symm, M_comp_M hYm hdisj, if_pos rfl, real_inner_comm]
  have h2 : ∑ i, ⟪M hYm i (x i), x i⟫_ℝ ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => inner_M_self_le hYm i (x i)
  have : ‖Φ₂ hYm x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

/-! ### The quadratic forms -/

include hdisj hbk in
theorem form_Φ₁ (y : L2) :
    ⟪blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ (Φ₁ hYm y), Φ₁ hYm y⟫_ℝ =
      ⟪kernelOp volume (sumKer Y Γ) y, y⟫_ℝ := by
  rw [sumKer_eq hdisj hbk, PiLp.inner_apply]
  simp only [ContinuousLinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockOp_univ_apply', sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Φ₁_apply, Φ₁_apply, A_comp_M hYm hdisj hbk, if_pos rfl, real_inner_comm, M_symm,
    M_comp_A hYm hdisj hbk, if_pos rfl, real_inner_comm]

include hdisj hbk in
theorem form_Φ₂ (x : SiteSpace q) :
    ⟪kernelOp volume (sumKer Y Γ) (Φ₂ hYm x), Φ₂ hYm x⟫_ℝ =
      ⟪blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ x, x⟫_ℝ := by
  rw [sumKer_eq hdisj hbk, PiLp.inner_apply]
  simp only [ContinuousLinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockOp_univ_apply', sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Φ₂_apply, map_sum, Finset.sum_eq_single k (fun l _ hl => by
      rw [A_comp_M hYm hdisj hbk, if_neg hl]) (by simp),
    A_comp_M hYm hdisj hbk, if_pos rfl, inner_sum, Finset.sum_eq_single i (fun m _ hm => by
      rw [← M_symm, M_comp_A hYm hdisj hbk, if_neg hm, inner_zero_left]) (by simp),
    ← M_symm, M_comp_A hYm hdisj hbk, if_pos rfl]

include hYm hdisj hbk in
/-- **Block transfer.** The block operator of cells with disjoint supports and the
Birman–Schwinger operator of their sum have the same positive max–min values. -/
theorem eig_blockOp_eq {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < eig (kernelOp volume (sumKer Y Γ)) k ∨
      0 < eig (blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ) k) :
    eig (blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ) k =
      eig (kernelOp volume (sumKer Y Γ)) k := by
  have h1 : 0 < eig (kernelOp volume (sumKer Y Γ)) k →
      eig (kernelOp volume (sumKer Y Γ)) k ≤
        eig (blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ) k :=
    eig_le_of_transfer _ _ (Φ₁ hYm) (norm_Φ₁_le hYm hdisj) (form_Φ₁ hYm hdisj hbk) hk
  have h2 : 0 < eig (blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ) k →
      eig (blockOp (fun i k => kernelOp volume (blkKer Y Γ i k)) Finset.univ) k ≤
        eig (kernelOp volume (sumKer Y Γ)) k :=
    eig_le_of_transfer _ _ (Φ₂ hYm) (norm_Φ₂_le hYm hdisj) (form_Φ₂ hYm hdisj hbk) hk
  rcases hpos with h | h
  · have := h1 h; exact le_antisymm (h2 (h.trans_le this)) this
  · have := h2 h; exact le_antisymm this (h1 (h.trans_le this))

end BlockTransfer

end LTFixedRank
