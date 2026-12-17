import LTFixedRank.Tree.Decay.CellDecay.Crossing.Trial

/-!
# Linear algebra for the charge gap

* `gap_of_pos_neg`: a symmetric matrix that is `≥ κ` on a subspace `V₊` and `≤ -κ` on a subspace
  `V₋` with `dim V₊ + dim V₋ ≥ n` satisfies `|M a| ≥ (κ/2) |a|` (write `a = p + m` and test
  `M a` against `p - m`; no spectral theorem).
* `quad_le_chargeMat`: the charge form is the maximum of the form of `A_S - 1` over the neutral
  completions: `⟨(A_S - 1) x, x⟩ ≤ aᵀ M_S a` for every `S`-supported `x` with charges `a`
  (the stationary lift is orthogonal to the neutral part, on which `A_S - 1 ≤ 0`).
* `trialLin`, `extendLin`: the trial vectors as linear maps.
-/

open MeasureTheory Filter Topology Metric Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

namespace ChargeGap

theorem dot_self_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

/-- **Gap from a positive and a negative subspace of complementary dimensions.** -/
theorem gap_of_pos_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : Mᵀ = M) (Vp Vn : Submodule ℝ (ι → ℝ))
    (hdim : Fintype.card ι ≤ Module.finrank ℝ Vp + Module.finrank ℝ Vn) {κ : ℝ} (hκ : 0 < κ)
    (hp : ∀ a ∈ Vp, κ * (a ⬝ᵥ a) ≤ a ⬝ᵥ (M *ᵥ a))
    (hn : ∀ a ∈ Vn, a ⬝ᵥ (M *ᵥ a) ≤ -(κ * (a ⬝ᵥ a))) (a : ι → ℝ) :
    (κ / 2) ^ 2 * (a ⬝ᵥ a) ≤ (M *ᵥ a) ⬝ᵥ (M *ᵥ a) := by
  have hinf : Vp ⊓ Vn = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro b hb
    have h1 := hp b hb.1
    have h2 := hn b hb.2
    have h3 : b ⬝ᵥ b = 0 := by nlinarith [dot_self_nonneg b]
    exact dotProduct_self_eq_zero.1 h3
  have hsup : Vp ⊔ Vn = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Vp Vn
    rw [hinf, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_le (Vp ⊔ Vn)
    rw [Module.finrank_fintype_fun_eq_card] at h2 ⊢
    omega
  have ha : a ∈ Vp ⊔ Vn := hsup ▸ Submodule.mem_top
  obtain ⟨p, hpV, m, hmV, rfl⟩ := Submodule.mem_sup.1 ha
  have hpp := hp p hpV
  have hmm := hn m hmV
  have hsym : (M *ᵥ m) ⬝ᵥ p = (M *ᵥ p) ⬝ᵥ m := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM]
  set u := M *ᵥ (p + m)
  have hud : u ⬝ᵥ (p - m) = p ⬝ᵥ (M *ᵥ p) - m ⬝ᵥ (M *ᵥ m) := by
    simp only [u, mulVec_add, add_dotProduct, dotProduct_sub, hsym]
    rw [dotProduct_comm (M *ᵥ p) p, dotProduct_comm (M *ᵥ m) m]
    ring
  have h0 := dot_self_nonneg (u - (κ / 2) • (p - m))
  have e0 : (u - (κ / 2) • (p - m)) ⬝ᵥ (u - (κ / 2) • (p - m)) =
      u ⬝ᵥ u - κ * (u ⬝ᵥ (p - m)) + (κ / 2) ^ 2 * ((p - m) ⬝ᵥ (p - m)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm p u, dotProduct_comm m u, dotProduct_comm m p]
    ring
  have epar : (p - m) ⬝ᵥ (p - m) + (p + m) ⬝ᵥ (p + m) = 2 * (p ⬝ᵥ p + m ⬝ᵥ m) := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm m p]
    ring
  have hP := dot_self_nonneg p
  have hMm := dot_self_nonneg m
  rw [e0, hud] at h0
  nlinarith [dot_self_nonneg (p + m)]

/-! ### Linear trial maps -/

section Lin

variable {q : ℕ}

/-- `α ↦ Σ_{i ∈ U} α_i e_i y_i`. -/
def trialLin (U : Finset (Fin q)) (y : Fin q → L2) : (Fin q → ℝ) →ₗ[ℝ] SiteSpace q where
  toFun α := trialVec U α y
  map_add' α β := by simp [trialVec, add_smul, Finset.sum_add_distrib]
  map_smul' c α := by simp [trialVec, Finset.smul_sum, smul_smul]

theorem trialLin_apply (U : Finset (Fin q)) (y : Fin q → L2) (α : Fin q → ℝ) :
    trialLin U y α = trialVec U α y := rfl

/-- Extension by zero from `U` to all sites. -/
def extendLin {ι : Type*} [DecidableEq ι] (U : Finset ι) : (U → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun β i := if h : i ∈ U then β ⟨i, h⟩ else 0
  map_add' β β' := by ext i; by_cases h : i ∈ U <;> simp [h]
  map_smul' c β := by ext i; by_cases h : i ∈ U <;> simp [h]

theorem extendLin_apply_mem {ι : Type*} [DecidableEq ι] (U : Finset ι) (β : U → ℝ) (i : U) :
    extendLin U β i = β i := by
  simp [extendLin]

theorem extendLin_injective {ι : Type*} [DecidableEq ι] (U : Finset ι) :
    Function.Injective (extendLin U) := fun β β' h => by
  funext i
  rw [← extendLin_apply_mem U β i, ← extendLin_apply_mem U β' i, h]

/-- Extension by zero from `L` to `S ⊇ L`. -/
def extendSub {ι : Type*} [DecidableEq ι] (S L : Finset ι) : (L → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun β i := if h : (i : ι) ∈ L then β ⟨i, h⟩ else 0
  map_add' β β' := by ext i; by_cases h : (i : ι) ∈ L <;> simp [h]
  map_smul' c β := by ext i; by_cases h : (i : ι) ∈ L <;> simp [h]

theorem extendSub_apply_of_not_mem {ι : Type*} [DecidableEq ι] (S L : Finset ι) (β : L → ℝ)
    {i : S} (hi : (i : ι) ∉ L) : extendSub S L β i = 0 := by
  simp [extendSub, hi]

theorem extendSub_injective {ι : Type*} [DecidableEq ι] {S L : Finset ι} (hLS : L ⊆ S) :
    Function.Injective (extendSub S L) := fun β β' h => by
  funext i
  have := congrFun h ⟨i, hLS i.2⟩
  simpa [extendSub] using this

end Lin

/-! ### The charge form as a maximum over neutral completions -/

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

theorem quad_le_chargeMat {P : TreeNode C} {n : ℕ} {S : Finset (Fin F.q)} {t : ℝ}
    (hG : P.Good n S t) {x : SiteSpace F.q} (hx : ∀ k ∉ S, x k = 0) :
    ⟪(P.blk n S t - 1) x, x⟫_ℝ ≤
      P.chg n S x ⬝ᵥ (P.chargeMat n S t *ᵥ P.chg n S x) := by
  set a := P.chg n S x
  set Φ := P.Phi n S t a
  set z := x - Φ with hz
  have hz1 : ∀ k ∉ S, z k = 0 := fun k hk => by
    rw [hz, PiLp.sub_apply, hx k hk, hG.Phi_apply_of_not_mem a hk, sub_zero]
  have hzc : ∀ k ∈ S, ⟪P.hyp.w n k, z k⟫_ℝ = 0 := fun k hk => hG.charge_sub_Phi_chg x hk
  have hPz : P.siteNeutral n S z = z := TreeNode.siteNeutral_of_charge hz1 hzc
  have hcross : ⟪(P.blk n S t - 1) Φ, z⟫_ℝ = 0 := by
    rw [← hPz, ← TreeNode.siteNeutral_symm,
      show (P.blk n S t - 1) Φ = -((1 - P.blk n S t) Φ) by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel,
      map_neg, hG.siteNeutral_one_sub_blk_Phi, neg_zero, inner_zero_left]
  have hzz : ⟪(P.blk n S t - 1) z, z⟫_ℝ ≤ 0 := by
    have h1 := hG.inner_blk_le_of_charge hzc
    have h2 := hG.joint.le
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖z‖]
  have hB : ∀ u w : SiteSpace F.q, ⟪(P.blk n S t - 1) u, w⟫_ℝ = ⟪u, (P.blk n S t - 1) w⟫_ℝ :=
    fun u w => by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
        inner_sub_right, TreeNode.blk_symm]
  have hsym : ⟪(P.blk n S t - 1) z, Φ⟫_ℝ = ⟪(P.blk n S t - 1) Φ, z⟫_ℝ := by
    rw [hB]; exact real_inner_comm _ _
  have hxe : x = Φ + z := by rw [hz]; abel
  have hΦ : ⟪(P.blk n S t - 1) Φ, Φ⟫_ℝ = a ⬝ᵥ (P.chargeMat n S t *ᵥ a) := by
    rw [← hG.toBilin'_eq, Matrix.toBilin'_apply']
  rw [hxe, map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hcross, hΦ]
  linarith

theorem abs_mul_le_half {a b : ℝ} : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem sum_sum_abs_le {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ i, ∑ k, |a i * a k| ≤ Fintype.card ι * (a ⬝ᵥ a) := by
  calc ∑ i, ∑ k, |a i * a k| ≤ ∑ i, ∑ k, (a i ^ 2 + a k ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => abs_mul_le_half
    _ = Fintype.card ι * (a ⬝ᵥ a) := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, dotProduct, ← Finset.mul_sum, ← Finset.sum_div]
        simp_rw [sq]
        ring

/-- **The charge form on slower sites.** If the sites of `L ⊆ S` have `f_i ≥ 1/3`, mixed entries
`|c_ik| ≤ η` among themselves and normalized columns `m_ii^{-1/2} ‖X_{·i}‖ ≤ ρ`, and
`‖Π A_S Π‖ ≤ 1/2`, then `aᵀ M_S a ≤ (-1/3 + |S| η + 2 |S| ρ²) |a|²` for `a` supported on `L`. -/
theorem chargeMat_quad_le_of_slow {P : TreeNode C} {n : ℕ} {S L : Finset (Fin F.q)} {t η ρ : ℝ}
    (hη : 0 ≤ η) (a : S → ℝ) (ha : ∀ i : S, (i : Fin F.q) ∉ L → a i = 0)
    (hf : ∀ i ∈ L, 1 / 3 ≤ P.compF n i t)
    (hc : ∀ i ∈ L, ∀ k ∈ L, i ≠ k → |P.compC n i k t| ≤ η)
    (hX : ∀ i ∈ L, (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹ * ‖P.column n S i t‖ ≤ ρ)
    (hB : ‖P.jointB n S t‖ ≤ 1 / 2) :
    a ⬝ᵥ (P.chargeMat n S t *ᵥ a) ≤ (-(1 / 3) + S.card * η + 2 * S.card * ρ ^ 2) * (a ⬝ᵥ a) := by
  set sw : Fin F.q → ℝ := fun i => (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹
  set N := Ring.inverse (P.jointNeutral n S t)
  set Y : SiteSpace F.q := ∑ i : S, (a i * sw i) • P.column n S i t
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  -- splitting the form
  have hsplit : a ⬝ᵥ (P.chargeMat n S t *ᵥ a) =
      ∑ i : S, a i ^ 2 * (-P.compF n i t) + ∑ i : S, ∑ k : S, a i * a k * P.compC n i k t +
        ∑ i : S, ∑ k : S, a i * a k * P.compE n S i k t := by
    have hterm : ∀ i k : S, a i * (P.chargeMat n S t i k * a k) =
        (if i = k then a i ^ 2 * (-P.compF n i t) else 0) + a i * a k * P.compC n i k t +
          a i * a k * P.compE n S i k t := by
      intro i k
      by_cases h : i = k
      · subst h; simp [TreeNode.chargeMat, TreeNode.compC]; ring
      · simp [TreeNode.chargeMat, h]; ring
    calc a ⬝ᵥ (P.chargeMat n S t *ᵥ a) = ∑ i : S, ∑ k : S, a i * (P.chargeMat n S t i k * a k) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ i : S, ∑ k : S, ((if i = k then a i ^ 2 * (-P.compF n i t) else 0) +
          a i * a k * P.compC n i k t + a i * a k * P.compE n S i k t) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hterm i k
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- diagonal part
  have hD : ∑ i : S, a i ^ 2 * (-P.compF n i t) ≤ -(1 / 3) * (a ⬝ᵥ a) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : Fin F.q) ∈ L
    · have := hf i hi; nlinarith [sq_nonneg (a i)]
    · rw [ha i hi]; simp
  -- mixed part
  have hC : ∑ i : S, ∑ k : S, a i * a k * P.compC n i k t ≤ S.card * η * (a ⬝ᵥ a) := by
    have h1 : ∀ i k : S, a i * a k * P.compC n i k t ≤ η * |a i * a k| := fun i k => by
      by_cases hi : (i : Fin F.q) ∈ L
      · by_cases hk : (k : Fin F.q) ∈ L
        · by_cases hik : (i : Fin F.q) = k
          · have : P.compC n i k t = 0 := by simp [TreeNode.compC, hik]
            rw [this, mul_zero]; positivity
          · have h2 := hc i hi k hk hik
            calc a i * a k * P.compC n i k t ≤ |a i * a k * P.compC n i k t| := le_abs_self _
              _ = |a i * a k| * |P.compC n i k t| := abs_mul _ _
              _ ≤ |a i * a k| * η := by gcongr
              _ = η * |a i * a k| := mul_comm _ _
        · rw [ha k hk]; simp
      · rw [ha i hi]; simp
    calc _ ≤ ∑ i : S, ∑ k : S, η * |a i * a k| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k
      _ = η * ∑ i : S, ∑ k : S, |a i * a k| := by simp only [Finset.mul_sum]
      _ ≤ η * (Fintype.card S * (a ⬝ᵥ a)) := by gcongr; exact sum_sum_abs_le a
      _ = S.card * η * (a ⬝ᵥ a) := by rw [hcard]; ring
  -- the completion part `⟨Y, N⁻¹ Y⟩`
  have hE : ∑ i : S, ∑ k : S, a i * a k * P.compE n S i k t = ⟪Y, N Y⟫_ℝ := by
    simp only [Y, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, TreeNode.compE]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [sw, N]
    ring
  have hBl : ‖P.jointB n S t‖ < 1 := hB.trans_lt (by norm_num)
  have hNY : ‖N Y‖ ≤ 2 * ‖Y‖ := by
    have := norm_inverse_one_sub_apply_le hBl Y
    rw [← P.jointNeutral_eq] at this
    have h2 : 1 / 2 ≤ 1 - ‖P.jointB n S t‖ := by linarith
    nlinarith [norm_nonneg (N Y)]
  have hY : ‖Y‖ ≤ ρ * ∑ i : S, |a i| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : Fin F.q) ∈ L
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hsw0 : 0 ≤ sw i := inv_nonneg.2 (Real.sqrt_nonneg _)
      rw [abs_of_nonneg hsw0]
      have := hX i hi
      calc |a i| * sw i * ‖P.column n S i t‖ = |a i| * (sw i * ‖P.column n S i t‖) := by ring
        _ ≤ |a i| * ρ := by gcongr
        _ = ρ * |a i| := mul_comm _ _
    · rw [ha i hi]; simp
  have hY2 : ‖Y‖ ^ 2 ≤ ρ ^ 2 * (S.card * (a ⬝ᵥ a)) := by
    have h1 : ‖Y‖ ^ 2 ≤ (ρ * ∑ i : S, |a i|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
    have h2 : (∑ i : S, |a i|) ^ 2 ≤ Fintype.card S * ∑ i : S, |a i| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S)) (f := fun i => |a i|)
      simpa using this
    have h3 : ∑ i : S, |a i| ^ 2 = a ⬝ᵥ a := by
      simp only [dotProduct, sq, abs_mul_abs_self]
    rw [h3, hcard] at h2
    calc ‖Y‖ ^ 2 ≤ (ρ * ∑ i : S, |a i|) ^ 2 := h1
      _ = ρ ^ 2 * (∑ i : S, |a i|) ^ 2 := by ring
      _ ≤ ρ ^ 2 * (S.card * (a ⬝ᵥ a)) := by gcongr
  have hEle : ⟪Y, N Y⟫_ℝ ≤ 2 * S.card * ρ ^ 2 * (a ⬝ᵥ a) := by
    calc ⟪Y, N Y⟫_ℝ ≤ ‖Y‖ * ‖N Y‖ := real_inner_le_norm _ _
      _ ≤ ‖Y‖ * (2 * ‖Y‖) := by gcongr
      _ = 2 * ‖Y‖ ^ 2 := by ring
      _ ≤ 2 * (ρ ^ 2 * (S.card * (a ⬝ᵥ a))) := by gcongr
      _ = 2 * S.card * ρ ^ 2 * (a ⬝ᵥ a) := by ring
  rw [hsplit, hE]
  nlinarith

end ChargeGap

end LTFixedRank
