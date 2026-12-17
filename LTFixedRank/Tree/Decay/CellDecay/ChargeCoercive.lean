import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Completions.Columns

/-!
# Coercivity of `1 - A_S` from a gap of the charge matrix

Paper, Section 6.6 (the complementary inverse, step C1 of `internal/complement-coercive-plan.md`).
At a good point `t` of a restriction `S` of a tree node, suppose the neutral parts are small
(`‖Q_l A_lk(t)‖ ≤ ε ≤ 1/2`, `‖Π A_S Π‖ ≤ 1/2`), the charge weights are bounded below
(`m_ii^{1/2} ≥ s₀`), and the charge matrix has a gap `κ |a| ≤ |M_S(t) a|`. Then
`c ‖y‖ ≤ ‖(1 - A_S(t)) y‖` for `S`-supported `y`, with
`c⁻¹ = 2 q² (1 + q)² / (s₀² κ) + 2` (`coercive_of_charge_gap`).

Proof: split `y = Φ(a) + z` with `a = chg y` and `z` charge-free. The charge part of
`(1 - A_S) Φ a` is `-m^{1/2} M_S a` and its neutral part vanishes; the form of `1 - A_S` on `z` is
`≥ ‖z‖²/2`; the cross terms `⟨w_k, A_kl z_l⟩ = ⟨Q_l A_lk w_k, z_l⟩` are `≤ ε ‖z_l‖`. Hence
`‖z‖ ≤ 2E`, `|M_S a| ≤ q(1+q)E/s₀` with `E = ‖(1 - A_S) y‖`, and the lifts have norm
`≤ (2 + 2q)/s₀`.
-/

open MeasureTheory Filter Topology Metric Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable {P : TreeNode C} {n : ℕ} {S : Finset (Fin F.q)} {t : ℝ}

theorem jointNeutral_eq' :
    P.jointNeutral n S t = 1 - P.siteNeutral n S * P.blk n S t * P.siteNeutral n S := by
  change P.siteNeutral n S * (1 - P.blk n S t) * P.siteNeutral n S + (1 - P.siteNeutral n S) = _
  rw [mul_sub, mul_one, sub_mul, siteNeutral_mul_self]; abel

theorem blk_apply_of_mem (x : SiteSpace F.q) {k : Fin F.q} (hk : k ∈ S) :
    P.blk n S t x k = ∑ l ∈ S, P.hyp.A n k l t (x l) := by
  rw [blk, blockOp_apply, if_pos hk]

/-- `|⟨w_k, A_kl z_l⟩| ≤ ε ‖z_l‖` for charge-free `z_l`. -/
theorem abs_inner_w_A_le {ε : ℝ} {k l : Fin F.q}
    (hQ : ‖neutralProj (P.hyp.w n l) ∘L P.hyp.A n l k t‖ ≤ ε) {z : L2}
    (hz : ⟪P.hyp.w n l, z⟫_ℝ = 0) :
    |⟪P.hyp.w n k, P.hyp.A n k l t z⟫_ℝ| ≤ ε * ‖z‖ := by
  have hzQ : neutralProj (P.hyp.w n l) z = z := by
    rw [neutralProj_apply, hz, zero_smul, sub_zero]
  have e : ⟪P.hyp.w n k, P.hyp.A n k l t z⟫_ℝ =
      ⟪z, neutralProj (P.hyp.w n l) (P.hyp.A n l k t (P.hyp.w n k))⟫_ℝ := by
    rw [real_inner_comm, P.hyp.symm, ← neutralProj_symm, hzQ]
  have : ‖(neutralProj (P.hyp.w n l) ∘L P.hyp.A n l k t) (P.hyp.w n k)‖ ≤ ε := by
    refine ((neutralProj (P.hyp.w n l) ∘L P.hyp.A n l k t).le_opNorm _).trans ?_
    rw [P.hyp.norm_w n k, mul_one]; exact hQ
  rw [e]
  calc |⟪z, neutralProj (P.hyp.w n l) (P.hyp.A n l k t (P.hyp.w n k))⟫_ℝ|
      ≤ ‖z‖ * ‖neutralProj (P.hyp.w n l) (P.hyp.A n l k t (P.hyp.w n k))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * ε := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ε * ‖z‖ := mul_comm _ _

end TreeNode

lemma abs_le_sqrt_dotProduct {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    |a i| ≤ Real.sqrt (a ⬝ᵥ a) := by
  rw [← Real.sqrt_mul_self_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => a k * a k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma sqrt_dotProduct_le_sum_abs {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Real.sqrt (a ⬝ᵥ a) ≤ ∑ i, |a i| := by
  have h0 : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.sqrt_le_left h0]
  calc a ⬝ᵥ a = ∑ i, |a i| ^ 2 := by
        rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
    _ ≤ (∑ i, |a i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

namespace TreeNode

variable {P : TreeNode C} {n : ℕ} {S : Finset (Fin F.q)} {t : ℝ}

/-- **Coercivity of `1 - A_S` from a charge-matrix gap.** -/
theorem coercive_of_charge_gap (hG : P.Good n S t) {ε s₀ κ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hQ : ∀ l ∈ S, ∀ k ∈ S, ‖neutralProj (P.hyp.w n l) ∘L P.hyp.A n l k t‖ ≤ ε)
    (hJ : ‖P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S‖ ≤ 1 / 2)
    (hs₀ : 0 < s₀) (hsw : ∀ i ∈ S, s₀ ≤ P.sw n i) (hκ : 0 < κ)
    (hgap : ∀ a : S → ℝ, κ ^ 2 * (a ⬝ᵥ a) ≤
      (P.chargeMat n S t *ᵥ a) ⬝ᵥ (P.chargeMat n S t *ᵥ a))
    (y : SiteSpace F.q) (hy : ∀ l, l ∉ S → y l = 0) :
    ‖y‖ ≤ (2 * (F.q : ℝ) ^ 2 * (1 + F.q) ^ 2 / (s₀ ^ 2 * κ) + 2) * ‖(1 - P.blk n S t) y‖ := by
  set q : ℝ := (F.q : ℝ) with hqdef
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hcardS : (S.card : ℝ) ≤ q := by
    have : S.card ≤ F.q := (Finset.card_le_univ S).trans (by simp)
    rw [hqdef]; exact_mod_cast this
  set B := 1 - P.blk n S t with hBdef
  set E := ‖B y‖ with hEdef
  set a := P.chg n S y
  set Φa := P.Phi n S t a
  set z := y - Φa with hzdef
  have hz1 : ∀ k, k ∉ S → z k = 0 := fun k hk => by
    rw [hzdef, PiLp.sub_apply, hy k hk, hG.Phi_apply_of_not_mem a hk, sub_zero]
  have hzc : ∀ k ∈ S, ⟪P.hyp.w n k, z k⟫_ℝ = 0 := fun k hk => hG.charge_sub_Phi_chg y hk
  have hyz : y = Φa + z := by rw [hzdef]; abel
  -- (1) the neutral part
  have hz2 : ‖z‖ ≤ 2 * E := by
    have h0 : ⟪B Φa, z⟫_ℝ = 0 :=
      inner_eq_zero_of_charge (fun k hk => hG.one_sub_blk_Phi_apply_of_not_mem a hk)
        (hG.siteNeutral_one_sub_blk_Phi a) hzc
    have h1 : ⟪P.blk n S t z, z⟫_ℝ ≤ 1 / 2 * ‖z‖ ^ 2 :=
      (hG.inner_blk_le_of_charge hzc).trans (mul_le_mul_of_nonneg_right hJ (sq_nonneg _))
    have h2 : ⟪B y, z⟫_ℝ = ‖z‖ ^ 2 - ⟪P.blk n S t z, z⟫_ℝ := by
      rw [hyz, map_add, inner_add_left, h0, zero_add, hBdef, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    have h3 : ⟪B y, z⟫_ℝ ≤ E * ‖z‖ := real_inner_le_norm _ _
    have hzn := norm_nonneg z
    have hzz : ‖z‖ * ‖z‖ ≤ (2 * E) * ‖z‖ := by nlinarith
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0]; positivity
    · exact le_of_mul_le_mul_right hzz (lt_of_le_of_ne hzn (Ne.symm hz0))
  -- (2) the charge part, componentwise
  have hcomp : ∀ k (hk : k ∈ S), P.sw n k * |(P.chargeMat n S t *ᵥ a) ⟨k, hk⟩| ≤ (1 + q) * E := by
    intro k hk
    have e1 := hG.charge_one_sub_blk_Phi a hk
    have e2 : ⟪P.hyp.w n k, (B z) k⟫_ℝ = -∑ l ∈ S, ⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ := by
      rw [hBdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
        blk_apply_of_mem z hk, inner_sub_right, hzc k hk, inner_sum, zero_sub]
    have e3 : ⟪P.hyp.w n k, (B y) k⟫_ℝ = -(P.sw n k * (P.chargeMat n S t *ᵥ a) ⟨k, hk⟩) -
        ∑ l ∈ S, ⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ := by
      rw [hyz, map_add, PiLp.add_apply, inner_add_right, e1, e2]; ring
    have hBy : |⟪P.hyp.w n k, (B y) k⟫_ℝ| ≤ E := by
      calc |⟪P.hyp.w n k, (B y) k⟫_ℝ| ≤ ‖P.hyp.w n k‖ * ‖(B y) k‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * E := by rw [P.hyp.norm_w n k]; gcongr; exact PiLp.norm_apply_le _ _
        _ = E := one_mul _
    have hsum : |∑ l ∈ S, ⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ| ≤ q * (ε * ‖z‖) := by
      calc |∑ l ∈ S, ⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ|
          ≤ ∑ l ∈ S, |⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ S, ε * ‖z‖ := Finset.sum_le_sum fun l hl =>
            (abs_inner_w_A_le (hQ l hl k hk) (hzc l hl)).trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z l) hε0)
        _ = S.card * (ε * ‖z‖) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (ε * ‖z‖) := mul_le_mul_of_nonneg_right hcardS (by positivity)
    have hsw0 : 0 ≤ P.sw n k := (hG.sw_pos hk).le
    have : P.sw n k * |(P.chargeMat n S t *ᵥ a) ⟨k, hk⟩| ≤ E + q * (ε * ‖z‖) := by
      rw [← abs_of_nonneg hsw0, ← abs_mul]
      have : P.sw n k * (P.chargeMat n S t *ᵥ a) ⟨k, hk⟩ =
          -(⟪P.hyp.w n k, (B y) k⟫_ℝ + ∑ l ∈ S, ⟪P.hyp.w n k, P.hyp.A n k l t (z l)⟫_ℝ) := by
        rw [e3]; ring
      rw [this, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add hBy hsum)
    have : q * (ε * ‖z‖) ≤ q * E := by
      apply mul_le_mul_of_nonneg_left _ hq0
      nlinarith [norm_nonneg z]
    linarith
  -- (3) the charge coordinates
  have hMa : Real.sqrt ((P.chargeMat n S t *ᵥ a) ⬝ᵥ (P.chargeMat n S t *ᵥ a)) ≤
      q * ((1 + q) * E / s₀) := by
    refine (sqrt_dotProduct_le_sum_abs _).trans ?_
    calc ∑ k : S, |(P.chargeMat n S t *ᵥ a) k| ≤ ∑ _k : S, (1 + q) * E / s₀ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [le_div_iff₀ hs₀]
          have h := hcomp k.1 k.2
          have : s₀ * |(P.chargeMat n S t *ᵥ a) k| ≤ P.sw n k * |(P.chargeMat n S t *ᵥ a) k| :=
            mul_le_mul_of_nonneg_right (hsw k.1 k.2) (abs_nonneg _)
          linarith
      _ = (S.card : ℝ) * ((1 + q) * E / s₀) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ q * ((1 + q) * E / s₀) := mul_le_mul_of_nonneg_right hcardS (by positivity)
  have ha : Real.sqrt (a ⬝ᵥ a) ≤ q * ((1 + q) * E / s₀) / κ := by
    have h := Real.sqrt_le_sqrt (hgap a)
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le] at h
    rw [le_div_iff₀ hκ]
    linarith
  -- (4) the lifts
  have hlift : ∀ i : S, ‖P.lift n S i t‖ ≤ (2 + 2 * q) / s₀ := by
    intro i
    have hi := i.2
    have hζ := (compVec_spec (P.hyp.norm_w n i) (hQ i hi i hi) hε).2.2
    have hX : ‖P.column n S i t‖ ≤ q := by
      refine (norm_le_sum_norm _).trans ?_
      calc ∑ k, ‖P.column n S i t k‖ ≤ ∑ _k : Fin F.q, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [column_apply]
            split_ifs with h
            · calc ‖neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t))‖
                  ≤ ‖neutralProj (P.hyp.w n k) ∘L P.hyp.A n k i t‖ * ‖P.zeta n i t‖ :=
                    (neutralProj (P.hyp.w n k) ∘L P.hyp.A n k i t).le_opNorm _
                _ ≤ (1 / 2) * 2 := by
                    gcongr
                    · exact (hQ k h.1 i hi).trans hε
                    · exact hζ
                _ = 1 := by norm_num
            · rw [norm_zero]; exact zero_le_one
        _ = q := by simp [hqdef]
    have hN : ‖Ring.inverse (P.jointNeutral n S t) (P.column n S i t)‖ ≤ 2 * q := by
      have hJ' : ‖P.siteNeutral n S * P.blk n S t * P.siteNeutral n S‖ ≤ 1 / 2 := hJ
      have h := norm_inverse_one_sub_apply_le (hJ'.trans_lt (by norm_num)) (P.column n S i t)
      rw [← jointNeutral_eq'] at h
      have h0 := norm_nonneg (Ring.inverse (P.jointNeutral n S t) (P.column n S i t))
      nlinarith
    have hsi := hG.sw_pos hi
    have hv : ‖SiteSpace.sing (i : Fin F.q) (P.zeta n i t) + Ring.inverse (P.jointNeutral n S t)
        (P.column n S i t)‖ ≤ 2 + 2 * q := by
      calc _ ≤ ‖SiteSpace.sing (i : Fin F.q) (P.zeta n i t)‖ + ‖Ring.inverse (P.jointNeutral n S t)
            (P.column n S i t)‖ := norm_add_le _ _
        _ ≤ 2 + 2 * q := by
            have hζ' : ‖P.zeta n i t‖ ≤ 2 := hζ
            rw [SiteSpace.norm_sing]; linarith
    rw [lift, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsi.le)]
    calc (P.sw n i)⁻¹ * ‖SiteSpace.sing (i : Fin F.q) (P.zeta n i t) +
          Ring.inverse (P.jointNeutral n S t) (P.column n S i t)‖
        ≤ s₀⁻¹ * (2 + 2 * q) :=
          mul_le_mul (inv_anti₀ hs₀ (hsw i hi)) hv (norm_nonneg _) (by positivity)
      _ = (2 + 2 * q) / s₀ := by ring
  have hΦ : ‖Φa‖ ≤ q * Real.sqrt (a ⬝ᵥ a) * ((2 + 2 * q) / s₀) := by
    rw [show Φa = ∑ i : S, a i • P.lift n S i t from rfl]
    calc ‖∑ i : S, a i • P.lift n S i t‖ ≤ ∑ i : S, |a i| * ((2 + 2 * q) / s₀) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hlift i) (abs_nonneg _)
      _ ≤ ∑ _i : S, Real.sqrt (a ⬝ᵥ a) * ((2 + 2 * q) / s₀) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (abs_le_sqrt_dotProduct a i) (by positivity)
      _ = (S.card : ℝ) * (Real.sqrt (a ⬝ᵥ a) * ((2 + 2 * q) / s₀)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ q * (Real.sqrt (a ⬝ᵥ a) * ((2 + 2 * q) / s₀)) :=
          mul_le_mul_of_nonneg_right hcardS (by positivity)
      _ = _ := by ring
  -- (5) assemble
  have hE0 : 0 ≤ E := norm_nonneg _
  have hsa := Real.sqrt_nonneg (a ⬝ᵥ a)
  calc ‖y‖ ≤ ‖Φa‖ + ‖z‖ := by rw [hyz]; exact norm_add_le _ _
    _ ≤ q * (q * ((1 + q) * E / s₀) / κ) * ((2 + 2 * q) / s₀) + 2 * E := by
        gcongr
        exact hΦ.trans (by gcongr)
    _ = (2 * q ^ 2 * (1 + q) ^ 2 / (s₀ ^ 2 * κ) + 2) * E := by
        field_simp

end TreeNode

end LTFixedRank
