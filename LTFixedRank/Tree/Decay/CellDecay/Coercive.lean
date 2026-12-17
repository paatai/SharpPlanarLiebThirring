import LTFixedRank.Tree.Decay.CellDecay.Reduction
import LTFixedRank.Tree.Decay.CellDecay.Crossing
import LTFixedRank.Tree.Decay.CellDecay.ChargeCoercive

/-!
# The complementary inverse off the group of a shallow momentum (interface)

Paper, Section 6.6, first paragraph: at the true momentum `a_φ` of the group `G` (the group of
`g₀` with `a_φ = a_{π g₀}`), `1 - A(a_φ)` restricted to the complement `S` of `G` has inverse of
norm `≤ C/γ`, i.e. `c γ ‖y‖ ≤ ‖(1 - A_SS) y‖`. The faster groups give supercritical trial
subspaces with margin `cγ` (separate completed charges, slope integrated from their separate
roots, cross terms `O(γ K(X/2))`, induction over unions of consecutive faster groups with true
resolvent monotonicity), their joint neutral subspace has gap `1 - o(1)`, the slower sites have
subcritical gaps `≥ cγ` (separate zeros smaller than `a_φ` by a diverging ratio, positive slope),
and the cross terms involving slower sites are `O(γ K(X))`.
-/

open MeasureTheory Filter Topology Metric Matrix

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- `‖Q_l A_lk(t)‖ ≤ ε` on the top window, for all pairs. -/
theorem top_neutral_all (C : ShallowCells F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topNode.hyp.lo n) (C.topNode.hyp.hi n),
      ∀ l k : Fin F.q, ‖neutralProj (C.topNode.hyp.w n l) ∘L C.topNode.hyp.A n l k t‖ ≤ ε := by
  filter_upwards [C.topNode.hyp.neutral ε hε, C.topNode.hyp.mixed ε hε,
    C.topNode.hyp.sep_far 1 one_pos] with n hneu hmix hfar t ht l k
  by_cases hlk : l = k
  · subst hlk; exact hneu t ht l (Finset.mem_univ _)
  set c := chargeWeight (C.topNode.hyp.μ n) l k *
    besselK0 (Real.exp t * ‖C.x n l - C.x n k‖)
  have e : neutralProj (C.topNode.hyp.w n l) ∘L C.topNode.hyp.A n l k t =
      neutralProj (C.topNode.hyp.w n l) ∘L (C.topNode.hyp.A n l k t -
        c • rankOneOp (C.topNode.hyp.w n l) (C.topNode.hyp.w n k)) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul,
      neutralProj_comp_rankOne (C.topNode.hyp.norm_w n l), smul_zero, sub_zero]
  have hD : 0 < ‖C.x n l - C.x n k‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (C.topNode.hyp.pos_ne n l (Finset.mem_univ _) k
      (Finset.mem_univ _) hlk))
  have hK : besselK0 (Real.exp t * ‖C.x n l - C.x n k‖) ≤
      besselK0 (Real.exp (C.topNode.hyp.lo n) * ‖C.x n l - C.x n k‖) :=
    besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht.1) hD.le)
  have hγ := T.γ_pos n
  have h3 := hmix t ht l (Finset.mem_univ _) k (Finset.mem_univ _) hlk
  have h4 := hfar l (Finset.mem_univ _) k (Finset.mem_univ _) hlk
  rw [e]
  calc _ ≤ ‖neutralProj (C.topNode.hyp.w n l)‖ * ‖C.topNode.hyp.A n l k t -
        c • rankOneOp (C.topNode.hyp.w n l) (C.topNode.hyp.w n k)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (ε * T.γ n * besselK0 (Real.exp t * ‖C.x n l - C.x n k‖)) :=
        mul_le_mul (norm_neutralProj_le (C.topNode.hyp.norm_w n l)) h3 (norm_nonneg _)
          zero_le_one
    _ ≤ ε := by
        rw [one_mul]
        have := mul_le_mul_of_nonneg_left hK hγ.le
        nlinarith

theorem complement_coercive (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q) (M : TreeCore C) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ : Fin (T.el n).M, F.m ≤ (φ : ℕ) →
      ∀ g₀ : Fin F.q, F.fieldMom n φ = F.a n (M.π g₀) →
        ∀ y : SiteSpace F.q, (∀ l, M.group l = M.group g₀ → y l = 0) →
          c * T.γ n * ‖y‖ ≤ ‖y - blockOp (fun i k => C.topBlock n i k
            (Real.log (F.fieldMom n φ))) (Finset.univ.filter fun l => M.group l ≠ M.group g₀) y‖ := by
  obtain ⟨κ, hκ, hgap⟩ := charge_gap hj C hq M
  set q : ℝ := (F.q : ℝ) with hqdef
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set ε : ℝ := 1 / (2 * (q ^ 2 + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hqε : q ^ 2 * ε ≤ 1 / 2 := by
    rw [hεdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set D := 2 * q ^ 2 * (1 + q) ^ 2 + 2 * κ with hDdef
  have hD0 : 0 < D := by positivity
  refine ⟨κ / D, div_pos hκ hD0, ?_⟩
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ S : Finset (Fin F.q),
      ∀ t ∈ Set.Icc (C.topNode.hyp.lo n) (C.topNode.hyp.hi n), C.topNode.Good n S t := by
    rw [Filter.eventually_all]
    intro S
    exact TreeNode.eventually_good C.topNode S (Finset.subset_univ _)
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 2 * Real.pi * T.γ n ≤ C.topNode.hyp.μ n i := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(isO1_iff.1 (C.topNode.hyp.mass i (Finset.mem_univ _))) (1 / 2)
      (by norm_num)] with n hn
    have hγ := T.γ_pos n
    have hpos : 0 < 4 * Real.pi * T.γ n := by positivity
    have := (abs_lt.1 hn).1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos] at this
    linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  filter_upwards [hgap, hgood, top_neutral_all C hε0, hmass, hγ1, C.log_mem_topWindow] with
    n hgap hgood hneu hmass hγ1 hlogw
  intro φ hφ g₀ hg₀ y hy
  set S := Finset.univ.filter fun l => M.group l ≠ M.group g₀
  set t := Real.log (F.fieldMom n φ)
  have hγ := T.γ_pos n
  -- the window
  have ht : t ∈ Set.Icc (C.topNode.hyp.lo n) (C.topNode.hyp.hi n) := by
    have h := hlogw (F.fieldMom n φ) (F.h_le_fieldMom n φ) (F.fieldMom_le_one n φ hφ)
    exact ⟨by have := h.1; change C.topLo n ≤ t; linarith,
      by have := h.2; change t ≤ C.topHi n; linarith⟩
  have hG := hgood S t ht
  have hQ : ∀ l ∈ S, ∀ k ∈ S, ‖neutralProj (C.topNode.hyp.w n l) ∘L
      C.topNode.hyp.A n l k t‖ ≤ ε := fun l _ k _ => hneu t ht l k
  have hJ : ‖C.topNode.siteNeutral n S ∘L C.topNode.blk n S t ∘L C.topNode.siteNeutral n S‖ ≤
      1 / 2 := by
    rw [TreeNode.siteNeutral_blk_siteNeutral]
    refine (norm_blockOp_le _ _).trans ?_
    have hcard : (S.card : ℝ) ≤ q := by
      have : S.card ≤ F.q := (Finset.card_le_univ S).trans (by simp)
      rw [hqdef]; exact_mod_cast this
    calc ∑ i ∈ S, ∑ k ∈ S, ‖neutralProj (C.topNode.hyp.w n i) ∘L C.topNode.hyp.A n i k t ∘L
          neutralProj (C.topNode.hyp.w n k)‖ ≤ ∑ _i ∈ S, ∑ _k ∈ S, ε := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          rw [← ContinuousLinearMap.comp_assoc]
          calc _ ≤ ‖neutralProj (C.topNode.hyp.w n i) ∘L C.topNode.hyp.A n i k t‖ *
                ‖neutralProj (C.topNode.hyp.w n k)‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ε * 1 := mul_le_mul (hneu t ht i k)
                (norm_neutralProj_le (C.topNode.hyp.norm_w n k)) (norm_nonneg _) hε0.le
            _ = ε := mul_one _
      _ = (S.card : ℝ) ^ 2 * ε := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ q ^ 2 * ε := by gcongr
      _ ≤ 1 / 2 := hqε
  have hs₀ : 0 < Real.sqrt (T.γ n) := Real.sqrt_pos.2 hγ
  have hsw : ∀ i ∈ S, Real.sqrt (T.γ n) ≤ C.topNode.sw n i := by
    intro i _
    unfold TreeNode.sw chargeWeight
    refine Real.sqrt_le_sqrt ?_
    have hμ := hmass i
    have hμ0 : 0 ≤ C.topNode.hyp.μ n i := le_trans (by positivity) hμ
    rw [Real.sqrt_mul_self hμ0, le_div_iff₀ (by positivity)]
    linarith
  have hgap' := hgap φ hφ g₀ hg₀
  have hy' : ∀ l, l ∉ S → y l = 0 := fun l hl => hy l (by simpa [S] using hl)
  have hmain := TreeNode.coercive_of_charge_gap hG hε0.le hε2 hQ hJ hs₀ hsw hκ hgap' y hy'
  rw [Real.sq_sqrt hγ.le] at hmain
  have hB : ‖(1 - C.topNode.blk n S t) y‖ = ‖y - blockOp (fun i k => C.topBlock n i k t) S y‖ := rfl
  rw [hB] at hmain
  set E := ‖y - blockOp (fun i k => C.topBlock n i k t) S y‖
  have hE0 : 0 ≤ E := norm_nonneg _
  have hcoef : 2 * q ^ 2 * (1 + q) ^ 2 / (T.γ n * κ) + 2 ≤ D / (T.γ n * κ) := by
    rw [hDdef, add_div, show 2 * κ / (T.γ n * κ) = 2 / T.γ n by field_simp]
    have : (2 : ℝ) ≤ 2 / T.γ n := by rw [le_div_iff₀ hγ]; linarith
    linarith
  have h1 : ‖y‖ ≤ D / (T.γ n * κ) * E := hmain.trans (mul_le_mul_of_nonneg_right hcoef hE0)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  rw [show κ / D * T.γ n * ‖y‖ = (‖y‖ * (T.γ n * κ)) / D by ring, div_le_iff₀ hD0]
  linarith

end LTFixedRank
