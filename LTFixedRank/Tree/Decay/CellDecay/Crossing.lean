import LTFixedRank.Tree.Completions.Node
import LTFixedRank.Tree.Termination.Sep
import LTFixedRank.Shallow.FieldRep
import LTFixedRank.Tree.Decay.CellDecay.Crossing.Faster
import LTFixedRank.Tree.Decay.CellDecay.Crossing.Algebra

/-!
# The charge-matrix gap off the group of a shallow momentum

Paper, Section 6.6, first paragraph. Let `φ` be a shallow field with momentum `a_φ = a_{π g₀}`,
`G` the terminal group of `g₀`, `S = Gᶜ` the remaining sites and `t = log a_φ`. The charge matrix
`M_S(t) = −diag f + [c_ik] + E` of the restriction `S` at the top node (`C.topNode.chargeMat n S t`)
has all its eigenvalues bounded away from `0`, uniformly: `κ |v| ≤ |M_S(t) v|`
(`charge_gap`). Together with the neutral coercivity of the top blocks this gives
`complement_coercive` (`Coercive.lean`, step C1): `‖(1 − A_SS(a_φ))⁻¹‖ ≤ C/γ`.

Proof (see `internal/complement-coercive-plan.md`, step C3):

* **Faster sites** `F ⊆ S` (`v_{g₀}/v_i → 0`): the trial vectors `y_i = ζ_i(s_i)`, `s_i = log(v_i/2)`,
  span an `|F|`-dimensional space on which `⟨(A_S(t) - 1) x, x⟩ ≥ c γ |x|²`
  (`Crossing/Faster.lean`: margin `γ/6` at `s_i`, cross terms `O(γ K(c/(2γ)))` at the slower speed,
  induction over the sites ordered by speed with the trial forms antitone in `t`); since
  `t = log a_φ ≤ log(v_i/2)`, this holds at `t`. The charge form is the maximum of this form over
  the neutral completions (`quad_le_chargeMat`), so `aᵀ M_S a ≥ κ |a|²` on an `|F|`-dimensional
  space of charges.
* **Slower sites** `L = S \ F` (`v_i/v_{g₀} → 0`): the separate root `b_i ≈ a_{π i} ≤ A v_i` is below
  `a_φ ≥ v_{g₀}` by a diverging ratio, so `f_i(t) ≥ (t - log b_i)/2 ≥ 1/3`; every pair involving a
  slower site has `e^t D ≥ min(v_i, v_k) D ≥ c/γ`, so `c_ik` and the columns `X_{·i}` are small and
  `aᵀ M_S a ≤ -|a|²/6` on charges supported on `L` (`chargeMat_quad_le_of_slow`).
* The two subspaces have complementary dimensions, so `|M_S a| ≥ (κ/2) |a|` (`gap_of_pos_neg`).

Plain interlacing is not enough: `A_S` is a compression of the full `A`, whose crossings are the
true momenta, but this allows up to `2|G|` crossings of `S` within `O(1)` of `log a_φ` (the `|G|`
momenta of the group itself lie there).

The only facts about the window used are `[log(h/2), log 2] ⊆ [lo, hi]` (`topWindow_mem`).
-/

open MeasureTheory Filter Topology Metric Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

namespace ChargeGap

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem slow_constants {Q s δ : ℝ} (hQ : 1 ≤ Q) (hs0 : 0 ≤ s) (hs : s ≤ Q)
    (hδ : δ = 1 / (240 * Q ^ 3)) : s * (20 * δ) + 2 * s * (2 * Q * δ) ^ 2 ≤ 1 / 6 := by
  have hQ3 : Q ≤ Q ^ 3 := by
    have h : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    nlinarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδQ : Q ^ 3 * δ = 1 / 240 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 240 := by nlinarith
  have h1 : s * δ ≤ Q ^ 3 * δ := by gcongr; linarith
  have h2 : s * Q ^ 2 ≤ Q ^ 3 := by
    calc s * Q ^ 2 ≤ Q * Q ^ 2 := by gcongr
      _ = Q ^ 3 := by ring
  have h3 : 2 * s * (2 * Q * δ) ^ 2 = 8 * (s * Q ^ 2) * δ ^ 2 := by ring
  have h4 : 8 * (s * Q ^ 2) * δ ^ 2 ≤ 8 * Q ^ 3 * δ ^ 2 := by gcongr
  have h5 : 8 * Q ^ 3 * δ ^ 2 = δ / 30 := by rw [sq, ← mul_assoc, mul_assoc 8, hδQ]; ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The charge gap for one group, at `t = log a_{π g₀}`. -/
theorem gap_at (C : ShallowCells F) (M : TreeCore C) (g₀ : Fin F.q) :
    ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ v : (Finset.univ.filter fun l => M.group l ≠ M.group g₀) → ℝ,
        κ ^ 2 * (v ⬝ᵥ v) ≤
          (C.topNode.chargeMat n (Finset.univ.filter fun l => M.group l ≠ M.group g₀)
              (Real.log (F.a n (M.π g₀))) *ᵥ v) ⬝ᵥ
            (C.topNode.chargeMat n (Finset.univ.filter fun l => M.group l ≠ M.group g₀)
              (Real.log (F.a n (M.π g₀))) *ᵥ v) := by
  set S := Finset.univ.filter fun l => M.group l ≠ M.group g₀ with hSdef
  classical
  set Fs := S.filter fun i => Tendsto (fun n => M.v n g₀ / M.v n i) (𝔘 : Filter ℕ) (𝓝 0)
    with hFsdef
  set Ls := S.filter fun i => ¬ Tendsto (fun n => M.v n g₀ / M.v n i) (𝔘 : Filter ℕ) (𝓝 0)
    with hLsdef
  have hFsS : Fs ⊆ S := Finset.filter_subset _ _
  have hLsS : Ls ⊆ S := Finset.filter_subset _ _
  have hcardS : Fs.card + Ls.card = S.card := Finset.card_filter_add_card_filter_not _
  obtain ⟨cF, hcF, hF⟩ := trial_margin (C := C) M Fs
  obtain ⟨A, hA⟩ := M.v_comparable
  set A' := max A 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos hA'1
  obtain ⟨cs, hcs, hsep⟩ := M.sep
  set Q : ℝ := (F.q : ℝ) + 1
  have hQ1 : 1 ≤ Q := by simp [Q]
  set δ : ℝ := 1 / (240 * Q ^ 3) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδQ : δ * (240 * Q ^ 3) = 1 := by rw [hδdef]; field_simp
  -- speeds relative to `g₀`
  have hfast : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Fs, M.v n g₀ / M.v n i ≤ 1 / (2 * A') := by
    refine (Filter.eventually_all_finset Fs).2 fun i hi => ?_
    exact ((Finset.mem_filter.1 hi).2).eventually (ge_mem_nhds (by positivity))
  have hslow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Ls, M.v n i / M.v n g₀ ≤ 4 / (15 * A') := by
    refine (Filter.eventually_all_finset Ls).2 fun i hi => ?_
    obtain ⟨hiS, hnot⟩ := Finset.mem_filter.1 hi
    have hg : M.group i ≠ M.group g₀ := (Finset.mem_filter.1 hiS).2
    rcases M.group_speed i g₀ hg with h | h
    · exact absurd h hnot
    · exact h.eventually (ge_mem_nhds (by positivity))
  have hroot : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, C.sepRoot n i / F.a n (M.π i) ≤ 5 / 4 := by
    rw [eventually_all]
    exact fun i => (M.root_match i).eventually (ge_mem_nhds (by norm_num))
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim.eventually (ge_mem_nhds one_pos)
  obtain ⟨Kd, hKd⟩ := C.topNode.compF_deriv Finset.univ subset_rfl
  -- the positive and negative subspaces at every late `n`
  refine ⟨min (cF / 16) (1 / 6) / 2, by positivity, ?_⟩
  filter_upwards [hF, hfast, hslow, hA, hroot, sepRoot_mem C, hKd (1 / 2) (by norm_num),
    C.topNode.compF_sep, (topWindow_mem C), TreeNode.eventually_good C.topNode S (Finset.subset_univ S),
    C.topNode.norm_jointB_le_half S (Finset.subset_univ S), (topMass_bounds C), (zeta_bounds C),
    (norm_topBlock_le C), C.topBlock_mixed 1 one_pos, hsep, besselK0_le_of_ge T hcs hδ0, hγ1,
    trialY_spec (C := C) M] with n hFn hfn hsn hAn hrn hbn hder hzero hwin hgood hjoint hμ hζ hblk
    hmix hsepn hK hγ1n hy
  intro v
  have hγ := T.γ_pos n
  have hh := F.h_pos n
  set aφ := F.a n (M.π g₀)
  have haφ : F.h n ≤ aφ := F.h_le_a n _
  have haφ0 : 0 < aφ := hh.trans_le haφ
  set t := Real.log aφ
  have htw : t ∈ Set.Icc (C.topLo n) (C.topHi n) :=
    hwin t (Real.log_le_log (by positivity) (by linarith))
      (Real.log_le_log haφ0 (by linarith [F.a_le_one n (M.π g₀)]))
  have hG := hgood t htw
  have hexp : Real.exp t = aφ := Real.exp_log haφ0
  have hvg₀ : M.v n g₀ ≤ aφ := (M.v_le n g₀).2
  have hvpos : ∀ i, 0 < M.v n i := v_pos M n
  set Mt := C.topNode.chargeMat n S t
  have hMsym : Mtᵀ = Mt := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian
  set y := trialY C M n
  -- the positive subspace
  set Lp : (Fs → ℝ) →ₗ[ℝ] (S → ℝ) :=
    C.topNode.chg n S ∘ₗ trialLin Fs y ∘ₗ extendLin Fs with hLp
  have hform : ∀ α : Fin F.q → ℝ, cF * T.γ n * ∑ i ∈ Fs, α i ^ 2 ≤
      ⟪(C.topNode.blk n S t - 1) (trialVec Fs α y), trialVec Fs α y⟫_ℝ := by
    intro α
    have h1 := hFn t (Real.log_le_log (by positivity) (by linarith)) (fun i hi => by
      have h2 := hfn i hi
      have h3 := hAn g₀
      rw [div_le_iff₀ (hvpos i)] at h2
      have h4 : A * M.v n g₀ ≤ A' * M.v n g₀ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hvpos g₀).le
      have h5 : aφ ≤ M.v n i / 2 := by
        have : A' * M.v n g₀ ≤ M.v n i / 2 := by
          have := mul_le_mul_of_nonneg_left h2 hA'0.le
          rw [show A' * (1 / (2 * A') * M.v n i) = M.v n i / 2 by field_simp] at this
          linarith
        linarith
      exact Real.log_le_log haφ0 h5) α
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_trialVec_sq]
    have e : ⟪C.topNode.blk n S t (trialVec Fs α y), trialVec Fs α y⟫_ℝ = (trialA C) n Fs α y t := by
      rw [TreeNode.blk, inner_blockOp_trialVec _ hFsS]
      rfl
    rw [e]
    exact h1
  have hsuppF : ∀ α : Fin F.q → ℝ, ∀ k ∉ S, trialVec Fs α y k = 0 := fun α k hk =>
    trialVec_of_not_mem Fs α y (fun h => hk (hFsS h))
  -- charges of trial vectors are controlled by `16 γ Σ α²`
  have hchg : ∀ α : Fin F.q → ℝ, C.topNode.chg n S (trialVec Fs α y) ⬝ᵥ
      C.topNode.chg n S (trialVec Fs α y) ≤ 16 * T.γ n * ∑ i ∈ Fs, α i ^ 2 := by
    intro α
    have hterm : ∀ i : S, C.topNode.chg n S (trialVec Fs α y) i *
        C.topNode.chg n S (trialVec Fs α y) i ≤
          if (i : Fin F.q) ∈ Fs then 16 * T.γ n * α i ^ 2 else 0 := by
      intro i
      rw [TreeNode.chg_apply, trialVec_apply]
      split_ifs with hi
      · have hw : |⟪C.topNode.hyp.w n i, α i • y i⟫_ℝ| ≤ |α i| * 2 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [C.topNode.hyp.norm_w, one_mul, norm_smul, Real.norm_eq_abs]
          gcongr
          exact (hy i).2
        have hsw2 : C.topNode.sw n i ^ 2 ≤ 4 * T.γ n := by
          rw [TreeNode.sw, Real.sq_sqrt (x := chargeWeight (C.topNode.hyp.μ n) i i)
            (by unfold chargeWeight; positivity)]
          exact chargeWeight_le (C.topMass_nonneg n i) (C.topMass_nonneg n i) (hμ i).2 (hμ i).2
        have h1 : ⟪C.topNode.hyp.w n i, α i • y i⟫_ℝ ^ 2 ≤ (|α i| * 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
        have h2 : (|α i| * 2) ^ 2 = 4 * α i ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith [sq_nonneg (C.topNode.sw n i), sq_nonneg ⟪C.topNode.hyp.w n i, α i • y i⟫_ℝ,
          sq_nonneg (α i)]
      · simp
    calc _ = ∑ i : S, C.topNode.chg n S (trialVec Fs α y) i *
          C.topNode.chg n S (trialVec Fs α y) i := rfl
      _ ≤ ∑ i : S, (if (i : Fin F.q) ∈ Fs then 16 * T.γ n * α i ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i ∈ S, (if i ∈ Fs then 16 * T.γ n * α i ^ 2 else 0) :=
          Finset.sum_coe_sort S (fun i => if i ∈ Fs then 16 * T.γ n * α i ^ 2 else 0)
      _ = 16 * T.γ n * ∑ i ∈ Fs, α i ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hFsS, Finset.mul_sum]
  set κ := min (cF / 16) (1 / 6)
  have hκ0 : 0 < κ := by positivity
  have hpos : ∀ a ∈ LinearMap.range Lp, κ * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Mt *ᵥ a) := by
    rintro a ⟨β, rfl⟩
    set α := extendLin Fs β
    have h1 := hform α
    have h2 := quad_le_chargeMat hG (hsuppF α)
    have h3 := hchg α
    have h4 : κ * (Lp β ⬝ᵥ Lp β) ≤ cF / 16 * (Lp β ⬝ᵥ Lp β) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (dot_self_nonneg _)
    have e : Lp β = C.topNode.chg n S (trialVec Fs α y) := rfl
    rw [e] at h4 ⊢
    nlinarith
  have hLp_inj : Function.Injective Lp := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    set α := extendLin Fs β
    have h1 := hform α
    have h2 := quad_le_chargeMat hG (hsuppF α)
    have e : Lp β = C.topNode.chg n S (trialVec Fs α y) := rfl
    rw [← e, hβ] at h2
    simp only [mulVec_zero, dotProduct_zero] at h2
    have h3 : ∑ i ∈ Fs, α i ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ i ∈ Fs, α i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : cF * T.γ n * ∑ i ∈ Fs, α i ^ 2 ≤ 0 := h1.trans h2
      nlinarith [mul_pos hcF hγ]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (α i)).1 h3
    funext i
    have := h4 i i.2
    rw [show α i = β i from extendLin_apply_mem Fs β i] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  -- the negative subspace
  set Ln : (Ls → ℝ) →ₗ[ℝ] (S → ℝ) := extendSub S Ls
  have hdist : ∀ i ∈ Ls, ∀ k, i ≠ k →
      cs / T.γ n ≤ Real.exp t * ‖C.x n i - C.x n k‖ := by
    intro i hi k hik
    have h1 := hsepn i k hik
    have h2 : M.v n i ≤ M.v n g₀ := by
      have := hsn i hi
      rw [div_le_iff₀ (hvpos g₀)] at this
      have h15 : 4 / (15 * A') ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [hvpos g₀]
    have hD : 0 ≤ C.D n i k := norm_nonneg _
    have h3 : min (M.v n i) (M.v n k) * C.D n i k ≤ aφ * C.D n i k :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (h2.trans hvg₀)) hD
    rw [hexp]
    exact h1.trans h3
  have hneg : ∀ a ∈ LinearMap.range Ln, a ⬝ᵥ (Mt *ᵥ a) ≤ -(κ * (a ⬝ᵥ a)) := by
    rintro a ⟨b, rfl⟩
    have hzero' : ∀ i : S, (i : Fin F.q) ∉ Ls → Ln b i = 0 := fun i hi =>
      extendSub_apply_of_not_mem S Ls b hi
    have hfslow : ∀ i ∈ Ls, 1 / 3 ≤ C.topNode.compF n i t := by
      intro i hi
      have hbi := hbn i
      have hb0 : 0 < C.sepRoot n i := hh.trans_le hbi.1
      have hai0 : 0 < F.a n (M.π i) := hh.trans_le (F.h_le_a n _)
      have hr := hrn i
      rw [div_le_iff₀ hai0] at hr
      have hAi := hAn i
      have hAi' : F.a n (M.π i) ≤ A' * M.v n i :=
        hAi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hvpos i).le)
      have hs := hsn i hi
      rw [div_le_iff₀ (hvpos g₀)] at hs
      -- `3 b_i ≤ a_φ`
      have h3 : 3 * C.sepRoot n i ≤ aφ := by
        have : 15 * A' * M.v n i ≤ 4 * M.v n g₀ := by
          have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 15 * A' by positivity)
          rw [show 15 * A' * (4 / (15 * A') * M.v n g₀) = 4 * M.v n g₀ by field_simp] at this
          linarith
        nlinarith
      set β := Real.log (C.sepRoot n i)
      have hgap : 2 / 3 ≤ t - β := by
        have e : t - β = Real.log (aφ / C.sepRoot n i) := by
          rw [Real.log_div haφ0.ne' hb0.ne']
        rw [e]
        have := one_sub_inv_le_log (show (0 : ℝ) < aφ / C.sepRoot n i by positivity)
        have h2 : (aφ / C.sepRoot n i)⁻¹ ≤ 1 / 3 := by
          rw [inv_div, div_le_iff₀ haφ0]; linarith
        linarith
      have hβw : β ∈ Set.Icc (C.topLo n) (C.topHi n) := hwin β
        (Real.log_le_log (by positivity) (by linarith [hbi.1]))
        (Real.log_le_log hb0 (by linarith [hbi.2]))
      have hslope := half_le_sub_of_abs_deriv (f := C.topNode.compF n i)
        (fun s hs => (hder s hs i (Finset.mem_univ i)).1) hβw.1 (by linarith) htw.2
      have hf0 : C.topNode.compF n i β = 0 := hzero i (Finset.mem_univ i)
      linarith
    have hKsl : ∀ i ∈ Ls, ∀ k, i ≠ k → besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) ≤ δ :=
      fun i hi k hik => hK _ (hdist i hi k hik)
    have hcslow : ∀ i ∈ Ls, ∀ k ∈ Ls, i ≠ k → |C.topNode.compC n i k t| ≤ 20 * δ := by
      intro i hi k _ hik
      have hm : T.γ n ≤ chargeWeight (C.topMass n) i k :=
        chargeWeight_ge hγ (hμ i).1 (hμ k).1
      have hm0 : 0 < chargeWeight (C.topMass n) i k := hγ.trans_le hm
      have hA' : ‖C.topBlock n i k t‖ ≤ 5 * T.γ n * δ :=
        (hblk t htw i k hik).trans (by gcongr; exact hKsl i hi k hik)
      have hin : |⟪C.topNode.zeta n i t, C.topBlock n i k t (C.topNode.zeta n k t)⟫_ℝ| ≤
          20 * T.γ n * δ := by
        calc _ ≤ ‖C.topNode.zeta n i t‖ * ‖C.topBlock n i k t (C.topNode.zeta n k t)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 2 * (‖C.topBlock n i k t‖ * 2) := by
              gcongr
              · exact (hζ t htw i).1
              · exact (C.topBlock n i k t).le_opNorm _ |>.trans (by gcongr; exact (hζ t htw k).1)
          _ ≤ 2 * (5 * T.γ n * δ * 2) := by gcongr
          _ = 20 * T.γ n * δ := by ring
      have e : C.topNode.compC n i k t = (chargeWeight (C.topMass n) i k)⁻¹ *
          ⟪C.topNode.zeta n i t, C.topBlock n i k t (C.topNode.zeta n k t)⟫_ℝ := by
        simp only [TreeNode.compC, if_neg hik]; rfl
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hm0)]
      calc _ ≤ (chargeWeight (C.topMass n) i k)⁻¹ * (20 * T.γ n * δ) := by gcongr
        _ = (T.γ n / chargeWeight (C.topMass n) i k) * (20 * δ) := by ring
        _ ≤ 1 * (20 * δ) := by gcongr; rw [div_le_one hm0]; exact hm
        _ = 20 * δ := one_mul _
    have hXslow : ∀ i ∈ Ls, (Real.sqrt (chargeWeight (C.topNode.hyp.μ n) i i))⁻¹ *
        ‖C.topNode.column n S i t‖ ≤ 2 * Q * δ := by
      intro i hi
      have hcol := C.topNode.norm_column_le n S i t (ε := 1) (hζ t htw i).1
        (fun k _ hki => hmix t htw k (Finset.mem_univ k) i (Finset.mem_univ i) hki)
      have hW : C.colWeight n S i t ≤ Q * δ := by
        unfold ShallowCells.colWeight
        calc _ ≤ ∑ _k ∈ S.erase i, δ := Finset.sum_le_sum fun k hk =>
              hKsl i hi k (Finset.ne_of_mem_erase hk).symm
          _ = (S.erase i).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Q * δ := by
              gcongr
              have : ((S.erase i).card : ℝ) ≤ F.q := by
                exact_mod_cast ((Finset.card_erase_le).trans (Finset.card_le_univ _)).trans
                  (Fintype.card_fin F.q).le
              simp only [Q]; linarith
      have hm : T.γ n ≤ chargeWeight (C.topMass n) i i := chargeWeight_ge hγ (hμ i).1 (hμ i).1
      have hsq : T.γ n ≤ Real.sqrt (chargeWeight (C.topMass n) i i) := by
        refine le_trans ?_ (Real.sqrt_le_sqrt hm)
        rw [Real.le_sqrt hγ.le hγ.le]; nlinarith
      have hsq0 : 0 < Real.sqrt (chargeWeight (C.topMass n) i i) := hγ.trans_le hsq
      have hW0 : 0 ≤ C.colWeight n S i t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
      show (Real.sqrt (chargeWeight (C.topMass n) i i))⁻¹ * ‖C.topNode.column n S i t‖ ≤ _
      rw [inv_mul_le_iff₀ hsq0]
      calc ‖C.topNode.column n S i t‖ ≤ 2 * 1 * T.γ n * C.colWeight n S i t := hcol
        _ ≤ 2 * T.γ n * (Q * δ) := by nlinarith
        _ ≤ Real.sqrt (chargeWeight (C.topMass n) i i) * (2 * Q * δ) := by
            have : 0 ≤ Q * δ := by positivity
            nlinarith
    have hquad := chargeMat_quad_le_of_slow (P := C.topNode) (by positivity : (0 : ℝ) ≤ 20 * δ)
      (Ln b) hzero' hfslow hcslow hXslow (hjoint t htw)
    have hSq : (S.card : ℝ) ≤ Q := by
      have : (S.card : ℝ) ≤ F.q := by
        exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin F.q).le
      linarith
    have hconst := slow_constants hQ1 (Nat.cast_nonneg S.card) hSq hδdef
    have hκ6 : κ ≤ 1 / 6 := min_le_right _ _
    have hdd := dot_self_nonneg (Ln b)
    have hcoef : -(1 / 3) + (S.card : ℝ) * (20 * δ) + 2 * S.card * (2 * Q * δ) ^ 2 ≤ -κ := by
      linarith
    calc _ ≤ _ := hquad
      _ ≤ -κ * (Ln b ⬝ᵥ Ln b) := mul_le_mul_of_nonneg_right hcoef hdd
      _ = _ := by ring
  -- dimensions and the conclusion
  have hdim : Fintype.card S ≤ Module.finrank ℝ (LinearMap.range Lp) +
      Module.finrank ℝ (LinearMap.range Ln) := by
    rw [LinearMap.finrank_range_of_inj hLp_inj,
      LinearMap.finrank_range_of_inj (extendSub_injective hLsS),
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hcardS]
  exact gap_of_pos_neg Mt hMsym _ _ hdim hκ0 hpos hneg v

end ChargeGap

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- **Charge-matrix gap** on the complement of the group of a shallow momentum. -/
theorem charge_gap (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q) (M : TreeCore C) :
    ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ : Fin (T.el n).M, F.m ≤ (φ : ℕ) →
      ∀ g₀ : Fin F.q, F.fieldMom n φ = F.a n (M.π g₀) →
        ∀ v : (Finset.univ.filter fun l => M.group l ≠ M.group g₀) → ℝ,
          κ ^ 2 * (v ⬝ᵥ v) ≤
            (C.topNode.chargeMat n (Finset.univ.filter fun l => M.group l ≠ M.group g₀)
                (Real.log (F.fieldMom n φ)) *ᵥ v) ⬝ᵥ
              (C.topNode.chargeMat n (Finset.univ.filter fun l => M.group l ≠ M.group g₀)
                (Real.log (F.fieldMom n φ)) *ᵥ v) := by
  choose κ hκ hgap using ChargeGap.gap_at C M
  have hne : (Finset.univ : Finset (Fin F.q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set κ₀ := Finset.univ.inf' hne κ
  have hκ₀ : 0 < κ₀ := (Finset.lt_inf'_iff hne).2 fun g _ => hκ g
  refine ⟨κ₀, hκ₀, ?_⟩
  filter_upwards [eventually_all.2 hgap] with n hn φ _ g₀ hφ v
  rw [hφ]
  have hle : κ₀ ≤ κ g₀ := Finset.inf'_le _ (Finset.mem_univ g₀)
  have h1 : κ₀ ^ 2 * (v ⬝ᵥ v) ≤ κ g₀ ^ 2 * (v ⬝ᵥ v) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ₀.le hle 2) (ChargeGap.dot_self_nonneg v)
  exact h1.trans (hn g₀ v)

end LTFixedRank
