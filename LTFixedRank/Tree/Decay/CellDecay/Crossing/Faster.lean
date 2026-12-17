import LTFixedRank.Tree.Decay.CellDecay.Crossing.Trial

/-!
# Supercritical trial subspaces from the faster sites

Paper, Section 6.6, first paragraph ("for each union of consecutive faster terminal groups,
evaluate at half the slowest group's speed …"). For a site `i` put `s_i = log(v_i/2)` and
`y_i = ζ_i(s_i)`, its separate completed charge at half its speed.

* At `s_i` the site is supercritical with margin `γ/6`: `f_i(s_i) ≤ -(log b_i - s_i)/2 ≤ -1/6`,
  since `f_i(log b_i) = 0`, `f_i' ≥ 1/2` and `b_i ≥ (3/4) a_{π i} ≥ (3/4) v_i` (`site_margin`).
* Cross terms at the slower of two speeds are `O(γ K(c/(2γ)))` by `TreeCore.sep` (`cross_small`).
* Induction over the sites ordered by speed, with the trial forms antitone in `t`
  (`trialA_antitoneOn`), gives for every set `U` of sites a uniform margin `c γ` of
  `⟨(A(t) - 1) x, x⟩` on `x = Σ_{i ∈ U} α_i e_i y_i` for every `t ≤ min_{i ∈ U} s_i` in the window
  (`trial_margin`).

No diagonal dominance is used: at a momentum far below the speeds of `U` the within-group entries
`K(e^t D_ik)` may be large, and the margin there comes from monotonicity in `t` alone.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

namespace ChargeGap

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- The trial time `s_i = log(v_i/2)`. -/
def trialTime (M : TreeCore C) (n : ℕ) (i : Fin F.q) : ℝ := Real.log (M.v n i / 2)

variable (C) in
/-- The trial vectors `y_i = ζ_i(s_i)`. -/
def trialY (M : TreeCore C) (n : ℕ) (i : Fin F.q) : L2 := C.topNode.zeta n i (trialTime M n i)

theorem v_pos (M : TreeCore C) (n : ℕ) (i : Fin F.q) : 0 < M.v n i :=
  (F.h_pos n).trans_le (M.v_le n i).1

theorem v_le_one (M : TreeCore C) (n : ℕ) (i : Fin F.q) : M.v n i ≤ 1 :=
  (M.v_le n i).2.trans (F.a_le_one n _)

theorem trialTime_mem (M : TreeCore C) (n : ℕ) (i : Fin F.q) :
    Real.log (F.h n / 2) ≤ trialTime M n i ∧ trialTime M n i ≤ Real.log 2 := by
  have hv := v_pos M n i
  constructor
  · exact Real.log_le_log (by have := F.h_pos n; positivity) (by linarith [(M.v_le n i).1])
  · exact Real.log_le_log (by positivity) (by linarith [v_le_one M n i])

theorem trialTime_le_of_le (M : TreeCore C) {n : ℕ} {i k : Fin F.q} (h : M.v n i ≤ M.v n k) :
    trialTime M n i ≤ trialTime M n k :=
  Real.log_le_log (by have := v_pos M n i; positivity) (by linarith)

theorem exp_trialTime (M : TreeCore C) (n : ℕ) (i : Fin F.q) :
    Real.exp (trialTime M n i) = M.v n i / 2 :=
  Real.exp_log (by have := v_pos M n i; positivity)

/-- The trial vectors lie in the support spaces and satisfy `‖y_i‖ ≤ 2`. -/
theorem trialY_spec (M : TreeCore C) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    C.topNode.hyp.P n i (trialY C M n i) = trialY C M n i ∧ ‖trialY C M n i‖ ≤ 2 := by
  filter_upwards [(topWindow_mem C), TreeNode.eventually_good C.topNode Finset.univ subset_rfl,
    (zeta_bounds C)] with n hwin hgood hz i
  have ht := hwin _ (trialTime_mem M n i).1 (trialTime_mem M n i).2
  exact ⟨C.topNode.P_zeta ((hgood _ ht).isUnit_site (Finset.mem_univ i)), (hz _ ht i).1⟩

/-- **Supercritical margin at half the speed**: `⟨(A_ii(s_i) - 1) y_i, y_i⟩ ≥ γ/6`. -/
theorem site_margin (M : TreeCore C) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    T.γ n / 6 ≤ ⟪C.topBlock n i i (trialTime M n i) (trialY C M n i), trialY C M n i⟫_ℝ -
      ‖trialY C M n i‖ ^ 2 := by
  obtain ⟨K, hK⟩ := C.topNode.compF_deriv Finset.univ subset_rfl
  have hroot : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 3 / 4 ≤ C.sepRoot n i / F.a n (M.π i) := by
    rw [eventually_all]
    exact fun i => (M.root_match i).eventually (le_mem_nhds (by norm_num))
  filter_upwards [hK (1 / 2) (by norm_num), C.topNode.compF_sep, hroot, sepRoot_mem C,
    (topWindow_mem C), (topMass_bounds C)] with n hder hsep hr hb hwin hμ i
  have hv := v_pos M n i
  have hh := F.h_pos n
  have hb0 : 0 < C.sepRoot n i := hh.trans_le (hb i).1
  have ha0 : 0 < F.a n (M.π i) := hh.trans_le (F.h_le_a n _)
  set s := trialTime M n i
  set β := Real.log (C.sepRoot n i)
  -- `β - s ≥ log(3/2) ≥ 1/3`
  have hratio : 3 / 2 ≤ C.sepRoot n i / (M.v n i / 2) := by
    have h1 := hr i
    rw [le_div_iff₀ ha0] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [(M.v_le n i).2]
  have hgap : 1 / 3 ≤ β - s := by
    have e : β - s = Real.log (C.sepRoot n i / (M.v n i / 2)) := by
      rw [Real.log_div hb0.ne' (by positivity)]; rfl
    rw [e]
    have := one_sub_inv_le_log (show (0 : ℝ) < C.sepRoot n i / (M.v n i / 2) by positivity)
    have h2 : (C.sepRoot n i / (M.v n i / 2))⁻¹ ≤ 2 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsw := hwin s (trialTime_mem M n i).1 (trialTime_mem M n i).2
  have hβw : β ∈ Set.Icc (C.topLo n) (C.topHi n) := hwin β
    (Real.log_le_log (by positivity) (by linarith [(hb i).1]))
    (Real.log_le_log hb0 (by linarith [(hb i).2]))
  have hslope := half_le_sub_of_abs_deriv (f := C.topNode.compF n i)
    (fun t ht => (hder t ht i (Finset.mem_univ i)).1) hsw.1 (by linarith) hβw.2
  have hf0 : C.topNode.compF n i β = 0 := hsep i (Finset.mem_univ i)
  have hfs : C.topNode.compF n i s ≤ -(1 / 6) := by linarith
  -- `⟨(A - 1) ζ, ζ⟩ = -m f`
  set m := chargeWeight (C.topMass n) i i
  have hm : T.γ n ≤ m := by
    rw [show m = C.topMass n i / (2 * Real.pi) from chargeWeight_self (C.topMass_nonneg n i),
      le_div_iff₀ (by positivity)]
    linarith [(hμ i).1]
  have hm0 : 0 < m := (T.γ_pos n).trans_le hm
  have hf : C.topNode.compF n i s = m⁻¹ *
      (‖trialY C M n i‖ ^ 2 - ⟪C.topBlock n i i s (trialY C M n i), trialY C M n i⟫_ℝ) := by
    simp only [TreeNode.compF, trialY]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    rfl
  rw [hf] at hfs
  have := (inv_mul_le_iff₀ hm0).1 hfs
  nlinarith

/-- **Cross terms at the slower speed**: `|⟨A_ik(s_i) y_k, y_i⟩|, |⟨A_ki(s_i) y_i, y_k⟩| ≤ γ δ`
when `v_i ≤ v_k`. -/
theorem cross_small (M : TreeCore C) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k,
    i ≠ k → M.v n i ≤ M.v n k →
      |⟪C.topBlock n i k (trialTime M n i) (trialY C M n k), trialY C M n i⟫_ℝ| ≤ T.γ n * δ ∧
      |⟪C.topBlock n k i (trialTime M n i) (trialY C M n i), trialY C M n k⟫_ℝ| ≤ T.γ n * δ := by
  obtain ⟨c, hc, hsep⟩ := M.sep
  filter_upwards [hsep, besselK0_le_of_ge T (half_pos hc) (show 0 < δ / 20 by positivity),
    (norm_topBlock_le C), trialY_spec M, (topWindow_mem C)] with n hs hK hA hy hwin i k hik hvik
  have hγ := T.γ_pos n
  have hv := v_pos M n i
  have hsw := hwin _ (trialTime_mem M n i).1 (trialTime_mem M n i).2
  have hz : c / 2 / T.γ n ≤ Real.exp (trialTime M n i) * ‖C.x n i - C.x n k‖ := by
    have h1 := hs i k hik
    rw [min_eq_left hvik] at h1
    rw [exp_trialTime]
    have e : c / 2 / T.γ n = (c / T.γ n) / 2 := by ring
    rw [e]
    have : C.D n i k = ‖C.x n i - C.x n k‖ := rfl
    rw [this] at h1
    linarith
  have hKs := hK _ hz
  have hyi := (hy i).2
  have hyk := (hy k).2
  have hbound : ∀ (B : L2 →L[ℝ] L2) (u w : L2), ‖B‖ ≤ 5 * T.γ n * (δ / 20) → ‖u‖ ≤ 2 →
      ‖w‖ ≤ 2 → |⟪B u, w⟫_ℝ| ≤ T.γ n * δ := fun B u w hB hu hw => by
    calc |⟪B u, w⟫_ℝ| ≤ ‖B u‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B‖ * ‖u‖) * ‖w‖ := by gcongr; exact B.le_opNorm u
      _ ≤ (5 * T.γ n * (δ / 20) * 2) * 2 := by gcongr
      _ = T.γ n * δ := by ring
  have hAik : ‖C.topBlock n i k (trialTime M n i)‖ ≤ 5 * T.γ n * (δ / 20) :=
    (hA _ hsw i k hik).trans (by gcongr)
  have hAki : ‖C.topBlock n k i (trialTime M n i)‖ ≤ 5 * T.γ n * (δ / 20) := by
    refine (hA _ hsw k i (Ne.symm hik)).trans ?_
    rw [norm_sub_rev]
    gcongr
  exact ⟨hbound _ _ _ hAik hyk hyi, hbound _ _ _ hAki hyi hyk⟩

/-! ### Ordering the sites by speed -/

open Classical in
/-- The number of sites strictly faster than `i`. -/
def slowRank (M : TreeCore C) (i : Fin F.q) : ℕ :=
  (Finset.univ.filter fun k => Tendsto (fun n => M.v n i / M.v n k) (𝔘 : Filter ℕ) (𝓝 0)).card

theorem not_tendsto_self (M : TreeCore C) (i : Fin F.q) :
    ¬ Tendsto (fun n => M.v n i / M.v n i) (𝔘 : Filter ℕ) (𝓝 0) := by
  intro h
  have e : (fun n => M.v n i / M.v n i) = fun _ => (1 : ℝ) :=
    funext fun n => div_self (v_pos M n i).ne'
  rw [e] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem tendsto_div_trans (M : TreeCore C) {i k l : Fin F.q}
    (h1 : Tendsto (fun n => M.v n i / M.v n k) (𝔘 : Filter ℕ) (𝓝 0))
    (h2 : Tendsto (fun n => M.v n k / M.v n l) (𝔘 : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n => M.v n i / M.v n l) (𝔘 : Filter ℕ) (𝓝 0) := by
  have := h1.mul h2
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  exact div_mul_div_cancel₀ (v_pos M n k).ne'

/-- A site of maximal slow rank is eventually at most as fast as any other. -/
theorem eventually_v_le_of_slowRank (M : TreeCore C) {a x : Fin F.q}
    (h : slowRank M x ≤ slowRank M a) : ∀ᶠ n in (𝔘 : Filter ℕ), M.v n a ≤ M.v n x := by
  classical
  by_cases hg : M.group a = M.group x
  · exact Eventually.of_forall fun n => (M.group_v n a x hg).le
  rcases M.group_speed a x hg with hxa | hax
  · exfalso
    have hsub : (Finset.univ.filter fun k => Tendsto (fun n => M.v n a / M.v n k)
          (𝔘 : Filter ℕ) (𝓝 0)) ⊂
        Finset.univ.filter fun k => Tendsto (fun n => M.v n x / M.v n k) (𝔘 : Filter ℕ) (𝓝 0) := by
      refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact tendsto_div_trans M hxa hk
      · simpa using hxa
      · simpa using not_tendsto_self M a
    exact absurd (Finset.card_lt_card hsub) (not_lt.2 h)
  · filter_upwards [hax.eventually (ge_mem_nhds one_pos)] with n hn
    exact (div_le_one (v_pos M n x)).1 hn

/-! ### The induction -/

theorem sum_insert_form {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (g : ι → ι → ℝ) (α : ι → ℝ) :
    ∑ i ∈ insert a s, ∑ k ∈ insert a s, α i * α k * g i k =
      ∑ i ∈ s, ∑ k ∈ s, α i * α k * g i k + α a ^ 2 * g a a +
        ∑ k ∈ s, α a * α k * (g a k + g k a) := by
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  simp_rw [Finset.sum_insert ha]
  rw [Finset.sum_add_distrib]
  have e : ∑ k ∈ s, α a * α k * (g a k + g k a) =
      ∑ k ∈ s, α a * α k * g a k + ∑ i ∈ s, α i * α a * g i a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  ring

theorem cross_le {ι : Type*} (s : Finset ι) (a : ι) (α : ι → ℝ) (h : ι → ℝ) {ε : ℝ}
    (hh : ∀ k ∈ s, |h k| ≤ 2 * ε) :
    -(ε * (s.card * α a ^ 2 + ∑ k ∈ s, α k ^ 2)) ≤ ∑ k ∈ s, α a * α k * h k := by
  have hε : ∀ k ∈ s, -(ε * (α a ^ 2 + α k ^ 2)) ≤ α a * α k * h k := fun k hk => by
    have h1 := abs_le.1 (hh k hk)
    have h0 : 0 ≤ ε := by have := abs_nonneg (h k); linarith [hh k hk]
    have h2 : |α a * α k| ≤ (α a ^ 2 + α k ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|α a| - |α k|), sq_abs (α a), sq_abs (α k)]
    have h3 : |α a * α k * h k| ≤ (α a ^ 2 + α k ^ 2) / 2 * (2 * ε) := by
      rw [abs_mul]; exact mul_le_mul h2 (hh k hk) (abs_nonneg _) (by positivity)
    have := (abs_le.1 h3).1
    linarith
  have := Finset.sum_le_sum hε
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] at this
  linarith

/-- **Supercritical trial subspaces**: for every set `U` of sites, `⟨(A(t) - 1) x, x⟩ ≥ c γ Σ α_i²`
on `x = Σ_{i ∈ U} α_i e_i y_i`, for every `t ∈ [log(h/2), min_{i ∈ U} s_i]`. -/
theorem trial_margin (M : TreeCore C) (U : Finset (Fin F.q)) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.log (F.h n / 2) ≤ t →
      (∀ i ∈ U, t ≤ trialTime M n i) → ∀ α : Fin F.q → ℝ,
        c * T.γ n * ∑ i ∈ U, α i ^ 2 ≤
          (trialA C) n U α (trialY C M n) t - ∑ i ∈ U, α i ^ 2 * ‖trialY C M n i‖ ^ 2 := by
  induction U using Finset.induction_on_max_value (slowRank M) with
  | empty => exact ⟨1, one_pos, Eventually.of_forall fun n t _ _ α => by simp [trialA]⟩
  | insert a s has hmax ih =>
    obtain ⟨c, hc, hIH⟩ := ih
    set δ : ℝ := min (c / 2) (1 / (12 * ((F.q : ℝ) + 1))) with hδdef
    have hδ0 : 0 < δ := lt_min (half_pos hc) (by positivity)
    have hvle : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ s, M.v n a ≤ M.v n x :=
      (Filter.eventually_all_finset s).2 fun x hx => eventually_v_le_of_slowRank M (hmax x hx)
    refine ⟨min (c / 2) (1 / 12), lt_min (half_pos hc) (by norm_num), ?_⟩
    filter_upwards [hIH, site_margin M, cross_small M hδ0, hvle, (trialA_antitoneOn C),
      trialY_spec M, (topWindow_mem C)] with n hI hsite hcross hv hmono hy hwin t ht hts α
    have hγ := T.γ_pos n
    set y := trialY C M n
    set sa := trialTime M n a
    -- the form at `s_a`
    have hIa := hI sa (trialTime_mem M n a).1
      (fun i hi => trialTime_le_of_le M (hv i hi)) α
    have hg := sum_insert_form has (fun i k => ⟪C.topBlock n i k sa (y k), y i⟫_ℝ) α
    have hcr := cross_le s a α (fun k => ⟪C.topBlock n a k sa (y k), y a⟫_ℝ +
        ⟪C.topBlock n k a sa (y a), y k⟫_ℝ) (ε := T.γ n * δ) fun k hk => by
      have hak : a ≠ k := fun h => has (h ▸ hk)
      obtain ⟨h1, h2⟩ := hcross a k hak (hv k hk)
      calc |⟪C.topBlock n a k sa (y k), y a⟫_ℝ + ⟪C.topBlock n k a sa (y a), y k⟫_ℝ|
          ≤ |⟪C.topBlock n a k sa (y k), y a⟫_ℝ| + |⟪C.topBlock n k a sa (y a), y k⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ 2 * (T.γ n * δ) := by linarith
    have hsa := hsite a
    have hcard : (s.card : ℝ) ≤ F.q := by
      exact_mod_cast (Finset.card_le_univ s).trans (Fintype.card_fin F.q).le
    have hδc : δ ≤ c / 2 := min_le_left _ _
    have hδq : δ * F.q ≤ 1 / 12 := by
      have h1 : δ ≤ 1 / (12 * ((F.q : ℝ) + 1)) := min_le_right _ _
      have h2 : 1 / (12 * ((F.q : ℝ) + 1)) * F.q ≤ 1 / 12 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) F.q]
    set Ss := ∑ i ∈ s, α i ^ 2
    have hSs : 0 ≤ Ss := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hform : min (c / 2) (1 / 12) * T.γ n * ∑ i ∈ insert a s, α i ^ 2 ≤
        (trialA C) n (insert a s) α y sa - ∑ i ∈ insert a s, α i ^ 2 * ‖y i‖ ^ 2 := by
      rw [trialA, hg, Finset.sum_insert has, Finset.sum_insert has]
      unfold trialA at hIa
      have hm1 : min (c / 2) (1 / 12) ≤ c / 2 := min_le_left _ _
      have hm2 : min (c / 2) (1 / 12) ≤ 1 / 12 := min_le_right _ _
      have e1 : T.γ n * δ * (s.card * α a ^ 2 + Ss) ≤
          T.γ n * (1 / 12) * α a ^ 2 + T.γ n * (c / 2) * Ss := by
        have h1 : δ * s.card ≤ 1 / 12 := le_trans (by gcongr) hδq
        nlinarith [sq_nonneg (α a), mul_le_mul_of_nonneg_right h1 (mul_nonneg hγ.le (sq_nonneg (α a))),
          mul_le_mul_of_nonneg_right hδc (mul_nonneg hγ.le hSs)]
      have e2 : α a ^ 2 * (T.γ n / 6) ≤
          α a ^ 2 * (⟪C.topBlock n a a sa (y a), y a⟫_ℝ - ‖y a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsa (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hm1 (mul_nonneg hγ.le hSs),
        mul_le_mul_of_nonneg_right hm2 (mul_nonneg hγ.le (sq_nonneg (α a)))]
    -- monotonicity from `s_a` down to `t`
    have hsupp : ∀ i ∈ insert a s, C.topNode.hyp.P n i (y i) = y i := fun i _ => (hy i).1
    have htw := hwin t ht (le_trans (hts a (Finset.mem_insert_self a s)) (trialTime_mem M n a).2)
    have hsw := hwin sa (trialTime_mem M n a).1 (trialTime_mem M n a).2
    have := hmono (insert a s) α y hsupp htw hsw (hts a (Finset.mem_insert_self a s))
    linarith

end ChargeGap

end LTFixedRank
