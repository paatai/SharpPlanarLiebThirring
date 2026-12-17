import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Completions.CompF
import LTFixedRank.Tree.Completions.Columns
import LTFixedRank.Tree.Completions.Node

/-!
# Endpoint bounds of a node

Paper, Section 6.1, second paragraph. At the largest and smallest coupled roots `H = H_1` and
`K_* = H_{|G|}` the charge matrix satisfies `M(H) ≤ 0` and `M(K_*) ≥ 0`
(`chargeMat_root_one_nonpos`, `chargeMat_root_card_nonneg`). With `f_i' = 1 + o(1)` this gives
`f_i(H) ≥ 0` and `-f_i(K_*) ≤ (1 + o(1)) L`, `L = log(H/K_*)`; the form of `M(K_*)` on `e_i - e_k`
at a maximizing pair gives `W_* ≤ (1 + o(1)) L` (`γ W_* = o(1)` by seed separation), and the
`2 × 2` minor at a maximizing partner gives `M_ii(K_*) ≥ c W_i² / L > E_ii`, i.e. `f_i(K_*) ≤ 0`.
The separate roots, zeros of the increasing `f_i`, then lie in `[K_*, H]`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

/-! ### Scalar facts -/

/-- A function with `|f' - 1| ≤ η < 1` on an interval is strictly increasing there. -/
theorem strictMonoOn_of_abs_deriv_sub_one_le {f : ℝ → ℝ} {a b η : ℝ} (hη : η < 1)
    (h : ∀ t ∈ Set.Icc a b, |deriv f t - 1| ≤ η) : StrictMonoOn f (Set.Icc a b) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < deriv f t := fun t ht => by
    have := (abs_le.1 (h t ht)).1; linarith
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    differentiableAt_of_deriv_ne_zero (hpos t ht).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  exact hpos t (interior_subset ht)

/-- A function with `|f' - 1| ≤ η < 1` on an interval grows at most at rate `1 + η`. -/
theorem sub_le_of_abs_deriv_sub_one_le {f : ℝ → ℝ} {a b η : ℝ} (hη : η < 1)
    (h : ∀ t ∈ Set.Icc a b, |deriv f t - 1| ≤ η) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) (hst : s ≤ t) : f t - f s ≤ (1 + η) * (t - s) := by
  have hd : ∀ τ ∈ Set.Icc a b, DifferentiableAt ℝ f τ := fun τ hτ =>
    differentiableAt_of_deriv_ne_zero (by have := (abs_le.1 (h τ hτ)).1; linarith)
  set g : ℝ → ℝ := fun τ => (1 + η) * τ - f τ
  have hgd : ∀ τ ∈ Set.Icc a b, HasDerivAt g ((1 + η) - deriv f τ) τ := fun τ hτ => by
    have := ((hasDerivAt_id' τ).const_mul (1 + η)).fun_sub (hd τ hτ).hasDerivAt
    simpa [g] using this
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun τ hτ => (hgd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hgd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ => ?_
    rw [(hgd τ (interior_subset hτ)).deriv]
    have := (abs_le.1 (h τ (interior_subset hτ))).2; linarith
  have := hmono hs ht hst
  simp only [g] at this
  linarith

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable (P : TreeNode C)

/-! ### Entries and two-site forms of the node charge matrix -/

theorem chargeMat_diag (n : ℕ) (t : ℝ) {i : Fin F.q} (hi : i ∈ P.sites) :
    P.chargeMat n P.sites t ⟨i, hi⟩ ⟨i, hi⟩ = -P.compF n i t + P.compE n P.sites i i t := by
  simp [chargeMat]

theorem chargeMat_off (n : ℕ) (t : ℝ) {i k : Fin F.q} (hi : i ∈ P.sites) (hk : k ∈ P.sites)
    (hik : i ≠ k) :
    P.chargeMat n P.sites t ⟨i, hi⟩ ⟨k, hk⟩ = P.compC n i k t + P.compE n P.sites i k t := by
  simp [chargeMat, hik]

/-- The form on `a e_i + b e_k`. -/
theorem quad_two (M : Matrix P.sites P.sites ℝ) {i k : P.sites} (hik : i ≠ k) (a b : ℝ) :
    ∑ x : P.sites, ∑ y : P.sites,
        ((if x = i then a else 0) + (if x = k then b else 0)) * M x y *
          ((if y = i then a else 0) + (if y = k then b else 0)) =
      a * a * M i i + a * b * M i k + b * a * M k i + b * b * M k k := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem quad_single (M : Matrix P.sites P.sites ℝ) (i : P.sites) :
    ∑ x : P.sites, ∑ y : P.sites,
        (if x = i then (1 : ℝ) else 0) * M x y * (if y = i then (1 : ℝ) else 0) = M i i := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The column weight is at most `q` times any bound on its terms. -/
theorem colWeight_le (n : ℕ) (t : ℝ) {i : Fin F.q} {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k ∈ P.sites, k ≠ i → besselK0 (Real.exp t * C.dist n i k) ≤ W) :
    C.colWeight n P.sites i t ≤ F.q * W := by
  unfold ShallowCells.colWeight
  calc _ ≤ ∑ _k ∈ P.sites.erase i, W := Finset.sum_le_sum fun k hk =>
        hW k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    _ = (P.sites.erase i).card * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ F.q * W := by
        gcongr
        exact_mod_cast ((Finset.card_erase_le).trans (Finset.card_le_univ _)).trans
          (Fintype.card_fin F.q).le

theorem colWeight_nonneg (n : ℕ) (t : ℝ) (i : Fin F.q) : 0 ≤ C.colWeight n P.sites i t :=
  Finset.sum_nonneg fun _ _ => besselK0_nonneg _

/-- On a singleton the completion has no columns. -/
theorem compE_singleton (n : ℕ) (t : ℝ) {i : Fin F.q} (h : P.sites = {i}) :
    P.compE n P.sites i i t = 0 := by
  have hX : P.column n P.sites i t = 0 := by
    unfold column
    rw [map_eq_zero_iff _ (PiLp.continuousLinearEquiv 2 ℝ _).symm.injective]
    funext k
    rw [Pi.zero_apply, if_neg]
    rintro ⟨hk, hki⟩
    rw [h] at hk
    exact hki (Finset.mem_singleton.1 hk)
  simp [compE, hX]

theorem root_pos' : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.root n 1 ∧ 0 < P.root n P.sites.card := by
  filter_upwards [P.hyp.root_pos] with n h
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  exact ⟨h 1 le_rfl h1, h _ h1 le_rfl⟩

/-! ### The common eventual data -/

/-- Eventually, at the two endpoints: `f_i(H) ≥ 0` and `-f_i(K_*) ≤ (1 + η) L` for every site. -/
theorem compF_endpoints {η : ℝ} (hη0 : 0 < η) (hη : η < 1) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
      0 ≤ P.compF n i (Real.log (P.root n 1)) ∧
      -P.compF n i (Real.log (P.root n P.sites.card)) ≤ (1 + η) * P.width n := by
  obtain ⟨K, hK⟩ := P.compF_deriv P.sites subset_rfl
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  filter_upwards [hK η hη0, P.chargeMat_root_one_nonpos, P.compE_nonneg P.sites subset_rfl,
    P.root_log_mem_window, P.hyp.root_anti, P.root_pos'] with n hder htop hE hwin hord hpos i hi
  have htH := hwin 1 le_rfl h1
  have htK := hwin _ h1 le_rfl
  have hEii := hE _ htH (fun x => if x = ⟨i, hi⟩ then 1 else 0)
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hEii
  have hMii := htop (fun x => if x = ⟨i, hi⟩ then 1 else 0)
  rw [quad_single, chargeMat_diag] at hMii
  have hf : 0 ≤ P.compF n i (Real.log (P.root n 1)) := by linarith
  refine ⟨hf, ?_⟩
  have hle : Real.log (P.root n P.sites.card) ≤ Real.log (P.root n 1) := by
    refine Real.log_le_log hpos.2 ?_
    have hmono : ∀ m, 1 + m ≤ P.sites.card → P.root n (1 + m) ≤ P.root n 1 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; exact (hord (1 + m) (by omega) (by omega)).trans (ih (by omega))
    have := hmono (P.sites.card - 1) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  have hsub := sub_le_of_abs_deriv_sub_one_le hη (fun t ht => (hder t ht i hi).1) htK htH hle
  have hw : P.width n = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) := by
    rw [width, Real.log_div hpos.1.ne' hpos.2.ne']
  rw [hw]
  linarith

/-! ### `W_* ≤ (1 + o(1)) L` -/

/-- The data at the bottom endpoint `K_*`: `γ K(K_* D_ab) ≤ δ` and the column bound for `E`. -/
theorem bottom_data :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ a ∈ P.sites, ∀ b ∈ P.sites, a ≠ b →
        T.γ n * besselK0 (Real.exp (Real.log (P.root n P.sites.card)) * C.dist n a b) ≤ δ) ∧
      ∀ a ∈ P.sites, ∀ b ∈ P.sites,
        |P.compE n P.sites a b (Real.log (P.root n P.sites.card))| ≤
          K' * T.γ n * C.colWeight n P.sites a (Real.log (P.root n P.sites.card)) *
            C.colWeight n P.sites b (Real.log (P.root n P.sites.card)) := by
  obtain ⟨Kc, hKc⟩ := P.compE_col P.sites subset_rfl
  refine ⟨max Kc 0, le_max_right _ _, fun δ hδ => ?_⟩
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  filter_upwards [hKc, P.hyp.sep_far δ hδ, P.root_log_mem_window] with n hE hfar hwin
  have htK := hwin _ h1 le_rfl
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb => ?_⟩
  · refine le_trans ?_ (hfar a ha b hb hab)
    exact mul_le_mul_of_nonneg_left (besselK0_le_lo htK.1 (P.dist_pos n ha hb hab))
      (T.γ_pos n).le
  · refine (hE _ htK a ha b hb).trans ?_
    have := P.colWeight_nonneg n (Real.log (P.root n P.sites.card)) a
    have := P.colWeight_nonneg n (Real.log (P.root n P.sites.card)) b
    have := T.γ_pos n
    gcongr
    exact le_max_left _ _

/-- The column bound in terms of row maxima. -/
theorem compE_le_of_rows {n : ℕ} {t K' : ℝ} (hK' : 0 ≤ K') {a b : Fin F.q} {Wa Wb : ℝ}
    (hWa0 : 0 ≤ Wa) (hWb0 : 0 ≤ Wb)
    (hE : |P.compE n P.sites a b t| ≤
      K' * T.γ n * C.colWeight n P.sites a t * C.colWeight n P.sites b t)
    (ha : ∀ y ∈ P.sites, y ≠ a → besselK0 (Real.exp t * C.dist n a y) ≤ Wa)
    (hb : ∀ y ∈ P.sites, y ≠ b → besselK0 (Real.exp t * C.dist n b y) ≤ Wb) :
    |P.compE n P.sites a b t| ≤ K' * F.q ^ 2 * T.γ n * Wa * Wb := by
  have hγ := T.γ_pos n
  have hca := P.colWeight_le n t hWa0 ha
  have hcb := P.colWeight_le n t hWb0 hb
  have hca0 := P.colWeight_nonneg n t a
  have hcb0 := P.colWeight_nonneg n t b
  refine hE.trans ?_
  calc K' * T.γ n * C.colWeight n P.sites a t * C.colWeight n P.sites b t
      ≤ K' * T.γ n * (F.q * Wa) * (F.q * Wb) := by gcongr
    _ = K' * F.q ^ 2 * T.γ n * Wa * Wb := by ring

theorem wstar_le_node : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, ∀ k ∈ P.sites, i ≠ k →
    besselK0 (P.root n P.sites.card * C.dist n i k) ≤ (1 + ε) * P.width n + ε := by
  intro ε hε
  set η : ℝ := min (1 / 8) (ε / 8)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
  obtain ⟨K', hK'0, hbot⟩ := P.bottom_data
  set δ : ℝ := η / (2 * (K' * F.q ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : K' * F.q ^ 2 * δ ≤ η / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hK'0 (sq_nonneg (F.q : ℝ))]
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  filter_upwards [hbot δ hδ0, P.compF_endpoints hη0 (by linarith), P.compC_close η hη0,
    P.chargeMat_root_card_nonneg, P.root_log_mem_window, P.root_pos'] with n hdata hf hc hM hwin hpos
  intro i hi k hk hik
  obtain ⟨hγD, hEb⟩ := hdata
  set tK := Real.log (P.root n P.sites.card)
  have htK := hwin _ h1 le_rfl
  have hexp : Real.exp tK = P.root n P.sites.card := Real.exp_log hpos.2
  -- a maximizing pair
  set pairs := (P.sites ×ˢ P.sites).filter fun p : Fin F.q × Fin F.q => p.1 ≠ p.2
  have hne : pairs.Nonempty := ⟨(i, k), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hk⟩, hik⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := pairs.exists_max_image
    (fun p => besselK0 (Real.exp tK * C.dist n p.1 p.2)) hne
  obtain ⟨hab', hab⟩ := Finset.mem_filter.1 hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab'
  simp only at hab
  set W := besselK0 (Real.exp tK * C.dist n a b)
  have hW0 : 0 ≤ W := besselK0_nonneg _
  have hWmax : ∀ x ∈ P.sites, ∀ y ∈ P.sites, x ≠ y →
      besselK0 (Real.exp tK * C.dist n x y) ≤ W := fun x hx y hy hxy =>
    hmax (x, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩)
  have hγW : T.γ n * W ≤ δ := hγD a ha b hb hab
  have hE : ∀ x ∈ P.sites, ∀ y ∈ P.sites, |P.compE n P.sites x y tK| ≤ η / 2 * W := by
    intro x hx y hy
    refine (P.compE_le_of_rows hK'0 hW0 hW0 (hEb x hx y hy)
      (fun z hz hzx => hWmax x hx z hz hzx.symm) (fun z hz hzy => hWmax y hy z hz hzy.symm)).trans ?_
    have h2 : K' * F.q ^ 2 * (T.γ n * W) ≤ K' * F.q ^ 2 * δ :=
      mul_le_mul_of_nonneg_left hγW (by positivity)
    nlinarith
  -- the form of `M(K_*)` on `e_a - e_b`
  have hq := hM (fun x => (if x = ⟨a, ha⟩ then (1 : ℝ) else 0) +
    (if x = ⟨b, hb⟩ then (-1 : ℝ) else 0))
  rw [quad_two P _ (fun h => hab (congrArg Subtype.val h)), chargeMat_diag, chargeMat_diag,
    chargeMat_off P n tK ha hb hab, chargeMat_off P n tK hb ha (Ne.symm hab)] at hq
  have hdb : C.dist n b a = C.dist n a b := norm_sub_rev _ _
  have hca := (abs_le.1 (hc tK htK a ha b hb hab)).1
  have hcb := (abs_le.1 (hc tK htK b hb a ha (Ne.symm hab))).1
  rw [hdb] at hcb
  have hfa := (hf a ha).2
  have hfb := (hf b hb).2
  have e1 := (abs_le.1 (hE a ha a ha)).2
  have e2 := (abs_le.1 (hE b hb b hb)).2
  have e3 := (abs_le.1 (hE a ha b hb)).1
  have e4 := (abs_le.1 (hE b hb a ha)).1
  have hkey : (1 - 2 * η) * W ≤ (1 + η) * P.width n := by nlinarith
  have hL : 0 ≤ P.width n := by
    have : 0 ≤ (1 - 2 * η) * W := mul_nonneg (by linarith) hW0
    nlinarith
  have hfac : 1 + η ≤ (1 + ε) * (1 - 2 * η) := by nlinarith
  have hWL : W ≤ (1 + ε) * P.width n := by
    have h3 : (1 - 2 * η) * W ≤ (1 - 2 * η) * ((1 + ε) * P.width n) := by
      nlinarith [mul_le_mul_of_nonneg_right hfac hL]
    exact le_of_mul_le_mul_left h3 (by linarith)
  rw [← hexp]
  linarith [hWmax i hi k hk hik]

/-! ### `f_i(K_*) ≤ 0` and the separate roots in `[K_*, H]` -/

set_option maxHeartbeats 1000000 in
/-- At the bottom endpoint every `f_i` is nonpositive: `M_ii(K_*) ≥ c W_i² / L > E_ii`. -/
theorem compF_bottom_nonpos :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, P.compF n i (Real.log (P.root n P.sites.card)) ≤ 0 := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / 8 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; norm_num
  obtain ⟨K', hK'0, hbot⟩ := P.bottom_data
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = K' * F.q ^ 2 := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η / (2 * (A + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hAδ : A * δ ≤ η / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = 1 / (8 * (A + 1)) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hAδ' : A * δ' ≤ 1 / 8 := by
    rw [hδ', mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hsw : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * (|P.hyp.lo n| + |P.hyp.hi n|) ≤ δ' :=
    P.hyp.small_window.eventually (ge_mem_nhds hδ'0) |>.mono fun _ h => h
  filter_upwards [hbot δ hδ0, P.compF_endpoints hη0 (by rw [hηdef]; norm_num), P.compC_close η hη0,
    P.chargeMat_root_card_nonneg, P.root_log_mem_window, P.root_pos', hsw]
    with n hdata hf hc hM hwin hpos hsmall
  intro i hi
  obtain ⟨hγD, hEb⟩ := hdata
  set tK := Real.log (P.root n P.sites.card)
  have htK := hwin _ h1 le_rfl
  have htH := hwin 1 le_rfl h1
  have hγ := T.γ_pos n
  have hdiag : ∀ x (hx : x ∈ P.sites), 0 ≤ P.chargeMat n P.sites tK ⟨x, hx⟩ ⟨x, hx⟩ := by
    intro x hx
    have := hM (fun y => if y = ⟨x, hx⟩ then 1 else 0)
    rwa [quad_single] at this
  by_cases hsing : ∃ k ∈ P.sites, k ≠ i
  swap
  · -- a singleton node: `E = 0`
    push_neg at hsing
    have hS : P.sites = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, hsing⟩
    have := hdiag i hi
    rw [chargeMat_diag, P.compE_singleton n tK hS] at this
    linarith
  obtain ⟨k₁, hk₁, hk₁i⟩ := hsing
  -- the global maximizing pair
  set pairs := (P.sites ×ˢ P.sites).filter fun p : Fin F.q × Fin F.q => p.1 ≠ p.2
  have hne : pairs.Nonempty :=
    ⟨(i, k₁), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hk₁⟩, hk₁i.symm⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := pairs.exists_max_image
    (fun p => besselK0 (Real.exp tK * C.dist n p.1 p.2)) hne
  obtain ⟨hab', hab⟩ := Finset.mem_filter.1 hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab'
  simp only at hab
  set W := besselK0 (Real.exp tK * C.dist n a b)
  have hW0 : 0 ≤ W := besselK0_nonneg _
  have hWmax : ∀ x ∈ P.sites, ∀ y ∈ P.sites, x ≠ y →
      besselK0 (Real.exp tK * C.dist n x y) ≤ W := fun x hx y hy hxy =>
    hmax (x, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩)
  have hγW : T.γ n * W ≤ δ := hγD a ha b hb hab
  -- the maximizing partner of `i`
  have hne' : (P.sites.erase i).Nonempty := ⟨k₁, Finset.mem_erase.2 ⟨hk₁i, hk₁⟩⟩
  obtain ⟨k, hk', hkmax⟩ := (P.sites.erase i).exists_max_image
    (fun k => besselK0 (Real.exp tK * C.dist n i k)) hne'
  obtain ⟨hki, hk⟩ := Finset.mem_erase.1 hk'
  set Wi := besselK0 (Real.exp tK * C.dist n i k) with hWidef
  have hWi0 : 0 < Wi := besselK0_pos (mul_pos (Real.exp_pos _) (P.dist_pos n hi hk hki.symm))
  have hWiW : Wi ≤ W := hWmax i hi k hk hki.symm
  have hrow : ∀ y ∈ P.sites, y ≠ i → besselK0 (Real.exp tK * C.dist n i y) ≤ Wi :=
    fun y hy hyi => hkmax y (Finset.mem_erase.2 ⟨hyi, hy⟩)
  -- column bounds at `i` and `k`
  have hEii := P.compE_le_of_rows hK'0 hWi0.le hWi0.le (hEb i hi i hi)
    (fun y hy hyi => hrow y hy hyi) (fun y hy hyi => hrow y hy hyi)
  have hEik := P.compE_le_of_rows hK'0 hWi0.le hW0 (hEb i hi k hk)
    (fun y hy hyi => hrow y hy hyi) (fun y hy hyk => hWmax k hk y hy hyk.symm)
  have hEki := P.compE_le_of_rows hK'0 hW0 hWi0.le (hEb k hk i hi)
    (fun y hy hyk => hWmax k hk y hy hyk.symm) (fun y hy hyi => hrow y hy hyi)
  have hEkk := P.compE_le_of_rows hK'0 hW0 hW0 (hEb k hk k hk)
    (fun y hy hyk => hWmax k hk y hy hyk.symm) (fun y hy hyk => hWmax k hk y hy hyk.symm)
  -- entries of `M(K_*)`
  set Mii := P.chargeMat n P.sites tK ⟨i, hi⟩ ⟨i, hi⟩
  set Mkk := P.chargeMat n P.sites tK ⟨k, hk⟩ ⟨k, hk⟩
  set Mik := P.chargeMat n P.sites tK ⟨i, hi⟩ ⟨k, hk⟩
  set Mki := P.chargeMat n P.sites tK ⟨k, hk⟩ ⟨i, hi⟩
  have hne2 : (⟨i, hi⟩ : P.sites) ≠ ⟨k, hk⟩ := fun h => hki (congrArg Subtype.val h).symm
  have hq : ∀ α β : ℝ, 0 ≤ α * α * Mii + α * β * Mik + β * α * Mki + β * β * Mkk := by
    intro α β
    have := hM (fun x => (if x = ⟨i, hi⟩ then α else 0) + (if x = ⟨k, hk⟩ then β else 0))
    rwa [quad_two P _ hne2] at this
  have hMii : Mii = -P.compF n i tK + P.compE n P.sites i i tK := chargeMat_diag P n tK hi
  have hMkk : Mkk = -P.compF n k tK + P.compE n P.sites k k tK := chargeMat_diag P n tK hk
  have hMik : Mik = P.compC n i k tK + P.compE n P.sites i k tK :=
    chargeMat_off P n tK hi hk (Ne.symm hki)
  have hMki : Mki = P.compC n k i tK + P.compE n P.sites k i tK :=
    chargeMat_off P n tK hk hi hki
  have hdb : C.dist n k i = C.dist n i k := norm_sub_rev _ _
  have hcik := (abs_le.1 (hc tK htK i hi k hk (Ne.symm hki))).1
  have hcki := (abs_le.1 (hc tK htK k hk i hi hki)).1
  rw [hdb, ← hWidef] at hcki
  rw [← hWidef] at hcik
  -- `m = (M_ik + M_ki)/2 ≥ (1 - 2η) W_i`
  have hγWi : A * T.γ n * W ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_left hγW hA
    have : A * T.γ n * W = A * (T.γ n * W) := by ring
    linarith
  have hm : (1 - 2 * η) * Wi ≤ (Mik + Mki) / 2 := by
    have e1 := (abs_le.1 hEik).1
    have e2 := (abs_le.1 hEki).1
    have e3 : K' * F.q ^ 2 * T.γ n * Wi * W = (A * T.γ n * W) * Wi := by subst hAdef; ring
    have e4 : K' * F.q ^ 2 * T.γ n * W * Wi = (A * T.γ n * W) * Wi := by subst hAdef; ring
    have e5 := mul_le_mul_of_nonneg_right hγWi hWi0.le
    have r1 : η / 2 * Wi = η * Wi / 2 := by ring
    have r2 : (1 - 2 * η) * Wi = Wi - 2 * (η * Wi) := by ring
    have r3 : 0 ≤ η * Wi := by positivity
    rw [hMik, hMki]
    linarith
  -- `M_kk ≤ X` with `γ A X ≤ 1/4`
  set L := P.width n
  have hL : L ≤ |P.hyp.lo n| + |P.hyp.hi n| := by
    have hw : L = Real.log (P.root n 1) - tK := by
      rw [show L = P.width n from rfl, width, Real.log_div hpos.1.ne' hpos.2.ne']
    rw [hw]
    have := le_abs_self (P.hyp.hi n); have := neg_abs_le (P.hyp.lo n)
    linarith [htH.2, htK.1]
  set X := (1 + η) * L + A * T.γ n * W * W
  have hMkkX : Mkk ≤ X := by
    have := (hf k hk).2
    have e := (abs_le.1 hEkk).2
    have : K' * F.q ^ 2 * T.γ n * W * W = A * T.γ n * W * W := by subst hAdef; ring
    linarith
  have hγX : A * T.γ n * X ≤ 1 / 4 := by
    have hLγ : T.γ n * L ≤ δ' := (mul_le_mul_of_nonneg_left hL hγ.le).trans hsmall
    have h1' : A * T.γ n * ((1 + η) * L) ≤ (1 + η) * (A * δ') := by
      have := mul_le_mul_of_nonneg_left hLγ hA
      nlinarith
    have h2' : A * T.γ n * (A * T.γ n * W * W) = (A * (T.γ n * W)) ^ 2 := by ring
    have h3' : A * (T.γ n * W) ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left hγW hA; linarith
    have h4' : 0 ≤ A * (T.γ n * W) := by positivity
    have : A * T.γ n * X = A * T.γ n * ((1 + η) * L) + A * T.γ n * (A * T.γ n * W * W) := by
      rw [show X = (1 + η) * L + A * T.γ n * W * W from rfl]; ring
    have h5 : (A * (T.γ n * W)) ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ h4' h3' 2
    have h6 : (1 + η) * (A * δ') ≤ (1 + η) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hAδ' (by positivity)
    have h7 : (1 + η) * (1 / 8) + (η / 2) ^ 2 ≤ 1 / 4 := by rw [hηdef]; norm_num
    linarith
  -- the `2 × 2` minor: `M_ii M_kk ≥ m²`, with `M_kk > 0`
  set m := (Mik + Mki) / 2
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos (by rw [hηdef]; norm_num) hWi0) hm
  have hq' : ∀ α β : ℝ, 0 ≤ α * α * Mii + 2 * α * β * m + β * β * Mkk := fun α β => by
    have := hq α β; simp only [m]; linarith
  have hMkk0 : 0 < Mkk := by
    by_contra h
    push_neg at h
    have := hq' 1 (-(Mii + 1) / (2 * m))
    have e : 1 * 1 * Mii + 2 * 1 * (-(Mii + 1) / (2 * m)) * m = -1 := by field_simp; ring
    nlinarith [mul_self_nonneg (-(Mii + 1) / (2 * m))]
  have hminor : m * m ≤ Mii * Mkk := by
    have := hq' Mkk (-m)
    have h' : 0 ≤ Mkk * (Mii * Mkk - m * m) := by nlinarith
    nlinarith [(mul_nonneg_iff_of_pos_left hMkk0).1 h']
  have hMii0 := hdiag i hi
  -- conclusion: `M_ii ≥ E_ii`
  have hX0 : 0 < X := lt_of_lt_of_le hMkk0 hMkkX
  have hm2 : (3 / 4) ^ 2 * Wi ^ 2 ≤ m * m := by
    have : (3 / 4) * Wi ≤ m := le_trans (by rw [hηdef]; norm_num) hm
    nlinarith
  have hEii' : P.compE n P.sites i i tK ≤ A * T.γ n * Wi ^ 2 := by
    have := (abs_le.1 hEii).2
    have : K' * F.q ^ 2 * T.γ n * Wi * Wi = A * T.γ n * Wi ^ 2 := by subst hAdef; ring
    linarith
  have hfin : X * P.compE n P.sites i i tK ≤ X * Mii := by
    have h1' : X * (A * T.γ n * Wi ^ 2) ≤ 1 / 4 * Wi ^ 2 := by
      have := mul_le_mul_of_nonneg_right hγX (sq_nonneg Wi)
      nlinarith
    have h2' : Mii * Mkk ≤ Mii * X := mul_le_mul_of_nonneg_left hMkkX hMii0
    nlinarith [mul_le_mul_of_nonneg_left hEii' hX0.le]
  have := le_of_mul_le_mul_left hfin hX0
  linarith

/-- Every separate root in the window lies in the root interval `[K_*, H] = [H_{|G|}, H_1]`. -/
theorem sep_mem_rootInterval_of_window
    (hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
      P.hyp.lo n ≤ Real.log (P.sep n i) ∧ Real.log (P.sep n i) ≤ P.hyp.hi n) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
      P.root n P.sites.card ≤ P.sep n i ∧ P.sep n i ≤ P.root n 1 := by
  obtain ⟨K, hK⟩ := P.compF_deriv P.sites subset_rfl
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  filter_upwards [hK (1 / 2) (by norm_num), P.compF_sep, P.compF_endpoints (η := 1 / 2)
    (by norm_num) (by norm_num), P.compF_bottom_nonpos, P.root_log_mem_window, P.root_pos',
    P.hyp.sep_pos, hsep] with n hder hzero hend hbot hwin hpos hsp hsw i hi
  have hmono := strictMonoOn_of_abs_deriv_sub_one_le (f := P.compF n i) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun t ht => (hder t ht i hi).1)
  have hp : Real.log (P.sep n i) ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := hsw i hi
  have htH := hwin 1 le_rfl h1
  have htK := hwin _ h1 le_rfl
  have hf0 := hzero i hi
  constructor
  · rw [← Real.log_le_log_iff hpos.2 (hsp i hi)]
    by_contra h
    push_neg at h
    have := hmono hp htK h
    linarith [hbot i hi]
  · rw [← Real.log_le_log_iff (hsp i hi) hpos.1]
    by_contra h
    push_neg at h
    have := hmono htH hp h
    linarith [(hend i hi).1]

/-! ### The interfaces -/

/-- Every separate root lies in the root interval `[K_*, H] = [H_{|G|}, H_1]`. -/
theorem sep_mem_rootInterval : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
    P.root n P.sites.card ≤ P.sep n i ∧ P.sep n i ≤ P.root n 1 :=
  P.sep_mem_rootInterval_of_window P.hyp.sep_window

/-- `W_* ≤ (1 + o(1)) L`: at the bottom crossing `K_*`, every pair has
`K(K_* D_ik) ≤ (1 + ε) L + ε`, `L = log(H/K_*)`. -/
theorem wstar_le : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, ∀ k ∈ P.sites, i ≠ k →
    besselK0 (P.root n P.sites.card * C.dist n i k) ≤ (1 + ε) * P.width n + ε :=
  P.wstar_le_node

end TreeNode

end LTFixedRank
