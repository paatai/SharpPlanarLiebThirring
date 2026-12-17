import LTFixedRank.Tree.Completions.Bridge
import LTFixedRank.Tree.Terminal
import LTFixedRank.Tree.NodeLimits
import LTFixedRank.Tree.Termination.Terminal
import LTFixedRank.Tree.Completions.Record

/-!
# The terminal margin of a node

Paper, Section 6.4, `(boundedmargin)`, applied to a terminal node of the tree. A node of bounded
width whose scaled distances `K_* D_{ik}` diverge has, through its completion data
(`NodeCompletion`), `𝔘`-eventually a `TerminalHyp` in `K_*` units (`terminalHyp_of_node`);
`bounded_margin` then gives
`c r Σ_i Σ_{k ≠ i} K(p_i D_{ik})² ≤ Σ_i (p_i/K_*)^r - Σ_k (H_k/K_*)^r = K_*^{-r} Q`,
and `K_*^r → 1` (the node window has `γ |t| → 0`) returns to the original units.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

theorem TreeNode.sum_sites_eq (N : TreeNode C) (g : Fin F.q → ℝ) :
    ∑ i ∈ N.sites, g i = ∑ a : Fin N.sites.card, g (NodeCompletion.site (N := N) a) := by
  have hmap := Finset.map_orderEmbOfFin_univ N.sites (rfl : N.sites.card = N.sites.card)
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

theorem TreeNode.exists_site (N : TreeNode C) {i : Fin F.q} (hi : i ∈ N.sites) :
    ∃ a : Fin N.sites.card, NodeCompletion.site (N := N) a = i := by
  refine ⟨(N.sites.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  simp only [NodeCompletion.site]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem TreeNode.site_mem (N : TreeNode C) (a : Fin N.sites.card) :
    NodeCompletion.site (N := N) a ∈ N.sites := Finset.orderEmbOfFin_mem _ _ _

theorem TreeNode.site_injective (N : TreeNode C) :
    Function.Injective (NodeCompletion.site (N := N)) :=
  (N.sites.orderEmbOfFin rfl).injective

/-- `K_*^r → 1` on a node. -/
theorem TreeNode.bottom_rpow_tendsto (N : TreeNode C)
    (hle : ∀ᶠ n in (𝔘 : Filter ℕ), N.bottom n ≤ N.root n 1) :
    Tendsto (fun n => N.bottom n ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  have hcard : 1 ≤ N.sites.card := Finset.card_pos.2 N.hyp.nonempty
  have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < N.bottom n := by
    filter_upwards [N.hyp.root_pos] with n h; exact h _ hcard le_rfl
  have hlog : Tendsto (fun n => Exps.r (T.γ n) * Real.log (N.bottom n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have hw := N.hyp.small_window
    have h2 : Tendsto (fun n => 2 * (T.γ n * (|N.hyp.lo n| + |N.hyp.hi n|))) (𝔘 : Filter ℕ)
        (𝓝 0) := by simpa using hw.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [N.hyp.window, hle, hpos, N.hyp.root_pos] with n hwin hle hp hr
    have h1 := hr 1 le_rfl hcard
    have hl : Real.log (N.bottom n) ≤ Real.log (N.root n 1) := Real.log_le_log hp hle
    simp only [TreeNode.bottom] at hl hp ⊢
    have hlo : N.hyp.lo n ≤ Real.log (N.root n N.sites.card) := by linarith [hwin.1]
    have hhi : Real.log (N.root n N.sites.card) ≤ N.hyp.hi n := by linarith [hwin.2]
    have habs : |Real.log (N.root n N.sites.card)| ≤ |N.hyp.lo n| + |N.hyp.hi n| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (N.hyp.lo n), abs_nonneg (N.hyp.hi n)]
      · linarith [le_abs_self (N.hyp.hi n), abs_nonneg (N.hyp.lo n)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (r_pos n)]
    simp only [Exps.r]
    have := T.γ_pos n
    nlinarith
  have := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [hpos] with n hp
  simp only [Function.comp_def]
  rw [Real.rpow_def_of_pos hp, mul_comm]

/-- The terminal margin from completion data. -/
theorem node_margin_of_completion (N : TreeNode C) (P : NodeCompletion N) (h2 : 2 ≤ N.sites.card)
    (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B)
    (hd : ∀ a b, a ≠ b → Tendsto (fun n => N.bottom n * N.dist n a b) (𝔘 : Filter ℕ) atTop) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c * Exps.r (T.γ n) * ∑ i ∈ N.sites,
      ∑ k ∈ N.sites.erase i, besselK0 (N.sep n i * ‖C.x n i - C.x n k‖) ^ 2 ≤ N.Q n := by
  classical
  have hcard : 1 ≤ N.sites.card := by omega
  -- the width is bounded
  have hwidth : IsBdd N.width := by
    obtain ⟨B, hB⟩ := hB
    refine ⟨max B 0, ?_⟩
    filter_upwards [hB, P.root_mem, N.hyp.root_pos] with n hb hm hp
    have h1 := hp 1 le_rfl hcard
    have hK := hp _ hcard le_rfl
    have hle := (hm 1 (Finset.mem_Icc.2 ⟨le_rfl, hcard⟩)).1
    have h0 : 0 ≤ N.width n := by
      simp only [TreeNode.width]
      exact Real.log_nonneg ((le_div_iff₀ hK).2 (by linarith))
    rw [abs_of_nonneg h0]; exact le_max_of_le_left hb
  -- the scaled distances diverge
  have hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k →
      1 ≤ N.root n N.sites.card * ‖C.x n i - C.x n k‖ := by
    have : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b : Fin N.sites.card, a ≠ b →
        1 ≤ N.bottom n * N.dist n a b :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
        by_cases hab : a = b
        · exact Eventually.of_forall fun n h => absurd hab h
        · filter_upwards [(hd a b hab).eventually_ge_atTop 1] with n hn _; exact hn
    filter_upwards [this] with n h i hi k hk hik
    obtain ⟨a, rfl⟩ := N.exists_site hi
    obtain ⟨b, rfl⟩ := N.exists_site hk
    exact h a b (fun h' => hik (congrArg _ h'))
  obtain ⟨B', hB', β, hβ, hβ1, Cc, hCc, hT⟩ := terminalHyp_of_node N P hwidth hsep
  obtain ⟨c, hc, γ₀, hγ₀, ε₀, hε₀, d₀, hBM⟩ := bounded_margin N.sites.card h2 hB' hβ hβ1 hCc
  refine ⟨c / 2, half_pos hc, ?_⟩
  have hD : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b : Fin N.sites.card, a ≠ b →
      d₀ ≤ NodeCompletion.DT (N := N) n a b :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
      by_cases hab : a = b
      · exact Eventually.of_forall fun n h => absurd hab h
      · filter_upwards [(hd a b hab).eventually_ge_atTop d₀] with n hn _; exact hn
  have hKle : ∀ᶠ n in (𝔘 : Filter ℕ), N.bottom n ≤ N.root n 1 := by
    filter_upwards [P.root_mem] with n h
    exact (h 1 (Finset.mem_Icc.2 ⟨le_rfl, hcard⟩)).1
  have hKr := (N.bottom_rpow_tendsto hKle).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hγ₀' : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < γ₀ := T.γ_lim (Iio_mem_nhds hγ₀)
  have hγ2 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 / 2 := T.γ_lim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hT ε₀ hε₀, hγ₀', hγ2, hD, hKr, N.hyp.root_pos, N.hyp.sep_pos, P.root_mem,
    N.hyp.window, P.null_eq] with n hTn hγ hγ2 hD hKr hrp hsp hrm hwin hnull
  set r := Exps.r (T.γ n) with hr_def
  have hr := r_pos (T := T) n
  have hr1 : r ≤ 1 := by simp only [hr_def, Exps.r]; linarith
  have hm := hBM r (T.γ n) ε₀ (NodeCompletion.ℓT (N := N) n) (NodeCompletion.DT (N := N) n)
    (P.fT n) (P.cT n) (P.ET n) (NodeCompletion.ZT (N := N) n) hr hr1 (T.γ_pos n) hγ.le
    hε₀.le le_rfl hD hTn
  set K := N.root n N.sites.card with hK_def
  have hK : 0 < K := hrp _ hcard le_rfl
  have hL : NodeCompletion.logKstar (N := N) n = Real.log K := rfl
  -- the left side
  have hsite_sep : ∀ a, 0 < N.sep n (NodeCompletion.site (N := N) a) := fun a =>
    hsp _ (N.site_mem a)
  have hprod : ∀ a b, Real.exp (NodeCompletion.ℓT (N := N) n a) *
      NodeCompletion.DT (N := N) n a b = N.sep n (NodeCompletion.site (N := N) a) *
        ‖C.x n (NodeCompletion.site (N := N) a) - C.x n (NodeCompletion.site (N := N) b)‖ := by
    intro a b
    simp only [NodeCompletion.ℓT, NodeCompletion.DT, hL]
    rw [Real.exp_sub, Real.exp_log (hsite_sep a), Real.exp_log hK]
    field_simp
    rfl
  have hLHS : ∑ a, ∑ b ∈ Finset.univ.erase a, besselK0 (Real.exp (NodeCompletion.ℓT (N := N) n a) *
      NodeCompletion.DT (N := N) n a b) ^ 2 = ∑ i ∈ N.sites, ∑ k ∈ N.sites.erase i,
        besselK0 (N.sep n i * ‖C.x n i - C.x n k‖) ^ 2 := by
    rw [N.sum_sites_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [NodeCompletion.sum_erase_site (fun k => besselK0 (N.sep n (NodeCompletion.site (N := N) a) *
      ‖C.x n (NodeCompletion.site (N := N) a) - C.x n k‖) ^ 2) a]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hprod]
  -- the right side
  have hexp : ∀ x : ℝ, 0 < x → Real.exp (r * (Real.log x - Real.log K)) = x ^ r / K ^ r := by
    intro x hx
    rw [mul_sub, Real.exp_sub, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hK, mul_comm r,
      mul_comm r]
  have hsepsum : ∑ a, Real.exp (r * NodeCompletion.ℓT (N := N) n a) =
      (∑ i ∈ N.sites, N.sep n i ^ r) / K ^ r := by
    rw [N.sum_sites_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [NodeCompletion.ℓT, hL]
    exact hexp _ (hsite_sep a)
  have hH : ∀ k ∈ Finset.Icc 1 N.sites.card, 0 < N.root n k := fun k hk => by
    rw [Finset.mem_Icc] at hk; exact hrp k hk.1 hk.2
  have hnullk : ∀ t ∈ NodeCompletion.ZT (N := N) n,
      (chargeNullity (P.fT n) (P.cT n) (P.ET n) t : ℝ) =
        (((Finset.Icc 1 N.sites.card).filter
          fun k => Real.log (N.root n k) - Real.log K = t).card : ℝ) := by
    intro t ht
    simp only [NodeCompletion.ZT, Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    have hk' := Finset.mem_Icc.1 hk
    have hmem : ((Real.log (N.root n k) : ℝ) : ℂ) ∈ nodeStrip N P.β n := by
      have h1 := (hrm k hk).1
      have h2 := (hrm k hk).2
      have hl1 : Real.log K ≤ Real.log (N.root n k) := Real.log_le_log hK h1
      have hl2 : Real.log (N.root n k) ≤ Real.log (N.root n 1) :=
        Real.log_le_log (hH k hk) h2
      have hlK1 : Real.log K ≤ Real.log (N.root n 1) := hl1.trans hl2
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.ofReal_re]; linarith [hwin.1]
      · simp only [Complex.ofReal_re]; linarith [hwin.2]
      · simp only [Complex.ofReal_im, abs_zero]; exact P.β_pos
    have hz : (((Real.log (N.root n k) - NodeCompletion.logKstar (N := N) n : ℝ) : ℂ) +
        ((NodeCompletion.logKstar (N := N) n : ℝ) : ℂ)) = ((Real.log (N.root n k) : ℝ) : ℂ) := by
      push_cast; ring
    have hM : chargeMatrix (P.fT n) (P.cT n) (P.ET n)
        ((Real.log (N.root n k) - NodeCompletion.logKstar (N := N) n : ℝ) : ℂ) =
        chargeMatrix (fun i => P.f n (N.sites.orderEmbOfFin rfl i))
          (fun i k => P.c n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
          (fun i k => P.E n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
          ((Real.log (N.root n k) : ℝ) : ℂ) := by
      ext i i'
      simp only [chargeMatrix, Matrix.of_apply, NodeCompletion.fT, NodeCompletion.cT,
        NodeCompletion.ET, NodeCompletion.site]
      rw [hz]
    have e1 : chargeNullity (P.fT n) (P.cT n) (P.ET n)
        ((Real.log (N.root n k) - NodeCompletion.logKstar (N := N) n : ℝ) : ℂ) =
        chargeNullity (fun i => P.f n (N.sites.orderEmbOfFin rfl i))
          (fun i k => P.c n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
          (fun i k => P.E n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
          ((Real.log (N.root n k) : ℝ) : ℂ) := by
      unfold chargeNullity; rw [hM]
    rw [e1, hnull _ hmem, hL]
    congr 2
    ext k'
    simp only [Finset.mem_filter]
    constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> linarith [h.2]
  have hrootsum : ∑ t ∈ NodeCompletion.ZT (N := N) n,
      (chargeNullity (P.fT n) (P.cT n) (P.ET n) t : ℝ) * Real.exp (r * t) =
      (∑ k ∈ Finset.Icc 1 N.sites.card, N.root n k ^ r) / K ^ r := by
    rw [Finset.sum_congr rfl fun t ht => by rw [hnullk t ht]]
    have hmaps : ∀ k ∈ Finset.Icc 1 N.sites.card,
        Real.log (N.root n k) - Real.log K ∈ NodeCompletion.ZT (N := N) n := fun k hk => by
      simp only [NodeCompletion.ZT, Finset.mem_image, hL]; exact ⟨k, hk, rfl⟩
    calc ∑ t ∈ NodeCompletion.ZT (N := N) n, (((Finset.Icc 1 N.sites.card).filter
          fun k => Real.log (N.root n k) - Real.log K = t).card : ℝ) * Real.exp (r * t)
        = ∑ t ∈ NodeCompletion.ZT (N := N) n, ∑ k ∈ (Finset.Icc 1 N.sites.card).filter
            (fun k => Real.log (N.root n k) - Real.log K = t),
              Real.exp (r * (Real.log (N.root n k) - Real.log K)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2],
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.Icc 1 N.sites.card, Real.exp (r * (Real.log (N.root n k) - Real.log K)) :=
          Finset.sum_fiberwise_of_maps_to hmaps _
      _ = (∑ k ∈ Finset.Icc 1 N.sites.card, N.root n k ^ r) / K ^ r := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun k hk => hexp _ (hH k hk)
  rw [hLHS, hsepsum, hrootsum, ← sub_div] at hm
  have hKr0 : 0 < K ^ r := Real.rpow_pos_of_pos hK r
  rw [le_div_iff₀ hKr0] at hm
  have hS0 : 0 ≤ ∑ i ∈ N.sites, ∑ k ∈ N.sites.erase i,
      besselK0 (N.sep n i * ‖C.x n i - C.x n k‖) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hX := mul_nonneg (mul_nonneg hc.le hr.le) hS0
  have hKr' : 1 / 2 < K ^ r := hKr
  simp only [TreeNode.Q]
  nlinarith

/-- Every node carries completion data (paper, Section 6.1, applied to the node's blocks):
the charge matrix `M = -diag f + [c] + E` with its strip, slope, column and inertia properties. -/
theorem node_completion (N : TreeNode C) : Nonempty (NodeCompletion N) :=
  N.nonempty_nodeCompletion

/-- The terminal margin of a node of bounded width with diverging scaled distances. -/
theorem node_margin (N : TreeNode C) (h2 : 2 ≤ N.sites.card)
    (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B)
    (hd : ∀ a b, a ≠ b → Tendsto (fun n => N.bottom n * N.dist n a b) (𝔘 : Filter ℕ) atTop) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c * Exps.r (T.γ n) * ∑ i ∈ N.sites,
      ∑ k ∈ N.sites.erase i, besselK0 (N.sep n i * ‖C.x n i - C.x n k‖) ^ 2 ≤ N.Q n := by
  obtain ⟨P⟩ := node_completion N
  exact node_margin_of_completion N P h2 hB hd

end LTFixedRank
