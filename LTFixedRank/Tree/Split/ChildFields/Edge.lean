import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.Edge.Scalar
import LTFixedRank.Tree.Split.ChildFields.Edge.Gain
import LTFixedRank.Tree.Split.ChildFields.Node
import LTFixedRank.Tree.Split.ChildFields.D0

/-!
# The child construction: `child_edge`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildEdge` and `EvLarge`.

* The mark exists: the child's separate root `p_i^G` lies above `H^G_{|G|} ≥ e^{lo + 1}` (endpoint
  argument on the child node), the child scalar has slope `≥ 1/2`, and the unshifted scalar is
  at most `(1 - δ)` times the shifted one plus `4 C_δ d⁰` (`compScalar_smul_le`, `d⁰ → 0`); so the
  eliminated block has an eigenvalue `≥ 1` at `log p_i^G - 1/2`, and at the last such time
  `t* = log b_{i,G}` its scalar is `≤ 0`.
* The signed gain (`markScalar_gain`) gives `f_i(t*) ≤ -α₀ L⁻¹ Σ_f K(b D_if)²`; the parent slope
  `1 ± 1/2` with `f_i(log p_i^P) = 0` gives `t* ≤ log p_i^P` and
  `log p_i^P - t* ≥ (2/3) α₀ L⁻¹ Σ_f K²`.
* `p^r - b^r ≥ b^r r log(p/b)` and `b^r ≥ 1/2` (`γ |t| → 0` on the window).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

set_option maxHeartbeats 1600000 in
/-- On the fresh restriction `F ∪ {i}`: `f_i^{F,0} - f_i = m*(M_FF + b₀ L)⁻¹ m - E_ii`
(two orders of Schur complementation), `‖E_{Fi}‖ ≤ C γ L w_i^*`, `E_ii ≤ C γ (w_i^*)²`,
`c_fi = (1 + o(1)) K(u D_fi)`, `‖M_FF‖ ≤ C L < b₀ L / 2`, so `f_i^{F,0} - f_i ≥ c L⁻¹ Σ_f K²`
(`dotProduct_le_mul_inv`). Integrate the parent slope from `b_{i,G}` to `p_i^P`,
`b^r = 1 + o(1)`. -/
theorem child_edge : EvLarge fun b₀ Cδ C' => ChildEdge P E y b₀ := by
  obtain ⟨B1, hB1⟩ := child_isNode hL hy
  obtain ⟨B3, hB3⟩ := markScalar_gain hL hy
  refine ⟨max B1 (max B3 1), fun b₀ hb₀ => ?_⟩
  obtain ⟨D1, hD1⟩ := hB1 b₀ (le_of_max_le_left hb₀)
  have hgain := hB3 b₀ (le_of_max_le_left (le_of_max_le_right hb₀))
  have hb1 : 1 ≤ b₀ := le_of_max_le_right (le_of_max_le_right hb₀)
  refine ⟨max D1 0, fun Cδ hCδ => ?_⟩
  have hCδ0 : 0 ≤ Cδ := le_of_max_le_right hCδ
  obtain ⟨E1, hE1⟩ := hD1 Cδ (le_of_max_le_left hCδ)
  refine ⟨E1, fun C' hC' => ?_⟩
  obtain ⟨h, hA, hw, hμ, -, hlo, hhi⟩ := hE1 C' hC'
  let N : TreeNode C := ⟨childSites P E y, sep P E y b₀ Cδ, root P E y b₀ Cδ, h⟩
  have hNh : N.hyp = h := rfl
  set α₀ : ℝ := (64 * ((F.q : ℝ) + 1) * b₀)⁻¹
  have hα₀ : 0 < α₀ := by positivity
  refine ⟨⟨α₀ / 3, by positivity, (Filter.eventually_all_finset _).2 fun i hiG => ?_⟩⟩
  have hiP : i ∈ P.sites := edge_childSites_subset hiG
  have hcard : 1 ≤ (childSites P E y).card := Finset.card_pos.2 ⟨i, hiG⟩
  have hd0 := (ChildD0.d0_tendsto P E y hL).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (64 * (Cδ + 1)) by positivity))
  filter_upwards [h.window, N.sep_mem_rootInterval, h.root_pos, h.sep_window,
    ChildGeom.eventually_compF_slope (P := N) (show (0 : ℝ) < 1 / 2 by norm_num), N.compF_sep,
    h.neutral (1 / 4) (by norm_num), hd0, T.γ_lim (Iic_mem_nhds one_pos), P.mass_ge,
    hgain i hiG, P.compF_sep, ChildGeom.eventually_compF_slope (P := P)
      (show (0 : ℝ) < 1 / 2 by norm_num), P.hyp.sep_window,
    ChildGeom.child_window_subset E y hL hy, P.hyp.sep_pos, h.smooth,
    P.hyp.small_window.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    ChildGeom.eventually_width_pos hL]
    with n hwin hsri hrp hsw hNsl hNsep hneu hd0n hγ1 hmass hgn hPsep hPsl hPsw hsub hPpos
      hsm hsmall hL0
  rw [hlo, hhi] at hwin hsw hneu
  rw [hlo, hhi] at hsm
  have hγ0 : 0 < T.γ n := T.γ_pos n
  set lo' := lo P E y n
  set hi' := hi P E y n
  -- the child data at site `i`
  set w := P.hyp.w n i
  have hwn : ‖w‖ = 1 := P.hyp.norm_w n i
  set m := chargeWeight (P.hyp.μ n) i i
  have hμpos : 0 < P.hyp.μ n i := lt_of_lt_of_le (by positivity) (hmass i hiP)
  have hm_eq : m = P.hyp.μ n i / (2 * Real.pi) := TreeNode.chargeWeight_self (P := P) hμpos
  have hmγ : T.γ n ≤ m := by
    rw [hm_eq, le_div_iff₀ (by positivity)]; linarith [hmass i hiP]
  have hm0 : 0 < m := lt_of_lt_of_le hγ0 hmγ
  set δ := Cδ * T.γ n * d0 P E y n
  have hd00 : 0 ≤ d0 P E y n := by
    unfold d0
    exact mul_nonneg (inv_nonneg.2 hL0.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hγ1' : T.γ n ≤ 1 := hγ1
  have hδ0 : 0 ≤ δ := by positivity
  have hd0s : (Cδ + 1) * d0 P E y n ≤ 1 / 64 := by
    rw [lt_div_iff₀ (by positivity)] at hd0n; linarith
  have hδ_le : δ ≤ 1 / 2 := by
    have : δ ≤ (Cδ + 1) * d0 P E y n := by
      simp only [δ]
      have : Cδ * T.γ n ≤ Cδ + 1 := by nlinarith
      nlinarith
    linarith
  set c := 1 - δ
  have hc12 : 1 / 2 ≤ c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  have hc0 : c ≠ 0 := by linarith
  have helim : ∀ t, elimBlock P E y b₀ n i i t = c • block P E y b₀ Cδ n i i t := fun t => by
    rw [block, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  -- symmetry, compactness, neutral bounds
  have hsymB : ∀ t, (block P E y b₀ Cδ n i i t).IsSymmetric := fun t x z => by
    have := h.symm n i i t x z
    rw [hA] at this
    exact this
  have hcptB : ∀ t, IsCompactOperator (block P E y b₀ Cδ n i i t) := fun t => by
    have := h.compact n i i t
    rw [hA] at this
    exact this
  have hsymE : ∀ t, (elimBlock P E y b₀ n i i t).IsSymmetric := fun t x z => by
    rw [helim]
    change ⟪(c • block P E y b₀ Cδ n i i t) x, z⟫_ℝ = ⟪x, (c • block P E y b₀ Cδ n i i t) z⟫_ℝ
    have h1 := hsymB t x z
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, h1]
  have hcptE : ∀ t, IsCompactOperator (elimBlock P E y b₀ n i i t) := fun t => by
    rw [helim]; exact (hcptB t).smul c
  have hneuB : ∀ t ∈ Set.Icc lo' hi', ‖neutralProj w ∘L block P E y b₀ Cδ n i i t‖ ≤ 1 / 4 :=
    fun t ht => by
      have := hneu t ht i hiG
      rw [hA, hw] at this
      exact this
  have hneuE : ∀ t ∈ Set.Icc lo' hi', ‖neutralProj w ∘L elimBlock P E y b₀ n i i t‖ ≤ 1 / 2 :=
    fun t ht => by
      rw [helim, ContinuousLinearMap.comp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < c)]
      have := hneuB t ht
      nlinarith [norm_nonneg (neutralProj w ∘L block P E y b₀ Cδ n i i t)]
  have hDE : ∀ t ∈ Set.Icc lo' hi', IsUnit (neutralOp w (elimBlock P E y b₀ n i i t)) :=
    fun t ht => CompScalar.isUnit_neutralOp hwn (hneuE t ht)
  have hDB : ∀ t ∈ Set.Icc lo' hi', IsUnit (neutralOp w (block P E y b₀ Cδ n i i t)) :=
    fun t ht => CompScalar.isUnit_neutralOp hwn ((hneuB t ht).trans (by norm_num))
  -- the child scalar is `compScalar` of the shifted block
  have hNf : ∀ t, N.compF n i t = compScalar m w (block P E y b₀ Cδ n i i t) := fun t => by
    simp only [TreeNode.compF, TreeNode.zeta, compScalar, hNh, hA, hw, hμ]
    rfl
  -- the separate root of the child
  set s := Real.log (sep P E y b₀ Cδ n i)
  have hrpos := hrp (childSites P E y).card hcard le_rfl
  have hs_lo : lo' + 1 ≤ s := by
    have h1 := (hsri i hiG).1
    exact hwin.1.trans (Real.log_le_log hrpos h1)
  have hs_hi : s ≤ hi' := (hsw i hiG).2
  have hNs : N.compF n i s = 0 := hNsep i hiG
  set t₀ := s - 1 / 2
  have ht₀ : t₀ ∈ Set.Icc lo' hi' := ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  have hNt₀ : N.compF n i t₀ ≤ -(1 / 4) := by
    have hmv := (ChildGeom.mvt_bounds (f := N.compF n i) (a := t₀) (b := s)
      (by simp only [t₀]; linarith) fun x hx => hNsl i hiG x
        (by rw [show N.hyp.lo = lo P E y from hlo, show N.hyp.hi = hi P E y from hhi]
            exact ⟨by linarith [hx.1, ht₀.1], by linarith [hx.2]⟩)).1
    rw [hNs] at hmv
    simp only [t₀] at hmv
    linarith
  -- the eliminated block has an eigenvalue `≥ 1` at `t₀`
  have hζ := (compVec_spec hwn (hneuB t₀ ht₀) (by norm_num)).2.2
  have hcmp := CompScalar.compScalar_smul_le hwn hm0 (B' := block P E y b₀ Cδ n i i t₀)
    (c := c) (by rw [← helim]; exact hsymE t₀) (by rw [← helim]; exact hneuE t₀ ht₀)
    (hDB t₀ ht₀)
  rw [← helim, ← hNf] at hcmp
  have hg₀ : compScalar m w (elimBlock P E y b₀ n i i t₀) ≤ 0 := by
    have h1 : (1 - c) * ‖compVec w (block P E y b₀ Cδ n i i t₀)‖ ^ 2 / m ≤ 1 / 16 := by
      have hn2 : ‖compVec w (block P E y b₀ Cδ n i i t₀)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (compVec w (block P E y b₀ Cδ n i i t₀))]
      rw [div_le_iff₀ hm0]
      have : 1 - c = δ := by simp only [c]; ring
      rw [this]
      have hδm : δ ≤ Cδ * d0 P E y n * m := by
        simp only [δ]
        have := mul_le_mul_of_nonneg_left hmγ (mul_nonneg hCδ0 hd00)
        nlinarith
      nlinarith
    nlinarith
  have heig₀ : 1 ≤ eig (elimBlock P E y b₀ n i i t₀) 1 :=
    CompScalar.one_le_eig_of_compScalar_nonpos hwn (hDE t₀ ht₀) hm0 hg₀
  -- continuity of the eliminated block on the child window
  obtain ⟨U, hUo, hWU, hUsm⟩ := hsm
  have hcontB : ContinuousOn (block P E y b₀ Cδ n i i) (Set.Icc lo' hi') := by
    have := (hUsm i hiG i hiG).continuousOn.mono hWU
    rw [hA] at this
    exact this
  have hcontE : ContinuousOn (elimBlock P E y b₀ n i i) (Set.Icc lo' hi') := by
    have : elimBlock P E y b₀ n i i = fun t => c • block P E y b₀ Cδ n i i t := funext helim
    rw [this]; exact hcontB.const_smul c
  have hlohi : lo' ≤ hi' := ht₀.1.trans ht₀.2
  obtain ⟨htsI, -, heigts⟩ := crossTime_one_le hlohi (continuousOn_eig hcontE 1) ht₀ heig₀
  set ts := crossTime (fun t => elimBlock P E y b₀ n i i t) 1 lo' hi'
  have hmark : mark P E y b₀ n i = Real.exp ts := rfl
  have hgts : markScalar P E y b₀ n i ts ≤ 0 :=
    CompScalar.compScalar_nonpos hwn (hsymE ts) (hneuE ts htsI) (hcptE ts) hm0 heigts
  -- the signed gain at `t*`
  set X := α₀ / P.width n *
    ∑ f ∈ fastSites P E y, besselK0 (Real.exp ts * ‖C.x n i - C.x n f‖) ^ 2
  have hX0 : 0 ≤ X := by
    have : 0 ≤ ∑ f ∈ fastSites P E y, besselK0 (Real.exp ts * ‖C.x n i - C.x n f‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hfts : P.compF n i ts ≤ -X := by
    have := hgn ts htsI (hDE ts htsI)
    linarith
  -- the parent slope
  set p := P.sep n i
  have hp0 : 0 < p := hPpos i hiP
  have htsP := hsub htsI
  have hpP : Real.log p ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := hPsw i hiP
  have hfp : P.compF n i (Real.log p) = 0 := hPsep i hiP
  have hslope : ∀ a b, a ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) →
      b ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) → a ≤ b →
      (1 - 1 / 2) * (b - a) ≤ P.compF n i b - P.compF n i a ∧
        P.compF n i b - P.compF n i a ≤ (1 + 1 / 2) * (b - a) :=
    fun a b ha hb hab => ChildGeom.mvt_bounds hab fun x hx =>
      hPsl i hiP x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hts_le : ts ≤ Real.log p := by
    by_contra hlt
    push_neg at hlt
    have := (hslope _ _ hpP htsP hlt.le).1
    rw [hfp] at this
    linarith
  have hgap : X ≤ (3 / 2) * (Real.log p - ts) := by
    have := (hslope _ _ htsP hpP hts_le).2
    rw [hfp] at this
    linarith
  -- powers
  set r := Exps.r (T.γ n)
  have hr : r = 2 * T.γ n := rfl
  have hr0 : 0 < r := by rw [hr]; positivity
  have hpr : p ^ r = Real.exp (Real.log p * r) := Real.rpow_def_of_pos hp0 r
  have hbr : mark P E y b₀ n i ^ r = Real.exp (ts * r) := by
    rw [hmark, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hbig : 1 / 2 ≤ Real.exp (ts * r) := by
    have habs : |ts| ≤ |P.hyp.lo n| + |P.hyp.hi n| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (P.hyp.lo n), abs_nonneg (P.hyp.hi n), htsP.1]
      · linarith [le_abs_self (P.hyp.hi n), abs_nonneg (P.hyp.lo n), htsP.2]
    have : -(1 / 4) ≤ ts * r := by
      have h1 : |ts * r| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hr0, hr]
        have := mul_le_mul_of_nonneg_left habs hγ0.le
        nlinarith [abs_nonneg ts]
      linarith [neg_abs_le (ts * r)]
    linarith [Real.add_one_le_exp (ts * r)]
  have hexp : Real.exp (ts * r) * (r * (Real.log p - ts)) ≤
      Real.exp (Real.log p * r) - Real.exp (ts * r) := by
    have h1 := Real.add_one_le_exp (Real.log p * r - ts * r)
    have h2 : Real.exp (Real.log p * r) = Real.exp (ts * r) * Real.exp (Real.log p * r - ts * r) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    have := Real.exp_pos (ts * r)
    nlinarith
  rw [hpr, hbr]
  have hlhs : ∑ f ∈ fastSites P E y, α₀ / 3 * r / P.width n *
      besselK0 (mark P E y b₀ n i * ‖C.x n i - C.x n f‖) ^ 2 = r / 3 * X := by
    rw [hmark]
    simp only [X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  rw [hlhs]
  have hd : 0 ≤ Real.log p - ts := by linarith
  calc r / 3 * X ≤ 1 / 2 * (r * (Real.log p - ts)) := by nlinarith
    _ ≤ Real.exp (ts * r) * (r * (Real.log p - ts)) := by
        gcongr
    _ ≤ _ := hexp

end LTFixedRank
