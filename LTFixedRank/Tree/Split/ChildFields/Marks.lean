import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.D0
import LTFixedRank.Tree.Split.ChildFields.Analytic
import LTFixedRank.Tree.Split.ChildFields.Estimates
import LTFixedRank.Tree.Split.ChildFields.Crossings
import LTFixedRank.Tree.Split.ChildFields.Edge
import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Spectral.EigSlope

/-!
# The child construction: `child_marks`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildMarks` and `EvLarge`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

namespace MarksAux

section CrossTime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem crossTime_mem (B : ℝ → H →L[ℝ] H) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    crossTime B k a b ∈ Set.Icc a b := by
  have hbdd : BddAbove (insert a {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}) :=
    ⟨b, fun t ht => by
      rcases ht with rfl | ⟨ht, -⟩
      · exact hab
      · exact ht.2⟩
  exact ⟨le_csSup hbdd (Set.mem_insert _ _), csSup_le (Set.insert_nonempty _ _) fun t ht => by
    rcases ht with rfl | ⟨ht, -⟩
    · exact hab
    · exact ht.2⟩

theorem crossTime_mono {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {B : ℝ → H →L[ℝ] H} {B' : ℝ → H' →L[ℝ] H'} {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, 1 ≤ eig (B t) k → 1 ≤ eig (B' t) k) :
    crossTime B k a b ≤ crossTime B' k a b := by
  refine csSup_le_csSup ⟨b, fun t ht => ?_⟩ (Set.insert_nonempty _ _) ?_
  · rcases ht with rfl | ⟨ht, -⟩
    · exact hab
    · exact ht.2
  · rintro t (rfl | ⟨ht, h1⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨ht, h t ht h1⟩

theorem eig_lt_of_crossTime_lt (B : ℝ → H →L[ℝ] H) (k : ℕ) {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) (hlt : crossTime B k a b < t) : eig (B t) k < 1 := by
  by_contra h
  have hbdd : BddAbove (insert a {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}) :=
    ⟨b, fun t ht => by
      rcases ht with rfl | ⟨ht, -⟩
      · exact hab
      · exact ht.2⟩
  exact absurd (le_csSup hbdd (Set.mem_insert_of_mem _ ⟨ht, not_lt.1 h⟩)) (not_le.2 hlt)

end CrossTime

/-- The top max-min value of a block operator dominates that of each diagonal block. -/
theorem one_le_eig_blockOp {q : ℕ} (A : Fin q → Fin q → L2 →L[ℝ] L2) {G : Finset (Fin q)}
    {i : Fin q} (hi : i ∈ G) (h : 1 ≤ eig (A i i) 1) : 1 ≤ eig (blockOp A G) 1 := by
  have hne : ∃ V : Submodule ℝ L2, Module.finrank ℝ V = 1 := by
    by_contra hne
    rw [eig_of_not_exists hne] at h
    norm_num at h
  have : Nonempty {V : Submodule ℝ L2 // Module.finrank ℝ V = 1} :=
    ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine h.trans (ciSup_le fun V => ?_)
  obtain ⟨x, hx, h0⟩ := exists_ne_zero_of_finrank V.2 le_rfl
  set X : SiteSpace q := SiteSpace.sing i x
  have hX0 : X ≠ 0 := by
    intro hX
    apply h0
    have := congrArg (fun z : SiteSpace q => z i) hX
    simpa [X, SiteSpace.sing_apply] using this
  have hinner : ⟪blockOp A G X, X⟫_ℝ = ⟪A i i x, x⟫_ℝ := by
    rw [inner_blockOp]
    simp only [X, SiteSpace.sing_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h'; exact absurd hi h'
    · intro i' _ hi'; simp [hi']
    · intro h'; exact absurd hi h'
  have hray : rayleigh (A i i) x = rayleigh (blockOp A G) X := by
    unfold rayleigh
    rw [hinner, SiteSpace.norm_sing]
  refine (minRayleigh_le hx h0).trans (hray ▸ ?_)
  refine le_trans ?_ (minRayleigh_le_eig (blockOp A G) (finrank_span_singleton hX0))
  refine le_minRayleigh ⟨X, Submodule.mem_span_singleton_self X, hX0⟩ fun z hz hz0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hc : c ≠ 0 := by rintro rfl; simp at hz0
  rw [rayleigh_smul _ hc]

/-- A vector with Rayleigh quotient `≥ 1/4` for a block that is neutral up to `1/8` has a charge
component `≥ ‖x‖/(8K)`, so `(diagder)` gives the slope `γ/(128K²)`. -/
theorem slope_of_neutral {A A' : L2 →L[ℝ] L2} {w : L2} (hw : ‖w‖ = 1) {K μ γ : ℝ}
    (hK0 : 0 < K) (hK : ‖A‖ ≤ K) (hQ : ‖neutralProj w ∘L A‖ ≤ 1 / 8)
    (hD : ‖A' + (μ / (2 * Real.pi)) • rankOneOp w w‖ ≤ 1 / (128 * K ^ 2) * γ)
    (hγ : 0 < γ) (hμ : γ ≤ μ / (2 * Real.pi)) {x : L2} (hx : x ≠ 0)
    (hR : 1 / 4 ≤ rayleigh A x) : γ / (128 * K ^ 2) ≤ -rayleigh A' x := by
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  set a := ⟪w, x⟫_ℝ with ha
  have hR' : ‖x‖ ^ 2 / 4 ≤ ⟪A x, x⟫_ℝ := by
    unfold rayleigh at hR
    rw [le_div_iff₀ hx2] at hR
    linarith
  -- `⟪A x, x⟫ = a ⟪A x, w⟫ + ⟪Q A x, x⟫`
  have hsplit : ⟪A x, x⟫_ℝ = a * ⟪A x, w⟫_ℝ + ⟪(neutralProj w ∘L A) x, x⟫_ℝ := by
    have : (neutralProj w ∘L A) x = A x - ⟪w, A x⟫_ℝ • w := rfl
    rw [this, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [real_inner_comm w (A x)]
    ring
  have h1 : a * ⟪A x, w⟫_ℝ ≤ |a| * (K * ‖x‖) := by
    calc a * ⟪A x, w⟫_ℝ ≤ |a * ⟪A x, w⟫_ℝ| := le_abs_self _
      _ = |a| * |⟪A x, w⟫_ℝ| := abs_mul _ _
      _ ≤ |a| * (K * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |⟪A x, w⟫_ℝ| ≤ ‖A x‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖x‖) * 1 := by rw [hw]; gcongr; exact A.le_opNorm x
          _ ≤ K * ‖x‖ := by rw [mul_one]; gcongr
  have h2 : ⟪(neutralProj w ∘L A) x, x⟫_ℝ ≤ ‖x‖ ^ 2 / 8 := by
    calc ⟪(neutralProj w ∘L A) x, x⟫_ℝ ≤ ‖neutralProj w ∘L A‖ * ‖x‖ ^ 2 :=
          inner_le_norm_mul_sq _ _
      _ ≤ 1 / 8 * ‖x‖ ^ 2 := by gcongr
      _ = ‖x‖ ^ 2 / 8 := by ring
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha2 : ‖x‖ ^ 2 / (64 * K ^ 2) ≤ a ^ 2 := by
    have h3 : ‖x‖ / (8 * K) ≤ |a| := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : ‖x‖ ^ 2 ≤ 8 * (|a| * (K * ‖x‖)) := by linarith
      have h5 : ‖x‖ * ‖x‖ ≤ (|a| * (8 * K)) * ‖x‖ := by
        calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := by ring
          _ ≤ 8 * (|a| * (K * ‖x‖)) := h6
          _ = _ := by ring
      exact le_of_mul_le_mul_right h5 hxn
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [sq_abs, div_pow] at h4
    calc ‖x‖ ^ 2 / (64 * K ^ 2) = ‖x‖ ^ 2 / (8 * K) ^ 2 := by ring
      _ ≤ a ^ 2 := h4
  -- the derivative form
  have hR1 : ⟪rankOneOp w w x, x⟫_ℝ = a ^ 2 := by
    have : rankOneOp w w x = a • w := rfl
    rw [this, inner_smul_left]
    simp only [conj_trivial, ← ha]
    ring
  have hE : ⟪(A' + (μ / (2 * Real.pi)) • rankOneOp w w) x, x⟫_ℝ ≤
      1 / (128 * K ^ 2) * γ * ‖x‖ ^ 2 :=
    (inner_le_norm_mul_sq _ _).trans (by gcongr)
  have hexp : ⟪(A' + (μ / (2 * Real.pi)) • rankOneOp w w) x, x⟫_ℝ =
      ⟪A' x, x⟫_ℝ + μ / (2 * Real.pi) * a ^ 2 := by
    rw [add_apply, inner_add_left, ContinuousLinearMap.smul_apply,
      inner_smul_left, hR1]
    simp
  have hμa : γ * (‖x‖ ^ 2 / (64 * K ^ 2)) ≤ μ / (2 * Real.pi) * a ^ 2 :=
    mul_le_mul hμ ha2 (by positivity) (hγ.le.trans hμ)
  unfold rayleigh
  rw [neg_div', le_div_iff₀ hx2]
  have : γ / (128 * K ^ 2) * ‖x‖ ^ 2 = γ * (‖x‖ ^ 2 / (64 * K ^ 2)) -
      1 / (128 * K ^ 2) * γ * ‖x‖ ^ 2 := by
    field_simp; ring
  rw [this]
  linarith

/-- The crossing of `s • B` at `1` is at most `(s - 1)/κ` after the crossing of `B`, when `s • B`
decreases at rate `κ` on near-top vectors. -/
theorem crossTime_shift (hnt : Nontrivial L2) (B A : ℝ → L2 →L[ℝ] L2) {s : ℝ} (hs : 1 ≤ s)
    (hAB : ∀ t, A t = s • B t) {lo hi : ℝ} (hlh : lo ≤ hi)
    {U : Set ℝ} (hU : IsOpen U) (hIU : Set.Icc lo hi ⊆ U)
    (hsmooth : ContDiffOn ℝ ⊤ A U) {κ : ℝ} (hκ : 0 < κ)
    (hslope : ∀ t ∈ Set.Icc lo hi, ∀ x : L2, x ≠ 0 → 1 / 4 ≤ rayleigh (A t) x →
      κ ≤ -rayleigh (deriv A t) x)
    (hbig : ∀ t ∈ Set.Icc lo (crossTime A 1 lo hi), 1 / 2 ≤ eig (A t) 1)
    (hcross : eig (A (crossTime A 1 lo hi)) 1 = 1) :
    crossTime A 1 lo hi - crossTime B 1 lo hi ≤ (s - 1) / κ := by
  haveI := hnt
  set tm := crossTime B 1 lo hi
  set ts := crossTime A 1 lo hi
  have hm := crossTime_mem B 1 hlh
  have hsI := crossTime_mem A 1 hlh
  have hs0 : 0 ≤ (s - 1) / κ := div_nonneg (by linarith) hκ.le
  rcases le_or_gt ts tm with h | h
  · linarith
  have hIoo := hIU
  have hdiff : ∀ t ∈ Set.Icc lo hi, HasDerivAt A (deriv A t) t := fun t ht =>
    ((hsmooth.differentiableOn (by simp)) t (hIoo ht)).differentiableAt
      (hU.mem_nhds (hIoo ht)) |>.hasDerivAt
  have hcontA : ContinuousOn A (Set.Icc lo hi) := hsmooth.continuousOn.mono hIoo
  -- `eig (B tm) ≤ 1`
  have hBc : ContinuousOn (fun t => eig (B t) 1) (Set.Icc lo hi) := by
    have : ∀ t, B t = s⁻¹ • A t := fun t => by
      rw [hAB, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    simp_rw [this]
    exact (lipschitzWith_eig_one (H := L2)).continuous.comp_continuousOn
      (hcontA.const_smul s⁻¹)
  have hBm : eig (B tm) 1 ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hBc tm hm) (eig (B tm) 1 - 1)
      (by linarith)
    set t := min (tm + δ / 2) ts
    have ht1 : tm < t := lt_min (by linarith) h
    have htI : t ∈ Set.Icc lo hi := ⟨by linarith [hm.1], (min_le_right _ _).trans hsI.2⟩
    have hdist : dist t tm < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (tm + δ / 2) ts]
    have := hball htI hdist
    rw [Real.dist_eq] at this
    have hlt := eig_lt_of_crossTime_lt B 1 hlh htI ht1
    have := (abs_lt.1 this).1
    linarith
  have hAm : eig (A tm) 1 ≤ s := by
    rw [hAB, Cells.eig_smul (by linarith)]
    nlinarith
  -- the slope on `[tm, ts]`
  set τ := ts - tm
  have hτ : 0 ≤ τ := by simp only [τ]; linarith
  have hsub : ∀ u ∈ Set.Icc (0 : ℝ) τ, tm + u ∈ Set.Icc lo hi := fun u hu =>
    ⟨by linarith [hm.1, hu.1], by linarith [hsI.2, hu.2]⟩
  have key := eig_one_le_sub_mul_of_slope (fun u => A (tm + u)) (fun u => deriv A (tm + u)) hτ
    (show (0 : ℝ) < 1 / 4 by norm_num)
    (fun u hu => ((hdiff _ (hsub u hu)).comp_const_add tm u).hasDerivWithinAt)
    (by
      have hd : ContinuousOn (deriv A) U :=
        hsmooth.continuousOn_deriv_of_isOpen hU (by simp)
      exact (hd.mono hIoo).comp (continuousOn_const.add continuousOn_id) fun u hu => hsub u hu)
    (fun u hu x hx hR => by
      refine hslope _ (hsub u hu) x hx ?_
      have := hbig (tm + u) ⟨(hsub u hu).1, by linarith [hu.2]⟩
      linarith)
    τ ⟨hτ, le_rfl⟩
  simp only [add_zero, show tm + τ = ts by simp only [τ]; ring] at key
  rw [hcross] at key
  rw [le_div_iff₀ hκ]
  nlinarith

theorem childSites_subset (P : TreeNode C) (E : WideEq P) (y : ℝ) :
    childSites P E y ⊆ P.sites := by
  intro i hi
  simp only [childSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

end MarksAux

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

/-- Marks lie in the lower buffer and `b_{i,G} ≤ p_i^P` (`child_edge`'s scalar comparison);
`b_{i,G} ≤ p_i^G` and `log(p_i^G / b_{i,G}) ≤ C' d⁰`: `p_i^G` is where the diagonal of
`A⁰` crosses `1 - δ` instead of `1` (`δ = C_δ γ d⁰`), and `-∂_t` of that crossing scalar is
`(μ_i/2π)(1 + o(1)) ≍ γ`, so the time shift is `O(δ/γ) = O(C_δ d⁰)`; `sep_le_top`: endpoint argument;
`d⁰ ≤ e^{-e^{cL}}` gives `shift_small`; `b^r ≤ 5/4` from `γ |t| → 0` on the window. -/
theorem child_marks : EvLarge fun b₀ Cδ C' => ChildMarks P E y b₀ Cδ C' := by
  classical
  obtain ⟨B₀, hB⟩ := ((child_edge hL hy).and (child_estimates hL hy)).and
    ((child_analytic hL hy).and (child_crossings hL hy))
  refine ⟨B₀, fun b₀ hb₀ => ?_⟩
  obtain ⟨D₀, hD⟩ := hB b₀ hb₀
  refine ⟨max D₀ 0, fun Cδ hCδ => ?_⟩
  obtain ⟨E₀, hE⟩ := hD Cδ (le_of_max_le_left hCδ)
  obtain ⟨⟨hEdge, hEst⟩, hAna, hCr⟩ := hE E₀ le_rfl
  have hCδ0 : 0 ≤ Cδ := le_of_max_le_right hCδ
  obtain ⟨K₀, hK₀⟩ := hAna.bounds
  set K : ℝ := max K₀ 1 with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set κc : ℝ := 1 / (128 * K ^ 2) with hκc
  have hκc0 : 0 < κc := by positivity
  refine ⟨max E₀ (max 0 (2 * Cδ / κc)), fun C' hC' => ?_⟩
  have hC'0 : 0 ≤ C' := (le_max_left _ _).trans ((le_max_right _ _).trans hC')
  have hC'2 : 2 * Cδ / κc ≤ C' := (le_max_right _ _).trans ((le_max_right _ _).trans hC')
  have hsub := MarksAux.childSites_subset P E y
  have hd0 := ChildD0.d0_tendsto P E y hL
  have hγd : Tendsto (fun n => T.γ n * d0 P E y n) (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using T.γ_lim.mul hd0
  have hd0nn : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ d0 P E y n := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact mul_nonneg (inv_nonneg.2 hn.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hδ : ∀ᶠ n in (𝔘 : Filter ℕ), Cδ * T.γ n * d0 P E y n ≤ 1 / 2 := by
    have h := hγd.const_mul Cδ
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    rw [mul_assoc]; exact hn.le
  have hμ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
      T.γ n ≤ P.hyp.μ n i / (2 * Real.pi) := by
    refine (Filter.eventually_all_finset _).2 fun i hiG => ?_
    filter_upwards [(P.hyp.mass i (hsub hiG)).eventually (lt_mem_nhds
      (show (-(1 / 2) : ℝ) < 0 by norm_num))] with n hn
    have hγ := T.γ_pos n
    have hπ := Real.pi_pos
    have h1 : 1 / 2 ≤ P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hscale : ∀ n, ∀ i k t, block P E y b₀ Cδ n i k t =
      (1 - Cδ * T.γ n * d0 P E y n)⁻¹ • elimBlock P E y b₀ n i k t := fun _ _ _ _ => rfl
  refine
    { C'_nonneg := hC'0
      mark_pos := Eventually.of_forall fun n i _ => Real.exp_pos _
      mark_le_sep := ?_
      sep_le_top := ?_
      d0_nonneg := hd0nn
      log_sep_le_shift := ?_
      mark_rpow_le := ?_
      shift_small := ?_ }
  · -- marks below both separate roots
    obtain ⟨α, hα, hev⟩ := hEdge.edge
    filter_upwards [hev, hδ, hd0nn, hL.eventually_gt_atTop 0, P.hyp.sep_pos, hCr.sep_window]
      with n he hδn hdn hLn hsp hsw i hiG
    have hlh : lo P E y n ≤ hi P E y n := (hsw i hiG).1.trans (hsw i hiG).2
    constructor
    · have hsum : 0 ≤ ∑ f ∈ fastSites P E y, α * Exps.r (T.γ n) / P.width n *
          besselK0 (mark P E y b₀ n i * ‖C.x n i - C.x n f‖) ^ 2 :=
        Finset.sum_nonneg fun f _ => mul_nonneg (div_nonneg (mul_nonneg hα.le
          (Exps.r_pos (T.γ_pos n)).le) hLn.le) (sq_nonneg _)
      have hle : mark P E y b₀ n i ^ Exps.r (T.γ n) ≤ P.sep n i ^ Exps.r (T.γ n) := by
        linarith [he i hiG]
      exact (Real.rpow_le_rpow_iff (Real.exp_pos _).le (hsp i (hsub hiG)).le
        (Exps.r_pos (T.γ_pos n))).1 hle
    · have hδ0 : 0 ≤ Cδ * T.γ n * d0 P E y n :=
        mul_nonneg (mul_nonneg hCδ0 (T.γ_pos n).le) hdn
      have hs1 : 1 ≤ (1 - Cδ * T.γ n * d0 P E y n)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by linarith)
      refine Real.exp_le_exp.2 (MarksAux.crossTime_mono hlh fun t _ h1 => ?_)
      show 1 ≤ eig (block P E y b₀ Cδ n i i t) 1
      rw [hscale, Cells.eig_smul (by linarith)]
      nlinarith
  · -- separate roots below the top coupled root
    filter_upwards [hCr.sep_window] with n hsw i hiG
    have hlh : lo P E y n ≤ hi P E y n := (hsw i hiG).1.trans (hsw i hiG).2
    unfold sep root
    exact Real.exp_le_exp.2 (MarksAux.crossTime_mono (B := fun t => block P E y b₀ Cδ n i i t)
      (B' := fun t => blockOp (fun i i' => block P E y b₀ Cδ n i i' t) (childSites P E y)) hlh
      fun t _ h1 => MarksAux.one_le_eig_blockOp (fun i i' => block P E y b₀ Cδ n i i' t) hiG h1)
  · -- the shift of the separate root
    have hsw0 := hCr.small_window.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity))
    filter_upwards [hEst.neutral (1 / 8) (by norm_num), hEst.diag_deriv κc hκc0, hAna.smooth, hK₀,
      hCr.sep_cross, hCr.sep_window, hδ, hd0nn, hμ, hsw0] with n hneu hdd hsm hKn hsc hsw hδn hdn
      hμn hwin i hiG
    have hγ := T.γ_pos n
    obtain ⟨U, hUo, hIU, hsmU⟩ := hsm
    set δ := Cδ * T.γ n * d0 P E y n with hδdef
    have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg hCδ0 hγ.le) hdn
    have hs1 : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by linarith)
    have hlh : lo P E y n ≤ hi P E y n := (hsw i hiG).1.trans (hsw i hiG).2
    have hnt : Nontrivial L2 := ⟨⟨P.hyp.w n i, 0, fun h => by
      have := P.hyp.norm_w n i; rw [h, norm_zero] at this; norm_num at this⟩⟩
    set f := fun t => block P E y b₀ Cδ n i i t with hf
    have hIoo := hIU
    have hcr : eig (f (crossTime f 1 (lo P E y n) (hi P E y n))) 1 = 1 := by
      have := hsc i hiG
      simp only [sep, Real.log_exp] at this
      exact this
    have hbig : ∀ t ∈ Set.Icc (lo P E y n) (crossTime f 1 (lo P E y n) (hi P E y n)),
        1 / 2 ≤ eig (f t) 1 := by
      intro t ht
      have hts := MarksAux.crossTime_mem f 1 hlh
      have htI : t ∈ Set.Icc (lo P E y n) (hi P E y n) := ⟨ht.1, ht.2.trans hts.2⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := K * T.γ n)
        (fun x hx => ((hsmU i hiG i hiG).differentiableOn (by simp) x (hIoo hx)).differentiableAt
          (hUo.mem_nhds (hIoo hx)))
        (fun x hx => by
          have h1 := (hKn x hx i hiG i hiG).2
          rw [iteratedDeriv_one] at h1
          have h2 : ‖deriv f x‖ ≤ K₀ * T.γ n := by
            linarith [norm_nonneg (iteratedDeriv 2 (block P E y b₀ Cδ n i i) x)]
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le))
        (convex_Icc _ _) htI hts
      have hlip := (lipschitzWith_eig_one (H := L2)).dist_le_mul (f t)
        (f (crossTime f 1 (lo P E y n) (hi P E y n)))
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← norm_neg, neg_sub] at hlip
      have hdt : ‖crossTime f 1 (lo P E y n) (hi P E y n) - t‖ ≤
          |lo P E y n| + |hi P E y n| := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        linarith [neg_abs_le (lo P E y n), le_abs_self (hi P E y n), hts.2, ht.1]
      have hKw : K * T.γ n * (|lo P E y n| + |hi P E y n|) ≤ 1 / 2 := by
        have := hwin
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith
      have h3 : K * T.γ n * ‖crossTime f 1 (lo P E y n) (hi P E y n) - t‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hdt (by positivity)).trans hKw
      have := (abs_le.1 (hlip.trans (hmvt.trans h3))).1
      rw [hcr] at this
      linarith
    have key := MarksAux.crossTime_shift hnt (fun t => elimBlock P E y b₀ n i i t) f hs1
      (fun t => hscale n i i t) hlh hUo hIU (hsmU i hiG i hiG) (κ := κc * T.γ n) (by positivity)
      (fun t ht x hx hR => by
        have := MarksAux.slope_of_neutral (P.hyp.norm_w n i) hK0
          ((hKn t ht i hiG i hiG).1.trans (le_max_left _ _)) (hneu t ht i hiG) (hdd t ht i hiG) hγ
          (hμn i hiG) hx hR
        calc κc * T.γ n = T.γ n / (128 * K ^ 2) := by simp only [κc]; ring
          _ ≤ _ := this)
      hbig hcr
    have hlog : Real.log (sep P E y b₀ Cδ n i / mark P E y b₀ n i) =
        crossTime f 1 (lo P E y n) (hi P E y n) -
          crossTime (fun t => elimBlock P E y b₀ n i i t) 1 (lo P E y n) (hi P E y n) := by
      simp only [sep, mark, ← Real.exp_sub, Real.log_exp]
      rfl
    rw [hlog]
    refine key.trans ?_
    have hs' : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    calc ((1 - δ)⁻¹ - 1) / (κc * T.γ n) ≤ 2 * δ / (κc * T.γ n) :=
          div_le_div_of_nonneg_right hs' (by positivity)
      _ = 2 * Cδ / κc * d0 P E y n := by simp only [hδdef]; field_simp
      _ ≤ C' * d0 P E y n := mul_le_mul_of_nonneg_right hC'2 hdn
  · -- marks are `1 + o(1)` on the power scale
    have hl54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
    filter_upwards [hCr.small_window.eventually (gt_mem_nhds (half_pos hl54)), hCr.sep_window]
      with n hw hsw i hiG
    have hlh : lo P E y n ≤ hi P E y n := (hsw i hiG).1.trans (hsw i hiG).2
    have hm := MarksAux.crossTime_mem (fun t => elimBlock P E y b₀ n i i t) 1 hlh
    set tm := crossTime (fun t => elimBlock P E y b₀ n i i t) 1 (lo P E y n) (hi P E y n)
    have hγ := T.γ_pos n
    have htm : |tm| ≤ |lo P E y n| + |hi P E y n| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (lo P E y n), le_abs_self (hi P E y n),
        abs_nonneg (lo P E y n), abs_nonneg (hi P E y n), le_abs_self (lo P E y n),
        neg_abs_le (hi P E y n), hm.1, hm.2]
    show Real.exp tm ^ Exps.r (T.γ n) ≤ 5 / 4
    rw [← Real.exp_mul, ← Real.exp_log (show (0 : ℝ) < 5 / 4 by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have : tm * Exps.r (T.γ n) ≤ 2 * (T.γ n * (|lo P E y n| + |hi P E y n|)) := by
      simp only [Exps.r]
      nlinarith [le_abs_self tm]
    linarith
  · -- the shift is small on the power scale
    have h := hγd.const_mul (2 * C')
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn
    simp only [Exps.r]
    nlinarith

end LTFixedRank
