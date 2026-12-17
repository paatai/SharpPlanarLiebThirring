import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.Geometry
import LTFixedRank.Tree.Split.ChildFields.FastInputs
import LTFixedRank.Tree.Split.ChildSchur
import LTFixedRank.Tree.Split.ChildFields.Crossings.Top
import LTFixedRank.Tree.Split.ChildFields.Analytic
import LTFixedRank.Tree.Split.ChildFields.Counting
import LTFixedRank.Tree.Completions.TopCrossing
import LTFixedRank.Tree.Completions.Core.Endpoints
import LTFixedRank.Tree.Completions.SepRoot
import LTFixedRank.Tree.Split.ChildFields.Estimates
import LTFixedRank.Tree.Split.ChildFields.Algebra

/-!
# The child construction: `child_crossings`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildCrossings` and `EvLarge`.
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


omit hL hy in
theorem child_root_pos (b₀ Cδ : ℝ) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k →
    k ≤ (childSites P E y).card → 0 < root P E y b₀ Cδ n k :=
  Eventually.of_forall fun _ _ _ _ => Real.exp_pos _

omit hL hy in
theorem child_sep_pos (b₀ Cδ : ℝ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, 0 < sep P E y b₀ Cδ n i :=
  Eventually.of_forall fun _ _ _ => Real.exp_pos _

/-- The child window is ordered and lies in the parent's window. -/
theorem child_lo_le_hi : ∀ᶠ n in (𝔘 : Filter ℕ), lo P E y n ≤ hi P E y n := by
  filter_upwards [P.hyp.root_pos, P.hyp.root_anti, ChildGeom.eventually_width_pos hL]
    with n hpos hanti hw
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  have hle : wLow P E y n ≤ wHigh P E y n :=
    ChildGeom.root_le_of_le P hanti (by omega) (by omega) hN
  have hwpos : 0 < wLow P E y n := hpos _ (by omega) hN
  have hbuf : 0 ≤ buffer P E n := mul_nonneg hw.le (Real.sqrt_nonneg _)
  unfold lo hi
  linarith [Real.log_le_log hwpos hle]

/-- `small_window` of the child from the parent's. -/
theorem child_small_window : IsO1 fun n => T.γ n * (|lo P E y n| + |hi P E y n|) := by
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (T.γ_pos n).le
    (add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_ (by simpa using P.hyp.small_window.const_mul 2)
  filter_upwards [ChildGeom.child_window_le E y hL hy, child_lo_le_hi hL hy] with n hw hlh
  have h1 : |lo P E y n| ≤ |P.hyp.lo n| + |P.hyp.hi n| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (P.hyp.lo n), le_abs_self (P.hyp.hi n), abs_nonneg (P.hyp.lo n),
        abs_nonneg (P.hyp.hi n), hw.1, hw.2]
  have h2 : |hi P E y n| ≤ |P.hyp.lo n| + |P.hyp.hi n| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (P.hyp.lo n), le_abs_self (P.hyp.hi n), abs_nonneg (P.hyp.lo n),
        abs_nonneg (P.hyp.hi n), hw.1, hw.2]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (T.γ_pos n).le
  linarith


omit hL hy in
private theorem childSites_disjoint_fast : Disjoint (childSites P E y) (fastSites P E y) := by
  rw [Finset.disjoint_left]
  intro i hi hf
  simp only [childSites, fastSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi hf
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, hab⟩ := hf
  rw [P.siteEmb.injective hab] at hb
  exact (lt_irrefl y) (ha ▸ hb)

omit hL hy in
private theorem fastSites_sub_sites : fastSites P E y ⊆ P.sites := by
  intro i hi
  simp only [fastSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

omit hL hy in
private theorem childSites_subset' : childSites P E y ⊆ P.sites := by
  intro i hi
  simp only [childSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

set_option maxHeartbeats 1600000 in
/-- **Strict crossing direction of the child**: `S' = J* A' J` (`FastSchur.fastElim_strict`) with
the parent's strict direction, times the positive factor `(1 - C_δ γ d⁰)⁻¹`. -/
theorem child_strict_anti {b₀ : ℝ} (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (Cδ : ℝ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ childSites P E y, x i = 0) →
        (∀ i, P.hyp.P n i (x i) = x i) →
          ⟪blockOp (fun i i' => deriv (block P E y b₀ Cδ n i i') t) (childSites P E y) x,
            x⟫_ℝ < 0 := by
  have hsmall := (isO1_iff.1 (ChildGeom.isO1_gamma_d0 E y hL hy)) (1 / (2 * (|Cδ| + 1)))
    (by positivity)
  filter_upwards [ChildData.fast_unit_child E y hL hy hb₀, ChildGeom.child_window_subset E y hL hy,
    P.hyp.strict_anti, P.hyp.smooth, hsmall] with n hunit hsub hstrict hsm hd0 t ht x hx0 hx hxP
  set G := childSites P E y
  set Fs := fastSites P E y
  have hGF : Disjoint G Fs := childSites_disjoint_fast
  have hGFs : G ∪ Fs ⊆ P.sites := Finset.union_subset childSites_subset' fastSites_sub_sites
  have htP := hsub ht
  obtain ⟨U, hU, hIU, hcd⟩ := hsm
  have hd : ∀ a ∈ G ∪ Fs, ∀ b ∈ G ∪ Fs, DifferentiableAt ℝ (P.hyp.A n a b) t := fun a ha b hb =>
    ((hcd a (hGFs ha) b (hGFs hb)).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hIU htP))
  have hPA : ∀ a b (z : L2), P.hyp.P n a (P.hyp.A n a b t z) = P.hyp.A n a b t z := by
    intro a b z
    rw [← P.hyp.A_proj n a b t]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (P.hyp.P n a) (P.hyp.P n a), P.hyp.P_idem]
  -- the positive factor
  set c := (1 - Cδ * T.γ n * d0 P E y n)⁻¹
  have hc : 0 < c := by
    have h1 : |Cδ * (T.γ n * d0 P E y n)| < 1 := by
      rw [abs_mul]
      have h2 : |T.γ n * d0 P E y n| < 1 / (2 * (|Cδ| + 1)) := hd0
      calc |Cδ| * |T.γ n * d0 P E y n| ≤ (|Cδ| + 1) * |T.γ n * d0 P E y n| := by
            gcongr; linarith
        _ < (|Cδ| + 1) * (1 / (2 * (|Cδ| + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have := (abs_lt.1 h1).2
    exact inv_pos.2 (by linarith [mul_assoc Cδ (T.γ n) (d0 P E y n)])
  have hder : ∀ i k, deriv (block P E y b₀ Cδ n i k) t =
      c • deriv (fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k) t := fun i k => by
    show deriv (fun s => c • elimBlock P E y b₀ n i k s) t = _
    exact deriv_fun_const_smul_field c (elimBlock P E y b₀ n i k)
  have hform : ⟪blockOp (fun i i' => deriv (block P E y b₀ Cδ n i i') t) G x, x⟫_ℝ =
      c * ⟪blockOp (fun i i' => deriv (fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i i')
        t) G x, x⟫_ℝ := by
    rw [inner_blockOp, inner_blockOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hder, ContinuousLinearMap.smul_apply, real_inner_smul_left]
  rw [hform]
  refine mul_neg_of_pos_of_neg hc ?_
  refine FastSchur.fastElim_strict (P.hyp.w n) (boost P b₀ n) hGF (fun s a b => P.hyp.symm n a b s) hd
    (hunit t ht).1 hPA (P.hyp.w_proj n) (fun z hz0 hzs hzP => ?_) hx0 hx hxP
  have h := hstrict t htP z hz0 (fun i hi => hzs i fun h' => hi (hGFs h')) hzP
  rwa [inner_blockOp_of_support _ hGFs hzs] at h


omit hL hy in
private theorem siteSpace_exists_finrank (hq : 0 < F.q) (k : ℕ) :
    ∃ V : Submodule ℝ (SiteSpace F.q), Module.finrank ℝ V = k := by
  obtain ⟨V, hV⟩ := L2_exists_finrank k
  have hinj : Function.Injective (SiteSpace.sing (q := F.q) ⟨0, hq⟩) := fun a b h => by
    have := congrArg (fun z : SiteSpace F.q => z ⟨0, hq⟩) h
    simpa [SiteSpace.sing_apply] using this
  refine ⟨V.map (SiteSpace.sing (q := F.q) ⟨0, hq⟩ : L2 →ₗ[ℝ] SiteSpace F.q), ?_⟩
  rw [← hV]
  exact (Submodule.equivMapOfInjective _ hinj V).finrank_eq.symm

omit hL hy in
private theorem eig_lipschitzWith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (k : ℕ) :
    LipschitzWith 1 (fun T : H →L[ℝ] H => eig T k) := by
  refine LipschitzWith.of_dist_le_mul fun S T => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have := abs_eig_add_sub_le T (S - T) k
  rwa [add_sub_cancel] at this

omit hL hy in
private theorem crossTime_mem_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ → H →L[ℝ] H) (k : ℕ) {a b : ℝ} (hab : a ≤ b) : crossTime B k a b ∈ Set.Icc a b := by
  have hbdd : BddAbove (insert a {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}) :=
    ⟨b, by rintro t (rfl | ⟨ht, -⟩); exacts [hab, ht.2]⟩
  refine ⟨le_csSup hbdd (Set.mem_insert _ _), csSup_le (Set.insert_nonempty _ _) ?_⟩
  rintro t (rfl | ⟨ht, -⟩); exacts [hab, ht.2]

omit hL hy in
private theorem crossTime_le_of {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ → H →L[ℝ] H) (k : ℕ) {a b c : ℝ} (hac : a ≤ c)
    (h : ∀ t ∈ Set.Icc a b, 1 ≤ eig (B t) k → t ≤ c) : crossTime B k a b ≤ c :=
  csSup_le (Set.insert_nonempty _ _) (by rintro t (rfl | ⟨ht, h'⟩); exacts [hac, h t ht h'])

omit hL hy in
/-- `crossTime` is antitone in the index. -/
private theorem crossTime_succ_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ → H →L[ℝ] H) {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≤ b)
    (hex : ∀ m, ∃ V : Submodule ℝ H, Module.finrank ℝ V = m) :
    crossTime B (k + 1) a b ≤ crossTime B k a b :=
  crossTime_le_of B (k + 1) (crossTime_mem_Icc B k hab).1 fun t ht h1 =>
    le_crossTime ht (h1.trans (eig_anti_of_exists _ hk (Nat.le_succ k) hex))

omit hL hy in
/-- At the last crossing the value is exactly `1`, if it is `≥ 1` somewhere and `< 1` at `b`. -/
private theorem eig_crossTime_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ → H →L[ℝ] H} {k : ℕ} {a b : ℝ}
    (hc : ContinuousOn (fun t => eig (B t) k) (Set.Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (h₀ : 1 ≤ eig (B t₀) k) (hb : eig (B b) k < 1) : eig (B (crossTime B k a b)) k = 1 := by
  set S := {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k}
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨t₀, ht₀, h₀⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have heq : crossTime B k a b = sSup S := by
    unfold crossTime
    rw [csSup_insert hbdd hne, max_eq_right (ht₀.1.trans (le_csSup hbdd ⟨ht₀, h₀⟩))]
  rw [heq]
  have hmem := hS.csSup_mem hne hbdd
  refine le_antisymm ?_ hmem.2
  by_contra hgt
  push Not at hgt
  have hlt : sSup S < b := lt_of_le_of_ne hmem.1.2 fun h => by
    rw [h] at hgt; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc _ hmem.1) (eig (B (sSup S)) k - 1)
    (by linarith)
  set t := min (sSup S + δ / 2) b
  have ht : t ∈ Set.Icc a b :=
    ⟨hmem.1.1.trans (le_min (by linarith) hlt.le), min_le_right _ _⟩
  have htS : sSup S < t := lt_min (by linarith) hlt
  have hdist : dist t (sSup S) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (sSup S + δ / 2) b]
  have h1 := hball ht hdist
  rw [Real.dist_eq] at h1
  have h2 : 1 ≤ eig (B t) k := by linarith [(abs_lt.1 h1).1]
  exact absurd (le_csSup hbdd ⟨ht, h2⟩) (not_le.2 htS)


/-- `log w ≤ log w⁺` and `0 ≤ M_L`, eventually. -/
theorem child_logw_le : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < wLow P E y n ∧
    Real.log (wLow P E y n) ≤ Real.log (wHigh P E y n) ∧ 0 ≤ buffer P E n := by
  filter_upwards [P.hyp.root_pos, P.hyp.root_anti, ChildGeom.eventually_width_pos hL]
    with n hpos hanti hw
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  have hle : wLow P E y n ≤ wHigh P E y n :=
    ChildGeom.root_le_of_le P hanti (by omega) (by omega) hN
  have hwpos : 0 < wLow P E y n := hpos _ (by omega) hN
  exact ⟨hwpos, Real.log_le_log hwpos hle, mul_nonneg hw.le (Real.sqrt_nonneg _)⟩

/-- The assigned parent roots lie in the child window. -/
theorem log_root_mem_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    Real.log (P.root n (off P E y + k)) ∈ Set.Icc (lo P E y n) (hi P E y n) ∧
      Real.log (P.root n (off P E y + k)) ≤ Real.log (wHigh P E y n) ∧
        Real.log (wLow P E y n) ≤ Real.log (P.root n (off P E y + k)) := by
  filter_upwards [P.hyp.root_pos, P.hyp.root_anti, child_logw_le hL hy] with n hpos hanti hw k hk1 hk
  have hN := ChildGeom.card_le_le_card E y
  have hce := card_le_eq (P := P) (E := E) (y := y)
  rw [card_childSites] at hk
  have h1 : P.root n (off P E y + k) ≤ wHigh P E y n :=
    ChildGeom.root_le_of_le P hanti (by omega) (by omega) (by omega)
  have h2 : wLow P E y n ≤ P.root n (off P E y + k) := by
    unfold wLow; rw [hce]
    exact ChildGeom.root_le_of_le P hanti (by omega) (by omega) (by omega)
  have hl1 := Real.log_le_log (hpos _ (by omega) (by omega)) h1
  have hl2 := Real.log_le_log hw.1 h2
  refine ⟨⟨?_, ?_⟩, hl1, hl2⟩
  · unfold lo; linarith
  · unfold hi; linarith [hw.2.2]

/-- `log(w⁺/w) + 1 ≤ M_L/3`, eventually. -/
theorem child_spread_le : ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.log (wHigh P E y n) - Real.log (wLow P E y n) + 1 ≤ buffer P E n / 3 := by
  filter_upwards [ChildGeom.abs_log_w_sub_le E y hL hy, ChildGeom.eventually_eL_le_buffer E hL
    (show (0 : ℝ) < 1 / 9 by norm_num), ChildGeom.eventually_width_pos hL, P.hyp.root_pos,
    child_logw_le hL hy] with n hlog heL hw hpos hwl
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  have hr1 := hpos 1 le_rfl (by omega)
  have hwH : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have h1 := ChildGeom.one_le_eL E hw
  rw [Real.log_div hr1.ne' hwH.ne'] at hlog
  rw [Real.log_div hr1.ne' hwl.1.ne'] at hlog
  have := (abs_le.1 hlog.1); have := (abs_le.1 hlog.2)
  linarith

variable {b₀ Cδ : ℝ}

/-- The child block operator. -/
abbrev childOp (b₀ Cδ : ℝ) (n : ℕ) (t : ℝ) : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  blockOp (fun i i' => block P E y b₀ Cδ n i i' t) (childSites P E y)

omit hL hy in
theorem child_root_eq (n k : ℕ) :
    Real.log (root P E y b₀ Cδ n k) = crossTime (childOp (P := P) (E := E) (y := y) b₀ Cδ n) k
      (lo P E y n) (hi P E y n) := by
  rw [root, Real.log_exp]

omit hL hy in
theorem child_root_anti_of (n : ℕ) (hlh : lo P E y n ≤ hi P E y n) :
    ∀ k, 1 ≤ k → k < (childSites P E y).card →
      root P E y b₀ Cδ n (k + 1) ≤ root P E y b₀ Cδ n k := fun k hk _ =>
  Real.exp_le_exp.2 (crossTime_succ_le _ hk hlh (siteSpace_exists_finrank F.one_le_q))

theorem child_eig_continuousOn (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ m, ContinuousOn
      (fun t => eig (childOp (P := P) (E := E) (y := y) b₀ Cδ n t) m)
      (Set.Icc (lo P E y n) (hi P E y n)) := by
  obtain ⟨K, ρ, hρ, h⟩ := child_analytic_core hL hy hb₀ hCδ
  filter_upwards [h] with n hn m
  obtain ⟨U, hU, hIU, hcd, -⟩ := hn
  have hop : ContinuousOn (fun t => childOp (P := P) (E := E) (y := y) b₀ Cδ n t)
      (Set.Icc (lo P E y n) (hi P E y n)) := fun t ht =>
    (hasDerivAt_blockOp_of_mem (childSites P E y) fun i hi k hk =>
      (((hcd i hi k hk).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hIU ht))).hasDerivAt).continuousAt.continuousWithinAt
  exact (eig_lipschitzWith m).continuous.comp_continuousOn hop


section Fields

variable
  (hcount : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    1 ≤ eig (childOp (P := P) (E := E) (y := y) b₀ Cδ n (Real.log (P.root n (off P E y + k)))) k)
  (htop : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (Real.log (wHigh P E y n) + buffer P E n / 3) (hi P E y n),
      eig (childOp (P := P) (E := E) (y := y) b₀ Cδ n t) 1 < 1)
include hcount htop

theorem child_window_of : ∀ᶠ n in (𝔘 : Filter ℕ),
    lo P E y n + 1 ≤ Real.log (root P E y b₀ Cδ n (childSites P E y).card) ∧
      2 * Real.log (root P E y b₀ Cδ n 1) -
          Real.log (root P E y b₀ Cδ n (childSites P E y).card) + 1 ≤ hi P E y n := by
  filter_upwards [hcount, htop, log_root_mem_window hL hy, child_logw_le hL hy,
    child_spread_le hL hy] with n hc ht hmem hw hsp
  have hcard : 1 ≤ (childSites P E y).card := Finset.card_pos.2 (childSites_nonempty hy)
  have hlow : Real.log (wLow P E y n) ≤
      crossTime (childOp (P := P) (E := E) (y := y) b₀ Cδ n) (childSites P E y).card
        (lo P E y n) (hi P E y n) :=
    (hmem _ hcard le_rfl).2.2.trans (le_crossTime (hmem _ hcard le_rfl).1 (hc _ hcard le_rfl))
  have hup : crossTime (childOp (P := P) (E := E) (y := y) b₀ Cδ n) 1 (lo P E y n) (hi P E y n) ≤
      Real.log (wHigh P E y n) + buffer P E n / 3 := by
    refine crossTime_le_of _ 1 ?_ fun t htI h1 => ?_
    · have hlo : lo P E y n = Real.log (wLow P E y n) - 1 := rfl
      linarith [hw.2.1, hw.2.2]
    · by_contra hlt
      push Not at hlt
      exact absurd h1 (not_le.2 (ht t ⟨hlt.le, htI.2⟩))
  have hlo : lo P E y n = Real.log (wLow P E y n) - 1 := rfl
  have hhi : hi P E y n = Real.log (wHigh P E y n) + buffer P E n := rfl
  rw [child_root_eq, child_root_eq]
  constructor
  · linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem child_root_cross_of (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
      eig (blockOp (fun i i' => block P E y b₀ Cδ n i i' (Real.log (root P E y b₀ Cδ n k)))
        (childSites P E y)) k = 1 := by
  filter_upwards [hcount, htop, log_root_mem_window hL hy, child_logw_le hL hy,
    child_eig_continuousOn hL hy hb₀ hCδ, child_lo_le_hi hL hy] with n hc ht hmem hw hcont hlh
    k hk1 hk
  have hhi : eig (childOp (P := P) (E := E) (y := y) b₀ Cδ n (hi P E y n)) k < 1 :=
    (eig_anti_of_exists _ le_rfl hk1 (siteSpace_exists_finrank F.one_le_q)).trans_lt
      (ht _ ⟨by
        have hhi : hi P E y n = Real.log (wHigh P E y n) + buffer P E n := rfl
        linarith [hw.2.2], le_rfl⟩)
  have h := eig_crossTime_eq (hcont k) (hmem k hk1 hk).1 (hc k hk1 hk) hhi
  rw [← child_root_eq] at h
  exact h

end Fields


omit hL hy in
/-- Max–min values do not decrease under an isometric embedding preserving the form. -/
private theorem eig_le_of_embed {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {T : H →L[ℝ] H} {T' : H' →L[ℝ] H'}
    (J : H →ₗ[ℝ] H') (hJ : ∀ x, ‖J x‖ = ‖x‖) (hT : ∀ x, ⟪T' (J x), J x⟫_ℝ = ⟪T x, x⟫_ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hex : ∃ V : Submodule ℝ H, Module.finrank ℝ V = k) :
    eig T k ≤ eig T' k := by
  obtain ⟨V₀, hV₀⟩ := hex
  haveI : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = k} := ⟨⟨V₀, hV₀⟩⟩
  have hinj : Function.Injective J := fun a b h => by
    have := hJ (a - b)
    rw [map_sub, h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
  refine ciSup_le fun V => ?_
  have hV' : Module.finrank ℝ (V.1.map J) = k :=
    (Submodule.equivMapOfInjective _ hinj V.1).finrank_eq.symm.trans V.2
  refine le_trans ?_ (minRayleigh_le_eig T' hV')
  obtain ⟨x0, hx0, hx00⟩ := exists_ne_zero_of_finrank V.2 hk
  refine le_minRayleigh ⟨J x0, Submodule.mem_map_of_mem hx0, fun h => hx00 (by
    have := hJ x0; rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)⟩ fun x' hx' h0 => ?_
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hx'
  have hx0' : x ≠ 0 := fun h => h0 (by rw [h, map_zero])
  refine (minRayleigh_le hx hx0').trans (le_of_eq ?_)
  simp only [rayleigh, hT, hJ]

omit hL hy in
private theorem eig_block_le {A : Fin F.q → Fin F.q → L2 →L[ℝ] L2} {G : Finset (Fin F.q)} {i : Fin F.q}
    (hi : i ∈ G) : eig (A i i) 1 ≤ eig (blockOp A G) 1 := by
  refine eig_le_of_embed (SiteSpace.sing i : L2 →L[ℝ] SiteSpace F.q).toLinearMap
    (fun x => SiteSpace.norm_sing i x) (fun x => ?_) le_rfl (L2_exists_finrank 1)
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_blockOp, Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp [SiteSpace.sing_apply]
  · intro b _ hb; simp [SiteSpace.sing_apply, hb]
  · intro h; exact absurd hi h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [SiteSpace.sing_apply, ha]
  · intro h; exact absurd hi h

theorem child_block_eig_continuousOn (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, ContinuousOn
      (fun t => eig (block P E y b₀ Cδ n i i t) 1) (Set.Icc (lo P E y n) (hi P E y n)) := by
  obtain ⟨K, ρ, hρ, h⟩ := child_analytic_core hL hy hb₀ hCδ
  filter_upwards [h] with n hn i hi
  obtain ⟨U, hU, hIU, hcd, -⟩ := hn
  exact (eig_lipschitzWith 1).continuous.comp_continuousOn
    ((hcd i hi i hi).continuousOn.mono hIU)

section Sep

variable
  (htop : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (Real.log (wHigh P E y n) + buffer P E n / 3) (hi P E y n),
      eig (childOp (P := P) (E := E) (y := y) b₀ Cδ n t) 1 < 1)
  (hwin : ∀ᶠ n in (𝔘 : Filter ℕ),
    lo P E y n + 1 ≤ Real.log (root P E y b₀ Cδ n (childSites P E y).card))
  (hbot : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    ⟪compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
        (Real.log (root P E y b₀ Cδ n (childSites P E y).card))),
      compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
          (Real.log (root P E y b₀ Cδ n (childSites P E y).card))) -
        block P E y b₀ Cδ n i i (Real.log (root P E y b₀ Cδ n (childSites P E y).card))
          (compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
            (Real.log (root P E y b₀ Cδ n (childSites P E y).card))))⟫_ℝ ≤ 0)
include htop hwin hbot

set_option maxHeartbeats 800000 in
theorem child_sep_cross_of (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
      eig (block P E y b₀ Cδ n i i (Real.log (sep P E y b₀ Cδ n i))) 1 = 1 := by
  filter_upwards [htop, hwin, hbot, child_logw_le hL hy, child_lo_le_hi hL hy,
    child_block_eig_continuousOn hL hy hb₀ hCδ] with n ht hw hb hwl hlh hcont i hiG
  have hmem := crossTime_mem_Icc (childOp (P := P) (E := E) (y := y) b₀ Cδ n)
    (childSites P E y).card hlh
  rw [← child_root_eq] at hmem
  have ht₀ : Real.log (root P E y b₀ Cδ n (childSites P E y).card) ∈
      Set.Icc (lo P E y n) (hi P E y n) := ⟨by linarith, hmem.2⟩
  have h₀ := one_le_eig_of_inner_compVec_nonpos (P.hyp.norm_w n i) (hb i hiG)
  have hhi : eig (block P E y b₀ Cδ n i i (hi P E y n)) 1 < 1 :=
    (eig_block_le (A := fun a b => block P E y b₀ Cδ n a b (hi P E y n)) hiG).trans_lt (ht _ ⟨by
      have hhi : hi P E y n = Real.log (wHigh P E y n) + buffer P E n := rfl
      linarith [hwl.2.2], le_rfl⟩)
  have h := eig_crossTime_eq (B := fun t => block P E y b₀ Cδ n i i t) (hcont i hiG) ht₀ h₀ hhi
  rw [sep, Real.log_exp]
  exact h

end Sep

theorem child_sep_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    lo P E y n ≤ Real.log (sep P E y b₀ Cδ n i) ∧ Real.log (sep P E y b₀ Cδ n i) ≤ hi P E y n := by
  filter_upwards [child_lo_le_hi hL hy] with n hlh i _
  rw [sep, Real.log_exp]
  exact crossTime_mem_Icc _ 1 hlh


/-! ### The child core and the separate roots -/

section Core

variable (b₀ Cδ) in
/-- The child's core hypotheses (no separate roots). -/
def childCoreHyp (hA : ChildAlgebra P E y b₀ Cδ) (hN : ChildAnalytic P E y b₀ Cδ)
    (hS : ChildEstimates P E y b₀ Cδ)
    (hwin : ∀ᶠ n in (𝔘 : Filter ℕ),
      lo P E y n + 1 ≤ Real.log (root P E y b₀ Cδ n (childSites P E y).card) ∧
        2 * Real.log (root P E y b₀ Cδ n 1) -
            Real.log (root P E y b₀ Cδ n (childSites P E y).card) + 1 ≤ hi P E y n)
    (hcross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
      eig (blockOp (fun i i' => block P E y b₀ Cδ n i i' (Real.log (root P E y b₀ Cδ n k)))
        (childSites P E y)) k = 1)
    (hstrict : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ childSites P E y, x i = 0) →
        (∀ i, P.hyp.P n i (x i) = x i) →
          ⟪blockOp (fun i i' => deriv (block P E y b₀ Cδ n i i') t) (childSites P E y) x,
            x⟫_ℝ < 0) :
    NodeHypCore C (childSites P E y) (root P E y b₀ Cδ) where
  A := block P E y b₀ Cδ
  w := P.hyp.w
  μ := P.hyp.μ
  P := P.hyp.P
  lo := lo P E y
  hi := hi P E y
  nonempty := childSites_nonempty hy
  norm_w := P.hyp.norm_w
  P_idem := P.hyp.P_idem
  P_adj := P.hyp.P_adj
  A_proj := hA.A_proj
  w_proj := P.hyp.w_proj
  mass := fun i hi => P.hyp.mass i (childSites_subset' hi)
  symm := hA.symm
  compact := hA.compact
  smooth := hN.smooth
  window := hwin
  small_window := child_small_window hL hy
  root_pos := child_root_pos b₀ Cδ
  root_anti := (child_lo_le_hi hL hy).mono fun n h => child_root_anti_of n h
  root_cross := hcross
  strict_anti := hstrict
  pos_ne := fun n i hi k hk hik =>
    P.hyp.pos_ne n i (childSites_subset' hi) k (childSites_subset' hk) hik
  sep_far := hS.sep_far
  neutral := hS.neutral
  mixed := hS.mixed
  diag_deriv := hS.diag_deriv
  bounds := hN.bounds
  strip := hN.strip

omit hL hy in
private theorem eventually_mass_pos (P : TreeNode C) {i : Fin F.q} (hi : i ∈ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.hyp.μ n i := by
  filter_upwards [(isO1_iff.1 (P.hyp.mass i hi)) (1 / 2) (by norm_num)] with n hn
  have hγ := T.γ_pos n
  have h := (abs_lt.1 hn).1
  have h4 : 0 < 4 * Real.pi * T.γ n := by positivity
  have : 0 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
  exact (div_pos_iff_of_pos_right h4).1 this

/-- The bottom sign `⟪ζ_i, (1 - A_ii) ζ_i⟫ ≤ 0` at `log K_*` from the core endpoint chain. -/
theorem child_bot_of_core (N : CoreNode C) (hsites : N.sites = childSites P E y)
    (hroot : N.root = root P E y b₀ Cδ) (hA : N.hyp.A = block P E y b₀ Cδ)
    (hw : N.hyp.w = P.hyp.w) (hμ : N.hyp.μ = P.hyp.μ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
      ⟪compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
          (Real.log (root P E y b₀ Cδ n (childSites P E y).card))),
        compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
            (Real.log (root P E y b₀ Cδ n (childSites P E y).card))) -
          block P E y b₀ Cδ n i i (Real.log (root P E y b₀ Cδ n (childSites P E y).card))
            (compVec (P.hyp.w n i) (block P E y b₀ Cδ n i i
              (Real.log (root P E y b₀ Cδ n (childSites P E y).card))))⟫_ℝ ≤ 0 := by
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, 0 < P.hyp.μ n i :=
    (Filter.eventually_all_finset _).2 fun i hi => eventually_mass_pos P (childSites_subset' hi)
  filter_upwards [N.compF_bottom_nonpos, hmass] with n hn hpos i hi
  have h := hn i (hsites ▸ hi)
  simp only [CoreNode.compF, CoreNode.zeta, hsites, hroot, hA, hw, hμ] at h
  have hcw : 0 < chargeWeight (P.hyp.μ n) i i := by
    unfold chargeWeight
    exact div_pos (Real.sqrt_pos.2 (mul_pos (hpos i hi) (hpos i hi))) (by positivity)
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (mul_pos (inv_pos.2 hcw) hc))

end Core

set_option maxHeartbeats 1600000 in
/-- The child charge matrix is negative definite on the top third of the window
(`child_top_eig_lt`); with the continuity of the ordered eigenvalues, `child_counting_eig` and the
strict direction (`S' = J* A' J`), each ordered eigenvalue crosses `1` at its last crossing time,
between `log w` and `log w⁺ + M_L/3`. Separate roots: the endpoint chain of the child's core
node (`CoreNode.compF_bottom_nonpos`) and the comparison with the block operator. -/
theorem child_crossings : EvLarge fun b₀ Cδ C' => ChildCrossings P E y b₀ Cδ := by
  have hbase : EvLarge fun b₀ Cδ _ => 768 * (F.q : ℝ) + 10 ≤ b₀ ∧ 0 ≤ Cδ :=
    ⟨768 * F.q + 10, fun b₀ hb => ⟨0, fun Cδ hC => ⟨0, fun _ _ => ⟨hb, hC⟩⟩⟩⟩
  obtain ⟨B, hB⟩ := (((((hbase.and (child_counting_eig hL hy)).and (child_top_eig_lt hL hy)).and
    (child_algebra hL hy)).and (child_analytic hL hy)).and (child_estimates hL hy))
  refine ⟨B, fun b₀ hb => ?_⟩
  obtain ⟨D, hD⟩ := hB b₀ hb
  refine ⟨D, fun Cδ hC => ?_⟩
  obtain ⟨E', hE'⟩ := hD Cδ hC
  refine ⟨E', fun C'' hC' => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hb₀, hCδ⟩, hcount⟩, htop⟩, hA⟩, hN⟩, hS⟩ := hE' C'' hC'
  have hwin := child_window_of hL hy hcount htop
  have hcross := child_root_cross_of hL hy hcount htop hb₀ hCδ
  have hstrict := child_strict_anti hL hy hb₀ Cδ
  let N : CoreNode C := ⟨childSites P E y, root P E y b₀ Cδ,
    childCoreHyp hL hy b₀ Cδ hA hN hS hwin hcross hstrict⟩
  have hbot := child_bot_of_core hL hy N rfl rfl rfl rfl rfl
  exact { window := hwin
          small_window := child_small_window hL hy
          root_pos := child_root_pos b₀ Cδ
          root_anti := (child_lo_le_hi hL hy).mono fun n h => child_root_anti_of n h
          sep_pos := child_sep_pos b₀ Cδ
          root_cross := hcross
          sep_cross := child_sep_cross_of hL hy htop (hwin.mono fun _ h => h.1) hbot hb₀ hCδ
          sep_window := child_sep_window hL hy
          strict_anti := hstrict }

end LTFixedRank
