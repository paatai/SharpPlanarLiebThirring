import LTFixedRank.Tree.Completions.Bridge
import LTFixedRank.Tree.Completions.Strip
import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Completions.Endpoints
import LTFixedRank.Tree.Completions.CompF
import LTFixedRank.Tree.Completions.RealComplex

/-!
# The completion record of a node

Paper, Section 6.1. Every node `N` carries a `NodeCompletion N` (the input of the bridge to the
terminal comparison): the holomorphic extensions of `exists_strip` (with `S = N.sites`) of the
real completions `f, c, E`, together with their real-axis properties (slopes, separate roots,
mixed entries), the endpoint bounds, and the inertia identification and strict crossing of the
charge matrix transported from `ℝ` to `ℂ`.
-/

open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace Matrix

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable (N : TreeNode C)

/-- The conclusion of `exists_strip` for `S = N.sites` at a fixed `n`. -/
def StripData (β K : ℝ) (n : ℕ) (f : Fin F.q → ℂ → ℂ) (c E : Fin F.q → Fin F.q → ℂ → ℂ) :
    Prop :=
  (∀ i ∈ N.sites, DifferentiableOn ℂ (f i) (N.strip n β)) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, DifferentiableOn ℂ (c i k) (N.strip n β)) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, DifferentiableOn ℂ (E i k) (N.strip n β)) ∧
  (∀ i ∈ N.sites, ∀ (t : ℝ), (t : ℂ) ∈ N.strip n β → f i t = N.compF n i t) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, ∀ (t : ℝ), (t : ℂ) ∈ N.strip n β → c i k t = N.compC n i k t) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, ∀ (t : ℝ), (t : ℂ) ∈ N.strip n β →
    E i k t = N.compE n N.sites i k t) ∧
  (∀ i k, c i k = c k i) ∧ (∀ i k, E i k = E k i) ∧
  (∀ i ∈ N.sites, ∀ z ∈ N.strip n β, ‖deriv (deriv (f i)) z‖ ≤ K) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k → ∀ z ∈ N.strip n β,
    ‖c i k z‖ ≤ K * (1 + besselK0 (Real.exp z.re * C.dist n i k))) ∧
  (∀ i ∈ N.sites, ∀ k ∈ N.sites, ∀ z ∈ N.innerStrip n β,
    ‖E i k z‖ ≤ K * T.γ n * C.colWeightC n N.sites K i z * C.colWeightC n N.sites K k z)

theorem exists_stripData :
    ∃ β K : ℝ, 0 < β ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ f c E, N.StripData β K n f c E :=
  N.exists_strip N.sites subset_rfl

theorem isOpen_strip (n : ℕ) (β : ℝ) : IsOpen (N.strip n β) := by
  have h1 : IsOpen {z : ℂ | N.hyp.lo n < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℂ | z.re < N.hyp.hi n} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < β} := isOpen_lt (continuous_abs.comp continuous_im)
    continuous_const
  have e : N.strip n β =
      {z : ℂ | N.hyp.lo n < z.re} ∩ ({z : ℂ | z.re < N.hyp.hi n} ∩ {z : ℂ | |z.im| < β}) := by
    ext z; simp [TreeNode.strip]
  rw [e]; exact h1.inter (h2.inter h3)

/-- The roots are ordered within `[K_*, H]`. -/
theorem root_chain : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ N.sites.card →
    N.root n N.sites.card ≤ N.root n k ∧ N.root n k ≤ N.root n 1 := by
  filter_upwards [N.hyp.root_anti] with n hord
  set g := N.sites.card
  have hmono : ∀ m k, 1 ≤ k → k + m ≤ g → N.root n (k + m) ≤ N.root n k := by
    intro m
    induction m with
    | zero => intro k _ _; simp
    | succ m ih =>
      intro k hk hkm
      exact (hord (k + m) (by omega) (by omega)).trans (ih k hk (by omega))
  intro k hk1 hkg
  refine ⟨?_, ?_⟩
  · have := hmono (g - k) k hk1 (by omega); rwa [Nat.add_sub_cancel' hkg] at this
  · have := hmono (k - 1) 1 le_rfl (by omega); rwa [Nat.add_sub_cancel' hk1] at this

/-- Every point of the root interval `[K_*, H]` lies strictly inside the window in `log`. -/
theorem log_mem_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x : ℝ,
    N.root n N.sites.card ≤ x → x ≤ N.root n 1 →
      N.hyp.lo n < Real.log x ∧ Real.log x < N.hyp.hi n := by
  filter_upwards [N.root_chain, N.hyp.window, N.hyp.root_pos] with n hch hwin hpos
  intro x h1 h2
  have hg : 1 ≤ N.sites.card := Finset.card_pos.2 N.hyp.nonempty
  have hK := hpos _ hg le_rfl
  have hc := hch 1 le_rfl hg
  have l1 := Real.log_le_log hK h1
  have l2 := Real.log_le_log (hK.trans_le h1) h2
  have l3 := Real.log_le_log hK hc.1
  constructor <;> linarith [hwin.1, hwin.2]

theorem ofReal_mem_strip {n : ℕ} {β : ℝ} (hβ : 0 < β) {t : ℝ}
    (h : N.hyp.lo n < t ∧ t < N.hyp.hi n) : (t : ℂ) ∈ N.strip n β := by
  simp [TreeNode.strip, h.1, h.2, hβ]

theorem mem_Icc_of_mem_strip {n : ℕ} {β : ℝ} {t : ℝ} (h : (t : ℂ) ∈ N.strip n β) :
    t ∈ Set.Icc (N.hyp.lo n) (N.hyp.hi n) := by
  simp only [TreeNode.strip, Set.mem_setOf_eq, ofReal_re] at h
  exact ⟨h.1.le, h.2.1.le⟩

/-- The site enumeration as an equivalence onto the subtype of sites. -/
def siteEquiv : Fin N.sites.card ≃ N.sites :=
  (N.sites.orderIsoOfFin rfl).toEquiv

theorem siteEquiv_coe (i : Fin N.sites.card) :
    ((N.siteEquiv i : N.sites) : Fin F.q) = N.sites.orderEmbOfFin rfl i := by
  simp [siteEquiv]

/-- On the real axis the complex charge matrix is the complexified real one, reindexed. -/
theorem chargeMatrix_ofReal {n : ℕ} {β K : ℝ} {f : Fin F.q → ℂ → ℂ}
    {c E : Fin F.q → Fin F.q → ℂ → ℂ} (hd : N.StripData β K n f c E) {t : ℝ}
    (ht : (t : ℂ) ∈ N.strip n β) :
    chargeMatrix (fun i => f (N.sites.orderEmbOfFin rfl i))
        (fun i k => c (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
        (fun i k => E (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k)) t =
      ((N.chargeMat n N.sites t).submatrix N.siteEquiv N.siteEquiv).map
        (fun x : ℝ => (x : ℂ)) := by
  obtain ⟨-, -, -, hf, hc, hE, -⟩ := hd
  ext i k
  have hi : N.sites.orderEmbOfFin rfl i ∈ N.sites := Finset.orderEmbOfFin_mem _ _ _
  have hk : N.sites.orderEmbOfFin rfl k ∈ N.sites := Finset.orderEmbOfFin_mem _ _ _
  simp only [chargeMatrix, TreeNode.chargeMat, Matrix.of_apply, Matrix.map_apply,
    Matrix.submatrix_apply, siteEquiv_coe]
  rw [hE _ hi _ hk t ht]
  by_cases hik : i = k
  · subst hik
    simp only [if_true, hf _ hi t ht]
    push_cast; ring
  · have hne : N.siteEquiv i ≠ N.siteEquiv k := fun h => hik (N.siteEquiv.injective h)
    rw [if_neg hik, if_neg hne, hc _ hi _ hk t ht]
    push_cast; rfl

/-- On the real axis the entrywise derivative of the complex charge matrix is the complexified
derivative of the real one. -/
theorem matDeriv_ofReal {n : ℕ} {β K : ℝ} {f : Fin F.q → ℂ → ℂ}
    {c E : Fin F.q → Fin F.q → ℂ → ℂ} (hd : N.StripData β K n f c E) {t : ℝ}
    (ht : (t : ℂ) ∈ N.strip n β) :
    matDeriv (chargeMatrix (fun i => f (N.sites.orderEmbOfFin rfl i))
        (fun i k => c (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
        (fun i k => E (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))) t =
      (Matrix.of fun i k => deriv (fun s => N.chargeMat n N.sites s (N.siteEquiv i)
        (N.siteEquiv k)) t).map (fun x : ℝ => (x : ℂ)) := by
  have hd' := hd
  obtain ⟨hfa, hca, hEa, hf, hc, hE, -⟩ := hd
  ext i k
  have hi : N.sites.orderEmbOfFin rfl i ∈ N.sites := Finset.orderEmbOfFin_mem _ _ _
  have hk : N.sites.orderEmbOfFin rfl k ∈ N.sites := Finset.orderEmbOfFin_mem _ _ _
  simp only [matDeriv, Matrix.of_apply, Matrix.map_apply]
  refine deriv_eq_of_eqOn_real (N.isOpen_strip n β) ?_ ht fun s hs => ?_
  · simp only [chargeMatrix, Matrix.of_apply]
    by_cases hik : i = k
    · simp only [hik, if_true]
      exact ((hfa _ hk).neg).add (hEa _ hk _ hk)
    · simp only [if_neg hik]
      exact (hca _ hi _ hk).add (hEa _ hi _ hk)
  · have := congrArg (fun M => M i k) (N.chargeMatrix_ofReal hd' hs)
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using this

theorem finrank_ker_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix κ κ ℝ) (e : ι ≃ κ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (A.submatrix e e))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) := by
  have h1 := (Matrix.toLin' (A.submatrix e e)).finrank_range_add_finrank_ker
  have h2 := (Matrix.toLin' A).finrank_range_add_finrank_ker
  have hr := Matrix.rank_submatrix A e e
  have hc : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  simp only [Matrix.rank, Module.finrank_fintype_fun_eq_card] at h1 h2 hr
  change Module.finrank ℝ (LinearMap.range (A.submatrix e e).mulVecLin) + _ = _ at h1
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) + _ = _ at h2
  omega

theorem nonempty_nodeCompletion : Nonempty (NodeCompletion N) := by
  classical
  obtain ⟨β, K, hβ, hstrip⟩ := N.exists_stripData
  have key : ∀ n, ∃ (f : Fin F.q → ℂ → ℂ) (c E : Fin F.q → Fin F.q → ℂ → ℂ),
      ((∃ f c E, N.StripData β K n f c E) → N.StripData β K n f c E) ∧
        (∀ i k, c i k = c k i) ∧ (∀ i k, E i k = E k i) := by
    intro n
    by_cases h : ∃ f c E, N.StripData β K n f c E
    · obtain ⟨f, c, E, hd⟩ := h
      exact ⟨f, c, E, fun _ => hd, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' h, fun _ _ => rfl, fun _ _ => rfl⟩
  choose f c E hfce hcs hEs using key
  have hD : ∀ᶠ n in (𝔘 : Filter ℕ), N.StripData β K n (f n) (c n) (E n) :=
    hstrip.mono fun n hn => hfce n hn
  obtain ⟨Kf, hKf⟩ := N.compF_deriv N.sites subset_rfl
  refine ⟨{
    f := f, c := c, E := E, β := β, β_pos := hβ, K := K
    an := hD.mono fun n hd i hi k hk => ⟨hd.1 i hi, hd.2.1 i hi k hk, hd.2.2.1 i hi k hk⟩
    c_symm := hcs
    E_symm := hEs
    real := hD.mono fun n hd i hi k hk t ht => by
      obtain ⟨-, -, -, hf, hc, hE, -⟩ := hd
      refine ⟨?_, ?_, ?_⟩
      · rw [hf i hi t ht]; exact ofReal_im _
      · rw [hc i hi k hk t ht]; exact ofReal_im _
      · rw [hE i hi k hk t ht]; exact ofReal_im _
    f_zero := by
      filter_upwards [hD, N.compF_sep, N.sep_mem_rootInterval, N.log_mem_window]
        with n hd hsep hmem hwin i hi
      have ht := N.ofReal_mem_strip hβ (hwin _ (hmem i hi).1 (hmem i hi).2)
      rw [hd.2.2.2.1 i hi _ ht, hsep i hi, ofReal_zero]
    f_slope := fun ε hε => by
      filter_upwards [hD, hKf ε hε] with n hd hsl i hi t ht
      rw [deriv_eq_of_eqOn_real (N.isOpen_strip n β) (hd.1 i hi) ht
        (fun s hs => hd.2.2.2.1 i hi s hs), ← ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_eq_abs]
      exact (hsl t (N.mem_Icc_of_mem_strip ht) i hi).1
    f_curv := hD.mono fun n hd i hi z hz => hd.2.2.2.2.2.2.2.2.1 i hi z hz
    c_close := fun ε hε => by
      filter_upwards [hD, N.compC_close ε hε] with n hd hcl i hi k hk hik t ht
      rw [hd.2.2.2.2.1 i hi k hk t ht, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact hcl t (N.mem_Icc_of_mem_strip ht) i hi k hk hik
    c_bdd := hD.mono fun n hd i hi k hk hik z hz => hd.2.2.2.2.2.2.2.2.2.1 i hi k hk hik z hz
    E_col := hD.mono fun n hd i hi k hk z hz => hd.2.2.2.2.2.2.2.2.2.2 i hi k hk z hz
    root_mem := N.root_chain.mono fun n h k hk => by
      rw [Finset.mem_Icc] at hk; exact h k hk.1 hk.2
    sep_mem := N.sep_mem_rootInterval
    null_eq := by
      filter_upwards [hD, N.chargeMat_nullity N.sites subset_rfl, N.crossDim_sites]
        with n hd hnull hcross t ht
      have hI := N.mem_Icc_of_mem_strip ht
      rw [chargeNullity, N.chargeMatrix_ofReal hd ht, finrank_ker_map_ofReal, ← hcross t hI,
        ← hnull t hI]
      exact finrank_ker_submatrix _ _
    cross := by
      filter_upwards [hD, N.chargeMat_deriv_neg N.sites subset_rfl, N.root_chain,
        N.log_mem_window] with n hd hneg hch hwin r hr v
      intro _ _ hv
      rw [Finset.mem_Icc] at hr
      have hroot := hch r hr.1 hr.2
      have hw := hwin _ hroot.1 hroot.2
      have ht := N.ofReal_mem_strip hβ hw
      have hI : Real.log (N.root n r) ∈ Set.Icc (N.hyp.lo n) (N.hyp.hi n) := ⟨hw.1.le, hw.2.le⟩
      rw [N.matDeriv_ofReal hd ht, re_star_dotProduct_mulVec_ofReal]
      have e : ∀ G : N.sites → N.sites → ℝ, ∑ i, ∑ k, G i k =
          ∑ i, ∑ k, G (N.siteEquiv i) (N.siteEquiv k) := fun G => by
        rw [← N.siteEquiv.sum_comp]
        exact Finset.sum_congr rfl fun i _ => (N.siteEquiv.sum_comp _).symm
      have hq : ∀ a : Fin N.sites.card → ℝ, a ≠ 0 →
          ∑ i, ∑ k, a i * (Matrix.of fun i k => deriv (fun s =>
            N.chargeMat n N.sites s (N.siteEquiv i) (N.siteEquiv k))
              (Real.log (N.root n r))) i k * a k < 0 := by
        intro a ha
        have h := hneg _ hI (a ∘ N.siteEquiv.symm) (by
          intro h0; apply ha; funext i; simpa using congrFun h0 (N.siteEquiv i))
        rw [e] at h
        simpa [Function.comp_def] using h
      have hq0 : ∀ a : Fin N.sites.card → ℝ,
          ∑ i, ∑ k, a i * (Matrix.of fun i k => deriv (fun s =>
            N.chargeMat n N.sites s (N.siteEquiv i) (N.siteEquiv k))
              (Real.log (N.root n r))) i k * a k ≤ 0 := by
        intro a
        by_cases ha : a = 0
        · simp [ha]
        · exact (hq a ha).le
      by_cases hre : (fun i => (v i).re) = 0
      · have him : (fun i => (v i).im) ≠ 0 := by
          intro h; apply hv; funext i
          apply Complex.ext
          · exact congrFun hre i
          · exact congrFun h i
        linarith [hq0 (fun i => (v i).re), hq _ him]
      · linarith [hq _ hre, hq0 (fun i => (v i).im)] }⟩

/-- The completion record of a node. -/
def nodeCompletion : NodeCompletion N := Classical.choice N.nonempty_nodeCompletion

end TreeNode

end LTFixedRank
