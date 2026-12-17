import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Completions.Strip
import LTFixedRank.Matrix.EigBridge

/-!
# Ordered crossings of the charge matrix

Paper, Section 6.1. On the full site set of a node, the decreasingly ordered eigenvalues of the
charge matrix `M(t)` are strictly decreasing in `t` (`chargeMat_deriv_neg`), each crosses zero at
most once, and the crossings are the coupled roots with multiplicity (`chargeMat_nullity`,
`crossDim_sites`). As the roots are ordered (`root_anti`), the `(a+1)`-st eigenvalue vanishes at
`log H_{a+1}`.
-/

open Filter Topology Finset Matrix

noncomputable section

namespace LTFixedRank

namespace TreeNode

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

variable (P : TreeNode C)

/-- The charge matrix is symmetric on the open window. -/
theorem chargeMat_isHermitian : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, P.hyp.lo n < t → t < P.hyp.hi n →
    (P.chargeMat n P.sites t).IsHermitian := by
  obtain ⟨β, K, hβ, h⟩ := P.exists_strip P.sites subset_rfl
  filter_upwards [h] with n hn
  obtain ⟨f, c, E, -, -, -, -, hc, hE, hcs, hEs, -⟩ := hn
  intro t hlo hhi
  have ht : (t : ℂ) ∈ P.strip n β := by simp [TreeNode.strip, hlo, hhi, hβ]
  ext i k
  simp only [Matrix.conjTranspose_apply, star_trivial, TreeNode.chargeMat, Matrix.of_apply]
  have hE' : P.compE n P.sites k i t = P.compE n P.sites i k t := by
    have h1 := hE k k.2 i i.2 t ht
    have h2 := hE i i.2 k k.2 t ht
    rw [hEs k i] at h1
    exact_mod_cast h1.symm.trans h2
  rw [hE']
  by_cases hik : i = k
  · subst hik; rfl
  · rw [if_neg (Ne.symm hik), if_neg hik]
    congr 1
    have h1 := hc k k.2 i i.2 t ht
    have h2 := hc i i.2 k k.2 t ht
    rw [hcs k i] at h1
    exact_mod_cast h1.symm.trans h2

lemma isOpen_strip (n : ℕ) (β : ℝ) : IsOpen (P.strip n β) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)))

lemma differentiableAt_of_strip {β : ℝ} (hβ : 0 < β) {n : ℕ} {g : ℂ → ℂ} {h : ℝ → ℝ}
    (hg : DifferentiableOn ℂ g (P.strip n β)) (hgh : ∀ t : ℝ, (t : ℂ) ∈ P.strip n β → g t = h t)
    {t : ℝ} (hlo : P.hyp.lo n < t) (hhi : t < P.hyp.hi n) : DifferentiableAt ℝ h t := by
  have hmem : ∀ x : ℝ, P.hyp.lo n < x → x < P.hyp.hi n → (x : ℂ) ∈ P.strip n β := fun x h1 h2 => by
    simp [TreeNode.strip, h1, h2, hβ]
  have hd : DifferentiableAt ℂ g t :=
    hg.differentiableAt ((P.isOpen_strip n β).mem_nhds (hmem t hlo hhi))
  have hre := hd.hasDerivAt.real_of_complex
  refine (hre.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
  rw [hgh x (hmem x hx.1 hx.2), Complex.ofReal_re]

/-- The entries of the charge matrix are differentiable on the open window. -/
theorem chargeMat_differentiableAt : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, P.hyp.lo n < t →
    t < P.hyp.hi n → ∀ i k : P.sites,
      DifferentiableAt ℝ (fun s => P.chargeMat n P.sites s i k) t := by
  obtain ⟨β, K, hβ, h⟩ := P.exists_strip P.sites subset_rfl
  filter_upwards [h] with n hn
  obtain ⟨f, c, E, hf, hcd, hEd, hfe, hce, hEe, -⟩ := hn
  intro t hlo hhi i k
  simp only [TreeNode.chargeMat, Matrix.of_apply]
  have hF := P.differentiableAt_of_strip hβ (hf i i.2) (hfe i i.2) hlo hhi
  have hC := P.differentiableAt_of_strip hβ (hcd i i.2 k k.2) (hce i i.2 k k.2) hlo hhi
  have hE := P.differentiableAt_of_strip hβ (hEd i i.2 k k.2) (hEe i i.2 k k.2) hlo hhi
  by_cases hik : i = k
  · simp only [if_pos hik]; exact hF.neg.add hE
  · simp only [if_neg hik]; exact hC.add hE

/-- Two antitone sequences with the same fibre cardinalities agree. -/
lemma eq_of_antitone_of_card_fiber {s : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i k, i ≤ k → k < s → f k ≤ f i) (hg : ∀ i k, i ≤ k → k < s → g k ≤ g i)
    (hc : ∀ c, ((range s).filter (f · = c)).card = ((range s).filter (g · = c)).card) :
    ∀ k < s, f k = g k := by
  have hge : ∀ c, ((range s).filter (c ≤ f ·)).card = ((range s).filter (c ≤ g ·)).card := by
    intro c
    set V := ((range s).image f ∪ (range s).image g).filter (c ≤ ·)
    have key : ∀ h : ℕ → ℝ, (∀ i ∈ range s, h i ∈ (range s).image f ∪ (range s).image g) →
        ((range s).filter (c ≤ h ·)).card = ∑ v ∈ V, ((range s).filter (h · = v)).card := by
      intro h hh
      rw [card_eq_sum_card_fiberwise (f := h) (t := V) fun i hi =>
        mem_filter.2 ⟨hh i (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩]
      refine sum_congr rfl fun v hv => ?_
      have hcv : c ≤ v := (mem_filter.1 hv).2
      congr 1; ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hcv⟩, h2⟩
    rw [key f fun i hi => mem_union_left _ (mem_image_of_mem f hi),
      key g fun i hi => mem_union_right _ (mem_image_of_mem g hi)]
    exact sum_congr rfl fun v _ => hc v
  have half : ∀ (f g : ℕ → ℝ), (∀ i k, i ≤ k → k < s → f k ≤ f i) →
      (∀ i k, i ≤ k → k < s → g k ≤ g i) →
      (∀ c, ((range s).filter (c ≤ f ·)).card = ((range s).filter (c ≤ g ·)).card) →
      ∀ k < s, g k ≤ f k := by
    intro f g hf hg hge k hk
    have hsub : range (k + 1) ⊆ (range s).filter (g k ≤ g ·) := fun i hi => by
      simp only [mem_range] at hi
      exact mem_filter.2 ⟨mem_range.2 (by omega), hg i k (by omega) hk⟩
    have hcard := card_le_card hsub
    rw [card_range, ← hge] at hcard
    by_contra hlt
    push Not at hlt
    have hsub2 : (range s).filter (g k ≤ f ·) ⊆ range k := fun i hi => by
      simp only [mem_filter, mem_range] at hi ⊢
      by_contra hik
      push Not at hik
      linarith [hf k i hik hi.1]
    have := card_le_card hsub2
    rw [card_range] at this
    omega
  intro k hk
  exact le_antisymm (half g f hg hf (fun c => (hge c).symm) k hk) (half f g hf hg hge k hk)

lemma card_filter_Icc_shift (s : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Icc 1 s).filter p).card = ((range s).filter fun k => p (k + 1)).card := by
  symm
  refine card_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega) (fun j hj => ?_)
  · simp only [mem_filter, mem_range, mem_Icc] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩
  · simp only [mem_filter, mem_Icc] at hj
    refine ⟨j - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by rw [show j - 1 + 1 = j by omega]; exact hj.2⟩

/-- The ordered charge eigenvalues cross zero at the ordered log roots. -/
theorem chargeMat_eigDesc_root : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a < P.sites.card,
    eigDesc (P.chargeMat n P.sites (Real.log (P.root n (a + 1)))) a = 0 := by
  have hs : 0 < P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  filter_upwards [P.chargeMat_nullity P.sites subset_rfl, P.crossDim_sites,
    P.chargeMat_deriv_neg P.sites subset_rfl, P.chargeMat_isHermitian,
    P.chargeMat_differentiableAt, P.hyp.root_anti, P.hyp.root_pos, P.hyp.window]
    with n hnull hcr hder hherm hdiff hanti hpos hwin
  set s := P.sites.card with hs_def
  set M : ℝ → Matrix P.sites P.sites ℝ := fun t => P.chargeMat n P.sites t
  set r : ℕ → ℝ := fun j => Real.log (P.root n j)
  have hcardS : Fintype.card P.sites = s := Fintype.card_coe _
  have hchain : ∀ k k', 1 ≤ k → k ≤ k' → k' ≤ s → P.root n k' ≤ P.root n k := by
    intro k k' hk hkk hk'
    induction k', hkk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hanti m (by omega) (by omega)).trans (ih (by omega))
  have hrw : ∀ j, 1 ≤ j → j ≤ s → P.hyp.lo n < r j ∧ r j < P.hyp.hi n := by
    intro j hj hjs
    have h1 := Real.log_le_log (hpos s hs le_rfl) (hchain j s hj hjs le_rfl)
    have h2 := Real.log_le_log (hpos j hj hjs) (hchain 1 j le_rfl hj hjs)
    have h3 := Real.log_le_log (hpos s hs le_rfl) (hchain 1 s le_rfl hs le_rfl)
    constructor <;> simp only [r] <;> linarith [hwin.1, hwin.2]
  have hranti : ∀ i k, i ≤ k → k < s → r (k + 1) ≤ r (i + 1) := fun i k hik hk =>
    Real.log_le_log (hpos _ (by omega) (by omega)) (hchain _ _ (by omega) (by omega) (by omega))
  -- zero counts
  have hcnt : ∀ t, P.hyp.lo n < t → t < P.hyp.hi n →
      ((range s).filter fun k => eigDesc (M t) k = 0).card =
        ((Icc 1 s).filter fun j => r j = t).card := by
    intro t h1 h2
    have := finrank_ker_eq_card (hherm t h1 h2)
    rw [hcardS] at this
    rw [← this, hnull t ⟨h1.le, h2.le⟩, hcr t ⟨h1.le, h2.le⟩]
  -- monotonicity of the quadratic forms and of the sorted eigenvalues
  have hform : ∀ v : P.sites → ℝ, ∀ t1 t2, P.hyp.lo n < t1 → t1 ≤ t2 → t2 < P.hyp.hi n →
      v ⬝ᵥ (M t2 *ᵥ v) ≤ v ⬝ᵥ (M t1 *ᵥ v) := by
    intro v t1 t2 h1 h12 h2
    set φ : ℝ → ℝ := fun t => ∑ i, ∑ k, v i * M t i k * v k
    have hφ : ∀ t, v ⬝ᵥ (M t *ᵥ v) = φ t := fun t => by
      simp only [φ, dotProduct, mulVec, Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    have hφd : ∀ t, P.hyp.lo n < t → t < P.hyp.hi n →
        HasDerivAt φ (∑ i, ∑ k, v i * deriv (fun s => M s i k) t * v k) t := fun t ht1 ht2 =>
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ =>
        (((hdiff t ht1 ht2 i k).hasDerivAt).const_mul (v i)).mul_const (v k)
    have hA : AntitoneOn φ (Set.Icc t1 t2) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t1 t2)
      · intro t ht
        exact (hφd t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφd t (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφd t (by linarith [ht.1]) (by linarith [ht.2])).deriv]
        by_cases hv : v = 0
        · simp [hv]
        · exact (hder t ⟨by linarith [ht.1], by linarith [ht.2]⟩ v hv).le
    rw [hφ, hφ]
    exact hA ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  have hmono : ∀ k t1 t2, P.hyp.lo n < t1 → t1 ≤ t2 → t2 < P.hyp.hi n →
      eigDesc (M t2) k ≤ eigDesc (M t1) k := fun k t1 t2 h1 h12 h2 =>
    eigDesc_mono (hherm t2 (by linarith) h2) (hherm t1 h1 (by linarith))
      (fun v => hform v t1 t2 h1 h12 h2) k
  -- the root values
  set R : Finset ℝ := (Icc 1 s).image r
  have hRw : ∀ t ∈ R, P.hyp.lo n < t ∧ t < P.hyp.hi n := fun t ht => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
    rw [mem_Icc] at hj; exact hrw j hj.1 hj.2
  -- each sorted eigenvalue vanishes at most once
  have huniq : ∀ k < s, ∀ t1 t2, P.hyp.lo n < t1 → t1 < P.hyp.hi n → P.hyp.lo n < t2 →
      t2 < P.hyp.hi n → eigDesc (M t1) k = 0 → eigDesc (M t2) k = 0 → t1 = t2 := by
    intro k hk t1 t2 a1 b1 a2 b2 h1 h2
    by_contra hne
    wlog hlt : t1 < t2 generalizing t1 t2
    · exact this t2 t1 a2 b2 a1 b1 h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hsub : Set.Icc t1 t2 ⊆ (R : Set ℝ) := by
      intro t ht
      have hz : eigDesc (M t) k = 0 := by
        have u1 := hmono k t1 t a1 ht.1 (by linarith [ht.2])
        have u2 := hmono k t t2 (by linarith [ht.1]) ht.2 b2
        linarith
      have hp : 0 < ((range s).filter fun k => eigDesc (M t) k = 0).card :=
        card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, hz⟩⟩
      rw [hcnt t (by linarith [ht.1]) (by linarith [ht.2])] at hp
      obtain ⟨j, hj⟩ := card_pos.1 hp
      exact mem_coe.2 (mem_image.2 ⟨j, (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩)
    exact (Set.Icc_infinite hlt) (R.finite_toSet.subset hsub)
  -- every sorted eigenvalue vanishes at a root value
  have hcover : ∀ k < s, ∃ t ∈ R, eigDesc (M t) k = 0 := by
    set Kz : ℝ → Finset ℕ := fun t => (range s).filter fun k => eigDesc (M t) k = 0
    have hdisj : (R : Set ℝ).PairwiseDisjoint Kz := by
      intro t1 ht1 t2 ht2 hne
      rw [Function.onFun, disjoint_left]
      intro k hk1 hk2
      have hw1 := hRw t1 ht1
      have hw2 := hRw t2 ht2
      exact hne (huniq k (mem_range.1 (mem_filter.1 hk1).1) t1 t2 hw1.1 hw1.2 hw2.1 hw2.2
        (mem_filter.1 hk1).2 (mem_filter.1 hk2).2)
    have hsum : (R.biUnion Kz).card = s := by
      rw [card_biUnion hdisj]
      have e : ∑ t ∈ R, (Kz t).card = ∑ t ∈ R, ((Icc 1 s).filter fun j => r j = t).card :=
        sum_congr rfl fun t ht => hcnt t (hRw t ht).1 (hRw t ht).2
      rw [e, ← card_eq_sum_card_fiberwise (fun j hj => mem_image_of_mem r hj)]
      simp
    have hsub : R.biUnion Kz ⊆ range s := biUnion_subset.2 fun t _ => filter_subset _ _
    have heq := eq_of_subset_of_card_le hsub (by rw [hsum, card_range])
    intro k hk
    have hk' : k ∈ R.biUnion Kz := heq ▸ mem_range.2 hk
    obtain ⟨t, ht, hkt⟩ := mem_biUnion.1 hk'
    exact ⟨t, ht, (mem_filter.1 hkt).2⟩
  choose! tz htzR htz0 using hcover
  have htzw : ∀ k < s, P.hyp.lo n < tz k ∧ tz k < P.hyp.hi n := fun k hk => hRw _ (htzR k hk)
  -- the zeros are ordered
  have htz_anti : ∀ i k, i ≤ k → k < s → tz k ≤ tz i := by
    intro i k hik hk
    by_contra hlt
    push Not at hlt
    have hwi := htzw i (by omega)
    have hwk := htzw k hk
    have h1 := hmono i (tz i) (tz k) hwi.1 hlt.le hwk.2
    have h2 : eigDesc (M (tz k)) k ≤ eigDesc (M (tz k)) i :=
      eigDesc_antitone (hherm _ hwk.1 hwk.2) hik (by rw [hcardS]; exact hk)
    rw [htz0 i (by omega)] at h1
    rw [htz0 k hk] at h2
    exact (ne_of_lt hlt) (huniq i (by omega) _ _ hwi.1 hwi.2 hwk.1 hwk.2 (htz0 i (by omega))
      (le_antisymm h1 h2))
  -- equal fibres
  have hfib : ∀ c, ((range s).filter (tz · = c)).card =
      ((range s).filter fun k => r (k + 1) = c).card := by
    intro c
    by_cases hc : P.hyp.lo n < c ∧ c < P.hyp.hi n
    · have e1 : (range s).filter (tz · = c) = (range s).filter fun k => eigDesc (M c) k = 0 := by
        ext k
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨hk, rfl⟩; exact ⟨hk, htz0 k hk⟩
        · rintro ⟨hk, hz⟩
          exact ⟨hk, huniq k hk _ _ (htzw k hk).1 (htzw k hk).2 hc.1 hc.2 (htz0 k hk) hz⟩
      rw [e1, hcnt c hc.1 hc.2, card_filter_Icc_shift]
    · have e1 : (range s).filter (tz · = c) = ∅ := by
        ext k
        simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hk h; exact hc (h ▸ htzw k hk)
      have e2 : (range s).filter (fun k => r (k + 1) = c) = ∅ := by
        ext k
        simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hk h; exact hc (h ▸ hrw (k + 1) (by omega) (by omega))
      rw [e1, e2]
  intro a ha
  have := eq_of_antitone_of_card_fiber htz_anti hranti hfib a ha
  show eigDesc (M (r (a + 1))) a = 0
  rw [← this]; exact htz0 a ha
end TreeNode

end LTFixedRank
