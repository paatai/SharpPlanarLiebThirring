import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.StepCells
import LTFixedRank.Cut.NextExterior.Counts
import LTFixedRank.Cut.NextExterior.ScreenStage

/-!
# The compact components of the next stage: construction

The data of the `CutComponents` record of `step_components`: the connected components of the fixed
edge graph `G` (`comp`, `rep`), the slowest centres `cn`, the centres, slowest momenta and radii of
the component discs, the predicate `Q` of the indices where the discs are the cut discs, and the
deterministic geometric lemmas about them.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace StepComp

section graph

variable {N : ℕ} (G : SimpleGraph (Fin N))

open Classical in
/-- The number of connected components of `G`. -/
noncomputable def nc : ℕ := Fintype.card G.ConnectedComponent

open Classical in
noncomputable def eqv : G.ConnectedComponent ≃ Fin (nc G) := Fintype.equivFin _

/-- The component of a site. -/
noncomputable def comp (l : Fin N) : Fin (nc G) := eqv G (G.connectedComponentMk l)

/-- A representative site of a component. -/
noncomputable def rep (c : Fin (nc G)) : Fin N := Quot.out ((eqv G).symm c)

lemma mk_rep (c : Fin (nc G)) : G.connectedComponentMk (rep G c) = (eqv G).symm c :=
  Quot.out_eq _

lemma comp_rep (c : Fin (nc G)) : comp G (rep G c) = c := by
  unfold comp; rw [mk_rep]; simp

lemma reachable_rep (l : Fin N) : G.Reachable (rep G (comp G l)) l := by
  apply SimpleGraph.ConnectedComponent.eq.1
  rw [mk_rep]; unfold comp; simp

end graph

lemma smul_mem_closedBall_iff {k : ℝ} (hk : 0 < k) (y X : Plane) (r : ℝ) :
    k • y ∈ closedBall (k • X) r ↔ ‖y - X‖ ≤ r / k := by
  rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
    le_div_iff₀ hk, mul_comm]

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b)
  {m : ℕ} (hm : m ≤ b)
  (θ σ ν C₁ C₂ : ℝ) (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))) (R : ℕ → Prop)

/-- The slowest centre of a component at index `n`. -/
noncomputable def cn (n : ℕ) (c : Fin (nc G)) : Fin (S.npole + (m + 1 - S.a)) :=
  Cut.cen G (transDataR Sel hm n).T (rep G c)

lemma cn_comp (n : ℕ) (l : Fin (S.npole + (m + 1 - S.a))) :
    cn Sel hm G n (comp G l) = Cut.cen G (transDataR Sel hm n).T l :=
  Cut.cen_eq_cen _ _ (reachable_rep G l)

lemma comp_cn (n : ℕ) (c : Fin (nc G)) : comp G (cn Sel hm G n c) = c := by
  unfold comp cn
  rw [Cut.cen_mk, mk_rep]; simp

noncomputable def centre (n : ℕ) (c : Fin (nc G)) : Plane := stepXR Sel hm n (cn Sel hm G n c)

noncomputable def sC (n : ℕ) (c : Fin (nc G)) : ℝ := stepSR Sel hm n (cn Sel hm G n c)

/-- The component radius `2 A_c / k₊` of the cut. -/
noncomputable def A0 (n : ℕ) (c : Fin (nc G)) : ℝ :=
  2 * Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c) / T.k n (m + 1)

/-- The indices where the component discs are the cut discs: valid transition indices on which
the placement factor `(N - 1) e^{-σ T_m}` is at most one and an extra condition `R` holds. -/
def Q (n : ℕ) : Prop :=
  TransGoodR Sel hm θ σ ν C₁ C₂ G n ∧
    (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) - 1) * Real.exp (-σ * (transDataR Sel hm n).Tm) ≤ 1 ∧ R n

open Classical in
/-- The component radius; off `Q` it is enlarged to contain all sites and all component discs. -/
noncomputable def A (n : ℕ) (c : Fin (nc G)) : ℝ :=
  if Q Sel hm θ σ ν C₁ C₂ G R n then A0 Sel hm θ G n c
  else A0 Sel hm θ G n c + 1 + ∑ l, ‖stepXR Sel hm n l - centre Sel hm G n c‖ + ∑ l, A0 Sel hm θ G n (comp G l)

lemma A0_pos (n : ℕ) (hk : 0 < T.k n (m + 1)) (c : Fin (nc G)) : 0 < A0 Sel hm θ G n c :=
  div_pos (mul_pos two_pos (Cut.physA_pos _)) hk

lemma A0_le_A (n : ℕ) (hk : 0 < T.k n (m + 1)) (c : Fin (nc G)) :
    A0 Sel hm θ G n c ≤ A Sel hm θ σ ν C₁ C₂ G R n c := by
  unfold A; split_ifs
  · exact le_rfl
  · have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
      norm_nonneg (stepXR Sel hm n l - centre Sel hm G n c)
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => (A0_pos Sel hm θ G n hk (comp G l)).le
    linarith

lemma A_of_Q {n : ℕ} (hn : Q Sel hm θ σ ν C₁ C₂ G R n) (c : Fin (nc G)) :
    A Sel hm θ σ ν C₁ C₂ G R n c = A0 Sel hm θ G n c := by
  simp only [A, hn, ↓reduceIte]

lemma A_of_not_Q {n : ℕ} (hn : ¬ Q Sel hm θ σ ν C₁ C₂ G R n) (hk : 0 < T.k n (m + 1))
    (c : Fin (nc G)) (l : Fin (S.npole + (m + 1 - S.a))) :
    ‖stepXR Sel hm n l - centre Sel hm G n c‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n c := by
  classical
  simp only [A, hn, ↓reduceIte]
  have h1 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
    norm_nonneg (stepXR Sel hm n l - centre Sel hm G n c)) (Finset.mem_univ l)
  have h2 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => (A0_pos Sel hm θ G n hk (comp G l)).le
  have h3 := A0_pos Sel hm θ G n hk c
  linarith

/-- Off `Q` every component disc lies in the enlarged disc of each component. -/
lemma disc_of_not_Q {n : ℕ} (hn : ¬ Q Sel hm θ σ ν C₁ C₂ G R n) (hk : 0 < T.k n (m + 1))
    (c : Fin (nc G)) (i : Fin (S.npole + (m + 1 - S.a))) {y : Plane}
    (hy : ‖y - centre Sel hm G n (comp G i)‖ ≤ A0 Sel hm θ G n (comp G i)) :
    ‖y - centre Sel hm G n c‖ ≤ A Sel hm θ σ ν C₁ C₂ G R n c := by
  classical
  simp only [A, hn, ↓reduceIte]
  have h1 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
    norm_nonneg (stepXR Sel hm n l - centre Sel hm G n c)) (Finset.mem_univ (cn Sel hm G n (comp G i)))
  have h2 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
    (A0_pos Sel hm θ G n hk (comp G l)).le) (Finset.mem_univ i)
  have h3 := A0_pos Sel hm θ G n hk c
  have h4 := norm_sub_le_norm_sub_add_norm_sub y (centre Sel hm G n (comp G i)) (centre Sel hm G n c)
  have h5 : centre Sel hm G n (comp G i) = stepXR Sel hm n (cn Sel hm G n (comp G i)) := rfl
  rw [h5] at h4 hy
  linarith

/-- The cut discs, at a valid index, in the normalized units. -/
lemma mem_cut_iff {n : ℕ} (hG : Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ = G)
    (hk : 0 < T.k n (m + 1)) (y : Plane) (i : Fin (S.npole + (m + 1 - S.a))) :
    T.k n (m + 1) • y ∈ closedBall ((transDataR Sel hm n).x
        (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i))
      (2 * Cut.physA (transDataR Sel hm n).T θ
        (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i))
      ↔ ‖y - centre Sel hm G n (comp G i)‖ ≤ A0 Sel hm θ G n (comp G i) := by
  rw [hG, ← cn_comp]
  exact smul_mem_closedBall_iff hk y _ _

/-- **Pole placement** on `Q`: every site lies in the inner half of its component disc. -/
lemma polein {n : ℕ} (hn : Q Sel hm θ σ ν C₁ C₂ G R n) (hσ : 0 ≤ σ) (hθσ : θ - σ ≤ 1)
    (hk : 0 < T.k n (m + 1)) (l : Fin (S.npole + (m + 1 - S.a))) :
    ‖stepXR Sel hm n l - centre Sel hm G n (comp G l)‖ ≤ A0 Sel hm θ G n (comp G l) / 2 := by
  obtain ⟨⟨hH, -, hG, -⟩, hsmall, -⟩ := hn
  have hd := Cut.dist_cen_le (x := (transDataR Sel hm n).x) (T := (transDataR Sel hm n).T) (θ := θ)
    (σ := σ) hθσ l
  rw [hG, ← cn_comp] at hd
  set c := cn Sel hm G n (comp G l)
  have hTm : (transDataR Sel hm n).Tm ≤ (transDataR Sel hm n).T c := hH.Tm_le c
  have hN : (0 : ℝ) ≤ ((S.npole + (m + 1 - S.a) : ℕ) : ℝ) - 1 := by
    have : 1 ≤ S.npole + (m + 1 - S.a) := Nat.one_le_iff_ne_zero.2 (Fin.pos l).ne'
    rw [sub_nonneg]; exact_mod_cast this
  have he : Real.exp ((θ - σ - 1) * (transDataR Sel hm n).T c) =
      Real.exp (-σ * (transDataR Sel hm n).T c) * Cut.physA (transDataR Sel hm n).T θ c := by
    unfold Cut.physA; rw [← Real.exp_add]; ring_nf
  have hmono : Real.exp (-σ * (transDataR Sel hm n).T c) ≤ Real.exp (-σ * (transDataR Sel hm n).Tm) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hA := Cut.physA_pos (T := (transDataR Sel hm n).T) (θ := θ) c
  have hd' : dist ((transDataR Sel hm n).x l) ((transDataR Sel hm n).x c) ≤
      Cut.physA (transDataR Sel hm n).T θ c := by
    rw [he] at hd
    calc _ ≤ _ := hd
      _ ≤ (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) - 1) * Real.exp (-σ * (transDataR Sel hm n).Tm) *
          Cut.physA (transDataR Sel hm n).T θ c := by
        rw [mul_assoc]; gcongr
      _ ≤ 1 * Cut.physA (transDataR Sel hm n).T θ c := by gcongr
      _ = _ := one_mul _
  have hx : ∀ i, (transDataR Sel hm n).x i = T.k n (m + 1) • stepXR Sel hm n i := fun i => rfl
  rw [hx, hx, ← mem_closedBall, smul_mem_closedBall_iff hk] at hd'
  unfold A0 centre
  rw [show 2 * Cut.physA (transDataR Sel hm n).T θ c / T.k n (m + 1) / 2 =
    Cut.physA (transDataR Sel hm n).T θ c / T.k n (m + 1) by ring]
  exact hd'

/-- The separation inequality behind `hsep` (`κ = σ/2`). -/
lemma sep_aux {σ θ a a' : ℝ} (hθσ : θ + σ ≤ 1) (h2 : 2 ≤ Real.exp (σ * a / 2)) :
    Real.exp (σ * a / 2) * (2 * Real.exp ((θ - 1) * a)) ≤
      Real.exp (σ * min a a') * max (Real.exp ((θ - 1) * a)) (Real.exp ((θ - 1) * a')) := by
  have hE : 2 * Real.exp (σ * a / 2) ≤ Real.exp (σ * a) := by
    have : Real.exp (σ * a) = Real.exp (σ * a / 2) * Real.exp (σ * a / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; nlinarith [Real.exp_pos (σ * a / 2)]
  have hP := Real.exp_pos ((θ - 1) * a)
  rcases le_total a a' with h | h
  · rw [min_eq_left h]
    calc Real.exp (σ * a / 2) * (2 * Real.exp ((θ - 1) * a))
        = 2 * Real.exp (σ * a / 2) * Real.exp ((θ - 1) * a) := by ring
      _ ≤ Real.exp (σ * a) * Real.exp ((θ - 1) * a) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [min_eq_right h]
    calc Real.exp (σ * a / 2) * (2 * Real.exp ((θ - 1) * a))
        = 2 * Real.exp (σ * a / 2) * Real.exp ((θ - 1) * a) := by ring
      _ ≤ Real.exp (σ * a) * Real.exp ((θ - 1) * a) := by gcongr
      _ = Real.exp (σ * a + (θ - 1) * a) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (σ * a' + (θ - 1) * a') := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (σ * a') * Real.exp ((θ - 1) * a') := Real.exp_add _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Separation of distinct component centres on `Q`, in normalized units. -/
lemma centre_sep {n : ℕ} (hn : Q Sel hm θ σ ν C₁ C₂ G R n) (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1)
    (hk : 0 < T.k n (m + 1)) {c c' : Fin (nc G)} (hcc : c ≠ c') :
    Real.exp (σ * min ((transDataR Sel hm n).T (cn Sel hm G n c)) ((transDataR Sel hm n).T (cn Sel hm G n c'))) *
        max (Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c))
          (Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c')) / T.k n (m + 1) ≤
      ‖centre Sel hm G n c - centre Sel hm G n c'‖ := by
  obtain ⟨⟨hH, -, hG, -⟩, -, -⟩ := hn
  have hne : cn Sel hm G n c ≠ cn Sel hm G n c' := fun he => hcc (by
    rw [← comp_cn Sel hm G n c, he, comp_cn])
  have hs := Cut.cen_sep (x := (transDataR Sel hm n).x) (T := (transDataR Sel hm n).T) hH.dich hθσ hθ
    (i := rep G c) (j := rep G c') (by rw [hG]; exact hne)
  rw [hG] at hs
  change _ ≤ dist (T.k n (m + 1) • stepXR Sel hm n (cn Sel hm G n c))
    (T.k n (m + 1) • stepXR Sel hm n (cn Sel hm G n c')) at hs
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hk, dist_eq_norm] at hs
  rw [div_le_iff₀ hk]
  unfold centre
  unfold cn at *
  linarith [hs]

lemma nat_dist (n : ℕ) (hk : 0 < T.k n (m + 1)) (c : Fin (nc G)) (hs : 0 < sC Sel hm G n c)
    (y : Plane) :
    Cut.nat_s (transDataR Sel hm n).T (cn Sel hm G n c) *
        dist (T.k n (m + 1) • y) ((transDataR Sel hm n).x (cn Sel hm G n c)) =
      sC Sel hm G n c * ‖y - centre Sel hm G n c‖ := by
  unfold Cut.nat_s
  change Real.exp (Real.log (stepSR Sel hm n (cn Sel hm G n c) / T.k n (m + 1))) *
      dist (T.k n (m + 1) • y) (T.k n (m + 1) • stepXR Sel hm n (cn Sel hm G n c)) =
    stepSR Sel hm n (cn Sel hm G n c) * ‖y - stepXR Sel hm n (cn Sel hm G n c)‖
  have hk0 := hk.ne'
  have hs' : 0 < stepSR Sel hm n (cn Sel hm G n c) := hs
  rw [Real.exp_log (div_pos hs' hk), dist_smul₀, Real.norm_eq_abs, abs_of_pos hk, dist_eq_norm]
  field_simp

lemma c_eq {n : ℕ} (hG : Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ = G)
    (i : Fin (S.npole + (m + 1 - S.a))) :
    (transDataR Sel hm n).c θ σ i = cn Sel hm G n (comp G i) := by
  change Cut.cen (Cut.edgeGraph _ _ θ σ) _ i = _
  rw [hG, cn_comp]

/-- On `Q`, the annulus `S'_C/8 ≤ s_C |y - X_C|` of the open component disc lies in the outer
shell of the cut. -/
lemma shell_mem {n : ℕ} (hn : Q Sel hm θ σ ν C₁ C₂ G R n) (hσ : 0 < σ) (hσν : σ ≤ ν)
    (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1) (hk : 0 < T.k n (m + 1))
    (hprot : ∀ i, ∀ y ∈ (transDataR Sel hm n).K i,
      Cut.nat_s (transDataR Sel hm n).T ((transDataR Sel hm n).c θ σ i) *
          dist y ((transDataR Sel hm n).x ((transDataR Sel hm n).c θ σ i)) ≤
        5 * ((S.npole + (m + 1 - S.a) : ℕ) + 1) *
          Real.exp ((θ - σ) * (transDataR Sel hm n).T ((transDataR Sel hm n).c θ σ i)))
    (c : Fin (nc G)) (hs : 0 < sC Sel hm G n c) {y : Plane}
    (hy1 : ‖y - centre Sel hm G n c‖ < A0 Sel hm θ G n c)
    (hy2 : 10 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) *
        Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) ≤
      sC Sel hm G n c * ‖y - centre Sel hm G n c‖) :
    T.k n (m + 1) • y ∈ (transDataR Sel hm n).shellSet θ σ (rep G c) := by
  obtain ⟨⟨hH, -, hG, hball, h4, hT0, -⟩, -, -⟩ := hn
  have hE := Real.exp_pos ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c))
  have hN : (0 : ℝ) < ((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1 := by positivity
  have hx : ∀ i, (transDataR Sel hm n).x i = T.k n (m + 1) • stepXR Sel hm n i := fun i => rfl
  -- membership in the open disc of `c`
  have hin : T.k n (m + 1) • y ∈ ball ((transDataR Sel hm n).x (cn Sel hm G n c))
      (2 * Cut.physA (transDataR Sel hm n).T θ (cn Sel hm G n c)) := by
    rw [mem_ball, hx, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk, dist_eq_norm]
    unfold A0 centre at hy1
    rw [lt_div_iff₀ hk] at hy1
    change T.k n (m + 1) * ‖y - stepXR Sel hm n (cn Sel hm G n c)‖ < _
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Cut.compDisc
    rw [hG]
    exact hin
  · intro hK
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hK
    by_cases hci : comp G i = c
    · have := hprot i _ hi
      rw [c_eq Sel hm θ σ G hG, hci, nat_dist Sel hm G n hk c hs] at this
      nlinarith
    · have h1 := hball i (closedBall_subset_closedBall (by
        have : Real.exp (-ν * (transDataR Sel hm n).T i) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hT0 i])
        have := Cut.physA_pos (T := (transDataR Sel hm n).T) (θ := θ) i
        nlinarith) (ball_subset_closedBall (hH.K_sub i hi)))
      have hne : Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ)
          (transDataR Sel hm n).T (rep G c) ≠
          Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ)
            (transDataR Sel hm n).T i := by
        rw [hG, ← cn_comp, comp_rep, ← cn_comp]
        intro he
        apply hci
        rw [← comp_cn Sel hm G n (comp G i), ← he, comp_cn]
      have hd := Cut.disc_disjoint hH.dich hθσ hθ hne (h4 _ _)
      unfold Cut.compDisc at h1
      refine Set.disjoint_left.1 hd ?_ h1
      rw [hG]
      exact hin
  · rw [c_eq Sel hm θ σ G hG, comp_rep, nat_dist Sel hm G n hk c hs]
    nlinarith

/-- On `Q`, the inner-annulus part of a component in its slowest native units is dominated by
the outer-shell potential `W_f` of the cut, off the circle `|X| = s_C A_C`. -/
lemma inner_le_Wf {n : ℕ} (hn : Q Sel hm θ σ ν C₁ C₂ G R n) (hσ : 0 < σ) (hσν : σ ≤ ν)
    (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1) (hk : 0 < T.k n (m + 1))
    (hprot : ∀ i, ∀ y ∈ (transDataR Sel hm n).K i,
      Cut.nat_s (transDataR Sel hm n).T ((transDataR Sel hm n).c θ σ i) *
          dist y ((transDataR Sel hm n).x ((transDataR Sel hm n).c θ σ i)) ≤
        5 * ((S.npole + (m + 1 - S.a) : ℕ) + 1) *
          Real.exp ((θ - σ) * (transDataR Sel hm n).T ((transDataR Sel hm n).c θ σ i)))
    (c : Fin (nc G)) (hs : 0 < sC Sel hm G n c) {a : ℝ}
    (ha : a = 160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) *
      Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) / sC Sel hm G n c)
    {W : Plane → ℝ} (hW : ∀ y, W y ≤ T.V n y) (X : Plane)
    (hX : ‖(sC Sel hm G n c)⁻¹ • X‖ ≠ A0 Sel hm θ G n c) :
    rescale (sC Sel hm G n c) (centre Sel hm G n c) ({x | a / 16 ≤ ‖x - centre Sel hm G n c‖}.indicator
      ((closedBall (centre Sel hm G n c) (A0 Sel hm θ G n c)).indicator W)) X ≤
      (transDataR Sel hm n).Wf θ σ (rep G c) X := by
  have hV0 : ∀ y, 0 ≤ T.V n y := (V_admissible T n).2.1
  have hk0 := hk.ne'
  have hs0 := hs.ne'
  set y := centre Sel hm G n c + (sC Sel hm G n c)⁻¹ • X with hy
  have hyc : y - centre Sel hm G n c = (sC Sel hm G n c)⁻¹ • X := by rw [hy]; abel
  have hWf : (transDataR Sel hm n).Wf θ σ (rep G c) X = (sC Sel hm G n c)⁻¹ ^ 2 *
      ((transDataR Sel hm n).shellSet θ σ (rep G c)).indicator (fun _ => T.V n y)
        (T.k n (m + 1) • y) := by
    have hs' : 0 < stepSR Sel hm n (cn Sel hm G n c) := hs
    have hnat : Cut.nat_s (transDataR Sel hm n).T (cn Sel hm G n c) = sC Sel hm G n c / T.k n (m + 1) := by
      unfold Cut.nat_s
      exact Real.exp_log (div_pos hs' hk)
    have harg : (transDataR Sel hm n).x (cn Sel hm G n c) +
        (Cut.nat_s (transDataR Sel hm n).T (cn Sel hm G n c))⁻¹ • X = T.k n (m + 1) • y := by
      rw [hnat, hy, smul_add, smul_smul]
      congr 2
      field_simp
    unfold Cut.CutData.Wf
    rw [c_eq Sel hm θ σ G hn.1.2.2.1, comp_rep]
    simp only [rescale]
    rw [harg, hnat]
    by_cases hsh : T.k n (m + 1) • y ∈ (transDataR Sel hm n).shellSet θ σ (rep G c)
    · rw [Set.indicator_of_mem hsh, Set.indicator_of_mem hsh]
      change (sC Sel hm G n c / T.k n (m + 1))⁻¹ ^ 2 *
          ((T.k n (m + 1))⁻¹ ^ 2 * T.V n (0 + (T.k n (m + 1))⁻¹ • T.k n (m + 1) • y)) = _
      rw [zero_add, smul_smul, inv_mul_cancel₀ hk0, one_smul]
      field_simp
    · rw [Set.indicator_of_notMem hsh, Set.indicator_of_notMem hsh]
      simp
  rw [hWf]
  simp only [rescale]
  by_cases hsh : T.k n (m + 1) • y ∈ (transDataR Sel hm n).shellSet θ σ (rep G c)
  · rw [Set.indicator_of_mem hsh]
    have hle : ∀ (S1 S2 : Set Plane) z, S1.indicator (S2.indicator W) z ≤ T.V n z := by
      intro S1 S2 z
      by_cases h1 : z ∈ S1 <;> by_cases h2 : z ∈ S2 <;> simp [h1, h2, hW z, hV0 z]
    exact mul_le_mul_of_nonneg_left (hle _ _ _) (by positivity)
  · rw [Set.indicator_of_notMem hsh, mul_zero]
    by_cases h1 : y ∈ {x | a / 16 ≤ ‖x - centre Sel hm G n c‖}
    · by_cases h2 : y ∈ closedBall (centre Sel hm G n c) (A0 Sel hm θ G n c)
      · exfalso
        apply hsh
        rw [Set.mem_ofPred_eq] at h1
        rw [mem_closedBall_iff_norm] at h2
        have hlt : ‖y - centre Sel hm G n c‖ < A0 Sel hm θ G n c :=
          lt_of_le_of_ne h2 (by rw [hyc]; exact hX)
        refine shell_mem Sel hm θ σ ν C₁ C₂ G R hn hσ hσν hθσ hθ hk hprot c hs hlt ?_
        rw [ha] at h1
        have := mul_le_mul_of_nonneg_left h1 hs.le
        have e : sC Sel hm G n c * (160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) *
            Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) / sC Sel hm G n c / 16) =
            10 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) *
              Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) := by
          field_simp; ring
        linarith
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem h1, mul_zero]

/-- The inner radius `A' = 160 (N+1) e^{(θ-σ)T}/s` (twice `S'_C/s`), once `160 (N+1) ≤ e^{σT/2}`. -/
lemma ain_real {s A0 t N1 θ σ : ℝ} (hs : 0 < s) (hN : 0 < N1) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hsA : s * A0 = 2 * Real.exp (θ * t)) (hbig : 160 * N1 ≤ Real.exp (σ / 2 * t)) :
    160 * N1 * Real.exp ((θ - σ) * t) / s ≤ A0 / 2 ∧
      σ / 2 * t ≤ Real.log (A0 / (160 * N1 * Real.exp ((θ - σ) * t) / s)) := by
  set E := Real.exp ((θ - σ) * t)
  set F := Real.exp (σ / 2 * t)
  have hE : 0 < E := Real.exp_pos _
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  have he : Real.exp (θ * t) = E * F * F := by
    simp only [E, F, ← Real.exp_add]; ring_nf
  have hA0 : A0 = 2 * (E * F * F) / s := by
    rw [← he, ← hsA]; field_simp
  constructor
  · rw [hA0, show 2 * (E * F * F) / s / 2 = E * F * F / s by ring]
    apply div_le_div_of_nonneg_right _ hs.le
    calc 160 * N1 * E ≤ F * E := by gcongr
      _ = E * F * 1 := by ring
      _ ≤ E * F * F := mul_le_mul_of_nonneg_left hF1 (by positivity)
  · have hq : A0 / (160 * N1 * E / s) = F * F / (80 * N1) := by
      rw [hA0]; field_simp; ring
    rw [hq, show σ / 2 * t = Real.log F from (Real.log_exp _).symm]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma lpNorm_le_of_eLpNorm_le' {γ M : ℝ} {Y : Plane → ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (h : eLpNorm Y (ENNReal.ofReal (Exps.p γ)) volume ≤ ENNReal.ofReal M) :
    lpNorm γ Y ≤ M := by
  have hMem : MemLp Y (ENNReal.ofReal (1 + γ)) := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hp : 0 < Exps.p γ := Exps.p_pos hγ
  have hpne : ENNReal.ofReal (Exps.p γ) ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
    hYm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h
  have hZint : Integrable (fun y => Y y ^ Exps.p γ) := by
    have := hMem.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hY0 y), Exps.p,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)]
  have h1 : ∫⁻ y, ‖Y y‖ₑ ^ Exps.p γ = ENNReal.ofReal (∫ y, Y y ^ Exps.p γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZint
      (Eventually.of_forall fun y => Real.rpow_nonneg (hY0 y) _)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_of_nonneg (hY0 y), ENNReal.ofReal_rpow_of_nonneg (hY0 y) hp.le]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _)
    (by positivity)] at h
  have := (ENNReal.ofReal_le_ofReal_iff hM).1 h
  simpa [lpNorm, potInt] using this

lemma lpNorm_nonneg' (γ : ℝ) {Y : Plane → ℝ} (hY0 : ∀ x, 0 ≤ Y x) : 0 ≤ lpNorm γ Y := by
  unfold lpNorm potInt
  exact Real.rpow_nonneg (setIntegral_nonneg MeasurableSet.univ fun x _ =>
    Real.rpow_nonneg (hY0 x) _) _

/-- The inner radius `A' = 160 (N+1) e^{(θ-σ)T_C}/s_C` of a component. -/
noncomputable def ain (n : ℕ) (c : Fin (nc G)) : ℝ :=
  160 * (((S.npole + (m + 1 - S.a) : ℕ) : ℝ) + 1) *
    Real.exp ((θ - σ) * (transDataR Sel hm n).T (cn Sel hm G n c)) / sC Sel hm G n c

/-- The potential of the next cut on the annulus `A'/16 ≤ |x - X_C| ≤ A_C`, in the slowest native
units of the component. -/
noncomputable def innerF (n : ℕ) (c : Fin (nc G)) : Plane → ℝ :=
  rescale (sC Sel hm G n c) (centre Sel hm G n c)
    ({x | ain Sel hm θ σ G n c / 16 ≤ ‖x - centre Sel hm G n c‖}.indicator
      ((closedBall (centre Sel hm G n c) (A0 Sel hm θ G n c)).indicator
        ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))))


/-- The support property of the cells from `step_cells` at index `n`: each cell lies in the closed
component disc of its slowest centre (in the units of `k₊`). -/
def cellR (Pc : PoleCells T.γ
    (fun n => (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
    (S.npole + (m + 1 - S.a)) (stepXR Sel hm) (stepSR Sel hm)) (n : ℕ) : Prop :=
  ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
    T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
      (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l))

end StepComp

end LTFixedRank
