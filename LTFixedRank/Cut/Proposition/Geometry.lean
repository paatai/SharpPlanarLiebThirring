import LTFixedRank.Statement

/-!
# Geometry of the simultaneous cut (Proposition `cut`, first paragraph of the proof)

Units of the next momentum. Sites `i : Fin m` have centres `x i` and native momenta
`s_i = e^{T_i}`; `H_i = e^{θ T_i}`, `A_i = H_i / s_i = e^{(θ-1) T_i}`, `r_i(y) = s_i |y - x_i|`.
A pair is an *edge* if its distance is at most `e^{(θ-σ-1) T_l}` with `l` the slower endpoint
(smaller `T`); the hypothesis `PairDichotomy` says every nonedge has distance at least
`e^{(θ+σ-1) T_l}`.

For each connected component of the edge graph we fix a slowest centre `cen i` (minimal `T`).
The component disc is `D_C = B(x_c, 2A_c)`. This file proves the deterministic geometric facts:
centre placement within `(m-1) e^{(θ-σ)T_C}` native units, containment of the primitive balls,
separation of component discs, the nonedge bounds to outside sites, protected parts inside
`S'_C/16`, and the distance bounds on the outer component shell.
-/

open Metric

namespace LTFixedRank.Cut

variable {m : ℕ} (x : Fin m → Plane) (T : Fin m → ℝ) (θ σ : ℝ)

/-- Native momentum `s_i = e^{T_i}`. -/
noncomputable def nat_s (i : Fin m) : ℝ := Real.exp (T i)

/-- Native primitive radius `H_i = e^{θ T_i}`. -/
noncomputable def nat_H (i : Fin m) : ℝ := Real.exp (θ * T i)

/-- Physical primitive radius `A_i = H_i / s_i = e^{(θ-1) T_i}`. -/
noncomputable def physA (i : Fin m) : ℝ := Real.exp ((θ - 1) * T i)

/-- Native distance `r_i(y) = s_i |y - x_i|`. -/
noncomputable def natDist (i : Fin m) (y : Plane) : ℝ := nat_s T i * dist y (x i)

/-- The edge graph: distinct sites at distance `≤ e^{(θ-σ-1) T_l}`, `l` the slower endpoint. -/
def edgeGraph : SimpleGraph (Fin m) where
  Adj i l := i ≠ l ∧ dist (x i) (x l) ≤ Real.exp ((θ - σ - 1) * min (T i) (T l))
  symm := ⟨fun i l h => ⟨h.1.symm, by rw [dist_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- The band hypothesis: each pair with slower endpoint `l` is an edge or has distance at least
`e^{(θ+σ-1) T_l}`. -/
def PairDichotomy : Prop :=
  ∀ i l, i ≠ l → T l ≤ T i →
    dist (x i) (x l) ≤ Real.exp ((θ - σ - 1) * T l) ∨
      Real.exp ((θ + σ - 1) * T l) ≤ dist (x i) (x l)

variable {x T θ σ}

lemma physA_mul_nat_s (i : Fin m) : physA T θ i * nat_s T i = nat_H T θ i := by
  simp only [physA, nat_s, nat_H, ← Real.exp_add]; ring_nf

lemma physA_pos (i : Fin m) : 0 < physA T θ i := Real.exp_pos _

lemma nat_s_pos (i : Fin m) : 0 < nat_s T i := Real.exp_pos _

lemma exp_mul_anti {a u v : ℝ} (ha : a ≤ 0) (h : u ≤ v) : Real.exp (a * v) ≤ Real.exp (a * u) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h ha)

lemma physA_anti (hθ : θ ≤ 1) {i j : Fin m} (h : T i ≤ T j) : physA T θ j ≤ physA T θ i :=
  exp_mul_anti (by linarith) h

/-! ### Slowest centres -/

lemma exists_slowest (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (C : G.ConnectedComponent) :
    ∃ c, G.connectedComponentMk c = C ∧ ∀ j, G.connectedComponentMk j = C → T c ≤ T j := by
  classical
  obtain ⟨v, rfl⟩ := C.exists_rep
  obtain ⟨c, hc, hmin⟩ := (Finset.univ.filter fun j => G.connectedComponentMk j =
    G.connectedComponentMk v).exists_min_image T ⟨v, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmin
  exact ⟨c, hc, fun j hj => hmin j hj⟩

/-- A slowest centre of a component. -/
noncomputable def cenC (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (C : G.ConnectedComponent) :
    Fin m :=
  Classical.choose (exists_slowest G T C)

/-- A slowest centre of the component of `i` (a function of the component only). -/
noncomputable def cen (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (i : Fin m) : Fin m :=
  cenC G T (G.connectedComponentMk i)

lemma cen_mk (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (i : Fin m) :
    G.connectedComponentMk (cen G T i) = G.connectedComponentMk i :=
  (Classical.choose_spec (exists_slowest G T (G.connectedComponentMk i))).1

lemma cen_le (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) {i j : Fin m} (h : G.Reachable i j) :
    T (cen G T i) ≤ T j :=
  (Classical.choose_spec (exists_slowest G T (G.connectedComponentMk i))).2 j
    (SimpleGraph.ConnectedComponent.eq.2 h.symm)

lemma cen_eq_cen (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) {i j : Fin m} (h : G.Reachable i j) :
    cen G T i = cen G T j := by
  unfold cen; rw [SimpleGraph.ConnectedComponent.eq.2 h]

lemma reachable_cen (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (i : Fin m) :
    G.Reachable i (cen G T i) :=
  SimpleGraph.ConnectedComponent.eq.1 (cen_mk G T i).symm

lemma cen_cen (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) (i : Fin m) :
    cen G T (cen G T i) = cen G T i :=
  cen_eq_cen G T (reachable_cen G T i).symm

lemma cen_eq_iff (G : SimpleGraph (Fin m)) (T : Fin m → ℝ) {i j : Fin m} :
    cen G T i = cen G T j ↔ G.Reachable i j :=
  ⟨fun h => (reachable_cen G T i).trans (h ▸ (reachable_cen G T j).symm), cen_eq_cen G T⟩

/-! ### Edges and paths -/

lemma edge_dist_le (hθσ : θ - σ ≤ 1) {i l c : Fin m} (h : (edgeGraph x T θ σ).Adj i l)
    (hi : T c ≤ T i) (hl : T c ≤ T l) :
    dist (x i) (x l) ≤ Real.exp ((θ - σ - 1) * T c) :=
  h.2.trans (exp_mul_anti (by linarith) (le_min hi hl))

lemma dist_le_of_walk (hθσ : θ - σ ≤ 1) (c : Fin m) {u v : Fin m}
    (w : (edgeGraph x T θ σ).Walk u v) (hc : ∀ z ∈ w.support, T c ≤ T z) :
    dist (x u) (x v) ≤ w.length * Real.exp ((θ - σ - 1) * T c) := by
  induction w with
  | nil => simp
  | @cons a b d h w ih =>
    have h1 := edge_dist_le hθσ h (hc a (by simp)) (hc b (by simp))
    have h2 := ih (fun z hz => hc z (by simp [hz]))
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc dist (x a) (x d) ≤ dist (x a) (x b) + dist (x b) (x d) := dist_triangle _ _ _
      _ ≤ _ := by linarith

/-- **Centre placement.** Every centre lies within `(m-1) e^{(θ-σ-1)T_c}` of its slowest centre
(at most `m - 1` edges, each of length `≤ e^{(θ-σ-1) T_c}`). -/
lemma dist_cen_le (hθσ : θ - σ ≤ 1) (i : Fin m) :
    dist (x i) (x (cen (edgeGraph x T θ σ) T i)) ≤
      ((m : ℝ) - 1) * Real.exp ((θ - σ - 1) * T (cen (edgeGraph x T θ σ) T i)) := by
  set G := edgeGraph x T θ σ
  obtain ⟨p, hp, -⟩ := (reachable_cen G T i).exists_path_of_dist
  have hlen : (p.length : ℝ) ≤ m - 1 := by
    have := hp.length_lt
    simp only [Fintype.card_fin] at this
    have : (p.length : ℝ) + 1 ≤ m := by exact_mod_cast this
    linarith
  have hc : ∀ z ∈ p.support, T (cen G T i) ≤ T z := fun z hz =>
    cen_le G T ⟨p.takeUntil z hz⟩
  exact (dist_le_of_walk hθσ _ p hc).trans
    (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)

lemma exp_split (a b t : ℝ) : Real.exp ((a + b) * t) = Real.exp (a * t) * Real.exp (b * t) := by
  rw [← Real.exp_add]; ring_nf

/-- In the native units of the slowest centre the placement bound reads
`s_c |x_i - x_c| ≤ (m-1) e^{(θ-σ)T_c}`. -/
lemma nat_dist_cen_le (hθσ : θ - σ ≤ 1) (i : Fin m) :
    nat_s T (cen (edgeGraph x T θ σ) T i) * dist (x i) (x (cen (edgeGraph x T θ σ) T i)) ≤
      ((m : ℝ) - 1) * Real.exp ((θ - σ) * T (cen (edgeGraph x T θ σ) T i)) := by
  set c := cen (edgeGraph x T θ σ) T i
  have h := dist_cen_le (x := x) (T := T) hθσ i
  have e : Real.exp ((θ - σ) * T c) = nat_s T c * Real.exp ((θ - σ - 1) * T c) := by
    unfold nat_s; rw [← Real.exp_add]; ring_nf
  rw [e]
  calc nat_s T c * dist (x i) (x c) ≤ nat_s T c * (((m : ℝ) - 1) * Real.exp ((θ - σ - 1) * T c)) :=
        mul_le_mul_of_nonneg_left h (nat_s_pos c).le
    _ = _ := by ring

/-- **Primitive balls lie in the component disc**, once `(m-1) e^{-σ T_c} < 1`. -/
lemma closedBall_subset_disc (hθσ : θ - σ ≤ 1) (hθ : θ ≤ 1) (i : Fin m)
    (hsmall : ((m : ℝ) - 1) * Real.exp (-σ * T (cen (edgeGraph x T θ σ) T i)) < 1) :
    closedBall (x i) (physA T θ i) ⊆
      ball (x (cen (edgeGraph x T θ σ) T i)) (2 * physA T θ (cen (edgeGraph x T θ σ) T i)) := by
  set G := edgeGraph x T θ σ
  set c := cen G T i
  intro y hy
  rw [mem_closedBall] at hy
  rw [mem_ball]
  have hA : physA T θ i ≤ physA T θ c := physA_anti hθ (cen_le G T (SimpleGraph.Reachable.refl i))
  have hd := dist_cen_le (x := x) (T := T) hθσ i
  have e : Real.exp ((θ - σ - 1) * T c) = Real.exp (-σ * T c) * physA T θ c := by
    unfold physA; rw [← Real.exp_add]; ring_nf
  rw [e] at hd
  have hApos := physA_pos (T := T) (θ := θ) c
  have : ((m : ℝ) - 1) * (Real.exp (-σ * T c) * physA T θ c) < physA T θ c := by
    rw [← mul_assoc]; exact (mul_lt_iff_lt_one_left hApos).2 hsmall
  calc dist y (x c) ≤ dist y (x i) + dist (x i) (x c) := dist_triangle _ _ _
    _ < 2 * physA T θ c := by linarith

/-! ### Nonedges and separation -/

/-- A nonedge has length at least `e^{(θ+σ-1) T}` at both endpoints (using `θ + σ ≤ 1`). -/
lemma nonedge_dist (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) {i j : Fin m} (hij : i ≠ j)
    (hna : ¬ (edgeGraph x T θ σ).Adj i j) :
    Real.exp ((θ + σ - 1) * T i) ≤ dist (x i) (x j) ∧
      Real.exp ((θ + σ - 1) * T j) ≤ dist (x i) (x j) := by
  have key : ∀ a b : Fin m, a ≠ b → ¬ (edgeGraph x T θ σ).Adj a b → T b ≤ T a →
      Real.exp ((θ + σ - 1) * T b) ≤ dist (x a) (x b) := by
    intro a b hab hna hba
    rcases hD a b hab hba with h | h
    · exact absurd ⟨hab, by rwa [min_eq_right hba]⟩ hna
    · exact h
  rcases le_total (T j) (T i) with h | h
  · have hj := key i j hij hna h
    exact ⟨(exp_mul_anti (by linarith) h).trans hj, hj⟩
  · have hi := key j i hij.symm (fun h' => hna h'.symm) h
    rw [dist_comm] at hi
    exact ⟨hi, (exp_mul_anti (by linarith) h).trans hi⟩

lemma exp_sigma_physA (i : Fin m) :
    Real.exp ((θ + σ - 1) * T i) = Real.exp (σ * T i) * physA T θ i := by
  unfold physA; rw [← Real.exp_add]; ring_nf

/-- **Outside sites.** If `j` is outside the component of `i`, with `c` the slowest centre of
`i`, then `|x_j - x_c| ≥ e^{σT_c} A_c` and `|x_j - x_c| ≥ e^{σT_j} A_j`. -/
lemma outside_dist (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) {i j : Fin m}
    (hj : ¬ (edgeGraph x T θ σ).Reachable i j) :
    Real.exp (σ * T (cen (edgeGraph x T θ σ) T i)) * physA T θ (cen (edgeGraph x T θ σ) T i) ≤
        dist (x j) (x (cen (edgeGraph x T θ σ) T i)) ∧
      Real.exp (σ * T j) * physA T θ j ≤ dist (x j) (x (cen (edgeGraph x T θ σ) T i)) := by
  set G := edgeGraph x T θ σ
  set c := cen G T i
  have hcj : ¬ G.Reachable c j := fun h => hj ((reachable_cen G T i).trans h)
  have hne : c ≠ j := fun h => hcj (h ▸ SimpleGraph.Reachable.refl c)
  have hna : ¬ G.Adj c j := fun h => hcj h.reachable
  obtain ⟨h1, h2⟩ := nonedge_dist hD hθσ hne hna
  rw [exp_sigma_physA, dist_comm] at h1 h2
  exact ⟨h1, h2⟩

/-- **Separation of component centres**: for distinct slowest centres
`|x_c - x_{c'}| ≥ e^{σ min(T_c, T_{c'})} max(A_c, A_{c'})`. -/
lemma cen_sep (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1) {i j : Fin m}
    (hij : cen (edgeGraph x T θ σ) T i ≠ cen (edgeGraph x T θ σ) T j) :
    Real.exp (σ * min (T (cen (edgeGraph x T θ σ) T i)) (T (cen (edgeGraph x T θ σ) T j))) *
        max (physA T θ (cen (edgeGraph x T θ σ) T i)) (physA T θ (cen (edgeGraph x T θ σ) T j)) ≤
      dist (x (cen (edgeGraph x T θ σ) T i)) (x (cen (edgeGraph x T θ σ) T j)) := by
  set G := edgeGraph x T θ σ
  set c := cen G T i
  set c' := cen G T j
  have hreach : ¬ G.Reachable c c' := by
    intro h
    apply hij
    rw [cen_eq_iff]
    exact (reachable_cen G T i).trans (h.trans (reachable_cen G T j).symm)
  have hna : ¬ G.Adj c c' := fun h => hreach h.reachable
  obtain ⟨h1, h2⟩ := nonedge_dist hD hθσ hij hna
  rw [exp_sigma_physA] at h1 h2
  rcases le_total (T c) (T c') with h | h
  · rw [min_eq_left h, max_eq_left (physA_anti hθ h)]; exact h1
  · rw [min_eq_right h, max_eq_right (physA_anti hθ h)]; exact h2

/-- Disjointness of component discs once `e^{σ min T} ≥ 4`. -/
lemma disc_disjoint (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1) {i j : Fin m}
    (hij : cen (edgeGraph x T θ σ) T i ≠ cen (edgeGraph x T θ σ) T j)
    (h4 : 4 ≤ Real.exp (σ * min (T (cen (edgeGraph x T θ σ) T i))
      (T (cen (edgeGraph x T θ σ) T j)))) :
    Disjoint (ball (x (cen (edgeGraph x T θ σ) T i)) (2 * physA T θ (cen (edgeGraph x T θ σ) T i)))
      (ball (x (cen (edgeGraph x T θ σ) T j)) (2 * physA T θ (cen (edgeGraph x T θ σ) T j))) := by
  apply ball_disjoint_ball
  have hs := cen_sep hD hθσ hθ hij
  set M := max (physA T θ (cen (edgeGraph x T θ σ) T i)) (physA T θ (cen (edgeGraph x T θ σ) T j))
  have hM1 := le_max_left (physA T θ (cen (edgeGraph x T θ σ) T i))
    (physA T θ (cen (edgeGraph x T θ σ) T j))
  have hM2 := le_max_right (physA T θ (cen (edgeGraph x T θ σ) T i))
    (physA T θ (cen (edgeGraph x T θ σ) T j))
  have hMpos : 0 < M := lt_of_lt_of_le (physA_pos _) hM1
  nlinarith

/-! ### Protected parts and the outer shell -/

/-- Protected parts lie inside `S'_C/16 = 5(m+1) e^{(θ-σ)T_C}` in slowest native units, if
`K_i ⊆ B(x_i, A_i e^{-ν T_i})`, `σ ≤ ν` and `T_C ≥ 0`. -/
lemma protected_native (hθσ : θ - σ ≤ 1) {ν : ℝ} (hσν : σ ≤ ν) (i : Fin m)
    (hT0 : 0 ≤ T (cen (edgeGraph x T θ σ) T i)) {y : Plane}
    (hy : dist y (x i) < physA T θ i * Real.exp (-ν * T i)) :
    nat_s T (cen (edgeGraph x T θ σ) T i) * dist y (x (cen (edgeGraph x T θ σ) T i)) ≤
      5 * (m + 1) * Real.exp ((θ - σ) * T (cen (edgeGraph x T θ σ) T i)) := by
  set c := cen (edgeGraph x T θ σ) T i
  have hci : T c ≤ T i := cen_le _ T (SimpleGraph.Reachable.refl i)
  have hpl := nat_dist_cen_le (x := x) (T := T) hθσ i
  have hs := nat_s_pos (T := T) c
  have h1 : nat_s T c * dist y (x i) ≤ Real.exp ((θ - σ) * T c) := by
    have : nat_s T c * (physA T θ i * Real.exp (-ν * T i)) =
        Real.exp (T c + (θ - 1 - ν) * T i) := by
      unfold nat_s physA; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc nat_s T c * dist y (x i) ≤ nat_s T c * (physA T θ i * Real.exp (-ν * T i)) :=
          mul_le_mul_of_nonneg_left hy.le hs.le
      _ = _ := this
      _ ≤ Real.exp ((θ - σ) * T c) := by
        gcongr
        nlinarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have he := (Real.exp_pos ((θ - σ) * T c)).le
  calc nat_s T c * dist y (x c) ≤ nat_s T c * (dist y (x i) + dist (x i) (x c)) :=
        mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hs.le
    _ ≤ Real.exp ((θ - σ) * T c) + ((m : ℝ) - 1) * Real.exp ((θ - σ) * T c) := by
        rw [mul_add]; linarith
    _ ≤ 5 * (m + 1) * Real.exp ((θ - σ) * T c) := by nlinarith

/-- **Outer shell, own sites.** If `s_c |y - x_c| ≥ S'_C/16 = 5(m+1)e^{(θ-σ)T_c}` then every site
of the component has `r_i(y) ≥ e^{(θ-σ)T_c}`. -/
lemma shell_own (hθσ : θ - σ ≤ 1) {i : Fin m} {y : Plane}
    (hy : 5 * (m + 1) * Real.exp ((θ - σ) * T (cen (edgeGraph x T θ σ) T i)) ≤
      nat_s T (cen (edgeGraph x T θ σ) T i) * dist y (x (cen (edgeGraph x T θ σ) T i))) :
    Real.exp ((θ - σ) * T (cen (edgeGraph x T θ σ) T i)) ≤ natDist x T i y := by
  set c := cen (edgeGraph x T θ σ) T i
  have hci : T c ≤ T i := cen_le _ T (SimpleGraph.Reachable.refl i)
  have hpl := nat_dist_cen_le (x := x) (T := T) hθσ i
  have hs := nat_s_pos (T := T) c
  have hss : nat_s T c ≤ nat_s T i := Real.exp_le_exp.2 hci
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have he := (Real.exp_pos ((θ - σ) * T c)).le
  have htri : dist y (x c) ≤ dist y (x i) + dist (x i) (x c) := dist_triangle _ _ _
  have h1 : Real.exp ((θ - σ) * T c) ≤ nat_s T c * dist y (x i) := by
    have := mul_le_mul_of_nonneg_left htri hs.le
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hss dist_nonneg)

/-- **Outer shell, outside sites.** A point of the component disc has
`r_j(y) ≥ e^{(θ+σ)T_j}/2` for every site `j` outside the component, once `e^{σ T_c} ≥ 4`. -/
lemma shell_outside (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) {i j : Fin m}
    (hj : ¬ (edgeGraph x T θ σ).Reachable i j) {y : Plane}
    (hy : dist y (x (cen (edgeGraph x T θ σ) T i)) < 2 * physA T θ (cen (edgeGraph x T θ σ) T i))
    (h4 : 4 ≤ Real.exp (σ * T (cen (edgeGraph x T θ σ) T i))) :
    Real.exp ((θ + σ) * T j) / 2 ≤ natDist x T j y := by
  set c := cen (edgeGraph x T θ σ) T i
  obtain ⟨h1, h2⟩ := outside_dist hD hθσ hj
  have hA := physA_pos (T := T) (θ := θ) c
  have htri : dist (x j) (x c) ≤ dist (x j) y + dist y (x c) := dist_triangle _ _ _
  have hhalf : dist (x j) (x c) / 2 ≤ dist y (x j) := by
    rw [dist_comm y]; nlinarith
  have e : Real.exp ((θ + σ) * T j) = nat_s T j * (Real.exp (σ * T j) * physA T θ j) := by
    unfold nat_s physA; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  unfold natDist
  rw [e, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (nat_s_pos j).le

end LTFixedRank.Cut
