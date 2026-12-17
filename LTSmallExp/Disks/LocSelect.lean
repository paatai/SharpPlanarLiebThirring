import LTSmallExp.Disks.LocDefs
import LTSmallExp.Variation.Far
import LTSmallExp.Variation.BSOperator

/-!
# Selection of wells

Combinatorial and measure-theoretic tools for the proof of Lemma `loc` (paper, lines 309–321,
proof lines 395–457):

* disjoint subdisks of a disk: `price_add_price_le_core`, `sum_price_core_le`,
  `sum_setIntegral_ball_le`;
* a maximal separated subset of a set whose separated subsets have bounded size:
  `exists_maximal_separated`;
* chains: a walk leaving a set crosses its boundary along an edge (`walk_exists_adj_cross`), and
  a chain of steps `< D` from `u` to `v` meets every annulus `{jD ≤ |· - u| < (j+1)D}` with
  `jD ≤ |v - u|` (`exists_mem_annulus`, `card_le_of_chain`);
* the transfer of the properties of a well from a disk to the whole potential (`IsWell.of_core`),
  and the bound `k₁(Z 1_B) ≤ k₁(Z)` (`pole_core_le`).
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul)

/-! ### Disjoint subdisks -/

/-- Two disjoint disks inside a third one: `𝒫(Z 1_{B₁}) + 𝒫(Z 1_{B₂}) ≤ 𝒫(Z 1_{B₀})`. -/
theorem price_add_price_le_core {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z)
    {y₁ y₂ y₀ : Plane} {r₁ r₂ σ : ℝ} (hdisj : Disjoint (ball y₁ r₁) (ball y₂ r₂))
    (h₁ : ball y₁ r₁ ⊆ ball y₀ σ) (h₂ : ball y₂ r₂ ⊆ ball y₀ σ) :
    price γ (core Z y₁ r₁) + price γ (core Z y₂ r₂) ≤ price γ (core Z y₀ σ) := by
  refine (price_add_le hγ (isPot_core hZ y₁ r₁) (isPot_core hZ y₂ r₂)).trans ?_
  refine price_mono hγ
    (fun z => add_nonneg (core_nonneg hZ.nonneg _ _ z) (core_nonneg hZ.nonneg _ _ z))
    (isPot_core hZ y₀ σ).memLp (core_nonneg hZ.nonneg _ _) (fun z => ?_)
    ((isPot_core hZ y₁ r₁).add (isPot_core hZ y₂ r₂)).measurable.aestronglyMeasurable
  simp only [Pi.add_apply, core]
  by_cases hz₁ : z ∈ ball y₁ r₁
  · have hz₂ : z ∉ ball y₂ r₂ := Set.disjoint_left.1 hdisj hz₁
    rw [indicator_of_mem hz₁, indicator_of_notMem hz₂, add_zero, indicator_of_mem (h₁ hz₁)]
  · rw [indicator_of_notMem hz₁, zero_add]
    by_cases hz₂ : z ∈ ball y₂ r₂
    · rw [indicator_of_mem hz₂, indicator_of_mem (h₂ hz₂)]
    · rw [indicator_of_notMem hz₂]
      exact indicator_nonneg (fun _ _ => hZ.nonneg _) z

/-- On pairwise disjoint disks, `Σ_s Z 1_{B(s,ρ)}` is `Z` on their union and `0` elsewhere. -/
theorem sum_core_apply_of_mem {Z : Plane → ℝ} {S : Finset Plane} {ρ : ℝ}
    (hS : (S : Set Plane).Pairwise fun a b => Disjoint (ball a ρ) (ball b ρ)) {s₀ : Plane}
    (hs₀ : s₀ ∈ S) {z : Plane} (hz : z ∈ ball s₀ ρ) : ∑ s ∈ S, core Z s ρ z = Z z := by
  rw [Finset.sum_eq_single s₀ (fun s hs hne => ?_) (fun h => absurd hs₀ h)]
  · exact indicator_of_mem hz Z
  · exact indicator_of_notMem (Set.disjoint_right.1 (hS hs hs₀ hne) hz) Z

theorem sum_core_apply_of_forall_notMem {Z : Plane → ℝ} {S : Finset Plane} {ρ : ℝ} {z : Plane}
    (hz : ∀ s ∈ S, z ∉ ball s ρ) : ∑ s ∈ S, core Z s ρ z = 0 :=
  Finset.sum_eq_zero fun s hs => indicator_of_notMem (hz s hs) Z

theorem sum_core_le_of_pairwise {Z : Plane → ℝ} (hZ0 : ∀ z, 0 ≤ Z z) {S : Finset Plane} {ρ : ℝ}
    (hS : (S : Set Plane).Pairwise fun a b => Disjoint (ball a ρ) (ball b ρ)) (z : Plane) :
    ∑ s ∈ S, core Z s ρ z ≤ Z z := by
  by_cases h : ∃ s ∈ S, z ∈ ball s ρ
  · obtain ⟨s₀, hs₀, hz⟩ := h
    exact (sum_core_apply_of_mem hS hs₀ hz).le
  · push_neg at h
    rw [sum_core_apply_of_forall_notMem h]
    exact hZ0 z

/-- Pairwise disjoint disks: `Σ_s 𝒫(Z 1_{B(s,ρ)}) ≤ 𝒫(Z)`. -/
theorem sum_price_core_le {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (S : Finset Plane)
    {ρ : ℝ} (hS : (S : Set Plane).Pairwise fun a b => Disjoint (ball a ρ) (ball b ρ)) :
    ∑ s ∈ S, price γ (core Z s ρ) ≤ price γ Z := by
  classical
  have hsum : ∀ T : Finset Plane,
      ∑ s ∈ T, price γ (core Z s ρ) ≤ price γ (∑ s ∈ T, core Z s ρ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact price_nonneg fun _ => le_rfl
    | insert a T haT ih =>
      rw [Finset.sum_insert haT, Finset.sum_insert haT]
      exact (add_le_add le_rfl ih).trans
        (price_add_le hγ (isPot_core hZ a ρ) (isPot_finset_sum T fun s _ => isPot_core hZ s ρ))
  refine (hsum S).trans (price_mono hγ (fun z => ?_) hZ.memLp hZ.nonneg (fun z => ?_)
    (isPot_finset_sum S fun s _ => isPot_core hZ s ρ).measurable.aestronglyMeasurable)
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun s _ => core_nonneg hZ.nonneg s ρ z
  · rw [Finset.sum_apply]
    exact sum_core_le_of_pairwise hZ.nonneg hS z

/-- Pairwise disjoint disks inside a disk `B(c,t)`: `Σ_s ∫_{B(s,ρ)} Z ≤ ∫_{B(c,t)} Z`. -/
theorem sum_setIntegral_ball_le {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z)
    (S : Finset Plane) {ρ : ℝ}
    (hS : (S : Set Plane).Pairwise fun a b => Disjoint (ball a ρ) (ball b ρ)) {c : Plane} {t : ℝ}
    (hsub : ∀ s ∈ S, ball s ρ ⊆ ball c t) :
    ∑ s ∈ S, ∫ z in ball s ρ, Z z ≤ ∫ z in ball c t, Z z := by
  have hint : ∀ (y : Plane) (r : ℝ), IntegrableOn Z (ball y r) := fun y r =>
    integrableOn_ball_of_memLp (by linarith) hZ.memLp y r
  rw [← integral_biUnion_finset S (fun s _ => measurableSet_ball) hS (fun s _ => hint s ρ)]
  refine setIntegral_mono_set (hint c t) (Eventually.of_forall fun z => hZ.nonneg z)
    (Eventually.of_forall ?_)
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨s, hs, hzs⟩ := hz
  exact hsub s hs hzs

/-! ### Maximal separated sets -/

/-- If the `δ`-separated finite subsets of `W` have at most `N` elements, then `W` has a
`δ`-separated finite subset `S` such that every point of `W` is `δ`-close to `S`. -/
theorem exists_maximal_separated {W : Set Plane} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : ∀ S : Finset Plane, (S : Set Plane) ⊆ W →
      (S : Set Plane).Pairwise (fun a b => δ ≤ dist a b) → S.card ≤ N) :
    ∃ S : Finset Plane, (S : Set Plane) ⊆ W ∧
      (S : Set Plane).Pairwise (fun a b => δ ≤ dist a b) ∧ ∀ w ∈ W, ∃ s ∈ S, dist w s < δ := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset Plane, S.card = n ∧ (S : Set Plane) ⊆ W ∧
    (S : Set Plane).Pairwise (fun a b => δ ≤ dist a b)
  have hP0 : P 0 := ⟨∅, Finset.card_empty, by simp, by simp⟩
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨S, hcard, hSW, hSsep⟩ := hspec
  refine ⟨S, hSW, hSsep, fun w hw => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hwS : w ∉ S := fun h => by
    have := hcon w h
    rw [dist_self] at this
    linarith
  have hsep' : ((insert w S : Finset Plane) : Set Plane).Pairwise
      (fun a b => δ ≤ dist a b) := by
    rw [Finset.coe_insert]
    refine hSsep.insert fun s hs _ => ⟨hcon s hs, ?_⟩
    rw [dist_comm]
    exact hcon s hs
  have hsub' : ((insert w S : Finset Plane) : Set Plane) ⊆ W := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hw hSW
  have hle := hN _ hsub' hsep'
  rw [Finset.card_insert_of_notMem hwS, hcard] at hle
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
    ⟨insert w S, by rw [Finset.card_insert_of_notMem hwS, hcard], hsub', hsep'⟩

/-! ### Chains -/

/-- A walk from a point of `P` to a point outside `P` has an edge from `P` to its complement, whose
first endpoint is reachable from the start. -/
theorem walk_exists_adj_cross {V : Type*} {G : SimpleGraph V} {P : Set V} :
    ∀ {u v : V} (_ : G.Walk u v), u ∈ P → v ∉ P →
      ∃ a b, G.Adj a b ∧ a ∈ P ∧ b ∉ P ∧ G.Reachable u a
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) h p, hu, hv => by
      by_cases hw : w ∈ P
      · obtain ⟨a, b, hab, ha, hb, hr⟩ := walk_exists_adj_cross p hw hv
        exact ⟨a, b, hab, ha, hb, h.reachable.trans hr⟩
      · exact ⟨u, w, h, hu, hw, SimpleGraph.Reachable.refl u⟩

theorem reachable_exists_adj_cross {V : Type*} {G : SimpleGraph V} {P : Set V} {u v : V}
    (huv : G.Reachable u v) (hu : u ∈ P) (hv : v ∉ P) :
    ∃ a b, G.Adj a b ∧ a ∈ P ∧ b ∉ P ∧ G.Reachable u a := by
  obtain ⟨p⟩ := huv
  exact walk_exists_adj_cross p hu hv

/-- A chain with steps `< D` and vertices in `S`, from `u` to `v`, meets the annulus
`{r ≤ |· - u| < r + D}` for `0 < r ≤ |v - u|`. -/
theorem exists_mem_annulus {S : Set Plane} {D : ℝ} {G : SimpleGraph Plane}
    (hG : ∀ a b, G.Adj a b → b ∈ S ∧ dist a b < D) {u v : Plane} (huv : G.Reachable u v) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ dist u v) : ∃ b ∈ S, r ≤ dist u b ∧ dist u b < r + D := by
  have hu : u ∈ ball u r := mem_ball_self hr0
  have hv : v ∉ ball u r := by
    rw [mem_ball, dist_comm, not_lt]
    exact hr
  obtain ⟨a, b, hab, ha, hb, -⟩ := reachable_exists_adj_cross huv hu hv
  obtain ⟨hbS, hdab⟩ := hG a b hab
  rw [mem_ball, dist_comm, not_lt] at hb
  rw [mem_ball, dist_comm] at ha
  exact ⟨b, hbS, hb, (dist_triangle u a b).trans_lt (by linarith)⟩

/-- A chain with steps `< D` and vertices in `S`, from `u` to `v` with `K D ≤ |v - u|`, has at least
`K` vertices in `B(u, (K+1) D)`. -/
theorem card_le_of_chain {S : Finset Plane} {D : ℝ} (hD : 0 < D) {G : SimpleGraph Plane}
    (hG : ∀ a b, G.Adj a b → b ∈ S ∧ dist a b < D) {u v : Plane} (huv : G.Reachable u v) {K : ℕ}
    (hK : K * D ≤ dist u v) :
    K ≤ (S.filter fun b => dist u b < (K + 1) * D).card := by
  classical
  have hex : ∀ j : ℕ, 1 ≤ j → j ≤ K →
      ∃ b ∈ (S : Set Plane), j * D ≤ dist u b ∧ dist u b < j * D + D := fun j hj1 hjK =>
    exists_mem_annulus hG huv (by positivity)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) hD.le).trans hK)
  choose! f hfS hf1 hf2 using hex
  have hinj : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have h1 := hf1 i hi.1 hi.2
    have h2 := hf2 i hi.1 hi.2
    have h3 := hf1 j hj.1 hj.2
    have h4 := hf2 j hj.1 hj.2
    rw [hij] at h1 h2
    have hlt1 : (i : ℝ) < j + 1 := by
      by_contra h
      push_neg at h
      nlinarith
    have hlt2 : (j : ℝ) < i + 1 := by
      by_contra h
      push_neg at h
      nlinarith
    have : i < j + 1 := by exact_mod_cast hlt1
    have : j < i + 1 := by exact_mod_cast hlt2
    omega
  have hsub : (Finset.Icc 1 K).image f ⊆ S.filter fun b => dist u b < (K + 1) * D := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
    refine Finset.mem_filter.2 ⟨hfS j hj1 hjK, (hf2 j hj1 hjK).trans_le ?_⟩
    have : (j : ℝ) ≤ K := by exact_mod_cast hjK
    nlinarith
  calc K = ((Finset.Icc 1 K).image f).card := by
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := Finset.card_le_card hsub

/-! ### Wells -/

/-- A well of `Z 1_{B(y,ρ)}` with `ρ` at least the inner and the core radius is a well of `Z`. -/
theorem IsWell.of_core {g ν b : ℝ} {Z : Plane → ℝ} {y : Plane} {ρ : ℝ}
    (h : IsWell g ν b (core Z y ρ) y) (hin : innerRad g ≤ ρ) (hd : coreRad b g ≤ ρ) :
    IsWell g ν b Z y := by
  have e1 := core_core_of_le Z y hin
  have e2 := core_core_of_le Z y hd
  exact ⟨e1 ▸ h.price_inner, e2 ▸ h.mass, e2 ▸ h.neutral, e2 ▸ h.pole_pos, e2 ▸ h.log_pole⟩

theorem mass_core_eq (Z : Plane → ℝ) (y : Plane) (ρ : ℝ) :
    mass (core Z y ρ) = ∫ z in ball y ρ, Z z :=
  integral_indicator measurableSet_ball

/-- `k₁(X) ≤ k₁(Y)` for an admissible `X ≤ Y` with `k₁(X) > 0`. -/
theorem pole_le_pole {γ : ℝ} (hγ : 0 < γ) {X Y : Plane → ℝ} (hX : Admissible γ X)
    (hY : Admissible γ Y) (hXY : ∀ z, X z ≤ Y z) (hpos : 0 < pole X) : pole X ≤ pole Y := by
  rw [le_pole_iff hγ hY hpos]
  exact ((le_pole_iff hγ hX hpos).1 le_rfl).trans
    (norm_bsMul_mono hγ hX.isPot hY.isPot hXY hpos)

/-- The remainder `R = Z - Σ C_i` vanishes on the cores. -/
theorem diffuse_eq_zero_of_mem {m : ℕ} {Z : Plane → ℝ} {x : Fin m → Plane} {ρ : ℝ}
    (hdisj : ∀ i j, i ≠ j → 2 * ρ ≤ dist (x i) (x j)) {i₀ : Fin m} {z : Plane}
    (hz : z ∈ ball (x i₀) ρ) : diffuse Z x ρ z = 0 := by
  rw [diffuse_apply, Finset.sum_eq_single i₀ (fun i _ hne => ?_) (fun h => absurd
    (Finset.mem_univ i₀) h)]
  · rw [core_apply, indicator_of_mem hz, sub_self]
  · refine indicator_of_notMem (fun hzi => ?_) Z
    have h := hdisj i i₀ hne
    rw [mem_ball] at hz hzi
    linarith [dist_triangle_left (x i) (x i₀) z]

/-- `LocalCores` is monotone in the tolerance. -/
theorem LocalCores.mono {g ν ν' b csep : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    (h : LocalCores g ν b csep Z m x) (hg : 0 ≤ g) (hνν' : ν ≤ ν') :
    LocalCores g ν' b csep Z m x where
  sep := h.sep
  pole_pos := h.pole_pos
  pole_le_one := h.pole_le_one
  log_pole := fun i => (h.log_pole i).trans hνν'
  price := fun i => (h.price i).trans hνν'
  mass := fun i => (h.mass i).trans (mul_le_mul_of_nonneg_right hνν' (by positivity))
  neutral := fun i k hk => (h.neutral i k hk).trans hνν'
  diffuse_small := h.diffuse_small
  diffuse_norm := h.diffuse_norm

/-- A restriction of `Z` with positive mass is admissible. -/
theorem admissible_core {γ : ℝ} {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane) (ρ : ℝ)
    (hm : 0 < mass (core Z y ρ)) : Admissible γ (core Z y ρ) := by
  have h := isPot_core hZ y ρ
  refine ⟨h.measurable, h.nonneg, h.memLp, fun hae => ?_⟩
  have : mass (core Z y ρ) = 0 := by
    rw [mass, integral_congr_ae hae]
    simp
  linarith

end LTSmallExp.Disks

end
