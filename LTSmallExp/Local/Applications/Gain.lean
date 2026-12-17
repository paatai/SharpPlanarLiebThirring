import LTSmallExp.Local.Applications.Insert
import LTSmallExp.Local.Applications.Restrict
import LTSmallExp.Local.Matrix.Defs

/-!
# The gain of the minorant `Π` at good sites (paper, lines 1030–1049)

"Delete good cores together with their disjoint collars of radii `10A/p_i`. The collars have
price `O(e^{-c/g})` each by (diff). For `W ≤ Z` let `W_i` be its restriction to such a core and
`l_i = (𝒫(C_i) - 𝒫(W_i))/p_i^r`. If `B l_i ≥ 1` the price difference pays the score. Otherwise
`W_i` is still a template of pole `t_i'` … To a list under `W` off the collars insert all these
`W_i`. … Compare with the infimum for `Z` off the collars, then take the infimum for `Z` and
restore the diffuse collars by Lipschitz continuity. Thus deletion gains at least
`(1 - o(a)) p_i^r` in `Π` per good site."

* `sum_price_indicator_sub_le`: for `W ≤ Z` and pairwise disjoint sets `S_j`,
  `Σ_j (𝒫(Z 1_{S_j}) - 𝒫(W 1_{S_j})) ≤ 𝒫(Z) - 𝒫(W)`;
* `neg_le_mul_sub_rpow`: `B l - 80 l^{1/p} ≥ -80 (80/B)^{1/g}` (minimization of `Bl - Cl^{1/p}`);
* the geometry of good sites: the collars `B(x_i, 10A/p_i)` of good sites contain their own core,
  meet no other core and are pairwise disjoint;
* `tmplInf_gain`: `Π(Z - Σ_{i ∈ G} C_i) + (1 - gainErr) Σ_{i ∈ G} p_i^r ≤ Π(Z)` for a set `G` of
  good sites, with `gainErr g B = 80 (80/B)^{1/g} + 81 e^{-rJ/g}/(1 - 2^{-r})
  + 800 B L₁ A² e^{6T} e^{-2p/g}`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos r_pos one_lt_p)

variable {g : ℝ}

/-! ### Prices of restrictions -/

theorem price_indicator (hg : 0 < g) (X : Plane → ℝ) {S : Set Plane} (hS : MeasurableSet S) :
    price g (S.indicator X) = L1 g * ∫ y in S, X y ^ p g := by
  rw [price_eq, ← integral_indicator hS]
  congr 2
  ext y
  by_cases hy : y ∈ S
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy, Real.zero_rpow (p_pos hg).ne']

/-- For `W ≤ Z` and pairwise disjoint sets `S_j`:
`Σ_j (𝒫(Z 1_{S_j}) - 𝒫(W 1_{S_j})) ≤ 𝒫(Z) - 𝒫(W)`. -/
theorem sum_price_indicator_sub_le (hg : 0 < g) {Z W : Plane → ℝ} (hZ : IsPot g Z)
    (hW : IsPot g W) (hWZ : ∀ y, W y ≤ Z y) {κ : Type*} (s : Finset κ) (S : κ → Set Plane)
    (hS : ∀ j, MeasurableSet (S j)) (hdisj : (s : Set κ).PairwiseDisjoint S) :
    ∑ j ∈ s, (price g ((S j).indicator Z) - price g ((S j).indicator W)) ≤
      price g Z - price g W := by
  have hZi := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hWi := integrable_rpow_p hg hW.nonneg hW.memLp
  set f : Plane → ℝ := fun y => Z y ^ p g - W y ^ p g with hf
  have hfi : Integrable f := hZi.sub hWi
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hW.nonneg y) (hWZ y) (p_pos hg).le)
  have h1 : ∀ j, price g ((S j).indicator Z) - price g ((S j).indicator W) =
      L1 g * ∫ y in S j, f y := by
    intro j
    rw [price_indicator hg Z (hS j), price_indicator hg W (hS j), ← mul_sub,
      ← integral_sub hZi.integrableOn hWi.integrableOn]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← integral_biUnion_finset s (fun j _ => hS j) hdisj
    (fun j _ => hfi.integrableOn), price_eq, price_eq, ← mul_sub, ← integral_sub hZi hWi]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hfi (Eventually.of_forall hf0)) (L1_nonneg g)

/-- The same with one more set `S₀` disjoint from all `S_j`. -/
theorem price_indicator_sub_add_sum_le (hg : 0 < g) {Z W : Plane → ℝ} (hZ : IsPot g Z)
    (hW : IsPot g W) (hWZ : ∀ y, W y ≤ Z y) {S₀ : Set Plane} (hS₀ : MeasurableSet S₀)
    {κ : Type*} (s : Finset κ) (S : κ → Set Plane)
    (hS : ∀ j, MeasurableSet (S j)) (hdisj : (s : Set κ).PairwiseDisjoint S)
    (h0 : ∀ j ∈ s, Disjoint S₀ (S j)) :
    (price g (S₀.indicator Z) - price g (S₀.indicator W)) +
      ∑ j ∈ s, (price g ((S j).indicator Z) - price g ((S j).indicator W)) ≤
      price g Z - price g W := by
  have hZi := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hWi := integrable_rpow_p hg hW.nonneg hW.memLp
  set f : Plane → ℝ := fun y => Z y ^ p g - W y ^ p g with hf
  have hfi : Integrable f := hZi.sub hWi
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hW.nonneg y) (hWZ y) (p_pos hg).le)
  have h1 : ∀ E : Set Plane, MeasurableSet E →
      price g (E.indicator Z) - price g (E.indicator W) = L1 g * ∫ y in E, f y := by
    intro E hE
    rw [price_indicator hg Z hE, price_indicator hg W hE, ← mul_sub,
      ← integral_sub hZi.integrableOn hWi.integrableOn]
  rw [h1 S₀ hS₀]
  simp_rw [h1 _ (hS _)]
  have hU : MeasurableSet (⋃ j ∈ s, S j) := s.measurableSet_biUnion fun j _ => hS j
  have hD : Disjoint S₀ (⋃ j ∈ s, S j) := Set.disjoint_iUnion₂_right.2 h0
  rw [← Finset.mul_sum, ← integral_biUnion_finset s (fun j _ => hS j) hdisj
    (fun j _ => hfi.integrableOn), ← mul_add, ← setIntegral_union hD hU hfi.integrableOn
    hfi.integrableOn, price_eq, price_eq, ← mul_sub, ← integral_sub hZi hWi]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hfi (Eventually.of_forall hf0)) (L1_nonneg g)

/-- For pairwise disjoint sets and `f ≥ 0`: `Σ_j f 1_{S_j} ≤ f`. -/
theorem sum_indicator_le {κ : Type*} (s : Finset κ) (S : κ → Set Plane)
    (hdisj : (s : Set κ).PairwiseDisjoint S) {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Plane) :
    ∑ j ∈ s, (S j).indicator f y ≤ f y := by
  rw [← Finset.indicator_biUnion_apply s S hdisj y]
  exact Set.indicator_le_self' (fun y _ => hf y) y

theorem integrable_core (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z) (y : Plane) (ρ : ℝ) :
    Integrable (Disks.core Z y ρ) := by
  have : IsFiniteMeasure (volume.restrict (ball y ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn Z (ball y ρ) :=
    (hZ.memLp.restrict _).integrable (by rw [ENNReal.one_le_ofReal]; linarith)
  exact hint.integrable_indicator measurableSet_ball

/-! ### Minimization of `Bl - 80 l^{1/p}` -/

theorem neg_le_mul_sub_rpow (hg : 0 < g) {B : ℝ} (hB : 0 < B) {l : ℝ} (hl : 0 ≤ l) :
    -(80 * (80 / B) ^ (1 / g)) ≤ B * l - 80 * l ^ (1 / p g) := by
  have hp : 0 < p g := p_pos hg
  have hE : 0 ≤ 80 * (80 / B) ^ (1 / g) := by positivity
  rcases hl.eq_or_lt with rfl | hl0
  · rw [Real.zero_rpow (by positivity), mul_zero, mul_zero, sub_zero]; linarith
  have hsplit : l ^ (g / p g) * l ^ (1 / p g) = l := by
    rw [← Real.rpow_add hl0, ← add_div, show g + 1 = p g by simp [LTFixedRank.Exps.p]; ring,
      div_self hp.ne', Real.rpow_one]
  rcases le_or_gt (80 / B) (l ^ (g / p g)) with h | h
  · have h1 : 80 ≤ B * l ^ (g / p g) := by rwa [div_le_iff₀ hB, mul_comm] at h
    have h2 : 80 * l ^ (1 / p g) ≤ B * l := by
      calc 80 * l ^ (1 / p g) ≤ B * l ^ (g / p g) * l ^ (1 / p g) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B * l := by rw [mul_assoc, hsplit]
    linarith
  · have h1 : l ^ (1 / p g) ≤ (80 / B) ^ (1 / g) := by
      have e : l ^ (1 / p g) = (l ^ (g / p g)) ^ (1 / g) := by
        rw [← Real.rpow_mul hl0.le]; congr 1; field_simp
      rw [e]
      exact Real.rpow_le_rpow (by positivity) h.le (by positivity)
    have h2 : 0 ≤ B * l := by positivity
    linarith

/-! ### Good sites and their collars -/

section Collars

variable {bL : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}

/-- The collar `B(x_i, 10A/p_i)` of a site. -/
def collar (g bL : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : Set Plane :=
  ball (x i) (10 * Scales.A g / poleAt g bL Z x i)

/-- The union of the collars of the sites in `G`. -/
def collars (g bL : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (G : Finset (Fin m)) : Set Plane :=
  ⋃ i ∈ G, collar g bL Z x i

theorem measurableSet_collars (G : Finset (Fin m)) : MeasurableSet (collars g bL Z x G) :=
  G.measurableSet_biUnion fun _ _ => measurableSet_ball

theorem coreAt_apply (i : Fin m) (y : Plane) :
    coreAt g bL Z x i y = (ball (x i) (Disks.coreRad bL g)).indicator Z y := rfl

/-- A good site is at distance at least `30A/p_i` from every other site. -/
theorem IsGood.far {i : Fin m} (h : IsGood g bL Z x i) (hp0 : 0 < poleAt g bL Z x i) {j : Fin m}
    (hji : j ≠ i) : 30 * Scales.A g / poleAt g bL Z x i ≤ dist (x i) (x j) := by
  rw [div_le_iff₀ hp0, mul_comm (dist _ _)]
  exact h.2 j hji

/-- A good site has `p_i ≥ e^{-3T}`. -/
theorem IsGood.inv_pole_le {i : Fin m} (h : IsGood g bL Z x i) (hp0 : 0 < poleAt g bL Z x i) :
    1 / poleAt g bL Z x i ≤ Real.exp (3 * Scales.T g) := by
  have h1 : Real.exp (-(3 * Scales.T g)) ≤ poleAt g bL Z x i := by
    rw [← Real.exp_log hp0]
    exact Real.exp_le_exp.2 h.1
  rw [div_le_iff₀ hp0]
  calc 1 = Real.exp (3 * Scales.T g) * Real.exp (-(3 * Scales.T g)) := by
        rw [← Real.exp_add]; simp
    _ ≤ Real.exp (3 * Scales.T g) * poleAt g bL Z x i :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- The collar of a good site meets no other core. -/
theorem coreAt_eq_zero_of_mem_collar (hA : 1 ≤ Scales.A g) (hd1 : Disks.coreRad bL g ≤ 1)
    {i : Fin m} (hi : IsGood g bL Z x i) (hp0 : 0 < poleAt g bL Z x i)
    (hp1 : poleAt g bL Z x i ≤ 1) {j : Fin m} (hji : j ≠ i) {y : Plane}
    (hy : y ∈ collar g bL Z x i) : coreAt g bL Z x j y = 0 := by
  rw [coreAt_apply, Set.indicator_of_notMem]
  set q := Scales.A g / poleAt g bL Z x i with hq
  have hqA : Scales.A g ≤ q := le_div_self (by linarith) hp0 hp1
  have h1 : 30 * q ≤ dist (x i) (x j) := by
    have := hi.far hp0 hji
    rwa [mul_div_assoc] at this
  have h2 : dist y (x i) < 10 * q := by
    have : dist y (x i) < 10 * Scales.A g / poleAt g bL Z x i := mem_ball.1 hy
    rwa [mul_div_assoc] at this
  have h3 := dist_triangle (x i) y (x j)
  rw [dist_comm (x i) y] at h3
  rw [mem_ball, not_lt]
  linarith

theorem ball_subset_collar (hA : 1 ≤ Scales.A g) (hd1 : Disks.coreRad bL g ≤ 1) (i : Fin m)
    (hp0 : 0 < poleAt g bL Z x i) (hp1 : poleAt g bL Z x i ≤ 1) :
    ball (x i) (Disks.coreRad bL g) ⊆ collar g bL Z x i := by
  refine ball_subset_ball ?_
  have : Scales.A g ≤ Scales.A g / poleAt g bL Z x i := le_div_self (by linarith) hp0 hp1
  rw [mul_div_assoc]
  linarith

theorem collar_disjoint {i j : Fin m} (hi : IsGood g bL Z x i) (hj : IsGood g bL Z x j)
    (hij : i ≠ j) (hpi : 0 < poleAt g bL Z x i) (hpj : 0 < poleAt g bL Z x j) :
    Disjoint (collar g bL Z x i) (collar g bL Z x j) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  have h1 := hi.far hpi hij.symm
  have h2 := hj.far hpj hij
  rw [dist_comm] at h2
  have e1 : dist y (x i) < 10 * Scales.A g / poleAt g bL Z x i := mem_ball.1 hyi
  have e2 : dist y (x j) < 10 * Scales.A g / poleAt g bL Z x j := mem_ball.1 hyj
  have e3 := dist_triangle (x i) y (x j)
  rw [dist_comm (x i) y] at e3
  have f1 : 30 * Scales.A g / poleAt g bL Z x i = 3 * (10 * Scales.A g / poleAt g bL Z x i) := by
    ring
  have f2 : 30 * Scales.A g / poleAt g bL Z x j = 3 * (10 * Scales.A g / poleAt g bL Z x j) := by
    ring
  have f3 : 0 ≤ dist y (x i) := dist_nonneg
  have f4 : 0 ≤ dist y (x j) := dist_nonneg
  linarith

/-- Standing assumptions on a set `G` of good sites of `Z`. -/
structure GoodSites (g bL : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (G : Finset (Fin m)) :
    Prop where
  A_ge : 1 ≤ Scales.A g
  rad_le : Disks.coreRad bL g ≤ 1
  pole_pos : ∀ i, 0 < poleAt g bL Z x i
  pole_le : ∀ i, poleAt g bL Z x i ≤ 1
  good : ∀ i ∈ G, IsGood g bL Z x i

variable {G : Finset (Fin m)}

theorem GoodSites.disjoint (h : GoodSites g bL Z x G) :
    (G : Set (Fin m)).PairwiseDisjoint (collar g bL Z x) := fun i hi j hj hij =>
  collar_disjoint (h.good i hi) (h.good j hj) hij (h.pole_pos i) (h.pole_pos j)

theorem GoodSites.ball_disjoint (h : GoodSites g bL Z x G) :
    (G : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) (Disks.coreRad bL g) :=
  fun i hi j hj hij => (h.disjoint hi hj hij).mono
    (ball_subset_collar h.A_ge h.rad_le i (h.pole_pos i) (h.pole_le i))
    (ball_subset_collar h.A_ge h.rad_le j (h.pole_pos j) (h.pole_le j))

/-- On the collar of a good site `i`, a sum of cores over `s ∋ i` is the core `C_i`. -/
theorem GoodSites.sum_coreAt_of_mem_collar (h : GoodSites g bL Z x G) {i : Fin m} (hi : i ∈ G)
    {s : Finset (Fin m)} (his : i ∈ s) {y : Plane} (hy : y ∈ collar g bL Z x i) :
    ∑ j ∈ s, coreAt g bL Z x j y = coreAt g bL Z x i y :=
  Finset.sum_eq_single_of_mem i his fun _ _ hji =>
    coreAt_eq_zero_of_mem_collar h.A_ge h.rad_le (h.good i hi) (h.pole_pos i) (h.pole_le i) hji hy

theorem GoodSites.sum_coreAt_of_notMem (h : GoodSites g bL Z x G) {y : Plane}
    (hy : y ∉ collars g bL Z x G) : ∑ j ∈ G, coreAt g bL Z x j y = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [coreAt_apply, Set.indicator_of_notMem]
  intro hyb
  exact hy (Set.mem_biUnion hj
    (ball_subset_collar h.A_ge h.rad_le j (h.pole_pos j) (h.pole_le j) hyb))

theorem GoodSites.exists_of_mem (_h : GoodSites g bL Z x G) {y : Plane}
    (hy : y ∈ collars g bL Z x G) : ∃ i ∈ G, y ∈ collar g bL Z x i := by
  simpa [collars] using hy

theorem GoodSites.sum_coreAt_le (h : GoodSites g bL Z x G) (hZ0 : ∀ y, 0 ≤ Z y) (y : Plane) :
    ∑ j ∈ G, coreAt g bL Z x j y ≤ Z y := by
  by_cases hy : y ∈ collars g bL Z x G
  · obtain ⟨i, hi, hyi⟩ := h.exists_of_mem hy
    rw [h.sum_coreAt_of_mem_collar hi hi hyi]
    exact Disks.core_le hZ0 _ _ y
  · rw [h.sum_coreAt_of_notMem hy]; exact hZ0 y

/-- On the collar of a good site the diffuse remainder is `Z - C_i`. -/
theorem GoodSites.diffuse_of_mem_collar (h : GoodSites g bL Z x G) {i : Fin m} (hi : i ∈ G)
    {y : Plane} (hy : y ∈ collar g bL Z x i) :
    Disks.diffuse Z x (Disks.coreRad bL g) y = Z y - coreAt g bL Z x i y := by
  have e := h.sum_coreAt_of_mem_collar hi (Finset.mem_univ i) hy
  simp only [Disks.diffuse, Pi.sub_apply, Finset.sum_apply]
  rw [← e]
  rfl

/-! ### Deleting the cores and the collars -/

theorem GoodSites.isPot_deleted (h : GoodSites g bL Z x G) (hZ : IsPot g Z) :
    IsPot g (Z - ∑ i ∈ G, coreAt g bL Z x i) :=
  hZ.sub_of_le (Disks.isPot_finset_sum G fun i _ => Disks.isPot_core hZ _ _) fun y => by
    rw [Finset.sum_apply]; exact h.sum_coreAt_le hZ.nonneg y

theorem GoodSites.off_le_deleted (h : GoodSites g bL Z x G) (hZ0 : ∀ y, 0 ≤ Z y) (y : Plane) :
    (collars g bL Z x G)ᶜ.indicator Z y ≤ (Z - ∑ i ∈ G, coreAt g bL Z x i) y := by
  simp only [Pi.sub_apply, Finset.sum_apply]
  by_cases hy : y ∈ collars g bL Z x G
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy)]
    linarith [h.sum_coreAt_le hZ0 y]
  · rw [Set.indicator_of_mem (Set.mem_compl hy), h.sum_coreAt_of_notMem hy, sub_zero]

theorem GoodSites.indicator_deleted (h : GoodSites g bL Z x G) :
    (collars g bL Z x G)ᶜ.indicator (Z - ∑ i ∈ G, coreAt g bL Z x i) =
      (collars g bL Z x G)ᶜ.indicator Z := by
  ext y
  by_cases hy : y ∈ collars g bL Z x G
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy)]
  · rw [Set.indicator_of_mem (Set.mem_compl hy), Set.indicator_of_mem (Set.mem_compl hy)]
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [h.sum_coreAt_of_notMem hy, sub_zero]

theorem GoodSites.volume_collar_le (h : GoodSites g bL Z x G) {i : Fin m} (hi : i ∈ G) :
    volume.real (collar g bL Z x i) ≤ 400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) := by
  have hA0 : 0 ≤ Scales.A g := by linarith [h.A_ge]
  have hp0 := h.pole_pos i
  have hinv := (h.good i hi).inv_pole_le hp0
  rw [measureReal_def, collar]
  refine (volume_ball_toReal_le _ (by positivity)).trans ?_
  have e1 : (1 / poleAt g bL Z x i) ^ 2 ≤ Real.exp (3 * Scales.T g) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv 2
  have e2 : Real.exp (3 * Scales.T g) ^ 2 = Real.exp (6 * Scales.T g) := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc 4 * (10 * Scales.A g / poleAt g bL Z x i) ^ 2
      = 400 * Scales.A g ^ 2 * (1 / poleAt g bL Z x i) ^ 2 := by ring
    _ ≤ 400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) := by
        rw [← e2]; exact mul_le_mul_of_nonneg_left e1 (by positivity)

/-- Restoring the diffuse collars: `𝒫(Z - Σ_G C_i) - 𝒫(Z 1_{off}) ≤ L₁ e^{-2p/g} |G| 400 A² e^{6T}`
by (diff). -/
theorem GoodSites.price_deleted_sub_le (hg : 0 < g) (h : GoodSites g bL Z x G) (hZ : IsPot g Z)
    {ν' csep : ℝ} (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hcol : 10 * Scales.A g * Real.exp (3 * Scales.T g) ≤ Real.exp (100 * Scales.T g)) :
    price g (Z - ∑ i ∈ G, coreAt g bL Z x i) - price g ((collars g bL Z x G)ᶜ.indicator Z) ≤
      L1 g * Real.exp (-2 / g) ^ p g *
        (G.card * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g))) := by
  set U := collars g bL Z x G with hUdef
  set Zm := Z - ∑ i ∈ G, coreAt g bL Z x i with hZmdef
  set c := Real.exp (-2 / g) with hc_def
  have hZm : IsPot g Zm := h.isPot_deleted hZ
  have hU : MeasurableSet U := measurableSet_collars G
  have hZmi := integrable_rpow_p hg hZm.nonneg hZm.memLp
  have hA0 : 0 ≤ Scales.A g := by linarith [h.A_ge]
  rw [← h.indicator_deleted, price_indicator hg Zm hU.compl, price_eq, ← mul_sub,
    ← integral_add_compl hU hZmi, add_sub_cancel_right, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (L1_nonneg g)
  have hae : ∀ᵐ y, ∀ i, dist y (x i) < Real.exp (100 * Scales.T g) →
      Disks.diffuse Z x (Disks.coreRad bL g) y ≤ c :=
    ae_all_iff.2 hc.diffuse_small
  have hUfin : volume U < ⊤ :=
    (measure_biUnion_finset_le G _).trans_lt (ENNReal.sum_lt_top.2 fun _ _ => measure_ball_lt_top)
  have h1 : ∫ y in U, Zm y ^ p g ≤ ∫ _ in U, c ^ p g := by
    refine setIntegral_mono_on_ae hZmi.integrableOn (integrableOn_const hUfin.ne) hU ?_
    filter_upwards [hae] with y hy hyU
    obtain ⟨i, hi, hyi⟩ := h.exists_of_mem hyU
    have e1 : Zm y = Disks.diffuse Z x (Disks.coreRad bL g) y := by
      simp only [hZmdef, Pi.sub_apply, Finset.sum_apply]
      rw [h.sum_coreAt_of_mem_collar hi hi hyi, h.diffuse_of_mem_collar hi hyi]
    have e2 : dist y (x i) < Real.exp (100 * Scales.T g) := by
      have hd : dist y (x i) < 10 * Scales.A g / poleAt g bL Z x i := mem_ball.1 hyi
      have hinv := (h.good i hi).inv_pole_le (h.pole_pos i)
      calc dist y (x i) < 10 * Scales.A g / poleAt g bL Z x i := hd
        _ = 10 * Scales.A g * (1 / poleAt g bL Z x i) := by ring
        _ ≤ 10 * Scales.A g * Real.exp (3 * Scales.T g) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ Real.exp (100 * Scales.T g) := hcol
    have e3 : Zm y ≤ c := by rw [e1]; exact hy i e2
    exact Real.rpow_le_rpow (hZm.nonneg y) e3 (p_pos hg).le
  have h3 : volume.real U ≤ G.card * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g)) := by
    calc volume.real U ≤ ∑ i ∈ G, volume.real (collar g bL Z x i) :=
          measureReal_biUnion_finset_le G _
      _ ≤ ∑ _i ∈ G, 400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) :=
          Finset.sum_le_sum fun i hi => h.volume_collar_le hi
      _ = G.card * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∫ y in U, Zm y ^ p g ≤ ∫ _ in U, c ^ p g := h1
    _ = volume.real U * c ^ p g := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ G.card * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g)) * c ^ p g :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = c ^ p g * (G.card * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g))) := by ring

/-! ### Restricted pieces -/

/-- The restriction `W 1_{B(x_i, d)}` of `W` to the core disk of site `i`. -/
def piece (g bL : ℝ) (x : Fin m → Plane) (W : Plane → ℝ) (i : Fin m) : Plane → ℝ :=
  (ball (x i) (Disks.coreRad bL g)).indicator W

theorem mem_ball_of_piece_ne_zero {W : Plane → ℝ} {i : Fin m} {y : Plane}
    (hy : piece g bL x W i y ≠ 0) : dist y (x i) < Disks.coreRad bL g :=
  mem_ball.1 (Set.mem_of_indicator_ne_zero hy)

theorem piece_le_coreAt {W : Plane → ℝ} (hWZ : ∀ y, W y ≤ Z y) (i : Fin m) (y : Plane) :
    piece g bL x W i y ≤ coreAt g bL Z x i y :=
  Set.indicator_le_indicator (hWZ y)

theorem one_half_le_rpow_pole {P ν' : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1)
    (hlog : g * |Real.log P| ≤ ν') (hν' : ν' ≤ 1 / 4) : 1 / 2 ≤ P ^ r g := by
  have hlog0 : Real.log P ≤ 0 := Real.log_nonpos hP0.le hP1
  rw [abs_of_nonpos hlog0] at hlog
  rw [Real.rpow_def_of_pos hP0]
  have := Real.add_one_le_exp (Real.log P * r g)
  have hr : Real.log P * r g = 2 * (g * Real.log P) := by
    simp only [LTFixedRank.Exps.r]; ring
  rw [hr] at this ⊢
  linarith

/-- A piece of relative price loss `l` with `B l < 1` is a template (paper, lines 1033–1040). -/
theorem restrict_piece (hg : 0 < g) (hg1 : g ≤ 1 / 10) {ν ν' b csep c₁ B : ℝ}
    (hZ : IsPot g Z) (hc : Disks.LocalCores g ν' bL csep Z m x) (hν'0 : 0 ≤ ν')
    (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hb : b ≤ bL) (hd1 : Disks.coreRad bL g ≤ 1)
    (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g) (hgg : g ^ (-(2 * g)) ≤ 2)
    (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g) (hB : 1 ≤ g ^ 6 * B)
    {W : Plane → ℝ} (hW : IsPot g W) (hWZ : ∀ y, W y ≤ Z y) (i : Fin m)
    (hBl : B * ((price g (coreAt g bL Z x i) - price g (piece g bL x W i)) /
      poleAt g bL Z x i ^ r g) < 1) :
    0 < pole (piece g bL x W i) ∧ pole (piece g bL x W i) ≤ poleAt g bL Z x i ∧
      IsTemplateAt g ν b 2 (pole (piece g bL x W i)) (x i) (piece g bL x W i) ∧
      (1 - 80 * ((price g (coreAt g bL Z x i) - price g (piece g bL x W i)) /
        poleAt g bL Z x i ^ r g) ^ (1 / p g)) * poleAt g bL Z x i ^ r g ≤
          pole (piece g bL x W i) ^ r g ∧
      poleAt g bL Z x i / 2 ≤ pole (piece g bL x W i) := by
  have hC := Disks.isPot_core hZ (x i) (Disks.coreRad bL g)
  have hWi : IsPot g (piece g bL x W i) := hW.indicator measurableSet_ball
  have hp0 : 0 < poleAt g bL Z x i := hc.pole_pos i
  have hpr : 0 < poleAt g bL Z x i ^ r g := Real.rpow_pos_of_pos hp0 _
  set l := (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) / poleAt g bL Z x i ^ r g
    with hl
  have hPle : price g (piece g bL x W i) ≤ price g (coreAt g bL Z x i) :=
    price_mono hg hWi.nonneg hC.memLp hC.nonneg (piece_le_coreAt hWZ i)
      hWi.measurable.aestronglyMeasurable
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hpr.le
  have hlp : price g (coreAt g bL Z x i) - price g (piece g bL x W i) ≤
      l * poleAt g bL Z x i ^ r g := by
    rw [hl, div_mul_cancel₀ _ hpr.ne']
  have hlg : l ≤ g ^ 6 := by
    have e1 : l ≤ l * (g ^ 6 * B) := le_mul_of_one_le_right hl0 hB
    have e2 : l * (g ^ 6 * B) = g ^ 6 * (B * l) := by ring
    have e3 : g ^ 6 * (B * l) ≤ g ^ 6 * 1 :=
      mul_le_mul_of_nonneg_left hBl.le (by positivity)
    linarith
  have hd : Disks.coreRad bL g ≤ Real.exp (-b / g) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hb hg.le
  exact isTemplateAt_restrict hg hg1 hν'0 hν'1 hν (Disks.coreRad_pos bL g) hd hd1 hc₁ hL1 hgg
    hsmall hC (integrable_core hg hZ _ _) (fun y hy => mem_ball.1 (Set.mem_of_indicator_ne_zero hy))
    (hc.pole_pos i) (hc.pole_le_one i) (hc.log_pole i) (hc.price i) (hc.mass i) (hc.neutral i)
    hWi.measurable hWi.nonneg (piece_le_coreAt hWZ i) hl0 hlp hlg

/-- Inserting restricted pieces at good sites into a packed list off the collars. -/
theorem GoodSites.tmplSup_insert_pieces (hg : 0 < g) (h : GoodSites g bL Z x G) {ν b : ℝ}
    {W : Plane → ℝ} (hW : IsPot g W) (G' : Finset (Fin m)) (hG' : G' ⊆ G)
    (ht : ∀ i ∈ G', 0 < pole (piece g bL x W i))
    (htle : ∀ i ∈ G', pole (piece g bL x W i) ≤ poleAt g bL Z x i)
    (hhalf : ∀ i ∈ G', poleAt g bL Z x i / 2 ≤ pole (piece g bL x W i))
    (hX : ∀ i ∈ G', IsTemplateAt g ν b 2 (pole (piece g bL x W i)) (x i) (piece g bL x W i)) :
    tmplSup g ν b ((collars g bL Z x G)ᶜ.indicator W) + ∑ i ∈ G', (pole (piece g bL x W i) ^ r g -
      81 * (pole (piece g bL x W i) * Real.exp (-(Scales.J g / g))) ^ r g / (1 - 2 ^ (-r g))) ≤
      tmplSup g ν b W := by
  classical
  set U := collars g bL Z x G with hU
  set d := Disks.coreRad bL g with hd
  set A := Scales.A g with hA
  have hA1 : 1 ≤ A := h.A_ge
  have hd1 : d ≤ 1 := h.rad_le
  have hd0 : 0 < d := Disks.coreRad_pos bL g
  have ht1 : ∀ i ∈ G', pole (piece g bL x W i) ≤ 1 := fun i hi => (htle i hi).trans (h.pole_le i)
  have hballU : ∀ i ∈ G, ball (x i) d ⊆ U := fun i hi y hy =>
    Set.mem_biUnion hi (ball_subset_collar h.A_ge h.rad_le i (h.pole_pos i) (h.pole_le i) hy)
  have hdisj' : (G' : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) d :=
    h.ball_disjoint.subset (Finset.coe_subset.2 hG')
  have key := tmplSup_insert (ν := ν) (b := b) (V' := (collars g bL Z x G)ᶜ.indicator W) hg hW
    (hW.indicator (measurableSet_collars (g := g) (bL := bL) (Z := Z) (x := x) G).compl)
    (ι := {i // i ∈ G'}) (X := fun i => piece g bL x W i) (x := fun i => x i)
    (t := fun i => pole (piece g bL x W i)) (fun i => ht i i.2) (fun i => hX i i.2)
    ?hsum ?hnn ?hno ?hloc
  · rwa [Finset.sum_coe_sort G' (fun i => pole (piece g bL x W i) ^ r g -
      81 * (pole (piece g bL x W i) * Real.exp (-(Scales.J g / g))) ^ r g /
        (1 - 2 ^ (-r g)))] at key
  case hsum =>
    intro y
    rw [Finset.sum_coe_sort G' (fun i => piece g bL x W i y)]
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), zero_add]
      exact sum_indicator_le G' (fun i => ball (x i) d) hdisj' hW.nonneg y
    · rw [Set.indicator_of_mem (Set.mem_compl hy)]
      have : ∑ i ∈ G', piece g bL x W i y = 0 := Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (fun hyb => hy (hballU i (hG' hi) hyb)) _
      rw [this, add_zero]
  case hnn =>
    intro i j hij y y' hy hy'
    have hi := i.2
    have hj := j.2
    have hij' : (i : Fin m) ≠ j := fun e => hij (Subtype.ext e)
    have hyi := mem_ball_of_piece_ne_zero hy
    have hyj := mem_ball_of_piece_ne_zero hy'
    set D := dist (x i) (x j) with hD
    have hpi := (h.good i (hG' hi)).2 j hij'.symm
    have hpj := (h.good j (hG' hj)).2 i hij'
    rw [dist_comm] at hpj
    set ti := pole (piece g bL x W i)
    set tj := pole (piece g bL x W j)
    have e1 : 15 * A ≤ min ti tj * D := by
      rw [min_mul_of_nonneg _ _ dist_nonneg]
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_right (hhalf i hi) (dist_nonneg : 0 ≤ D); linarith
      · have := mul_le_mul_of_nonneg_right (hhalf j hj) (dist_nonneg : 0 ≤ D); linarith
    have hμ0 : 0 ≤ min ti tj := le_min (ht i hi).le (ht j hj).le
    have hμ1 : min ti tj ≤ 1 := (min_le_left _ _).trans (ht1 i hi)
    have e2 : D - 2 * d ≤ dist y y' := by
      have t1 := dist_triangle (x i) y (x j)
      have t2 := dist_triangle y y' (x j)
      rw [dist_comm (x i) y] at t1
      linarith
    have e3 : min ti tj * (D - 2 * d) ≤ min ti tj * dist y y' :=
      mul_le_mul_of_nonneg_left e2 hμ0
    have e4 : min ti tj * d ≤ 1 :=
      (mul_le_mul hμ1 hd1 hd0.le zero_le_one).trans_eq (one_mul 1)
    show A ≤ min ti tj * dist y y'
    nlinarith
  case hno =>
    intro i y y' hy' hy
    have hi := i.2
    have hyU : y ∉ U := fun hyU => hy (Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyU) _)
    have hyc : y ∉ collar g bL Z x i := fun hyc => hyU (Set.mem_biUnion (hG' hi) hyc)
    have h1 : 10 * A / poleAt g bL Z x i ≤ dist y (x i) := by
      by_contra hlt; push Not at hlt; exact hyc (mem_ball.2 hlt)
    have h2 := mem_ball_of_piece_ne_zero hy'
    have h3 := dist_triangle y y' (x i)
    set ti := pole (piece g bL x W i)
    have hp0 := h.pole_pos i
    have e1 : ti * (10 * A / poleAt g bL Z x i) ≥ 5 * A := by
      have := mul_le_mul_of_nonneg_right (hhalf i hi)
        (by positivity : 0 ≤ 10 * A / poleAt g bL Z x i)
      have e : poleAt g bL Z x i / 2 * (10 * A / poleAt g bL Z x i) = 5 * A := by
        field_simp; ring
      linarith
    have e2 : ti * (10 * A / poleAt g bL Z x i) ≤ ti * (dist y y' + d) :=
      mul_le_mul_of_nonneg_left (by linarith) (ht i hi).le
    have e3 : ti * d ≤ 1 :=
      (mul_le_mul (ht1 i hi) hd1 hd0.le zero_le_one).trans_eq (one_mul 1)
    show A ≤ ti * dist y y'
    nlinarith
  case hloc =>
    intro i y' hy'
    have hi := i.2
    have h2 := mem_ball_of_piece_ne_zero hy'
    have e1 : pole (piece g bL x W i) * dist y' (x i) ≤ 1 * 1 :=
      mul_le_mul (ht1 i hi) (h2.le.trans hd1) dist_nonneg zero_le_one
    show pole (piece g bL x W i) * dist y' (x i) ≤ A
    linarith

/-! ### The gain -/

theorem le_site_gain {κ₁ η₁ B l q P t X : ℝ} (hκ : 0 ≤ κ₁) (hP : 0 ≤ P) (htP : t ≤ P)
    (ht : (1 - 80 * q) * P ≤ t) (hX : X = B * l * P) (hη : -η₁ ≤ B * l - 80 * q) :
    (1 - η₁ - κ₁) * P ≤ t - κ₁ * t + X := by
  have e1 : κ₁ * t ≤ κ₁ * P := mul_le_mul_of_nonneg_left htP hκ
  have e2 : P * (-η₁) ≤ P * (B * l - 80 * q) := mul_le_mul_of_nonneg_left hη hP
  rw [hX]
  linarith

theorem one_sub_two_rpow_pos (hg : 0 < g) : 0 < 1 - (2 : ℝ) ^ (-r g) := by
  have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos (r_pos hg))
  linarith

/-- Deleting the good cores together with their collars gains `(1 - η₁ - κ₁) Σ_G p_i^r` in `Π`,
`η₁ = 80 (80/B)^{1/g}`, `κ₁ = 81 e^{-rJ/g}/(1 - 2^{-r})`. -/
theorem GoodSites.le_tmplInf_off (hg : 0 < g) (hg1 : g ≤ 1 / 10) (h : GoodSites g bL Z x G)
    {ν ν' b csep c₁ B : ℝ} (hZ : IsPot g Z) (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hν'0 : 0 ≤ ν') (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hb : b ≤ bL)
    (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g) (hgg : g ^ (-(2 * g)) ≤ 2)
    (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g) (hB : 1 ≤ g ^ 6 * B)
    (hB0 : 0 < B) :
    tmplInf g ν b B ((collars g bL Z x G)ᶜ.indicator Z) +
      (1 - 80 * (80 / B) ^ (1 / g) -
        81 * Real.exp (-(Scales.J g / g)) ^ r g / (1 - 2 ^ (-r g))) *
        ∑ i ∈ G, poleAt g bL Z x i ^ r g ≤ tmplInf g ν b B Z := by
  classical
  set U := collars g bL Z x G with hUdef
  set e := Real.exp (-(Scales.J g / g)) with he
  set κ₁ := 81 * e ^ r g / (1 - 2 ^ (-r g)) with hκ₁
  set η₁ := 80 * (80 / B) ^ (1 / g) with hη₁
  have hκ0 : 0 ≤ κ₁ := div_nonneg (by positivity) (one_sub_two_rpow_pos hg).le
  have hη0 : 0 ≤ η₁ := by positivity
  have hU : MeasurableSet U := measurableSet_collars G
  have hZoff : IsPot g (Uᶜ.indicator Z) := hZ.indicator hU.compl
  refine le_tmplInf hZ.nonneg fun W hW hWZ => ?_
  have hWoff : IsPot g (Uᶜ.indicator W) := hW.indicator hU.compl
  have hWoffZ : ∀ y, Uᶜ.indicator W y ≤ Uᶜ.indicator Z y := fun y =>
    Set.indicator_le_indicator (hWZ y)
  -- the price splits over the region off the collars and the core disks
  have hsplit := price_indicator_sub_add_sum_le hg hZ hW hWZ hU.compl G
    (fun i => ball (x i) (Disks.coreRad bL g)) (fun _ => measurableSet_ball) h.ball_disjoint
    (fun i hi => Set.disjoint_compl_left_iff_subset.2 fun y hy =>
      Set.mem_biUnion hi (ball_subset_collar h.A_ge h.rad_le i (h.pole_pos i) (h.pole_le i) hy))
  change (price g (Uᶜ.indicator Z) - price g (Uᶜ.indicator W)) +
    ∑ i ∈ G, (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) ≤
      price g Z - price g W at hsplit
  -- relative price losses
  set l : Fin m → ℝ := fun i =>
    (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) / poleAt g bL Z x i ^ r g with hl
  have hpr : ∀ i, 0 < poleAt g bL Z x i ^ r g := fun i => Real.rpow_pos_of_pos (h.pole_pos i) _
  have hlP : ∀ i, price g (coreAt g bL Z x i) - price g (piece g bL x W i) =
      l i * poleAt g bL Z x i ^ r g := fun i => by
    simp only [hl]; rw [div_mul_cancel₀ _ (hpr i).ne']
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have hC := Disks.isPot_core hZ (x i) (Disks.coreRad bL g)
    have hWi : IsPot g (piece g bL x W i) := hW.indicator measurableSet_ball
    have : price g (piece g bL x W i) ≤ price g (coreAt g bL Z x i) :=
      price_mono hg hWi.nonneg hC.memLp hC.nonneg (piece_le_coreAt hWZ i)
        hWi.measurable.aestronglyMeasurable
    exact div_nonneg (by linarith) (hpr i).le
  set G' := G.filter fun i => B * l i < 1 with hG'
  have hres := fun i (hi : i ∈ G') => restrict_piece (ν := ν) (b := b) hg hg1 hZ hc hν'0 hν'1 hν
    hb h.rad_le hc₁ hL1 hgg hsmall hB hW hWZ i (Finset.mem_filter.1 hi).2
  have hins := h.tmplSup_insert_pieces hg hW G' (Finset.filter_subset _ _)
    (fun i hi => (hres i hi).1) (fun i hi => (hres i hi).2.1) (fun i hi => (hres i hi).2.2.2.2)
    (fun i hi => (hres i hi).2.2.1)
  have hinf := tmplInf_le (ν := ν) (b := b) hg hB0.le hZoff hWoff hWoffZ
  -- the sums
  set SP := ∑ i ∈ G, poleAt g bL Z x i ^ r g with hSP
  set S1 := ∑ i ∈ G', (pole (piece g bL x W i) ^ r g - κ₁ * pole (piece g bL x W i) ^ r g)
    with hS1
  set S2 := ∑ i ∈ G, (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) with hS2
  have hins' : tmplSup g ν b (Uᶜ.indicator W) + S1 ≤ tmplSup g ν b W := by
    refine le_trans (le_of_eq ?_) hins
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.mul_rpow (hres i hi).1.le (Real.exp_pos _).le, hκ₁]
    ring
  have hsites : (1 - η₁ - κ₁) * SP ≤ S1 + B * S2 := by
    rw [hSP, hS2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not G (fun i => B * l i < 1),
      ← Finset.sum_filter_add_sum_filter_not G (fun i => B * l i < 1)
        (fun i => B * (price g (coreAt g bL Z x i) - price g (piece g bL x W i)))]
    have hd : ∑ i ∈ G', (1 - η₁ - κ₁) * poleAt g bL Z x i ^ r g ≤
        S1 + ∑ i ∈ G', B * (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) := by
      rw [hS1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨ht0, htp, -, ht, -⟩ := hres i hi
      exact le_site_gain (l := l i) (q := l i ^ (1 / p g)) hκ0 (hpr i).le
        (Real.rpow_le_rpow ht0.le htp (r_pos hg).le) ht
        (by rw [hlP, mul_assoc]) (neg_le_mul_sub_rpow hg hB0 (hl0 i))
    have he : ∑ i ∈ G with ¬ B * l i < 1, (1 - η₁ - κ₁) * poleAt g bL Z x i ^ r g ≤
        ∑ i ∈ G with ¬ B * l i < 1,
          B * (price g (coreAt g bL Z x i) - price g (piece g bL x W i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h1 : 1 ≤ B * l i := not_lt.1 (Finset.mem_filter.1 hi).2
      have h2 := (hpr i).le
      rw [hlP]
      have e1 : (1 - η₁ - κ₁) * poleAt g bL Z x i ^ r g ≤ poleAt g bL Z x i ^ r g := by
        nlinarith
      have e2 : poleAt g bL Z x i ^ r g ≤ B * l i * poleAt g bL Z x i ^ r g :=
        le_mul_of_one_le_left h2 h1
      linarith
    linarith
  have hB2 : B * ((price g (Uᶜ.indicator Z) - price g (Uᶜ.indicator W)) + S2) ≤
      B * (price g Z - price g W) := mul_le_mul_of_nonneg_left hsplit hB0.le
  linarith

/-- The relative error of the gain per good site. -/
def gainErr (g B : ℝ) : ℝ :=
  80 * (80 / B) ^ (1 / g) + 81 * Real.exp (-(Scales.J g / g)) ^ r g / (1 - 2 ^ (-r g)) +
    800 * B * L1 g * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) * Real.exp (-2 / g) ^ p g

/-- **The gain at good sites** (paper, lines 1030–1049):
`Π(Z - Σ_{i ∈ G} C_i) + (1 - gainErr) Σ_{i ∈ G} p_i^r ≤ Π(Z)`. -/
theorem GoodSites.tmplInf_gain (hg : 0 < g) (hg1 : g ≤ 1 / 10) (h : GoodSites g bL Z x G)
    {ν ν' b csep c₁ B : ℝ} (hZ : IsPot g Z) (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hν'0 : 0 ≤ ν') (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hb : b ≤ bL)
    (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g) (hgg : g ^ (-(2 * g)) ≤ 2)
    (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g) (hB : 1 ≤ g ^ 6 * B)
    (hB0 : 0 < B)
    (hcol : 10 * Scales.A g * Real.exp (3 * Scales.T g) ≤ Real.exp (100 * Scales.T g)) :
    tmplInf g ν b B (Z - ∑ i ∈ G, coreAt g bL Z x i) +
      (1 - gainErr g B) * ∑ i ∈ G, poleAt g bL Z x i ^ r g ≤ tmplInf g ν b B Z := by
  set U := collars g bL Z x G with hUdef
  have hU : MeasurableSet U := measurableSet_collars G
  have hZoff : IsPot g (Uᶜ.indicator Z) := hZ.indicator hU.compl
  have h1 := h.le_tmplInf_off (ν := ν) (b := b) hg hg1 hZ hc hν'0 hν'1 hν hb hc₁ hL1 hgg hsmall
    hB hB0
  have h2 := tmplInf_le_add (ν := ν) (b := b) hg hB0.le (h.isPot_deleted hZ) hZoff
    (h.off_le_deleted hZ.nonneg)
  have h3 := h.price_deleted_sub_le hg hZ hc hcol
  set SP := ∑ i ∈ G, poleAt g bL Z x i ^ r g with hSP
  have h4 : (G.card : ℝ) ≤ 2 * SP := by
    rw [hSP, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum fun i _ => ?_
    have := one_half_le_rpow_pole (h.pole_pos i) (h.pole_le i) (hc.log_pole i) (by linarith)
    linarith
  set K := L1 g * Real.exp (-2 / g) ^ p g * (400 * Scales.A g ^ 2 * Real.exp (6 * Scales.T g))
    with hK
  have hK0 : 0 ≤ K := by
    have := L1_nonneg g
    positivity
  have e1 : B * (price g (Z - ∑ i ∈ G, coreAt g bL Z x i) - price g (Uᶜ.indicator Z)) ≤
      B * (K * G.card) :=
    mul_le_mul_of_nonneg_left (h3.trans_eq (by rw [hK]; ring)) hB0.le
  have e2 : B * (K * G.card) ≤ B * (K * (2 * SP)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK0) hB0.le
  have e3 : gainErr g B * SP = (80 * (80 / B) ^ (1 / g) +
      81 * Real.exp (-(Scales.J g / g)) ^ r g / (1 - 2 ^ (-r g))) * SP + B * (K * (2 * SP)) := by
    rw [gainErr, hK]; ring
  have e4 : (1 - gainErr g B) * SP = (1 - 80 * (80 / B) ^ (1 / g) -
      81 * Real.exp (-(Scales.J g / g)) ^ r g / (1 - 2 ^ (-r g))) * SP - B * (K * (2 * SP)) := by
    rw [sub_mul, e3]; ring
  rw [e4]
  linarith

end Collars

end LTSmallExp.Local
