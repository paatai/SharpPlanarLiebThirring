import LTSmallExp.Disks.Average
import LTSmallExp.Disks.Euler
import LTSmallExp.Disks.Heavy
import LTSmallExp.Disks.Rigid
import LTSmallExp.Disks.DiffNorm
import LTSmallExp.Disks.WellPole
import LTSmallExp.Disks.LocSelect
import LTSmallExp.Disks.LocScales

/-!
# Lemma `loc`: the wells of a local problem (paper, lines 309–457)

For a local problem `Z` (`LocalProblem g n Cs lam ε Z`, finite `n`, `ε ≤ g^{10}`) there are
centers `x_1, …, x_m` of fixed separation such that the cores `C_i = Z 1_{B(x_i,d)}`,
`d = e^{-b/g}`, and the remainder `R = Z - Σ C_i` satisfy (core) and (diff)
(`LocalCores`), and `max_i k₁(C_i) ≥ c`.

Proof (`docs/blueprint/disks.md`, Section 4): with `α = 1/log(1/g)`, let
`K = {y : ‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - α}`. Call `y` a well if the disks around `y` have the
properties of `IsWell`. Since wells carry price `≥ 1 - ν` on their inner disks, a family of
`2g²`-separated wells is finite, and we take a maximal one, `S`. By (heavy) and (rigid), every
point `z` with `Z(z) > e^{-2/g}` and `dist(z, K) ≤ e^{120T}/2` lies within `C₀ g` of a well, hence
within `C₀ g + 2g²` of `S`, and then, since its disk of radius `d/8` carries price `≥ c₁` and the
price of a disk of radius `O(g)` is at most `1 + O(g)`, even within `d` of `S` (`exists_near`). The
centers are the points of `S` joined to a point within `2 e^{100T}` of `K` by a chain of steps
`< 3 e^{100T}` in `S`; by (empty) and the mass `≈ 4πg` of each well, such chains stay within
`e^{110T}/2` of `K` (`dist_lt`). Then the remainder is small near the centers and near `K`, which
gives (diff) with `diffuse_norm_le`; the separation of the centers comes from the price bound of
`Disks.disk`. Finally `exists_pole_ge` gives a well of large pole.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul freeKernel)

/-- A well carries mass at least `g` on its core. -/
theorem IsWell.le_mass {g ν b : ℝ} {Z : Plane → ℝ} {y : Plane} (h : IsWell g ν b Z y) (hg : 0 < g)
    (hν : ν ≤ 1 / 2) : g ≤ ∫ z in ball y (coreRad b g), Z z := by
  have h1 := (abs_le.1 h.mass).1
  rw [mass_core_eq] at h1
  have h2 : 12 * g ≤ 4 * Real.pi * g :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hg.le
  have h3 : ν * (4 * Real.pi * g) ≤ 1 / 2 * (4 * Real.pi * g) :=
    mul_le_mul_of_nonneg_right hν (by positivity)
  linarith

/-- The assembly of Lemma `loc` at a fixed `g`, from the conclusions of (heavy), (rigid),
`Disks.disk`, (empty) and `diffuse_norm_le` at this `g`, for a set `K`. -/
theorem loc_at {g ν b csep δ C₀ c₁ Cd cd : ℝ} {Z : Plane → ℝ} {K : Set Plane}
    (hg : 0 < g) (hg1 : g ≤ 1 / 2) (hZ : Admissible g Z) (hpole1 : pole Z = 1)
    (hν : 0 < ν) (hν8 : ν ≤ 1 / 8) (hνc : ν ≤ c₁ / 4) (hCd : 0 < Cd)
    (hcsep : 0 < csep) (h2csep : 2 * csep ≤ cd) (hCdcsep : Cd * (2 * csep) ^ 2 ≤ 1 / 4)
    (hCdg : Cd * g < 1 / 2) (hgcsep : g ^ 2 ≤ csep)
    (hdisk : ∀ y s, 0 < s → s ≤ cd → price g (core Z y s) ≤ 1 + Cd * (g + s ^ 2))
    (hheavy : ∀ᵐ x, Real.exp (-2 / g) ≤ Z x → infDist x K ≤ Real.exp (120 * Scales.T g) / 2 →
      (∃ y, dist x y ≤ C₀ * g ∧ 1 - δ ≤ ∫ z, freeKernel 1 (y - z) * core Z y (g ^ 2) z) ∧
      c₁ ≤ price g (core Z x (coreRad b g / 8)))
    (hrig : ∀ (X : Plane → ℝ) (y : Plane), IsPot g X → Function.support X ⊆ ball y (g ^ 2) →
      1 - δ ≤ ∫ z, freeKernel 1 (y - z) * X z → price g X ≤ 1 + δ → IsWell g ν b X y)
    (hg2 : g ^ 2 ≤ cd) (hδ : Cd * (g + (g ^ 2) ^ 2) ≤ δ)
    (hempty : ∀ (x : Plane) (t : ℝ), 0 < t → t ≤ Rstar g → Disjoint (ball x (4 * t)) K →
      ∫ z in ball x t, Z z ≤ Real.log (1 / g) ^ 10 * g)
    (hdn : ∀ R : Plane → ℝ, IsPot g R → (∀ z, R z ≤ Z z) →
      (∀ᵐ z, infDist z K ≤ Real.exp (100 * Scales.T g) → R z ≤ Real.exp (-2 / g)) →
      ‖bsMul R (Real.exp (-30 * Scales.T g))‖ ≤ 1 - Real.sqrt g)
    (hd : coreRad b g ≤ g ^ 2) (hin : 8 * innerRad g ≤ coreRad b g)
    (hR : Real.exp (110 * Scales.T g) ≤ Rstar g)
    (hL : Real.log (1 / g) ^ 10 + 3 ≤ Real.exp (10 * Scales.T g) / 150)
    (hσ : C₀ * g + 2 * g ^ 2 + coreRad b g / 8 ≤ cd)
    (hσ' : Cd * (g + (C₀ * g + 2 * g ^ 2 + coreRad b g / 8) ^ 2) < c₁ / 2)
    (hdν : Cd * (g + coreRad b g ^ 2) ≤ ν) (hdcd : coreRad b g ≤ cd) :
    ∃ (m : ℕ) (x : Fin m → Plane), LocalCores g ν b csep Z m x := by
  classical
  have hZp : IsPot g Z := hZ.isPot
  set d := coreRad b g with hd_def
  set ri := innerRad g with hri_def
  set T := Scales.T g with hT_def
  set E := Real.exp (100 * T) with hE_def
  set F := Real.exp (10 * T) with hF_def
  have hd0 : 0 < d := coreRad_pos b g
  have hri0 : 0 < ri := Real.exp_pos _
  have hrid : ri ≤ d / 8 := by linarith
  have hg2pos : 0 < g ^ 2 := by positivity
  have hg21 : g ^ 2 < 1 := pow_lt_one₀ hg.le (by linarith) two_ne_zero
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith [T_ge_one hg (by linarith)])
  have hL0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)
  have hF : 450 ≤ F := by
    have := pow_nonneg hL0 10
    linarith
  have hE0 : 0 < E := by linarith
  have hEF : 450 * E ≤ E * F := by
    have := mul_le_mul_of_nonneg_left hF hE0.le
    linarith
  have hEFpos : 0 < E * F := by linarith
  have hEFF : 450 * (E * F) ≤ E * F * F := by
    have := mul_le_mul_of_nonneg_left hF hEFpos.le
    linarith
  have e110 : Real.exp (110 * T) = E * F := by rw [hE_def, hF_def, ← Real.exp_add]; ring_nf
  have e120 : Real.exp (120 * T) = E * F * F := by
    rw [hE_def, hF_def, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e110] at hR
  rw [e120] at hheavy
  /- The wells and a maximal separated family `S` of wells. -/
  set W : Set Plane := {y | IsWell g ν b Z y} with hW_def
  have hsepS : ∀ S : Finset Plane, (S : Set Plane) ⊆ W →
      (S : Set Plane).Pairwise (fun a b => 2 * g ^ 2 ≤ dist a b) → S.card ≤ ⌊2 * price g Z⌋₊ := by
    intro S hSW hS
    have hdisj : (S : Set Plane).Pairwise fun a b => Disjoint (ball a ri) (ball b ri) :=
      fun a ha b hb hab => ball_disjoint_ball (by linarith [hS ha hb hab])
    have h2 : ∀ s ∈ S, (1 / 2 : ℝ) ≤ price g (core Z s ri) := fun s hs => by
      linarith [(hSW hs : IsWell g ν b Z s).price_inner]
    have h3 : (S.card : ℝ) * (1 / 2) ≤ price g Z := by
      calc (S.card : ℝ) * (1 / 2) = ∑ _s ∈ S, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ S, price g (core Z s ri) := Finset.sum_le_sum h2
        _ ≤ price g Z := sum_price_core_le hg hZp S hdisj
    exact Nat.le_floor (by linarith)
  obtain ⟨S, hSW, hSsep, hSmax⟩ := exists_maximal_separated (by positivity) hsepS
  have hSdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * d ≤ dist a b := fun a ha b hb hab => by
    linarith [hSsep ha hb hab]
  /- Every point of large potential not too far from `K` lies within `d` of `S`. -/
  have exists_near : ∀ᵐ z, Real.exp (-2 / g) < Z z → infDist z K ≤ E * F * F / 2 →
      ∃ s ∈ S, dist z s < d := by
    filter_upwards [hheavy] with z hz hZz hzK
    obtain ⟨⟨y', hy'z, hy'int⟩, hpr⟩ := hz hZz.le hzK
    have hwell : IsWell g ν b (core Z y' (g ^ 2)) y' := by
      refine hrig _ y' (isPot_core hZp y' _) (support_indicator_subset) hy'int ?_
      exact (hdisk y' (g ^ 2) (by positivity) hg2).trans (by linarith)
    have hy'W : y' ∈ W := hwell.of_core (by linarith) hd
    obtain ⟨s, hsS, hy's⟩ := hSmax y' hy'W
    refine ⟨s, hsS, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hzs : dist z s < C₀ * g + 2 * g ^ 2 := (dist_triangle z y' s).trans_lt (by linarith)
    have hdisj : Disjoint (ball z (d / 8)) (ball s ri) := by
      refine Set.disjoint_left.2 fun w hw1 hw2 => ?_
      rw [mem_ball] at hw1 hw2
      linarith [dist_triangle_left z s w]
    set σ := C₀ * g + 2 * g ^ 2 + d / 8 with hσ_def
    have h1 : ball z (d / 8) ⊆ ball s σ := fun w hw => by
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w z s]
    have hzs0 := dist_nonneg (x := z) (y := s)
    have h2 : ball s ri ⊆ ball s σ := ball_subset_ball (by linarith)
    have hadd := price_add_price_le_core hg hZp hdisj h1 h2
    have hup := hdisk s σ (by linarith) hσ
    have hin' : 1 - ν ≤ price g (core Z s ri) := (hSW hsS : IsWell g ν b Z s).price_inner
    linarith
  /- Joins and the retained centers. -/
  set D := 3 * E with hD_def
  have hD0 : 0 < D := by linarith
  let G : SimpleGraph Plane := SimpleGraph.fromRel fun a b => a ∈ S ∧ b ∈ S ∧ dist a b < D
  have hG : ∀ a b, G.Adj a b → b ∈ S ∧ dist a b < D := by
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · exact ⟨h.1, by rw [dist_comm]; exact h.2.2⟩
  set Rt : Finset Plane := S.filter fun s => ∃ s₀ ∈ S, infDist s₀ K ≤ 2 * E ∧ G.Reachable s₀ s
    with hRt_def
  have hRtS : ∀ s ∈ Rt, s ∈ S := fun s hs => (Finset.mem_filter.1 hs).1
  have hroot : ∀ s ∈ S, infDist s K ≤ 2 * E → s ∈ Rt := fun s hs h =>
    Finset.mem_filter.2 ⟨hs, s, hs, h, SimpleGraph.Reachable.refl s⟩
  have hjoin : ∀ s ∈ Rt, ∀ s' ∈ S, dist s s' < D → s' ∈ Rt := by
    intro s hs s' hs' hss'
    obtain ⟨hsS, s₀, hs₀, hs₀K, hr⟩ := Finset.mem_filter.1 hs
    refine Finset.mem_filter.2 ⟨hs', s₀, hs₀, hs₀K, ?_⟩
    by_cases heq : s = s'
    · exact heq ▸ hr
    · exact hr.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨heq, Or.inl ⟨hsS, hs', hss'⟩⟩))
  /- Retained centers stay within `e^{110T}/2` of `K`. -/
  have dist_lt : ∀ s ∈ Rt, infDist s K < E * F / 2 := by
    intro s hs
    by_contra hcon
    push_neg at hcon
    obtain ⟨-, s₀, hs₀S, hs₀K, hreach⟩ := Finset.mem_filter.1 hs
    obtain ⟨a, c, hac, ha, hc, hra⟩ := reachable_exists_adj_cross (P := {y | infDist y K < E * F / 5})
      hreach (show infDist s₀ K < E * F / 5 by linarith) (show ¬infDist s K < E * F / 5 by
        push_neg; linarith)
    obtain ⟨hcS, hacD⟩ := hG a c hac
    have hc_low : E * F / 5 ≤ infDist c K := not_lt.1 hc
    have hc_up : infDist c K < E * F / 5 + D := by
      have := infDist_le_infDist_add_dist (x := c) (y := a) (s := K)
      rw [dist_comm] at this
      have ha' : infDist a K < E * F / 5 := ha
      linarith
    have hrc : G.Reachable c s := (hra.trans hac.reachable).symm.trans hreach
    set t := E * F / 50 with ht_def
    have ht0 : 0 < t := by linarith
    have hcs : t ≤ dist c s := by
      have := infDist_le_infDist_add_dist (x := s) (y := c) (s := K)
      rw [dist_comm] at this
      linarith
    have htD : t / D = F / 150 := by
      rw [ht_def, hD_def]
      field_simp
      ring
    set Kn := ⌊t / D - 1⌋₊ with hKn_def
    have hKn1 : (Kn : ℝ) ≤ t / D - 1 := Nat.floor_le (by rw [htD]; linarith)
    have hKn2 : t / D - 2 < Kn := by
      have := Nat.lt_floor_add_one (t / D - 1)
      linarith
    have hKD : (Kn : ℝ) * D ≤ dist c s := by
      have : (Kn : ℝ) * D ≤ (t / D - 1) * D := mul_le_mul_of_nonneg_right hKn1 hD0.le
      have e : (t / D - 1) * D = t - D := by field_simp
      linarith
    have hcard := card_le_of_chain hD0 hG hrc hKD
    set Sc := S.filter fun b => dist c b < (Kn + 1) * D with hSc_def
    have hdisjd : (Sc : Set Plane).Pairwise fun a b => Disjoint (ball a d) (ball b d) := by
      intro a ha b hb hab
      have hab' := hSdisj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
      exact ball_disjoint_ball (by linarith)
    have hKD1 : ((Kn : ℝ) + 1) * D ≤ t := by
      have : ((Kn : ℝ) + 1) * D ≤ (t / D) * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
      rwa [div_mul_cancel₀ t hD0.ne'] at this
    have hdt : d ≤ t := by linarith
    have hsub : ∀ s ∈ Sc, ball s d ⊆ ball c (2 * t) := by
      intro s hs w hw
      have hs' := (Finset.mem_filter.1 hs).2
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w s c, dist_comm c s]
    have hsum := sum_setIntegral_ball_le hg hZp Sc hdisjd hsub
    have hmass : ∀ s ∈ Sc, g ≤ ∫ z in ball s d, Z z := fun s hs =>
      (hSW (Finset.mem_filter.1 hs).1 : IsWell g ν b Z s).le_mass hg (by linarith)
    have hEmp := hempty c (2 * t) (by linarith) (by linarith) (by
      refine Set.disjoint_left.2 fun w hw hwK => ?_
      have h1 := infDist_le_dist_of_mem (x := c) hwK
      rw [mem_ball, dist_comm] at hw
      linarith)
    have hlow : (Sc.card : ℝ) * g ≤ ∑ s ∈ Sc, ∫ z in ball s d, Z z := by
      calc (Sc.card : ℝ) * g = ∑ _s ∈ Sc, g := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hmass
    have hKc : (Kn : ℝ) ≤ Sc.card := by exact_mod_cast hcard
    have hKg : (Kn : ℝ) * g ≤ Sc.card * g := mul_le_mul_of_nonneg_right hKc hg.le
    have : (Kn : ℝ) * g ≤ Real.log (1 / g) ^ 10 * g := by linarith
    have : (Kn : ℝ) ≤ Real.log (1 / g) ^ 10 := le_of_mul_le_mul_right this hg
    rw [htD] at hKn2
    linarith
  /- The centers. -/
  set m := Rt.card
  let x : Fin m → Plane := fun i => (Rt.equivFin.symm i : Plane)
  have hxRt : ∀ i, x i ∈ Rt := fun i => (Rt.equivFin.symm i).2
  have hxS : ∀ i, x i ∈ S := fun i => hRtS _ (hxRt i)
  have hxW : ∀ i, IsWell g ν b Z (x i) := fun i => hSW (hxS i)
  have hxinj : Function.Injective x := fun i j hij =>
    Rt.equivFin.symm.injective (Subtype.ext hij)
  have hxsurj : ∀ s ∈ Rt, ∃ i, x i = s := fun s hs =>
    ⟨Rt.equivFin ⟨s, hs⟩, by simp [x]⟩
  have hdisjx : ∀ i j, i ≠ j → 2 * d ≤ dist (x i) (x j) := fun i j hij =>
    hSdisj _ (hxS i) _ (hxS j) (hxinj.ne hij)
  have hmass_pos : ∀ i, 0 < mass (core Z (x i) d) := fun i => by
    rw [mass_core_eq]
    linarith [(hxW i).le_mass hg (by linarith)]
  have hRzero : ∀ z, ∀ s ∈ Rt, dist z s < d → diffuse Z x d z = 0 := by
    intro z s hs hzs
    obtain ⟨i, rfl⟩ := hxsurj s hs
    exact diffuse_eq_zero_of_mem hdisjx (mem_ball.2 hzs)
  have hexp0 : 0 < Real.exp (-2 / g) := Real.exp_pos _
  refine ⟨m, x, ?_⟩
  exact
    { sep := by
        intro i j hij
        by_contra hcon
        push_neg at hcon
        have hsij := hSsep (hxS i) (hxS j) (hxinj.ne hij)
        have hdisj : Disjoint (ball (x i) ri) (ball (x j) ri) := ball_disjoint_ball (by linarith)
        have h1 : ball (x i) ri ⊆ ball (x i) (2 * csep) := ball_subset_ball (by linarith)
        have h2 : ball (x j) ri ⊆ ball (x i) (2 * csep) := fun w hw => by
          rw [mem_ball] at hw ⊢
          linarith [dist_triangle w (x j) (x i), dist_comm (x i) (x j)]
        have hadd := price_add_price_le_core hg hZp hdisj h1 h2
        have hup := hdisk (x i) (2 * csep) (by positivity) h2csep
        linarith [(hxW i).price_inner, (hxW j).price_inner]
      pole_pos := fun i => (hxW i).pole_pos
      pole_le_one := fun i =>
        (pole_le_pole hg (admissible_core hZp (x i) d (hmass_pos i)) hZ
          (core_le hZp.nonneg _ _) (hxW i).pole_pos).trans hpole1.le
      log_pole := fun i => (hxW i).log_pole
      price := fun i => by
        refine abs_le.2 ⟨?_, ?_⟩
        · have h1 := (hxW i).price_inner
          have h2 := price_core_mono hg hZp (x i) (show ri ≤ d by linarith)
          linarith
        · have := hdisk (x i) d hd0 hdcd
          linarith
      mass := fun i => (hxW i).mass
      neutral := fun i => (hxW i).neutral
      diffuse_small := by
        intro i
        filter_upwards [exists_near] with z hz hzi
        by_contra hcon
        push_neg at hcon
        have hZz : Real.exp (-2 / g) < Z z := hcon.trans_le (diffuse_le hZp.nonneg x d z)
        have hzK : infDist z K ≤ E * F * F / 2 := by
          have h1 := infDist_le_infDist_add_dist (x := z) (y := x i) (s := K)
          have h2 := dist_lt _ (hxRt i)
          linarith
        obtain ⟨s, hsS, hzs⟩ := hz hZz hzK
        have hsRt : s ∈ Rt := hjoin _ (hxRt i) s hsS (by
          have := dist_triangle (x i) z s
          rw [dist_comm (x i) z] at this
          linarith)
        rw [hRzero z s hsRt hzs] at hcon
        linarith
      diffuse_norm := by
        refine hdn _ (isPot_diffuse hZp hdisjx) (diffuse_le hZp.nonneg x d) ?_
        filter_upwards [exists_near] with z hz hzK
        by_contra hcon
        push_neg at hcon
        have hZz : Real.exp (-2 / g) < Z z := hcon.trans_le (diffuse_le hZp.nonneg x d z)
        obtain ⟨s, hsS, hzs⟩ := hz hZz (by linarith)
        have hsRt : s ∈ Rt := hroot s hsS (by
          have := infDist_le_infDist_add_dist (x := s) (y := z) (s := K)
          rw [dist_comm] at this
          linarith)
        rw [hRzero z s hsRt hzs] at hcon
        linarith }

/-- **Lemma `loc`** (paper, lines 309–321): wells with (core), (diff) and neutral norms `o(1)`
(`LocalCores`, tolerance `ν`), and a well of pole at least `cmax`. -/
theorem loc : ∃ b csep cmax : ℝ, 0 < b ∧ 0 < csep ∧ 0 < cmax ∧ ∀ ν : ℝ, 0 < ν →
    ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∃ (m : ℕ) (x : Fin m → Plane), LocalCores g ν b csep Z m x ∧
          ∃ i, cmax ≤ pole (core Z (x i) (coreRad b g)) := by
  obtain ⟨C₀, b₀, c₁, hC₀, hb₀, hc₁, hheavy⟩ := heavy
  obtain ⟨b₁, hb₁, hrigid⟩ := rigid
  obtain ⟨Cd, cd, hCd, hcd, hdisk⟩ := disk
  set b := min (min b₀ b₁) (1 / 4) with hb_def
  have hb : 0 < b := lt_min (lt_min hb₀ hb₁) (by norm_num)
  have hbb₀ : b ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hbb₁ : b ≤ b₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hb4 : b ≤ 1 / 4 := min_le_right _ _
  set csep := min (cd / 2) (min (1 / 2) (1 / (8 * Cd))) with hcsep_def
  have hcsep : 0 < csep := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have h2csep : 2 * csep ≤ cd := by linarith [min_le_left (cd / 2) (min (1 / 2) (1 / (8 * Cd)))]
  have hCdcsep : Cd * (2 * csep) ^ 2 ≤ 1 / 4 := by
    have h1 : csep ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : csep ≤ 1 / (8 * Cd) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : Cd * csep ≤ 1 / 8 := by
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have h4 : Cd * csep * csep ≤ 1 / 8 * (1 / 2) :=
      mul_le_mul h3 h1 hcsep.le (by norm_num)
    have e : Cd * (2 * csep) ^ 2 = 4 * (Cd * csep * csep) := by ring
    rw [e]
    linarith
  obtain ⟨cmax, ν₀, hcmax, hν₀, hpoleev⟩ := exists_pole_ge b csep hb hcsep
  refine ⟨b, csep, cmax, hb, hcsep, hcmax, fun ν hν => ?_⟩
  set ν' := min (min ν ν₀) (min (1 / 8) (c₁ / 4)) with hν'_def
  have hν' : 0 < ν' := lt_min (lt_min hν hν₀) (lt_min (by norm_num) (by positivity))
  have hν'ν : ν' ≤ ν := (min_le_left _ _).trans (min_le_left _ _)
  have hν'ν₀ : ν' ≤ ν₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hν'8 : ν' ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hν'c : ν' ≤ c₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hrig⟩ := hrigid b hb hbb₁ ν' hν'
  have ev : ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0, g < η := fun η hη =>
    Filter.mem_of_superset (Ioo_mem_nhdsGT hη) fun g hg => hg.2
  set A := C₀ + 3 with hA_def
  have hA : 0 < A := by positivity
  filter_upwards [hheavy δ hδ b hb hbb₀, hrig, hdisk, empty, diffuse_norm_le, hpoleev,
    exp_neg_div_le_sq hb, eight_innerRad_le hb4, exp_110T_le_Rstar, log_pow_add_le_exp_T,
    self_mem_nhdsWithin, ev (1 / 2) (by norm_num), ev (1 / (4 * Cd)) (by positivity),
    ev (min cd csep) (lt_min hcd hcsep), ev (δ / (2 * Cd)) (by positivity),
    ev (cd / A) (by positivity), ev (c₁ / (4 * Cd * (1 + A ^ 2))) (by positivity),
    ev (ν' / (2 * Cd)) (by positivity)]
    with g hheavy_g hrig_g hdisk_g hempty_g hdn_g hpole_g hd_g hin_g hR_g hL_g hg0 hg12 hgCd
      hgcc hgδ hgA hgc₁ hgν
  intro n Cs lam ε Z hZ hε
  have hg : 0 < g := hg0
  have hg1 : g ≤ 1 := by linarith
  have hgg : g ^ 2 ≤ g := by
    have := mul_le_mul_of_nonneg_left hg1 hg.le
    rw [sq]
    linarith
  have hd : coreRad b g ≤ g ^ 2 := hd_g
  have hd0 : 0 < coreRad b g := coreRad_pos b g
  have hdg : coreRad b g ≤ g := hd.trans hgg
  have hgcd : g < cd := hgcc.trans_le (min_le_left _ _)
  have hgcs : g < csep := hgcc.trans_le (min_le_right _ _)
  have hCdg : Cd * g < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hgCd
    linarith
  have hσ1 : C₀ * g + 2 * g ^ 2 + coreRad b g / 8 ≤ A * g := by
    rw [hA_def]
    linarith
  have hAg : A * g < cd := by
    rw [lt_div_iff₀ hA] at hgA
    linarith
  have hσ2 : Cd * (g + (C₀ * g + 2 * g ^ 2 + coreRad b g / 8) ^ 2) < c₁ / 2 := by
    have h0 : 0 ≤ C₀ * g + 2 * g ^ 2 + coreRad b g / 8 := by positivity
    have h1 : (C₀ * g + 2 * g ^ 2 + coreRad b g / 8) ^ 2 ≤ A ^ 2 * g := by
      have h1a := pow_le_pow_left₀ h0 hσ1 2
      have h1b : A ^ 2 * g ^ 2 ≤ A ^ 2 * g := mul_le_mul_of_nonneg_left hgg (sq_nonneg A)
      rw [mul_pow] at h1a
      linarith
    have h2 : Cd * (1 + A ^ 2) * g < c₁ / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hgc₁
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hCd.le
    linarith
  have hg4 : (g ^ 2) ^ 2 ≤ g := by
    have : (g ^ 2) ^ 2 ≤ g ^ 2 := by
      rw [sq (g ^ 2)]
      exact mul_le_of_le_one_left (sq_nonneg g) (by linarith)
    linarith
  have hδ' : Cd * (g + (g ^ 2) ^ 2) ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at hgδ
    have := mul_le_mul_of_nonneg_left hg4 hCd.le
    linarith
  have hdν : Cd * (g + coreRad b g ^ 2) ≤ ν' := by
    rw [lt_div_iff₀ (by positivity)] at hgν
    have h1 : coreRad b g ^ 2 ≤ (g ^ 2) ^ 2 := pow_le_pow_left₀ hd0.le hd 2
    have := mul_le_mul_of_nonneg_left (h1.trans hg4) hCd.le
    linarith
  obtain ⟨m, x, hLC⟩ := loc_at (K := wellSet g Z) hg (by linarith) hZ.admissible hZ.pole_eq hν'
    hν'8 hν'c hCd hcsep h2csep hCdcsep hCdg (by linarith) (hdisk_g n Cs lam ε Z hZ hε).2.1
    (hheavy_g n Cs lam ε Z hZ hε) (hrig_g) (by linarith) hδ' (hempty_g n Cs lam ε Z hZ hε)
    (hdn_g n Cs lam ε Z hZ hε) hd hin_g hR_g hL_g (by linarith) hσ2 hdν (by linarith)
  obtain ⟨i, hi⟩ := hpole_g n Cs lam ε Z hZ hε ν' hν'ν₀ m x hLC
  exact ⟨m, x, hLC.mono hg.le hν'ν, i, hi⟩

end LTSmallExp.Disks

end
