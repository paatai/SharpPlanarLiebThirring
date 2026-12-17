import LTSmallExp.Selection.Structure
import LTSmallExp.Selection.Asymp

/-!
# The hypotheses of Section 7: measurability, separation, ownership, apertures, boundary

For the configuration `config g β V s` of a good state (paper, lines 2000–2036): `Config.Basic`,
the separation (i) of centres and cores, the ownership properties (ii) of the inner sets, the
bounds (iii) on the apertures, and the domination of `e^{-20} Σ_{L_i<T} t_i^r e^{-2L_i}` by the
boundary cost `bdry g s`.

## Proofs (blueprint, §7)
* `Basic`: the assignment sets are defined by the largest profile with ties broken by `Site.ord`;
  cores and inner sets are finite Boolean combinations of balls; disjointness of cores of one
  generation by the separation `a₀ J/t` against the radius `e^{-β/g}/t`, across generations by
  the exclusion of the faster older disks and `|x_i - x_l| ≥ 2K/t_l` (`Good.site_dist_older`);
  inner sets are disjoint by the fastest-covering-label rule and avoid all cores by definition.
* Separation of centres: within a generation `|x_i - x_j| ≥ a₀ J/min(t_i, t_j) ≥ K/t_j`; across
  generations the newer centre lies off the older marked disk, of radius `2K/t_older`.
* Separation of cores: `C_i` lives in `K_i ⊂ B(x_i, e^{-β/g}/t_i)`; for an older `j` with
  `t_j ≤ g^{-5} t_i` use `|x_i - x_j| ≥ 2K/t_j` and `e^{-β/g} g^{-5} ≤ K`; for an older `j` with
  `t_j > g^{-5} t_i` the disk `B_j` is removed from `K_i`; for a newer `j`,
  `|x_j - x_i| ≥ 2K/t_i ≥ 2K/t_j`.
* Ownership: `D_j ≠ 0` only on `E_j ⊂ B_j`; on `U_i ⊂ B_i` the residual vanishes; the inner
  owner is the fastest covering label; within `e^{-2β/g}/t_i` of `x_i` a point outside `K_i` lies
  in an older disk `B_l` with `t_l > g^{-5} t_i`, whence `t_j ≥ t_l`.
* Apertures: `t_i |x_i - x_j| - 10 ≥ a₀ J - 10 ≥ 10⁻⁵ J`, and `T ≥ 10⁻⁵ J`.
* Boundary: a site with `L_i < T` has an unselected candidate `j*` of its generation with
  `t_i |x_i - x_{j*}| = L_i + 10 < T'`, an arrow `i → j*` of the cut, whose boundary term is
  `e^{-20} t_i^r e^{-2L_i}`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)
open Comparison (profile)

variable {b ν₆ β ν c₀ C M : ℝ}

/-! ### Preliminaries -/

section Prelim

variable {g : ℝ} {V : Plane → ℝ} {s : List Gen}

theorem Good.site_t_pos (hs : Good g ν₆ b c₀ C M V s) (i : Site s) : 0 < i.t :=
  (hs.genOK i.1).t_pos i.2.1

/-- Two distinct sites of one generation are two distinct selected candidates of it. -/
theorem Site.exists_of_gen_eq {i j : Site s} (h : i.gen = j.gen) (hij : i ≠ j) :
    ∃ (k : Fin s.length) (a b : Fin (s.get k).m), a ≠ b ∧
      i.x = (s.get k).x a ∧ i.t = (s.get k).t a ∧ j.x = (s.get k).x b ∧ j.t = (s.get k).t b := by
  obtain ⟨k, a, ha⟩ := i
  obtain ⟨k', b', hb⟩ := j
  have hk : k = k' := Fin.ext h
  subst hk
  refine ⟨k, a, b', fun hab => hij ?_, rfl, rfl, rfl, rfl⟩
  subst hab
  rfl

/-- The scale facts used below. -/
theorem eventually_geom (hβ : 0 < β) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ g < 1 ∧ 10000 * Scales.K g ≤ Scales.J g ∧ 60000 ≤ Scales.J g ∧
      g ^ (-5 : ℝ) * Real.exp (-β / g) ≤ 1 ∧ 3 ≤ Scales.T₀ g := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_mul_rpow_neg_le (a := 39 / 1000) (a' := 50 / 1000) (C := 10000) (by norm_num),
    Scales.tendsto_J.eventually_ge_atTop 60000,
    eventually_exp_neg_le (a := 1) (c := β) (C := 1) (N := 5) one_pos hβ one_pos,
    Scales.tendsto_T₀.eventually_ge_atTop 3] with g (hg : 0 < g) hg1 hKJ hJ hexp hT
  refine ⟨hg, hg1.2, hKJ, hJ, ?_, hT⟩
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← neg_div, one_mul] at hexp
  calc g ^ (-5 : ℝ) * Real.exp (-β / g) ≤ g ^ (-5 : ℝ) * g ^ (5 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hg.le _)
    _ = 1 := by rw [← Real.rpow_add hg]; norm_num

theorem aperture_le (g : ℝ) (s : List Gen) (i : Site s) : aperture g s i ≤ Scales.T₀ g := by
  unfold aperture
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem mem_core {g β : ℝ} {s : List Gen} {i : Site s} {y : Plane} (hy : y ∈ core g β s i) :
    dist y i.x < Real.exp (-β / g) / i.t ∧ y ∈ i.disk g ∧
      ∀ l : Site s, l.gen < i.gen → g ^ (-5 : ℝ) * i.t < l.t → y ∉ l.disk g := by
  refine ⟨mem_ball.1 hy.1.1, hy.1.2, fun l hl hlt hyl => hy.2 ?_⟩
  exact Set.mem_iUnion₂.2 ⟨l, ⟨hl, hlt⟩, hyl⟩

theorem mem_disk {g : ℝ} {s : List Gen} {i : Site s} {y : Plane} :
    y ∈ i.disk g ↔ dist y i.x < 2 * Scales.K g / i.t := mem_ball

end Prelim

-- The field lemmas share one signature; not every field uses every hypothesis.
set_option linter.unusedVariables false

/-! ### Measurability, assignment and disjointness -/

theorem hyp_basic (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      (config g β V s).Basic g := by
  filter_upwards [eventually_geom hβ] with g hgeo V s hV hVb hVc hs
  obtain ⟨hg, hg1, hKJ, hJ, hexp, -⟩ := hgeo
  have hK : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hexp1 : Real.exp (-β / g) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ.le) hg.le)
  have hg5 : 1 ≤ g ^ (-5 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.le
    (by norm_num)
  -- cores of an older and a newer site are disjoint
  have hcore_older : ∀ l i : Site s, l.gen < i.gen → Disjoint (core g β s l) (core g β s i) := by
    intro l i hl
    refine Set.disjoint_left.2 fun y hyl hyi => ?_
    obtain ⟨hdl, hdiskl, -⟩ := mem_core hyl
    obtain ⟨hdi, -, hfast⟩ := mem_core hyi
    have htl := hs.site_t_pos l
    have hti := hs.site_t_pos i
    by_cases hlt : g ^ (-5 : ℝ) * i.t < l.t
    · exact hfast l hl hlt hdiskl
    · push Not at hlt
      have hsep := hs.site_dist_older i l hl
      have h1 : l.t * dist y i.x < 1 := by
        calc l.t * dist y i.x ≤ g ^ (-5 : ℝ) * i.t * dist y i.x :=
              mul_le_mul_of_nonneg_right hlt dist_nonneg
          _ = g ^ (-5 : ℝ) * (i.t * dist y i.x) := by ring
          _ < g ^ (-5 : ℝ) * Real.exp (-β / g) := by
              refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hg _)
              rwa [lt_div_iff₀ hti, mul_comm] at hdi
          _ ≤ 1 := hexp
      have h2 : l.t * dist y l.x < 1 := by
        rw [lt_div_iff₀ htl, mul_comm] at hdl
        linarith
      have h3 : 2 * Scales.K g ≤ dist i.x l.x * l.t := (div_le_iff₀ htl).1 hsep
      have h4 := mul_le_mul_of_nonneg_left (dist_triangle_left i.x l.x y) htl.le
      linarith
  refine
    { V_meas := hV.measurable
      V_nonneg := hV.nonneg
      V_bdd := hVb
      V_compact := hVc
      t_pos := hs.site_t_pos
      assign_meas := fun i => ?_
      assign_disj := fun i j hij => ?_
      assign_max := fun i y hy j => ?_
      assign_cover := fun y hy => ?_
      core_meas := fun i => ?_
      inner_meas := fun i => ?_
      core_disj := fun i j hij => ?_
      inner_disj := fun i j hij => ?_
      core_inner_disj := fun i j => ?_ }
  · have : assign g s i = ⋂ j : Site s,
        ({y | profile g j.t j.x y < profile g i.t i.x y} ∪
          ({y | profile g j.t j.x y = profile g i.t i.x y} ∩ {_y | i.ord ≤ j.ord})) := by
      ext y
      simp [assign]
    show MeasurableSet (assign g s i)
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_lt (measurable_profile _ _ _) (measurable_profile _ _ _)).union
        ((measurableSet_eq_fun (measurable_profile _ _ _) (measurable_profile _ _ _)).inter
          (MeasurableSet.const _))
  · refine Set.disjoint_left.2 fun y hyi hyj => hij (Site.ord_injective ?_)
    rcases hyi j with h1 | h1 <;> rcases hyj i with h2 | h2
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h2.1 h1.ne'
    · exact absurd h1.1 h2.ne'
    · exact le_antisymm h1.2 h2.2
  · rcases hy j with h | h
    · exact h.le
    · exact h.1.le
  · classical
    by_cases hne : Nonempty (Site s)
    · obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
        (fun j : Site s => profile g j.t j.x y) Finset.univ_nonempty
      set S := Finset.univ.filter fun j : Site s => profile g j.t j.x y = profile g m.t m.x y
      obtain ⟨i, hiS, hi⟩ := S.exists_min_image Site.ord ⟨m, by simp [S]⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hi
      refine ⟨i, fun j => ?_⟩
      have hj : profile g j.t j.x y ≤ profile g i.t i.x y :=
        (hm j (Finset.mem_univ _)).trans_eq hiS.symm
      rcases hj.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hi j (h.trans hiS)⟩
    · exfalso
      have : IsEmpty (Site s) := not_nonempty_iff.1 hne
      have hH : (config g β V s).Hmax g y = 0 := Real.iSup_of_isEmpty _
      have hW : (config g β V s).W g y = V y := by
        show max (V y - (config g β V s).Hmax g y) 0 = V y
        rw [hH, sub_zero]
        exact max_eq_left (hV.nonneg y)
      exact absurd hy (by rw [hW]; exact lt_irrefl _)
  · exact (measurableSet_ball.inter measurableSet_ball).diff
      (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_ball)
  · have hcm : ∀ l, MeasurableSet (core g β s l) := fun l =>
      (measurableSet_ball.inter measurableSet_ball).diff
        (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_ball)
    have : inner g β s i = i.disk g ∩ ((⋂ l, (core g β s l)ᶜ) ∩
        ⋂ l : Site s, ((l.disk g)ᶜ ∪ {_y | l.t < i.t ∨ (l.t = i.t ∧ i.ord ≤ l.ord)})) := by
      ext y
      simp only [inner, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_union, imp_iff_not_or]
    show MeasurableSet (inner g β s i)
    rw [this]
    exact measurableSet_ball.inter ((MeasurableSet.iInter fun l => (hcm l).compl).inter
      (MeasurableSet.iInter fun l => measurableSet_ball.compl.union (MeasurableSet.const _)))
  · rcases lt_trichotomy i.gen j.gen with hlt | heq | hgt
    · exact hcore_older i j hlt
    · obtain ⟨k, a, a', haa, hxi, hti, hxj, htj⟩ := Site.exists_of_gen_eq heq hij
      refine Set.disjoint_left.2 fun y hyi hyj => ?_
      obtain ⟨hdi, -, -⟩ := mem_core hyi
      obtain ⟨hdj, -, -⟩ := mem_core hyj
      have hsep := (hs.genOK k).sep a a' haa
      unfold slowDist a₀ at hsep
      have hta := (hs.genOK k).t_pos a
      have hta' := (hs.genOK k).t_pos a'
      rw [hxi, hti] at hdi
      rw [hxj, htj] at hdj
      rw [lt_div_iff₀ hta, mul_comm] at hdi
      rw [lt_div_iff₀ hta', mul_comm] at hdj
      have hm1 : min ((s.get k).t a) ((s.get k).t a') * dist y ((s.get k).x a) ≤
          (s.get k).t a * dist y ((s.get k).x a) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
      have hm2 : min ((s.get k).t a) ((s.get k).t a') * dist y ((s.get k).x a') ≤
          (s.get k).t a' * dist y ((s.get k).x a') :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      have htri : dist ((s.get k).x a) ((s.get k).x a') ≤
          dist y ((s.get k).x a) + dist y ((s.get k).x a') := dist_triangle_left _ _ _
      have hmin : 0 < min ((s.get k).t a) ((s.get k).t a') := lt_min hta hta'
      have := mul_le_mul_of_nonneg_left htri hmin.le
      linarith
    · exact (hcore_older j i hgt).symm
  · refine Set.disjoint_left.2 fun y hyi hyj => hij (Site.ord_injective ?_)
    rcases hyi.2.2 j hyj.1 with h1 | h1 <;> rcases hyj.2.2 i hyi.1 with h2 | h2
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h2.1 h1.ne'
    · exact absurd h1.1 h2.ne'
    · exact le_antisymm h1.2 h2.2
  · exact Set.disjoint_left.2 fun y hyi hyj => hyj.2.1 i hyi

/-! ### Separation (i) -/

theorem hyp_sep_center (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i j, i ≠ j → (config g β V s).t i ≤ (config g β V s).t j →
        Scales.K g / (config g β V s).t j ≤ dist ((config g β V s).x i) ((config g β V s).x j) := by
  filter_upwards [eventually_geom hβ] with g hgeo V s _ _ _ hs i j hij htij
  obtain ⟨hg, hg1, hKJ, -, -, -⟩ := hgeo
  have hK : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hti := hs.site_t_pos i
  have htj := hs.site_t_pos j
  show Scales.K g / j.t ≤ dist i.x j.x
  rcases lt_trichotomy i.gen j.gen with hlt | heq | hgt
  · have h := hs.site_dist_older j i hlt
    rw [dist_comm] at h
    calc Scales.K g / j.t ≤ Scales.K g / i.t := div_le_div_of_nonneg_left (by linarith) hti htij
      _ ≤ 2 * Scales.K g / i.t := div_le_div_of_nonneg_right (by linarith) hti.le
      _ ≤ dist i.x j.x := h
  · obtain ⟨k, a, a', haa, hxi, hti', hxj, htj'⟩ := Site.exists_of_gen_eq heq hij
    have hsep := (hs.genOK k).sep a a' haa
    unfold slowDist a₀ at hsep
    rw [hxi, hxj, htj', div_le_iff₀ ((hs.genOK k).t_pos a')]
    have : min ((s.get k).t a) ((s.get k).t a') * dist ((s.get k).x a) ((s.get k).x a') ≤
        (s.get k).t a' * dist ((s.get k).x a) ((s.get k).x a') :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    linarith
  · have h := hs.site_dist_older i j hgt
    calc Scales.K g / j.t ≤ 2 * Scales.K g / j.t := div_le_div_of_nonneg_right (by linarith) htj.le
      _ ≤ dist i.x j.x := h

theorem hyp_sep_core (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i j, i ≠ j → (config g β V s).t i ≤ (config g β V s).t j →
        ∀ y, (config g β V s).C g i y ≠ 0 →
          Scales.K g / (config g β V s).t j ≤ dist y ((config g β V s).x j) := by
  filter_upwards [eventually_geom hβ] with g hgeo V s _ _ _ hs i j hij htij
    y hy
  obtain ⟨hg, hg1, hKJ, -, hexp, -⟩ := hgeo
  have hK : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hti := hs.site_t_pos i
  have htj := hs.site_t_pos j
  have hexp1 : Real.exp (-β / g) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ.le) hg.le)
  have hyc : y ∈ core g β s i := Set.mem_of_indicator_ne_zero hy
  obtain ⟨hdi, -, hfast⟩ := mem_core hyc
  rw [lt_div_iff₀ hti, mul_comm] at hdi
  show Scales.K g / j.t ≤ dist y j.x
  rw [div_le_iff₀ htj, mul_comm]
  rcases lt_trichotomy i.gen j.gen with hlt | heq | hgt
  · -- `j` newer: `|x_j - x_i| ≥ 2K/t_i`
    have h : 2 * Scales.K g ≤ dist j.x i.x * i.t := (div_le_iff₀ hti).1 (hs.site_dist_older j i hlt)
    have htri := mul_le_mul_of_nonneg_left (dist_triangle_left j.x i.x y) hti.le
    have h1 : i.t * dist y j.x ≤ j.t * dist y j.x := mul_le_mul_of_nonneg_right htij dist_nonneg
    linarith
  · obtain ⟨k, a, a', haa, hxi, hti', hxj, htj'⟩ := Site.exists_of_gen_eq heq hij
    have hsep := (hs.genOK k).sep a a' haa
    unfold slowDist a₀ at hsep
    have hm : min ((s.get k).t a) ((s.get k).t a') * dist ((s.get k).x a) ((s.get k).x a') ≤
        (s.get k).t a * dist ((s.get k).x a) ((s.get k).x a') :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
    rw [← hxi, ← hxj, ← hti'] at hm hsep
    have htri := mul_le_mul_of_nonneg_left (dist_triangle_left i.x j.x y) hti.le
    have h1 : i.t * dist y j.x ≤ j.t * dist y j.x := mul_le_mul_of_nonneg_right htij dist_nonneg
    linarith
  · -- `j` older
    by_cases hlt : g ^ (-5 : ℝ) * i.t < j.t
    · have hyj : y ∉ j.disk g := hfast j hgt hlt
      rw [mem_disk, not_lt, div_le_iff₀ htj] at hyj
      linarith
    · push Not at hlt
      have h : 2 * Scales.K g ≤ dist i.x j.x * j.t := (div_le_iff₀ htj).1 (hs.site_dist_older i j hgt)
      have htri := mul_le_mul_of_nonneg_left (dist_triangle_left i.x j.x y) htj.le
      have h1 : j.t * dist y i.x ≤ g ^ (-5 : ℝ) * (i.t * dist y i.x) := by
        calc j.t * dist y i.x ≤ g ^ (-5 : ℝ) * i.t * dist y i.x :=
              mul_le_mul_of_nonneg_right hlt dist_nonneg
          _ = g ^ (-5 : ℝ) * (i.t * dist y i.x) := by ring
      have h2 : g ^ (-5 : ℝ) * (i.t * dist y i.x) ≤ g ^ (-5 : ℝ) * Real.exp (-β / g) :=
        mul_le_mul_of_nonneg_left hdi.le (Real.rpow_nonneg hg.le _)
      linarith

/-! ### Ownership (ii) -/

theorem hyp_inner_support (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ j y, (config g β V s).D g j y ≠ 0 →
        dist y ((config g β V s).x j) < 2 * Scales.K g / (config g β V s).t j :=
  Eventually.of_forall fun g V s _ _ _ _ j y hy =>
    mem_disk.1 (Set.mem_of_indicator_ne_zero hy : y ∈ inner g β s j).1

theorem hyp_R_zero (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, ∀ y ∈ (config g β V s).U g i, (config g β V s).R g y = 0 := by
  filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g) V s _ _ _ hs i y hy
  rw [config_R]
  have hK : 0 < Scales.K g := Real.rpow_pos_of_pos hg _
  exact resid_eq_zero (i := i) (ball_subset_ball
    (div_le_div_of_nonneg_right (by linarith) (hs.site_t_pos i).le) hy)

theorem hyp_inner_owner (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, ∀ y ∈ (config g β V s).U g i, ∀ j, (config g β V s).D g j y ≠ 0 →
        (config g β V s).t i ≤ (config g β V s).t j := by
  filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g) V s _ _ _ hs i y hy j hD
  have hK : 0 < Scales.K g := Real.rpow_pos_of_pos hg _
  have hmem : y ∈ inner g β s j := Set.mem_of_indicator_ne_zero hD
  have hyi : y ∈ i.disk g := ball_subset_ball
    (div_le_div_of_nonneg_right (by linarith) (hs.site_t_pos i).le) hy
  rcases hmem.2.2 i hyi with h | h
  · exact h.le
  · exact h.1.le

theorem hyp_inner_center (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i j y, dist y ((config g β V s).x i) < Real.exp (-(2 * β) / g) / (config g β V s).t i →
        (config g β V s).D g j y ≠ 0 → g ^ (-5 : ℝ) * (config g β V s).t i < (config g β V s).t j := by
  filter_upwards [eventually_geom hβ] with g hgeo V s _ _ _ hs i j y hy hD
  obtain ⟨hg, hg1, -, -, -, -⟩ := hgeo
  have hK : 1 < Scales.K g := Scales.one_lt_K hg hg1
  have hti := hs.site_t_pos i
  have hmem : y ∈ inner g β s j := Set.mem_of_indicator_ne_zero hD
  have h2β : Real.exp (-(2 * β) / g) ≤ Real.exp (-β / g) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hg.le)
  have h2β1 : Real.exp (-(2 * β) / g) ≤ 2 * Scales.K g :=
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)).trans
      (by linarith)
  have hball : y ∈ ball i.x (Real.exp (-β / g) / i.t) :=
    mem_ball.2 (lt_of_lt_of_le hy (div_le_div_of_nonneg_right h2β hti.le))
  have hdisk : y ∈ i.disk g :=
    mem_ball.2 (lt_of_lt_of_le hy (div_le_div_of_nonneg_right h2β1 hti.le))
  have hU : y ∈ ⋃ (l : Site s) (_ : l.gen < i.gen ∧ g ^ (-5 : ℝ) * i.t < l.t), l.disk g := by
    by_contra hno
    exact hmem.2.1 i ⟨⟨hball, hdisk⟩, hno⟩
  obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.1 hU
  rcases hmem.2.2 l hyl with h | h
  · exact hl.2.trans h
  · exact hl.2.trans_le h.1.le

/-! ### Apertures (iii) -/

theorem hyp_aper_ge (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, 1 / 100000 * Scales.J g ≤ (config g β V s).aper i := by
  filter_upwards [eventually_geom hβ] with g hgeo V s _ _ _ hs i
  obtain ⟨hg, hg1, -, hJ, -, -⟩ := hgeo
  have hJT : Scales.J g < Scales.T₀ g :=
    ((Scales.J_lt_A hg hg1).trans (Scales.A_lt_F₀ hg hg1)).trans
      ((Scales.F₀_lt_H₀ hg hg1).trans (Scales.H₀_lt_T₀ hg hg1))
  have hT : 1 / 100000 * Scales.J g ≤ Scales.T₀ g := by linarith
  show 1 / 100000 * Scales.J g ≤ aperture g s i
  unfold aperture
  split_ifs with h
  · refine le_min hT ((Finset.le_inf'_iff _ _).2 fun j hj => ?_)
    have hne : i.2.1 ≠ j := fun he => (Finset.mem_sdiff.1 hj).2 (he ▸ i.2.2)
    have hsep := (hs.genOK i.1).sep i.2.1 j hne
    unfold slowDist a₀ at hsep
    have : min ((s.get i.1).t i.2.1) ((s.get i.1).t j) * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j)
        ≤ (s.get i.1).t i.2.1 * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
    show 1 / 100000 * Scales.J g ≤ (s.get i.1).t i.2.1 * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j) - 10
    linarith
  · exact hT

theorem hyp_aper_le (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, (config g β V s).aper i ≤ Scales.T₀ g :=
  Eventually.of_forall fun g _ s _ _ _ _ i => aperture_le g s i

/-! ### The boundary bound -/

theorem hyp_boundary (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      (config g β V s).BoundaryBound g (bdry g s) := by
  filter_upwards [eventually_geom hβ] with g hgeo V s _ _ _ hs
  obtain ⟨hg, hg1, -, -, -, hT⟩ := hgeo
  classical
  -- the boundary term of a site with `L_i < T`
  have hsite : ∀ i : Site s, Real.exp (-20) * (if aperture g s i < Scales.T₀ g then
      i.t ^ r g * Real.exp (-(2 * aperture g s i)) else 0) ≤
      ∑ j ∈ Finset.univ \ (s.get i.1).sel,
        if Arrow g (s.get i.1).x (s.get i.1).t i.2.1 j then
          (s.get i.1).t i.2.1 ^ (2 * g) *
            Real.exp (-(2 * ((s.get i.1).t i.2.1 * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j))))
        else 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ \ (s.get i.1).sel, 0 ≤
        if Arrow g (s.get i.1).x (s.get i.1).t i.2.1 j then
          (s.get i.1).t i.2.1 ^ (2 * g) *
            Real.exp (-(2 * ((s.get i.1).t i.2.1 * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j))))
        else 0 := fun j _ => by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (hs.site_t_pos i).le _) (Real.exp_pos _).le
      · exact le_rfl
    split_ifs with hL
    · unfold aperture at hL ⊢
      split_ifs at hL ⊢ with hne
      · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne
          (fun j => i.t * dist i.x ((s.get i.1).x j) - 10)
        rw [hjeq] at hL ⊢
        have hmin : min (Scales.T₀ g) (i.t * dist i.x ((s.get i.1).x j) - 10) =
            i.t * dist i.x ((s.get i.1).x j) - 10 := min_eq_right (min_lt_iff.1 hL |>.resolve_left
              (lt_irrefl _)).le
        rw [hmin] at hL ⊢
        have harrow : Arrow g (s.get i.1).x (s.get i.1).t i.2.1 j := by
          refine ⟨fun he => (Finset.mem_sdiff.1 hj).2 (he ▸ i.2.2), ?_⟩
          show i.t * dist i.x ((s.get i.1).x j) ≤ scaleT' g
          rw [scaleT', scaleT_eq]
          linarith
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hj)
        rw [ite_eq_left harrow]
        show Real.exp (-20) * (i.t ^ r g * Real.exp (-(2 * (i.t * dist i.x ((s.get i.1).x j) - 10))))
          = i.t ^ (2 * g) * Real.exp (-(2 * (i.t * dist i.x ((s.get i.1).x j))))
        rw [show r g = 2 * g from rfl, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      · exact absurd hL (lt_irrefl _)
    · rw [mul_zero]
      exact Finset.sum_nonneg hnn
  -- sum over the sites, generation by generation
  show Real.exp (-20) * ∑ i : Site s, (if aperture g s i < Scales.T₀ g then
      i.t ^ r g * Real.exp (-(2 * aperture g s i)) else 0) ≤ bdry g s
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hsite i).trans (le_of_eq ?_)
  rw [bdry, ← Fin.sum_univ_fun_getElem]
  refine (Fintype.sum_sigma (fun i : Σ k : Fin s.length, {j // j ∈ (s.get k).sel} =>
    ∑ j ∈ Finset.univ \ (s.get i.1).sel,
      if Arrow g (s.get i.1).x (s.get i.1).t i.2.1 j then
        (s.get i.1).t i.2.1 ^ (2 * g) *
          Real.exp (-(2 * ((s.get i.1).t i.2.1 * dist ((s.get i.1).x i.2.1) ((s.get i.1).x j))))
      else 0)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = boundary g (s.get k).x (s.get k).t (s.get k).sel
  rw [boundary, ← Finset.sum_coe_sort (s.get k).sel]
  -- `boundary` is stated with classical decidable equality on the indices
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr (by ext; simp) fun j _ => rfl

end LTSmallExp.Selection
