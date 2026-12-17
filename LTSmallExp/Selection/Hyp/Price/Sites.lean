import LTSmallExp.Selection.Hyp.Price.Pointwise
import LTSmallExp.Selection.Mass

/-!
# Sites of a good state

Facts about the sites of a good state used for the price estimates of Section 7 (paper,
lines 2015–2036).

* Each site is a selected candidate of its generation and inherits the facts recorded at its
  creation (`Good.t_pos`, `Good.E_support`, `Good.E_le_resid`, …).
* Separation: two sites of one generation have slower separation `a₀ J`, and a newer centre
  avoids every older marked disk; hence any two distinct sites satisfy
  `max(t_i, t_l) |x_i - x_l| ≥ min(a₀ J, 2K)` (`Good.max_sep`), which is what dyadic packing
  needs (`Good.sum_rpow_le`).
* The cores, inner sets and assignment sets are measurable.
* The piece `E_i` lives in the core `K_i` (`Good.E_mem_core`).
* `W` and the residual `R^{(k)}` of the first `k` generations: `W ≤ R^{(k)}` off the marked disks
  of generation `< k` (`trimmed_le_resid_take`), and `R^{(k)} ≤ W + ε` where every profile of
  generation `≥ k` is `≤ ε` (`resid_take_le_trimmed_add`). On the core region of a site `i` the
  profiles of generation `≥ k(i)` are `≤ e^{-1/g} t_i²` (`Good.profile_le_near`): the site itself,
  slower siblings trivially, faster siblings at distance `≥ (a₀J - 1)/t_i`, newer sites at
  distance `≥ (2K - 1)/t_i`.
* The defect `f_l = R^{(k(l))} 1_{B(x_l, 3K/t_l)} - E_l ≥ 0` of a site has
  `L₁ ∫ f_l^p ≤ 𝒟(R^{(k(l))} 1_{B(x_l, 3K/t_l)}, E_l) ≤ 2 ε_J t_l^r` (`GenOK.dist_R`), and
  `W ≤ f_l` at the points of `B_l` where `E_l` vanishes and which lie in no older marked disk
  (`Good.trimmed_le_defect`): there `W ≤ R^{(k(l))}`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection.HypEst

open LTFixedRank.Exps (p r)
open Comparison (profile)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ} {s : List Gen}

/-! ### Measurability of the sets of the configuration -/

theorem measurableSet_disk (g : ℝ) (i : Site s) : MeasurableSet (i.disk g) := measurableSet_ball

theorem measurableSet_core (g β : ℝ) (s : List Gen) (i : Site s) :
    MeasurableSet (core g β s i) :=
  (measurableSet_ball.inter (measurableSet_disk g i)).diff
    (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_disk g l)

theorem measurableSet_inner (g β : ℝ) (s : List Gen) (i : Site s) :
    MeasurableSet (inner g β s i) := by
  have e : inner g β s i = i.disk g ∩ (⋂ l, (core g β s l)ᶜ) ∩
      ⋂ l : Site s, ((l.disk g)ᶜ ∪ {_y | l.t < i.t ∨ (l.t = i.t ∧ i.ord ≤ l.ord)}) := by
    ext y
    simp only [inner, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun l => (em (y ∈ l.disk g)).elim (fun h => Or.inr (h3 l h)) Or.inl⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun l hl => (h3 l).resolve_left (not_not.2 hl)⟩
  rw [e]
  exact ((measurableSet_disk g i).inter
    (MeasurableSet.iInter fun l => (measurableSet_core g β s l).compl)).inter
    (MeasurableSet.iInter fun l => (measurableSet_disk g l).compl.union (MeasurableSet.const _))

theorem measurableSet_assign (g : ℝ) (s : List Gen) (i : Site s) :
    MeasurableSet (assign g s i) := by
  have e : assign g s i = ⋂ j : Site s, ({y | profile g j.t j.x y < profile g i.t i.x y} ∪
      ({y | profile g j.t j.x y = profile g i.t i.x y} ∩ {_y | i.ord ≤ j.ord})) := by
    ext y
    simp only [assign, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
  rw [e]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_lt (measurable_profile _ _ _) (measurable_profile _ _ _)).union
      ((measurableSet_eq_fun (measurable_profile _ _ _) (measurable_profile _ _ _)).inter
        (MeasurableSet.const _))

/-! ### `W` and the residuals of the generations -/

/-- Off the marked disks of the generations `< k`, `W ≤ R^{(k)}`. -/
theorem trimmed_le_resid_take {k : ℕ} {y : Plane}
    (hy : ∀ l : Site s, l.gen < k → y ∉ l.disk g) :
    trimmed g V s y ≤ resid g V (s.take k) y := by
  rw [resid_take]
  have hmem : y ∈ (⋃ i : Site s, if i.gen < k then i.disk g else ∅)ᶜ := by
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨l, hl⟩
    by_cases h : l.gen < k
    · rw [ite_eq_left h] at hl; exact hy l h hl
    · rw [ite_eq_right h] at hl; exact hl
  rw [Set.indicator_of_mem hmem]
  have hsup : (⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0) ≤
      ⨆ i : Site s, profile g i.t i.x y := by
    cases isEmpty_or_nonempty (Site s)
    · simp
    · refine ciSup_mono (Set.finite_range _).bddAbove fun i => ?_
      split_ifs
      · exact le_rfl
      · exact profile_nonneg _ _ _ _
  exact max_le_max (by linarith) le_rfl

/-- `R^{(k)} ≤ W + ε` at a point where the profiles of the sites of generation `≥ k` are `≤ ε`. -/
theorem resid_take_le_trimmed_add {k : ℕ} {y : Plane} {ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ l : Site s, k ≤ l.gen → profile g l.t l.x y ≤ ε) :
    resid g V (s.take k) y ≤ trimmed g V s y + ε := by
  rw [resid_take]
  set S₁ := ⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0 with hS₁
  set S := ⨆ i : Site s, profile g i.t i.x y with hS
  have h1 : (⋃ i : Site s, if i.gen < k then i.disk g else ∅)ᶜ.indicator
      (fun y => max (V y - ⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0) 0) y ≤
        max (V y - S₁) 0 :=
    Set.indicator_le_self' (fun _ _ => le_max_right _ _) y
  have hS₁0 : 0 ≤ S₁ := Real.iSup_nonneg fun l => by
    split_ifs
    · exact profile_nonneg _ _ _ _
    · exact le_rfl
  have h2 : S ≤ S₁ + ε := by
    cases isEmpty_or_nonempty (Site s)
    · rw [hS, Real.iSup_of_isEmpty]; linarith
    · refine ciSup_le fun l => ?_
      by_cases h : l.gen < k
      · have := le_ciSup (Set.finite_range
          (fun l : Site s => if l.gen < k then profile g l.t l.x y else 0)).bddAbove l
        rw [ite_eq_left h] at this
        linarith
      · have := hH l (not_lt.1 h)
        linarith
  refine h1.trans ?_
  unfold trimmed
  rcases le_total (V y - S₁) 0 with h | h
  · rw [max_eq_right h]; linarith [le_max_right (V y - S) 0]
  · rw [max_eq_left h]; linarith [le_max_left (V y - S) 0]

/-- Every point of a marked disk has an oldest covering label. -/
theorem exists_oldest {y : Plane} {l : Site s} (hy : y ∈ l.disk g) :
    ∃ l₀ : Site s, y ∈ l₀.disk g ∧ l₀.gen ≤ l.gen ∧
      ∀ l' : Site s, l'.gen < l₀.gen → y ∉ l'.disk g := by
  classical
  obtain ⟨l₀, hl₀, hmin⟩ := (Finset.univ.filter fun l' : Site s => y ∈ l'.disk g).exists_min_image
    Site.gen ⟨l, by simp [hy]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hmin
  exact ⟨l₀, hl₀, hmin l hy, fun l' hl' hy' => absurd (hmin l' hy') (not_le.2 hl')⟩

/-- The defect `f_l = R^{(k(l))} 1_{B(x_l, 3K/t_l)} - E_l` of a site. -/
def defect (g : ℝ) (V : Plane → ℝ) (s : List Gen) (l : Site s) (y : Plane) : ℝ :=
  (ball l.x (3 * Scales.K g / l.t)).indicator (resid g V (s.take l.gen)) y - l.E y

namespace Good

variable (hs : Good g ν b c₀ C M V s)
include hs

/-! ### The facts recorded for a site -/

theorem ok (i : Site s) : GenOK g ν b c₀ C M (resid g V (s.take i.gen)) (s.get i.1) :=
  hs.genOK i.1

theorem t_pos (i : Site s) : 0 < i.t := (ok hs i).t_pos i.2.1

theorem E_nonneg (i : Site s) (y : Plane) : 0 ≤ i.E y :=
  (ok hs i).E_nonneg (fun _ => resid_nonneg _ _) i.2.1 y

theorem E_le_resid (i : Site s) (y : Plane) : i.E y ≤ resid g V (s.take i.gen) y :=
  (ok hs i).E_le_R i.2.1 y

theorem E_le_F (i : Site s) (y : Plane) : i.E y ≤ i.F y := (ok hs i).E_le_F i.2.1 y

theorem template (i : Site s) : IsTemplateAt g ν b 2 i.t ((s.get i.1).c i.2.1) i.F :=
  (ok hs i).template i.2.1

theorem E_support (i : Site s) {y : Plane} (hy : i.E y ≠ 0) :
    dist y i.x ≤ 2 * Real.exp (-b / g) / i.t :=
  (ok hs i).E_support (fun _ => resid_nonneg _ _) i.2.1 hy

theorem F_isPot (hg : 0 < g) (i : Site s) : IsPot g i.F :=
  (admissible_of_isTemplateAt hg (t_pos hs i) (template hs i)).isPot

theorem E_isPot (hg : 0 < g) (hV : IsPot g V) (i : Site s) : IsPot g i.E := by
  have hR := resid_isPot hV (s.take i.gen)
  have hm : Measurable i.E := by
    have e : i.E = fun y => min (i.F y) (resid g V (s.take i.gen) y) :=
      funext ((ok hs i).E_eq i.2.1)
    rw [e]
    exact (F_isPot hs hg i).measurable.min hR.measurable
  exact hR.of_le hm (E_nonneg hs i) (E_le_resid hs i)

/-! ### Separation -/

/-- Two distinct sites of one generation have slower separation `a₀ J`. -/
theorem sep_of_gen_eq {i l : Site s} (hne : i ≠ l) (hgen : i.gen = l.gen) :
    a₀ * Scales.J g ≤ min i.t l.t * dist i.x l.x := by
  obtain ⟨k, j, hj⟩ := i
  obtain ⟨k', j', hj'⟩ := l
  have hk : k = k' := Fin.ext hgen
  subst hk
  have hjj : j ≠ j' := by
    rintro rfl
    exact hne rfl
  exact (hs.genOK k).sep j j' hjj

/-- **Faster-unit separation of the sites**: `max(t_i, t_l) |x_i - x_l| ≥ min(a₀ J, 2K)`. -/
theorem max_sep {i l : Site s} (hne : i ≠ l) :
    min (a₀ * Scales.J g) (2 * Scales.K g) ≤ max i.t l.t * dist i.x l.x := by
  rcases lt_trichotomy i.gen l.gen with h | h | h
  · have h1 := hs.site_dist_older l i h
    have ht := t_pos hs i
    rw [div_le_iff₀ ht, dist_comm] at h1
    calc min (a₀ * Scales.J g) (2 * Scales.K g) ≤ 2 * Scales.K g := min_le_right _ _
      _ ≤ dist i.x l.x * i.t := h1
      _ ≤ max i.t l.t * dist i.x l.x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · calc min (a₀ * Scales.J g) (2 * Scales.K g) ≤ a₀ * Scales.J g := min_le_left _ _
      _ ≤ min i.t l.t * dist i.x l.x := sep_of_gen_eq hs hne h
      _ ≤ max i.t l.t * dist i.x l.x := mul_le_mul_of_nonneg_right min_le_max dist_nonneg
  · have h1 := hs.site_dist_older i l h
    have ht := t_pos hs l
    rw [div_le_iff₀ ht] at h1
    calc min (a₀ * Scales.J g) (2 * Scales.K g) ≤ 2 * Scales.K g := min_le_right _ _
      _ ≤ dist i.x l.x * l.t := h1
      _ ≤ max i.t l.t * dist i.x l.x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- **Dyadic packing of sites**: sites with momenta `≤ t₀` and `t_l |x_l - c| ≤ P` carry
weight `∑ t_l^r ≤ (2P/K + 1)² t₀^r · 2/g` (when `2K ≤ a₀ J`). -/
theorem sum_rpow_le (hg : 0 < g) (hg1 : g ≤ 1) (hK : 0 < Scales.K g)
    (hJK : 2 * Scales.K g ≤ a₀ * Scales.J g) (S : Finset (Site s)) (c : Plane) {t₀ P : ℝ}
    (ht₀ : 0 < t₀) (hS : ∀ l ∈ S, l.t ≤ t₀ ∧ l.t * dist l.x c ≤ P) :
    ∑ l ∈ S, l.t ^ r g ≤ (2 * P / Scales.K g + 1) ^ 2 * t₀ ^ r g * (2 / g) := by
  have hr : 0 < r g := LTFixedRank.Exps.r_pos hg
  have hmin : min (a₀ * Scales.J g) (2 * Scales.K g) = 2 * Scales.K g := min_eq_right hJK
  have h := sum_rpow_le_of_dyadic_max S Site.x Site.t c (t₀ := t₀) (P := P)
    (a := 2 * Scales.K g) (r := r g) (fun l _ => t_pos hs l) (fun l hl => (hS l hl).1) ht₀
    (fun l hl => (hS l hl).2) (by positivity)
    (fun i _ l _ hne => hmin ▸ max_sep hs hne) hr
  have e1 : 4 * P / (2 * Scales.K g) = 2 * P / Scales.K g := by field_simp; ring
  have e2 : (2 : ℝ) ^ (-r g) = (2 : ℝ) ^ (-(2 * g)) := rfl
  have hgeo := inv_one_sub_two_rpow_le hg hg1
  have hq1 : (2 : ℝ) ^ (-(2 * g)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [e1, e2] at h
  refine h.trans ?_
  rw [div_eq_mul_one_div _ (1 - (2 : ℝ) ^ (-(2 * g)))]
  exact mul_le_mul_of_nonneg_left hgeo (by positivity)

/-! ### Pieces and cores -/

/-- The piece `E_i` lives in the core `K_i`. -/
theorem E_mem_core (hβb : 2 * Real.exp (-b / g) < Real.exp (-β / g))
    (hbK : Real.exp (-b / g) < Scales.K g) (i : Site s) {y : Plane} (hy : i.E y ≠ 0) :
    y ∈ core g β s i := by
  have ht := t_pos hs i
  have hd := E_support hs i hy
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball]
    exact hd.trans_lt (div_lt_div_of_pos_right hβb ht)
  · show dist y i.x < 2 * Scales.K g / i.t
    exact hd.trans_lt (div_lt_div_of_pos_right (by linarith) ht)
  · intro hmem
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨⟨hlgen, -⟩, hyl⟩ := Set.mem_iUnion.1 hl
    exact hy (hs.E_eq_zero_of_older i.1 i.2.1 l hlgen hyl)

/-! ### Profiles near a site -/

/-- Within `1/t_i` of `x_i` the profiles of the sites of generation `≥ k(i)` are at most
`e^{-1/g} t_i²` (when `a₀ J ≥ 2` and `K ≥ 1`). -/
theorem profile_le_near (hJ : 2 ≤ a₀ * Scales.J g) (hK : 1 ≤ Scales.K g) {i : Site s}
    {y : Plane} (hy : dist y i.x < 1 / i.t) (l : Site s) (hl : i.gen ≤ l.gen) :
    profile g l.t l.x y ≤ Real.exp (-(1 / g)) * i.t ^ 2 := by
  have hti := t_pos hs i
  have htl := t_pos hs l
  rcases eq_or_ne l i with rfl | hne
  · exact profile_le_of_le htl.le le_rfl
  rcases hl.lt_or_eq with hlt | heq
  · have h1 := hs.site_dist_older l i hlt
    apply profile_le_of_le_dist hti htl.le
    have h2 : 2 / i.t ≤ 2 * Scales.K g / i.t := by gcongr; linarith
    have h3 := dist_triangle l.x y i.x
    rw [dist_comm l.x y] at h3
    have h4 : 2 / i.t = 1 / i.t + 1 / i.t := by ring
    linarith
  · have hsep := sep_of_gen_eq hs hne.symm heq
    rcases le_total l.t i.t with h | h
    · exact profile_le_of_le htl.le h
    · rw [min_eq_left h] at hsep
      apply profile_le_of_le_dist hti htl.le
      have h1 : 2 / i.t ≤ dist i.x l.x := by
        rw [div_le_iff₀ hti]; linarith [mul_comm i.t (dist i.x l.x)]
      have h3 := dist_triangle i.x y l.x
      rw [dist_comm i.x y] at h3
      have h4 : 2 / i.t = 1 / i.t + 1 / i.t := by ring
      linarith

/-! ### The defect -/

theorem defect_nonneg (hbK : Real.exp (-b / g) < Scales.K g) (l : Site s) (y : Plane) :
    0 ≤ defect g V s l y := by
  unfold defect
  by_cases hy : y ∈ ball l.x (3 * Scales.K g / l.t)
  · rw [Set.indicator_of_mem hy]; exact sub_nonneg.2 (E_le_resid hs l y)
  · rw [Set.indicator_of_notMem hy]
    have hE : l.E y = 0 := by
      by_contra hne
      apply hy
      rw [mem_ball]
      exact (E_support hs l hne).trans_lt
        (div_lt_div_of_pos_right (by linarith [Real.exp_pos (-b / g)]) (t_pos hs l))
    rw [hE, sub_zero]

theorem defect_rpow_le (hg : 0 < g) (hbK : Real.exp (-b / g) < Scales.K g) (l : Site s)
    (y : Plane) :
    defect g V s l y ^ p g ≤ (ball l.x (3 * Scales.K g / l.t)).indicator
      (resid g V (s.take l.gen)) y ^ p g - l.E y ^ p g := by
  have h := defect_nonneg hs hbK l y
  unfold defect at h ⊢
  exact sub_rpow_le (E_nonneg hs l y) (by linarith) (by simp only [p]; linarith)

theorem integrable_defect_rpow (hg : 0 < g) (hV : IsPot g V)
    (hbK : Real.exp (-b / g) < Scales.K g) (l : Site s) :
    Integrable fun y => defect g V s l y ^ p g := by
  have hX := (resid_isPot hV (s.take l.gen)).indicator
    (measurableSet_ball (x := l.x) (ε := 3 * Scales.K g / l.t))
  have hE := E_isPot hs hg hV l
  have hXi := integrable_rpow_p hg hX.nonneg hX.memLp
  refine hXi.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((hX.measurable.sub hE.measurable).pow_const _).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (defect_nonneg hs hbK l y) _)]
    have := defect_rpow_le hs hg hbK l y
    linarith [Real.rpow_nonneg (E_nonneg hs l y) (p g)]

/-- `L₁ ∫ f_l^p ≤ 2 ε_J t_l^r`. -/
theorem integral_defect_le (hg : 0 < g) (hV : IsPot g V)
    (hbK : Real.exp (-b / g) < Scales.K g) (l : Site s) :
    LTFixedRank.L1 g * ∫ y, defect g V s l y ^ p g ≤ 2 * εJ g * l.t ^ r g := by
  have hdR := (ok hs l).dist_R l.2.1
  unfold priceDist at hdR
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (L1_nonneg g)) hdR
  have hX := (resid_isPot hV (s.take l.gen)).indicator
    (measurableSet_ball (x := l.x) (ε := 3 * Scales.K g / l.t))
  have hE := E_isPot hs hg hV l
  have hXi := integrable_rpow_p hg hX.nonneg hX.memLp
  have hEi := integrable_rpow_p hg hE.nonneg hE.memLp
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun y => Real.rpow_nonneg (defect_nonneg hs hbK l y) _)
    (hXi.sub hEi).abs (Eventually.of_forall fun y => ?_)
  exact (defect_rpow_le hs hg hbK l y).trans (le_abs_self _)

/-- `W ≤ f_l` at a point of `B_l` in no older marked disk where `E_l` vanishes. -/
theorem trimmed_le_defect (hK : 0 ≤ Scales.K g) {l : Site s} {y : Plane} (hy : y ∈ l.disk g)
    (hold : ∀ l' : Site s, l'.gen < l.gen → y ∉ l'.disk g) (hE : l.E y = 0) :
    trimmed g V s y ≤ defect g V s l y := by
  unfold defect
  have hB : y ∈ ball l.x (3 * Scales.K g / l.t) :=
    ball_subset_ball (div_le_div_of_nonneg_right (by linarith) (t_pos hs l).le)
      (show y ∈ ball l.x (2 * Scales.K g / l.t) from hy)
  rw [Set.indicator_of_mem hB, hE, sub_zero]
  exact trimmed_le_resid_take hold

end Good

end LTSmallExp.Selection.HypEst
