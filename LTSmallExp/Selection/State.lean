import LTSmallExp.Selection.Defs
import LTSmallExp.Comparison.Basic

/-!
# The state of the selection and its configuration (paper, Section 11)

The iteration of Section 11 (lines 1974–2044) adds one *generation* at a time. A generation
(`Gen`) records the candidates `j` kept in one step after the discards (lines 1984–1988): the
template `F_j`, its template centre `c_j`, the nominal momentum `t_j`, the centre `x_j` (a point
where the piece is positive), the piece `E_j = min(F_j, R)` of the current residual `R`, and the
selected candidates `sel` (the output of `(cut)`). A state is the list of generations, oldest
first; its *sites* (`Site`) are the selected candidates of all generations.

## The configuration of a state (lines 2000–2015)
`config g β V s` is the Section 7 configuration on the sites of `s`:
* marked disks `B_i = B(x_i, 2K/t_i)` (`Site.disk`);
* apertures `L_i = min(T, min_j (t_i |x_i - x_j| - 10))` over the unselected candidates `j` of
  the generation of `i` (`aperture`);
* the assignment of `V - W` to the first maximizing profile (`assign`), ties broken by a fixed
  numbering of the sites (`Site.ord`);
* cores `K_i = (B(x_i, e^{-β/g}/t_i) ∩ B_i) ∖ ⋃ {B_l : l older than i, t_l > g^{-5} t_i}`
  (`core`);
* inner sets: the points of the marked disks outside all cores whose fastest covering label is
  `i` (`inner`).
Then `⋃ (K_i ∪ E_i) = ⋃ B_i`, so the residual of the configuration is `W` off the marked disks
(`resid`, `config_R`); it does not depend on `β` or on the tie breaking.

## Recorded facts (lines 1984–1998)
`GenOK g ν b c₀ C M R G`: the facts established when the generation `G` is created from the
residual `R` (templates, separation, pieces, local discrepancies, outer residual near selected
sites, closure and cost of the cut). `Good g ν b c₀ C M V s`: every generation of `s` satisfies
them with respect to the residual of the generations before it. Since a generation only refers
to the residual at its creation, adding generations keeps the earlier facts (`good_append`).
The boundary cost of the state is `𝔅 = Σ_k 𝔅_k` (`bdry`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)
open Comparison (profile)

/-- One generation of the selection: candidates `j : Fin m` with template `F j` centred at
`c j`, nominal momentum `t j`, centre `x j`, piece `E j`, and the selected candidates `sel`. -/
structure Gen where
  /-- The number of candidates. -/
  m : ℕ
  /-- The templates `F_j`. -/
  F : Fin m → Plane → ℝ
  /-- The template centres `c_j`. -/
  c : Fin m → Plane
  /-- The nominal momenta `t_j`. -/
  t : Fin m → ℝ
  /-- The centres `x_j`. -/
  x : Fin m → Plane
  /-- The pieces `E_j = min(F_j, R)`. -/
  E : Fin m → Plane → ℝ
  /-- The selected candidates. -/
  sel : Finset (Fin m)

/-- The sites of a state (generations, oldest first): the selected candidates of all
generations, as pairs (generation, candidate). -/
def Site (s : List Gen) : Type :=
  Σ k : Fin s.length, {j : Fin (s.get k).m // j ∈ (s.get k).sel}

instance (s : List Gen) : Fintype (Site s) := by unfold Site; infer_instance

instance (s : List Gen) : DecidableEq (Site s) := by unfold Site; infer_instance

namespace Site

variable {s : List Gen}

/-- The generation of a site. -/
def gen (i : Site s) : ℕ := i.1

/-- The centre `x_i`. -/
def x (i : Site s) : Plane := (s.get i.1).x i.2.1

/-- The nominal momentum `t_i`. -/
def t (i : Site s) : ℝ := (s.get i.1).t i.2.1

/-- The template `F_i`. -/
def F (i : Site s) : Plane → ℝ := (s.get i.1).F i.2.1

/-- The piece `E_i`. -/
def E (i : Site s) : Plane → ℝ := (s.get i.1).E i.2.1

/-- The marked disk `B_i = B(x_i, 2K/t_i)` (paper, line 2003). -/
def disk (g : ℝ) (i : Site s) : Set Plane := ball i.x (2 * Scales.K g / i.t)

/-- A fixed injective numbering of the sites, used to break ties. -/
def ord (i : Site s) : ℕ := (Fintype.equivFin (Site s) i : ℕ)

theorem ord_injective : Function.Injective (ord : Site s → ℕ) := fun _ _ h =>
  (Fintype.equivFin (Site s)).injective (Fin.ext h)

end Site

/-- The aperture `L_i = min(T, min_j (t_i |x_i - x_j| - 10))`, the minimum over the unselected
candidates `j` of the generation of `i` (paper, lines 2004–2011). -/
def aperture (g : ℝ) (s : List Gen) (i : Site s) : ℝ :=
  if h : (Finset.univ \ (s.get i.1).sel).Nonempty then
    min (Scales.T₀ g) ((Finset.univ \ (s.get i.1).sel).inf' h
      fun j => i.t * dist i.x ((s.get i.1).x j) - 10)
  else Scales.T₀ g

/-- The assignment set of `i`: the points where `i` is the first maximizing profile. -/
def assign (g : ℝ) (s : List Gen) (i : Site s) : Set Plane :=
  {y | ∀ j : Site s, profile g j.t j.x y < profile g i.t i.x y ∨
    (profile g j.t j.x y = profile g i.t i.x y ∧ i.ord ≤ j.ord)}

/-- The core `K_i = (B(x_i, e^{-β/g}/t_i) ∩ B_i) ∖ ⋃ {B_l : l older than i, t_l > g^{-5} t_i}`
(paper, line 2012). -/
def core (g β : ℝ) (s : List Gen) (i : Site s) : Set Plane :=
  (ball i.x (Real.exp (-β / g) / i.t) ∩ i.disk g) \
    ⋃ (l : Site s) (_ : l.gen < i.gen ∧ g ^ (-5 : ℝ) * i.t < l.t), l.disk g

/-- The inner set of `i`: the points of the marked disks outside all cores whose fastest
covering label is `i`, ties broken by `Site.ord` (paper, lines 2013–2015). -/
def inner (g β : ℝ) (s : List Gen) (i : Site s) : Set Plane :=
  {y | y ∈ i.disk g ∧ (∀ l, y ∉ core g β s l) ∧
    ∀ l : Site s, y ∈ l.disk g → l.t < i.t ∨ (l.t = i.t ∧ i.ord ≤ l.ord)}

/-- The Section 7 configuration of a state (paper, lines 2000–2015). -/
def config (g β : ℝ) (V : Plane → ℝ) (s : List Gen) : Comparison.Config (Site s) where
  V := V
  x := Site.x
  t := Site.t
  aper := aperture g s
  assign := assign g s
  core := core g β s
  inner := inner g β s

/-- `W = (V - max_i H_i)_+` for the sites of a state (paper, line 1114). -/
def trimmed (g : ℝ) (V : Plane → ℝ) (s : List Gen) (y : Plane) : ℝ :=
  max (V y - ⨆ i : Site s, profile g i.t i.x y) 0

/-- The residual of a state: `W` off the marked disks, zero on them. -/
def resid (g : ℝ) (V : Plane → ℝ) (s : List Gen) : Plane → ℝ :=
  (⋃ i : Site s, i.disk g)ᶜ.indicator (trimmed g V s)

/-- The boundary cost `𝔅 = Σ_k 𝔅_k` of the cuts of all generations (paper, line 2038). -/
def bdry (g : ℝ) (s : List Gen) : ℝ :=
  (s.map fun G => boundary g G.x G.t G.sel).sum

/-- The facts recorded when the generation `G` is created from the residual `R` (paper,
lines 1984–1998), with tolerance `ν`, radius exponent `b`, `δ = e^{-c₀ K}`, the constant `C` of
`(cut)` and `λ = g^M`:
* the templates `F_j` (tolerance `ν`, radius `e^{-b/g}`, price at most two in native units) have
  disjoint supports, the centres have slower separation `a₀ J` and lie within `e^{-b/g}/t_j` of
  the template centres;
* `E_j = min(F_j, R)`, `E_j(x_j) > 0`, `𝒟(F_j, E_j) ≤ ε_J t_j^r` and
  `𝒟(R 1_{B(x_j, 3K/t_j)}, E_j) ≤ 2ε_J t_j^r`;
* for selected `j`, the outer residual `R - Σ E` has price `≤ δ t_j^r/4` in `B(x_j, 5T/t_j)`;
* the selection is nonempty, closed under the fast arrows, and `𝔅(sel) ≤ C (T/J²) G_nom(sel)`. -/
structure GenOK (g ν b c₀ C M : ℝ) (R : Plane → ℝ) (G : Gen) : Prop where
  t_pos : ∀ j, 0 < G.t j
  template : ∀ j, IsTemplateAt g ν b 2 (G.t j) (G.c j) (G.F j)
  disj : ∀ j j', j ≠ j' → ∀ y, G.F j y = 0 ∨ G.F j' y = 0
  sep : ∀ j j', j ≠ j' → a₀ * Scales.J g ≤ slowDist G.x G.t j j'
  center : ∀ j, dist (G.x j) (G.c j) ≤ Real.exp (-b / g) / G.t j
  E_eq : ∀ j y, G.E j y = min (G.F j y) (R y)
  E_pos : ∀ j, 0 < G.E j (G.x j)
  dist_F : ∀ j, priceDist g (G.F j) (G.E j) ≤ εJ g * G.t j ^ r g
  dist_R : ∀ j, priceDist g ((ball (G.x j) (3 * Scales.K g / G.t j)).indicator R) (G.E j) ≤
    2 * εJ g * G.t j ^ r g
  outer : ∀ j ∈ G.sel, priceOn g (fun y => R y - ∑ j', G.E j' y)
    (ball (G.x j) (5 * Scales.T₀ g / G.t j)) ≤ Scales.δ c₀ g * G.t j ^ r g / 4
  sel_nonempty : G.sel.Nonempty
  closed : ∀ i ∈ G.sel, ∀ j, Arrow g G.x G.t i j → Real.exp (1 / scaleT' g) * G.t i < G.t j →
    j ∈ G.sel
  cut : boundary g G.x G.t G.sel ≤ C * (Scales.T₀ g / Scales.J g ^ 2) * Gnom g M G.x G.t G.sel

/-- Every generation satisfies `GenOK` with respect to the residual of the generations before
it. -/
def Good (g ν b c₀ C M : ℝ) (V : Plane → ℝ) (s : List Gen) : Prop :=
  ∀ (k : ℕ) (hk : k < s.length), GenOK g ν b c₀ C M (resid g V (s.take k)) (s.get ⟨k, hk⟩)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ}

theorem good_nil : Good g ν b c₀ C M V [] := fun _ hk => absurd hk (Nat.not_lt_zero _)

theorem good_append {s : List Gen} {G : Gen} :
    Good g ν b c₀ C M V (s ++ [G]) ↔ Good g ν b c₀ C M V s ∧ GenOK g ν b c₀ C M (resid g V s) G := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hk' : k < (s ++ [G]).length := by simp; omega
      have h1 := h k hk'
      rwa [List.take_append_of_le_length hk.le, List.get_eq_getElem, List.getElem_append_left hk]
        at h1
    · have hk' : s.length < (s ++ [G]).length := by simp
      have h1 := h s.length hk'
      rwa [List.take_left' rfl, List.get_eq_getElem, List.getElem_concat_length rfl] at h1
  · rintro ⟨hs, hG⟩ k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [List.take_append_of_le_length hk.le, List.get_eq_getElem, List.getElem_append_left hk]
      exact hs k hk
    · rw [List.take_left' rfl, List.get_eq_getElem, List.getElem_concat_length rfl]
      exact hG

theorem config_V (s : List Gen) : (config g β V s).V = V := rfl

theorem Gen.x_cast {G G' : Gen} (h : G = G') (j : Fin G.m) :
    G'.x (Fin.cast (congrArg Gen.m h) j) = G.x j := by subst h; rfl

theorem Gen.t_cast {G G' : Gen} (h : G = G') (j : Fin G.m) :
    G'.t (Fin.cast (congrArg Gen.m h) j) = G.t j := by subst h; rfl

theorem Gen.mem_sel_cast {G G' : Gen} (h : G = G') {j : Fin G.m} (hj : j ∈ G.sel) :
    Fin.cast (congrArg Gen.m h) j ∈ G'.sel := by subst h; exact hj

theorem profile_nonneg (g t : ℝ) (x y : Plane) : 0 ≤ profile g t x y := by
  unfold profile; positivity

/-- A site of the first `k` generations is a site of the state, of generation `< k`. -/
theorem exists_site_of_take {s : List Gen} {k : ℕ} (i : Site (s.take k)) :
    ∃ i' : Site s, i'.gen < k ∧ i'.x = i.x ∧ i'.t = i.t := by
  obtain ⟨k', j, hj⟩ := i
  have hk' : k'.1 < s.length := lt_of_lt_of_le k'.2 (List.length_take_le' _ _)
  have hG : (s.take k).get k' = s.get ⟨k'.1, hk'⟩ := by
    simp [List.get_eq_getElem, List.getElem_take]
  refine ⟨⟨⟨k'.1, hk'⟩, ⟨Fin.cast (congrArg Gen.m hG) j, Gen.mem_sel_cast hG hj⟩⟩, ?_,
    Gen.x_cast hG j, Gen.t_cast hG j⟩
  have := k'.2
  simp only [List.length_take] at this
  exact lt_of_lt_of_le this (min_le_left _ _)

/-- A site of the state of generation `< k` is a site of the first `k` generations. -/
theorem exists_site_take {s : List Gen} {k : ℕ} (i : Site s) (hi : i.gen < k) :
    ∃ i' : Site (s.take k), i'.x = i.x ∧ i'.t = i.t := by
  obtain ⟨k', j, hj⟩ := i
  have hk' : k'.1 < (s.take k).length := by
    simp only [List.length_take]; exact lt_min hi k'.2
  have hG : s.get k' = (s.take k).get ⟨k'.1, hk'⟩ := by
    simp [List.get_eq_getElem, List.getElem_take]
  exact ⟨⟨⟨k'.1, hk'⟩, ⟨Fin.cast (congrArg Gen.m hG) j, Gen.mem_sel_cast hG hj⟩⟩,
    Gen.x_cast hG j, Gen.t_cast hG j⟩

theorem iSup_eq_of_forall {α β : Type*} [Finite α] [Finite β] {f : α → ℝ} {h : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hh : ∀ b, 0 ≤ h b) (h1 : ∀ a, ∃ b, f a ≤ h b)
    (h2 : ∀ b, h b ≤ 0 ∨ ∃ a, h b ≤ f a) : ⨆ a, f a = ⨆ b, h b := by
  apply le_antisymm
  · cases isEmpty_or_nonempty α
    · rw [Real.iSup_of_isEmpty]; exact Real.iSup_nonneg hh
    · exact ciSup_le fun a => (h1 a).elim fun b hb =>
        hb.trans (le_ciSup (Set.finite_range h).bddAbove b)
  · cases isEmpty_or_nonempty β
    · rw [Real.iSup_of_isEmpty]; exact Real.iSup_nonneg hf
    · refine ciSup_le fun b => (h2 b).elim (fun hb => hb.trans (Real.iSup_nonneg hf)) ?_
      rintro ⟨a, ha⟩
      exact ha.trans (le_ciSup (Set.finite_range f).bddAbove a)

/-- **The residual of the first `k` generations**, in terms of the sites of the whole state:
`W` computed with the sites of generation `< k`, off their marked disks. -/
theorem resid_take (s : List Gen) (k : ℕ) :
    resid g V (s.take k) = (⋃ i : Site s, if i.gen < k then i.disk g else ∅)ᶜ.indicator
      (fun y => max (V y - ⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0) 0) := by
  unfold resid trimmed
  have hU : (⋃ i : Site (s.take k), i.disk g) =
      ⋃ i : Site s, if i.gen < k then i.disk g else ∅ := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', hk, hx, ht⟩ := exists_site_of_take i
      refine ⟨i', ?_⟩
      rw [ite_eq_left hk]
      simpa [Site.disk, hx, ht] using hi
    · rintro ⟨i, hi⟩
      by_cases hk : i.gen < k
      · rw [ite_eq_left hk] at hi
        obtain ⟨i', hx, ht⟩ := exists_site_take i hk
        exact ⟨i', by simpa [Site.disk, hx, ht] using hi⟩
      · rw [ite_eq_right hk] at hi; exact hi.elim
  have hS : ∀ y, (⨆ i : Site (s.take k), profile g i.t i.x y) =
      ⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0 := by
    intro y
    apply iSup_eq_of_forall (fun _ => profile_nonneg _ _ _ _)
      (fun i => by split_ifs <;> simp [profile_nonneg])
    · intro i
      obtain ⟨i', hk, hx, ht⟩ := exists_site_of_take i
      exact ⟨i', by rw [ite_eq_left hk, hx, ht]⟩
    · intro i
      by_cases hk : i.gen < k
      · obtain ⟨i', hx, ht⟩ := exists_site_take i hk
        exact Or.inr ⟨i', by rw [ite_eq_left hk, hx, ht]⟩
      · exact Or.inl (by rw [ite_eq_right hk])
  rw [hU]
  congr 1
  funext y
  rw [hS y]

/-- The residual of the whole state in the form of `resid_take`. -/
theorem resid_eq (s : List Gen) :
    resid g V s = (⋃ i : Site s, i.disk g)ᶜ.indicator
      (fun y => max (V y - ⨆ i : Site s, profile g i.t i.x y) 0) := rfl

/-- The residual only decreases when generations are added. -/
theorem resid_take_anti (s : List Gen) {k k' : ℕ} (hkk : k ≤ k') (y : Plane) :
    resid g V (s.take k') y ≤ resid g V (s.take k) y := by
  rw [resid_take, resid_take]
  have hsup : (⨆ i : Site s, if i.gen < k then profile g i.t i.x y else 0) ≤
      ⨆ i : Site s, if i.gen < k' then profile g i.t i.x y else 0 := by
    cases isEmpty_or_nonempty (Site s)
    · simp
    · refine ciSup_mono (Set.finite_range _).bddAbove fun i => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hkk) h2
      · exact profile_nonneg _ _ _ _
      · exact le_rfl
  by_cases hy : y ∈ (⋃ i : Site s, if i.gen < k' then i.disk g else ∅)ᶜ
  · have hy' : y ∈ (⋃ i : Site s, if i.gen < k then i.disk g else ∅)ᶜ := by
      intro h
      apply hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      by_cases h1 : i.gen < k
      · rw [ite_eq_left h1] at hi
        rw [ite_eq_left (lt_of_lt_of_le h1 hkk)]
        exact hi
      · rw [ite_eq_right h1] at hi
        exact absurd hi (Set.notMem_empty y)
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    exact max_le_max (by linarith) le_rfl
  · rw [Set.indicator_of_notMem hy]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _

/-- The residual of the whole state is at most that of its first `k` generations. -/
theorem resid_le_take (s : List Gen) (k : ℕ) (y : Plane) :
    resid g V s y ≤ resid g V (s.take k) y := by
  rcases le_total k s.length with hk | hk
  · have := resid_take_anti (g := g) (V := V) s hk y
    rwa [List.take_length] at this
  · rw [List.take_of_length_le hk]

/-- The residual of the first `k` generations vanishes on the marked disks of the sites of
generation `< k`. -/
theorem resid_take_eq_zero {s : List Gen} {k : ℕ} {i : Site s} (hi : i.gen < k) {y : Plane}
    (hy : y ∈ i.disk g) : resid g V (s.take k) y = 0 := by
  rw [resid_take]
  refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_iUnion.2 ⟨i, ?_⟩)) _
  rw [ite_eq_left hi]; exact hy

theorem measurable_profile (g t : ℝ) (x : Plane) : Measurable (profile g t x) := by
  unfold profile; fun_prop

theorem measurable_trimmed (hV : Measurable V) (s : List Gen) : Measurable (trimmed g V s) :=
  (hV.sub (Measurable.iSup fun _ => measurable_profile g _ _)).max measurable_const

theorem trimmed_nonneg (s : List Gen) (y : Plane) : 0 ≤ trimmed g V s y := le_max_right _ _

theorem trimmed_le (hV : ∀ y, 0 ≤ V y) (s : List Gen) (y : Plane) : trimmed g V s y ≤ V y :=
  (config g 0 V s).W_le_V g hV y

theorem measurable_resid (hV : Measurable V) (s : List Gen) : Measurable (resid g V s) :=
  (measurable_trimmed hV s).indicator (MeasurableSet.iUnion fun _ => measurableSet_ball).compl

theorem resid_nonneg (s : List Gen) (y : Plane) : 0 ≤ resid g V s y :=
  Set.indicator_nonneg (fun y _ => trimmed_nonneg s y) y

theorem resid_le (hV : ∀ y, 0 ≤ V y) (s : List Gen) (y : Plane) : resid g V s y ≤ V y :=
  (Set.indicator_le_self' (fun y _ => trimmed_nonneg s y) y).trans (trimmed_le hV s y)

theorem resid_isPot (hV : IsPot g V) (s : List Gen) : IsPot g (resid g V s) :=
  hV.of_le (measurable_resid hV.measurable s) (resid_nonneg s) (resid_le hV.nonneg s)

/-- The residual vanishes on the marked disks. -/
theorem resid_eq_zero {s : List Gen} {i : Site s} {y : Plane} (hy : y ∈ i.disk g) :
    resid g V s y = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_iUnion.2 ⟨i, hy⟩)) _

theorem config_W (s : List Gen) : (config g β V s).W g = trimmed g V s := rfl

/-- The cores and inner sets cover exactly the marked disks. -/
theorem iUnion_core_union_inner (s : List Gen) :
    ⋃ i, core g β s i ∪ inner g β s i = ⋃ i : Site s, i.disk g := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => Set.union_subset ?_ ?_
    · exact fun y hy => Set.mem_iUnion.2 ⟨i, hy.1.2⟩
    · exact fun y hy => Set.mem_iUnion.2 ⟨i, hy.1⟩
  · intro y hy
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hy
    by_cases hc : ∃ l, y ∈ core g β s l
    · obtain ⟨l, hl⟩ := hc
      exact Set.mem_iUnion.2 ⟨l, Or.inl hl⟩
    · push Not at hc
      classical
      set S := Finset.univ.filter fun l : Site s => y ∈ l.disk g
      have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
      obtain ⟨m, hmS, hm⟩ := S.exists_max_image Site.t hS
      set S' := S.filter fun l => l.t = m.t
      have hS' : S'.Nonempty := ⟨m, by simp [S', hmS]⟩
      obtain ⟨l, hlS', hl⟩ := S'.exists_min_image Site.ord hS'
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hlS' hm hl
      refine Set.mem_iUnion.2 ⟨l, Or.inr ⟨hlS'.1, hc, fun l' hl' => ?_⟩⟩
      rcases (hm l' hl').lt_or_eq with h | h
      · exact Or.inl (by rw [hlS'.2]; exact h)
      · exact Or.inr ⟨h.trans hlS'.2.symm, hl l' ⟨hl', h⟩⟩

theorem config_R (s : List Gen) : (config g β V s).R g = resid g V s := by
  unfold Comparison.Config.R resid
  rw [show (⋃ i, (config g β V s).core i ∪ (config g β V s).inner i) =
    ⋃ i : Site s, i.disk g from iUnion_core_union_inner s]
  rfl

end LTSmallExp.Selection
