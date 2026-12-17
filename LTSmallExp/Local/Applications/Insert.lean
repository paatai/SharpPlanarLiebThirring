import LTSmallExp.Local.Applications.Templates
import LTSmallExp.Selection.Packing

/-!
# Inserting templates into a packed list (paper, lines 1040–1045)

"To a list under `W` off the collars insert all these `W_i`. The first separation is automatic.
For the second discard old labels of momentum `t ≤ t_i' e^{-J/g}` with support within `A/t` of
the new site. In each dyadic class there are `O(1)` by packing the nearby support points. Their
weight sums to `≤ C g^{-1} e^{-2J} p_i^r` per insertion."

* `sum_discard_le`: labels `k` of a packed list with `s_k ≤ t₀` and a support point `y` with
  `s_k |y - x₀| < 2A` weigh at most `81 t₀^r / (1 - 2^{-r})` (dyadic packing of the chosen
  support points, which are `A`-separated in the unit of the faster label).
* `tmplSup_insert`: new templates `X_i` of poles `t_i` about `x_i` with `V' + Σ X_i ≤ V`,
  separated from each other (`min(t_i, t_j)|y - y'| ≥ A`) and from the support of `V'`
  (`t_i |y - y'| ≥ A`), and concentrated (`t_i |y' - x_i| ≤ A` on the support of `X_i`), give
  `𝒜(V) ≥ 𝒜(V') + Σ_i (t_i^r - 81 (t_i e^{-J/g})^r / (1 - 2^{-r}))`. Given a packed list under
  `V'`, discard for each `i` the labels of momentum `s ≤ t_i e^{-J/g}` with a support point
  within `2A/s` of `x_i`, and add the `X_i`. For a kept label `s < t_i` with
  `log(t_i/s) ≥ J/g`, every support point `y` has `s|y - x_i| ≥ 2A`, so
  `s|y - y'| ≥ 2A - t_i|y' - x_i| ≥ A`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (rescale)
open LTFixedRank.Exps (p r p_pos r_pos)

variable {g ν b : ℝ}

theorem sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (T : ι → Finset κ)
    {f : κ → ℝ} (hf : ∀ k, 0 ≤ f k) : ∑ k ∈ s.biUnion T, f k ≤ ∑ i ∈ s, ∑ k ∈ T i, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := T a) (s₂ := s.biUnion T) (f := f)
    have h2 : 0 ≤ ∑ k ∈ T a ∩ s.biUnion T, f k := Finset.sum_nonneg fun k _ => hf k
    linarith

/-- The discarded labels of one insertion weigh at most `81 t₀^r / (1 - 2^{-r})`. -/
theorem sum_discard_le (hg : 0 < g) {V : Plane → ℝ} {n : ℕ} {Y : Fin n → Plane → ℝ}
    {c : Fin n → Plane} {s : Fin n → ℝ} (h : PackedList g ν b V n Y c s) (x₀ : Plane) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (S : Finset (Fin n))
    (hS : ∀ k ∈ S, s k ≤ t₀ ∧ ∃ y, Y k y ≠ 0 ∧ s k * dist y x₀ < 2 * Scales.A g) :
    ∑ k ∈ S, s k ^ r g ≤ 81 * t₀ ^ r g / (1 - 2 ^ (-r g)) := by
  classical
  set pt : Fin n → Plane := fun k => if hk : k ∈ S then Classical.choose (hS k hk).2 else 0
  have hpt : ∀ k ∈ S, Y k (pt k) ≠ 0 ∧ s k * dist (pt k) x₀ < 2 * Scales.A g := by
    intro k hk
    simp only [pt, hk, ↓reduceDIte]
    exact Classical.choose_spec (hS k hk).2
  have hA := Scales.A_pos hg
  have key := Selection.sum_rpow_le_of_dyadic_of_max S pt s x₀ (t₀ := t₀)
    (P := 2 * Scales.A g) (a := Scales.A g) (r := r g) (fun k _ => h.t_pos k)
    (fun k hk => (hS k hk).1) ht₀ (fun k hk => (hpt k hk).2.le) hA
    (fun k hk k' hk' hkk' => (h.packed k k' hkk' _ _ (hpt k hk).1 (hpt k' hk').1).1) (r_pos hg)
  rwa [show 4 * (2 * Scales.A g) / Scales.A g + 1 = 9 by field_simp; norm_num,
    show (9 : ℝ) ^ 2 = 81 by norm_num] at key

/-- **Insertion** (paper, lines 1040–1045). -/
theorem tmplSup_insert (hg : 0 < g) {V V' : Plane → ℝ} (hV : IsPot g V) (hV' : IsPot g V')
    {ι : Type*} [Fintype ι] {X : ι → Plane → ℝ} {x : ι → Plane} {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hX : ∀ i, IsTemplateAt g ν b 2 (t i) (x i) (X i))
    (hsum : ∀ y, V' y + ∑ i, X i y ≤ V y)
    (hnn : ∀ i j, i ≠ j → ∀ y y', X i y ≠ 0 → X j y' ≠ 0 →
      Scales.A g ≤ min (t i) (t j) * dist y y')
    (hno : ∀ i y y', X i y' ≠ 0 → V' y ≠ 0 → Scales.A g ≤ t i * dist y y')
    (hloc : ∀ i y', X i y' ≠ 0 → t i * dist y' (x i) ≤ Scales.A g) :
    tmplSup g ν b V' + ∑ i, (t i ^ r g -
      81 * (t i * Real.exp (-(Scales.J g / g))) ^ r g / (1 - 2 ^ (-r g))) ≤ tmplSup g ν b V := by
  classical
  set A := Scales.A g with hAdef
  set e := Real.exp (-(Scales.J g / g)) with he
  have he0 : 0 < e := Real.exp_pos _
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨n, Y, c, s, hl, hlt⟩ := exists_lt_tmplSup (g := g) (ν := ν) (b := b) hV'.nonneg hδ
  set D : ι → Finset (Fin n) := fun i => Finset.univ.filter fun k =>
    s k ≤ t i * e ∧ ∃ y, Y k y ≠ 0 ∧ s k * dist y (x i) < 2 * A with hD
  set Disc := (Finset.univ : Finset ι).biUnion D with hDisc
  set K := (Finset.univ : Finset (Fin n)) \ Disc with hK
  have hY0 : ∀ k y, 0 ≤ Y k y := fun k y => (hl.template k).nonneg (hl.t_pos k) y
  -- an old label and a new template
  have hold : ∀ k, k ∉ Disc → ∀ i y y', Y k y ≠ 0 → X i y' ≠ 0 →
      A ≤ max (s k) (t i) * dist y y' ∧
        (Scales.J g / g ≤ |Real.log (s k / t i)| → A ≤ min (s k) (t i) * dist y y') := by
    intro k hk i y y' hy hy'
    have hV'y : V' y ≠ 0 := by
      have h1 : 0 < Y k y := lt_of_le_of_ne (hY0 k y) (Ne.symm hy)
      have h2 : Y k y ≤ ∑ j, Y j y :=
        Finset.single_le_sum (fun j _ => hY0 j y) (Finset.mem_univ k)
      have h3 := hl.sum_le y
      exact (lt_of_lt_of_le h1 (h2.trans h3)).ne'
    have h1 := hno i y y' hy' hV'y
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg), fun hlog => ?_⟩
    rcases le_or_gt (t i) (s k) with hts | hts
    · rw [min_eq_right hts]; exact h1
    · rw [min_eq_left hts.le]
      have hsk : s k ≤ t i * e := by
        have hpos : 0 < s k / t i := div_pos (hl.t_pos k) (ht i)
        have hneg : Real.log (s k / t i) < 0 :=
          Real.log_neg hpos ((div_lt_one (ht i)).2 hts)
        rw [abs_of_neg hneg] at hlog
        have h2 : s k / t i ≤ e := by
          rw [← Real.exp_log hpos, he]
          exact Real.exp_le_exp.2 (by linarith)
        rwa [div_le_iff₀ (ht i), mul_comm] at h2
      have hkD : k ∉ D i := fun hmem =>
        hk (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hmem⟩)
      have hfar : 2 * A ≤ s k * dist y (x i) := by
        by_contra hlt'
        push Not at hlt'
        exact hkD (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsk, y, hy, hlt'⟩)
      have h2 := hloc i y' hy'
      have h3 := mul_le_mul_of_nonneg_left (dist_triangle y y' (x i)) (hl.t_pos k).le
      have h4 : s k * dist y' (x i) ≤ t i * dist y' (x i) :=
        mul_le_mul_of_nonneg_right hts.le dist_nonneg
      nlinarith
  -- the new family on `K ⊕ ι`
  set Y'' : {k // k ∈ K} ⊕ ι → Plane → ℝ := Sum.elim (fun k => Y k) X
  set c'' : {k // k ∈ K} ⊕ ι → Plane := Sum.elim (fun k => c k) x
  set t'' : {k // k ∈ K} ⊕ ι → ℝ := Sum.elim (fun k => s k) t
  have hfam : PackedFam g ν b V Y'' c'' t'' := by
    refine ⟨fun a => ?_, fun a => ?_, fun y => ?_, fun a a' haa' y y' hy hy' => ?_⟩
    · rcases a with k | i
      · exact hl.t_pos k
      · exact ht i
    · rcases a with k | i
      · exact hl.template k
      · exact hX i
    · rw [Fintype.sum_sum_type]
      simp only [Y'', Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ k : {k // k ∈ K}, Y k y ≤ ∑ k, Y k y := by
        rw [Finset.sum_coe_sort K (fun k => Y k y)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ => hY0 k y
      linarith [hl.sum_le y, hsum y]
    · rcases a with k | i <;> rcases a' with k' | j
      · exact hl.packed k k' (fun e => haa' (by rw [Subtype.ext e])) y y' hy hy'
      · have hk : k.1 ∉ Disc := (Finset.mem_sdiff.1 k.2).2
        exact hold k.1 hk j y y' hy hy'
      · have hk : k'.1 ∉ Disc := (Finset.mem_sdiff.1 k'.2).2
        obtain ⟨h1, h2⟩ := hold k'.1 hk i y' y hy' hy
        simp only [t'', Sum.elim_inl, Sum.elim_inr]
        refine ⟨by rw [max_comm, dist_comm]; exact h1, fun hlog => ?_⟩
        rw [min_comm, dist_comm]
        refine h2 ?_
        rwa [← abs_neg, ← Real.log_inv, inv_div]
      · have hij : i ≠ j := fun e => haa' (by rw [e])
        have h1 := hnn i j hij y y' hy hy'
        exact ⟨h1.trans (mul_le_mul_of_nonneg_right min_le_max dist_nonneg), fun _ => h1⟩
  -- the weight
  have hle := hfam.le_tmplSup hg hV
  rw [Fintype.sum_sum_type] at hle
  simp only [t'', Sum.elim_inl, Sum.elim_inr] at hle
  have hKsum : ∑ k : {k // k ∈ K}, s k ^ r g = ∑ k, s k ^ r g - ∑ k ∈ Disc, s k ^ r g := by
    rw [Finset.sum_coe_sort K (fun k => s k ^ r g), hK]
    have := Finset.sum_sdiff (f := fun k => s k ^ r g) (Finset.subset_univ Disc)
    linarith
  have hDsum : ∑ k ∈ Disc, s k ^ r g ≤ ∑ i, ∑ k ∈ D i, s k ^ r g :=
    sum_biUnion_le_of_nonneg _ _ fun k => Real.rpow_nonneg (hl.t_pos k).le _
  have hDi : ∀ i, ∑ k ∈ D i, s k ^ r g ≤ 81 * (t i * e) ^ r g / (1 - 2 ^ (-r g)) := by
    intro i
    refine sum_discard_le hg hl (x i) (mul_pos (ht i) he0) (D i) fun k hk => ?_
    exact (Finset.mem_filter.1 hk).2
  have hsplit : ∑ i, (t i ^ r g - 81 * (t i * e) ^ r g / (1 - 2 ^ (-r g))) =
      ∑ i, t i ^ r g - ∑ i, 81 * (t i * e) ^ r g / (1 - 2 ^ (-r g)) := Finset.sum_sub_distrib _ _
  have hDtot : ∑ k ∈ Disc, s k ^ r g ≤ ∑ i, 81 * (t i * e) ^ r g / (1 - 2 ^ (-r g)) :=
    hDsum.trans (Finset.sum_le_sum fun i _ => hDi i)
  rw [hsplit]
  linarith

end LTSmallExp.Local
