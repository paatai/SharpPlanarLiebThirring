import LTSmallExp.Local.Applications.Defs
import LTSmallExp.Local.Applications.Reduction
import LTSmallExp.Disks.Defs

/-!
# Packed lists of templates, the supremum `𝒜` and its minorant `Π` (paper, lines 1009–1025)

* Templates: a translated dilated template `Y` of pole `t` about `c` is nonnegative, admissible,
  of pole `t` and price `≥ t^r`, supported in `B̄(c, e^{-b/g}/t)`; dilations act on templates.
* `PackedFam`: a packed list of templates indexed by an arbitrary finite type (`PackedList` is
  the case `Fin m`); reindexing, sublists, monotonicity in `V`, dilations, and
  `Σ t_i^r ≤ 𝒫(V)`.
* `tmplSup g ν b V = 𝒜(V)`, the supremum of `Σ t_i^r` over packed lists of templates under `V`:
  `0 ≤ 𝒜(V) ≤ 𝒫(V)`, monotone, `𝒜(V_k) = k^{-r} 𝒜(V)` for `V_k = rescale k 0 V`.
* `tmplInf g ν b B V = Π(V) = inf_{0 ≤ W ≤ V} [𝒜(W) + B(𝒫(V) - 𝒫(W))]` (line 1023):
  `0 ≤ Π ≤ 𝒜`, `Π(0) = 0`, monotone, `Π(V) ≤ Π(V') + B(𝒫(V) - 𝒫(V'))` for `V' ≤ V` (paper,
  lines 1024–1025: "testing with `W ∧ V'` for `V' ≤ V` and conversely using the smaller
  competitors on `V`"), hence `B`-Lipschitz in `𝒟`, and `Π(V_k) = k^{-r} Π(V)`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos r_pos one_lt_p)

variable {g ν b : ℝ}

/-! ### Templates -/

section Templates

variable {P₀ t : ℝ} {c : Plane} {Y : Plane → ℝ}

theorem IsTemplateAt.nonneg (ht : 0 < t) (h : IsTemplateAt g ν b P₀ t c Y) (z : Plane) :
    0 ≤ Y z := by
  have h0 := h.admissible.2.1 (t • (z - c))
  simp only [rescale] at h0
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel] at h0
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0

theorem rescale_inv_rescale (ht : 0 < t) (c : Plane) (Y : Plane → ℝ) :
    rescale t⁻¹ (-(t • c)) (rescale t c Y) = Y := by
  funext y
  simp only [rescale]
  rw [inv_inv, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul, add_neg_cancel_left]
  field_simp

theorem IsTemplateAt.admissible' (hg : 0 < g) (ht : 0 < t) (h : IsTemplateAt g ν b P₀ t c Y) :
    Admissible g Y := by
  have h1 := admissible_rescale hg (inv_pos.2 ht) (-(t • c)) h.admissible
  rwa [rescale_inv_rescale ht] at h1

theorem IsTemplateAt.isPot (hg : 0 < g) (ht : 0 < t) (h : IsTemplateAt g ν b P₀ t c Y) :
    IsPot g Y :=
  (h.admissible' hg ht).isPot

/-- A translated dilated template of pole `t` has price at least `t^r`. -/
theorem IsTemplateAt.rpow_le_price (hg : 0 < g) (ht : 0 < t)
    (h : IsTemplateAt g ν b P₀ t c Y) : t ^ r g ≤ price g Y := by
  have h1 := pole_rpow_le_price hg (h.admissible' hg ht)
  rwa [h.pole_eq ht] at h1

/-- A translated dilated template of pole `t` about `c` is supported in `B̄(c, e^{-b/g}/t)`. -/
theorem IsTemplateAt.dist_le (ht : 0 < t) (h : IsTemplateAt g ν b P₀ t c Y) {z : Plane}
    (hz : Y z ≠ 0) : dist z c ≤ Real.exp (-b / g) / t := by
  have hmem : t • (z - c) ∈ Function.support (rescale t c Y) := by
    simp only [Function.mem_support, rescale]
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact mul_ne_zero (by positivity) hz
  have h1 := h.support_subset hmem
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h1
  rw [le_div_iff₀ ht]
  linarith [mul_comm t (dist z c)]

theorem rescale_rescale_div {k : ℝ} (ht : 0 < t) (hk : 0 < k) (c : Plane) (Y : Plane → ℝ) :
    rescale (t / k) (k • c) (rescale k 0 Y) = rescale t c Y := by
  funext y
  simp only [rescale, zero_add]
  rw [smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, smul_smul,
    show k⁻¹ * (t / k)⁻¹ = t⁻¹ by field_simp, ← mul_assoc, ← mul_pow,
    show (t / k)⁻¹ * k⁻¹ = t⁻¹ by field_simp]

/-- Dilations act on templates: `Y_k = rescale k 0 Y` is a template of pole `t/k` about `k c`. -/
theorem IsTemplateAt.dilate {k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (h : IsTemplateAt g ν b P₀ t c Y) : IsTemplateAt g ν b P₀ (t / k) (k • c) (rescale k 0 Y) := by
  show IsTemplate g ν b P₀ (LTFixedRank.rescale (t / k) (k • c) (LTFixedRank.rescale k 0 Y))
  rw [rescale_rescale_div ht hk]
  exact h

end Templates

namespace Local

/-! ### Packed families -/

section Packed

/-- A packed list of templates under `V` indexed by a finite type: `PackedList` for an arbitrary
index type. -/
structure PackedFam (g ν b : ℝ) (V : Plane → ℝ) {κ : Type*} [Fintype κ] (Y : κ → Plane → ℝ)
    (c : κ → Plane) (t : κ → ℝ) : Prop where
  t_pos : ∀ i, 0 < t i
  template : ∀ i, IsTemplateAt g ν b 2 (t i) (c i) (Y i)
  sum_le : ∀ y, ∑ i, Y i y ≤ V y
  packed : Packed g t Y

variable {V : Plane → ℝ}

theorem PackedList.fam {m : ℕ} {Y : Fin m → Plane → ℝ} {c : Fin m → Plane} {t : Fin m → ℝ}
    (h : PackedList g ν b V m Y c t) : PackedFam g ν b V Y c t :=
  ⟨h.t_pos, h.template, h.sum_le, h.packed⟩

theorem PackedFam.list {m : ℕ} {Y : Fin m → Plane → ℝ} {c : Fin m → Plane} {t : Fin m → ℝ}
    (h : PackedFam g ν b V Y c t) : PackedList g ν b V m Y c t :=
  ⟨h.t_pos, h.template, h.sum_le, h.packed⟩

variable {κ : Type*} [Fintype κ] {Y : κ → Plane → ℝ} {c : κ → Plane} {t : κ → ℝ}

theorem PackedFam.comp_equiv (h : PackedFam g ν b V Y c t) {κ' : Type*} [Fintype κ']
    (e : κ' ≃ κ) : PackedFam g ν b V (Y ∘ e) (c ∘ e) (t ∘ e) where
  t_pos i := h.t_pos (e i)
  template i := h.template (e i)
  sum_le y := by
    have := h.sum_le y
    rwa [← Equiv.sum_comp e (fun i => Y i y)] at this
  packed i j hij y y' hy hy' := h.packed (e i) (e j) (e.injective.ne hij) y y' hy hy'

/-- A packed family gives a packed list with the same weight `Σ t_i^r`. -/
theorem PackedFam.exists_list (h : PackedFam g ν b V Y c t) :
    ∃ (m : ℕ) (Y' : Fin m → Plane → ℝ) (c' : Fin m → Plane) (t' : Fin m → ℝ),
      PackedList g ν b V m Y' c' t' ∧ ∑ i, t' i ^ r g = ∑ i, t i ^ r g := by
  set e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, Y ∘ e, c ∘ e, t ∘ e, (h.comp_equiv e).list, ?_⟩
  exact Equiv.sum_comp e (fun i => t i ^ r g)

theorem PackedFam.mono (h : PackedFam g ν b V Y c t) {V' : Plane → ℝ} (hV : ∀ y, V y ≤ V' y) :
    PackedFam g ν b V' Y c t :=
  ⟨h.t_pos, h.template, fun y => (h.sum_le y).trans (hV y), h.packed⟩

/-- A sublist of a packed list is packed. -/
theorem PackedFam.restrict (h : PackedFam g ν b V Y c t) (s : Finset κ) :
    PackedFam g ν b V (fun i : s => Y i) (fun i : s => c i) (fun i : s => t i) where
  t_pos i := h.t_pos i
  template i := h.template i
  sum_le y := by
    refine le_trans ?_ (h.sum_le y)
    rw [Finset.sum_coe_sort s (fun i => Y i y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ => (h.template i).nonneg (h.t_pos i) y
  packed i j hij y y' hy hy' :=
    h.packed i j (fun e => hij (Subtype.ext e)) y y' hy hy'

/-- `Σ_i 𝒫(Y_i) ≤ 𝒫(Σ_i Y_i)` for potentials. -/
theorem sum_price_le_price_sum (hg : 0 < g) {ι : Type*} (s : Finset ι) {X : ι → Plane → ℝ}
    (hX : ∀ i, IsPot g (X i)) : ∑ i ∈ s, price g (X i) ≤ price g (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact price_nonneg fun _ => le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [price_add_le hg (hX a) (Disks.isPot_finset_sum s fun i _ => hX i)]

/-- The weight of a packed list under a potential `V` is at most `𝒫(V)`. -/
theorem PackedFam.sum_rpow_le_price (hg : 0 < g) (hV : IsPot g V)
    (h : PackedFam g ν b V Y c t) : ∑ i, t i ^ r g ≤ price g V := by
  have hY : ∀ i, IsPot g (Y i) := fun i => (h.template i).isPot hg (h.t_pos i)
  have hS : IsPot g (∑ i, Y i) := Disks.isPot_finset_sum _ fun i _ => hY i
  calc ∑ i, t i ^ r g ≤ ∑ i, price g (Y i) :=
        Finset.sum_le_sum fun i _ => (h.template i).rpow_le_price hg (h.t_pos i)
    _ ≤ price g (∑ i, Y i) := sum_price_le_price_sum hg _ hY
    _ ≤ price g V := price_mono hg hS.nonneg hV.memLp hV.nonneg
        (fun y => by rw [Finset.sum_apply]; exact h.sum_le y) hS.measurable.aestronglyMeasurable

/-- Dilations act on packed lists: in units of momentum `k`, poles `t_i/k`, centres `k c_i`. -/
theorem PackedFam.dilate {k : ℝ} (hk : 0 < k) (h : PackedFam g ν b V Y c t) :
    PackedFam g ν b (rescale k 0 V) (fun i => rescale k 0 (Y i)) (fun i => k • c i)
      (fun i => t i / k) where
  t_pos i := div_pos (h.t_pos i) hk
  template i := (h.template i).dilate (h.t_pos i) hk
  sum_le y := by
    simp only [LTFixedRank.rescale, zero_add]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum_le _) (by positivity)
  packed i j hij y y' hy hy' := by
    simp only [LTFixedRank.rescale, zero_add, ne_eq, mul_eq_zero, not_or] at hy hy'
    obtain ⟨h1, h2⟩ := h.packed i j hij _ _ hy.2 hy'.2
    have hd : dist (k⁻¹ • y) (k⁻¹ • y') = k⁻¹ * dist y y' := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hk).le]
    rw [hd] at h1 h2
    refine ⟨?_, fun hl => ?_⟩
    · rw [max_div_div_right hk.le, div_eq_mul_inv]
      linarith [show max (t i) (t j) * (k⁻¹ * dist y y') =
        max (t i) (t j) * k⁻¹ * dist y y' by ring]
    · rw [div_div_div_cancel_right₀ hk.ne'] at hl
      rw [min_div_div_right hk.le, div_eq_mul_inv]
      linarith [h2 hl, show min (t i) (t j) * (k⁻¹ * dist y y') =
        min (t i) (t j) * k⁻¹ * dist y y' by ring]

end Packed

/-! ### The supremum `𝒜` -/

section Sup

variable {V : Plane → ℝ}

/-- `𝒜(V)`: the supremum of `Σ t_i^r` over packed lists of templates under `V`
(paper, lines 1011–1013). -/
def tmplSup (g ν b : ℝ) (V : Plane → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (m : ℕ) (Y : Fin m → Plane → ℝ) (c : Fin m → Plane) (t : Fin m → ℝ),
    PackedList g ν b V m Y c t ∧ s = ∑ i, t i ^ r g}

theorem tmplSup_nonempty (hV0 : ∀ y, 0 ≤ V y) :
    {s : ℝ | ∃ (m : ℕ) (Y : Fin m → Plane → ℝ) (c : Fin m → Plane) (t : Fin m → ℝ),
      PackedList g ν b V m Y c t ∧ s = ∑ i, t i ^ r g}.Nonempty :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, fun y => by simpa using hV0 y,
      fun i => i.elim0⟩, by simp⟩

theorem tmplSup_bddAbove (hg : 0 < g) (hV : IsPot g V) :
    BddAbove {s : ℝ | ∃ (m : ℕ) (Y : Fin m → Plane → ℝ) (c : Fin m → Plane) (t : Fin m → ℝ),
      PackedList g ν b V m Y c t ∧ s = ∑ i, t i ^ r g} :=
  ⟨price g V, by
    rintro _ ⟨m, Y, c, t, h, rfl⟩
    exact h.fam.sum_rpow_le_price hg hV⟩

theorem PackedFam.le_tmplSup (hg : 0 < g) (hV : IsPot g V) {κ : Type*} [Fintype κ]
    {Y : κ → Plane → ℝ} {c : κ → Plane} {t : κ → ℝ} (h : PackedFam g ν b V Y c t) :
    ∑ i, t i ^ r g ≤ tmplSup g ν b V := by
  obtain ⟨m, Y', c', t', h', he⟩ := h.exists_list
  rw [← he]
  exact le_csSup (tmplSup_bddAbove hg hV) ⟨m, Y', c', t', h', rfl⟩

theorem tmplSup_nonneg (hg : 0 < g) (hV : IsPot g V) : 0 ≤ tmplSup g ν b V := by
  obtain ⟨s, m, Y, c, t, h, rfl⟩ := tmplSup_nonempty (g := g) (ν := ν) (b := b) hV.nonneg
  refine le_trans ?_ (h.fam.le_tmplSup hg hV)
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h.t_pos i).le _

theorem tmplSup_le_price (hg : 0 < g) (hV : IsPot g V) : tmplSup g ν b V ≤ price g V :=
  csSup_le (tmplSup_nonempty hV.nonneg) (by
    rintro _ ⟨m, Y, c, t, h, rfl⟩
    exact h.fam.sum_rpow_le_price hg hV)

/-- A packed list of weight close to `𝒜(V)`. -/
theorem exists_lt_tmplSup (hV0 : ∀ y, 0 ≤ V y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (Y : Fin m → Plane → ℝ) (c : Fin m → Plane) (t : Fin m → ℝ),
      PackedList g ν b V m Y c t ∧ tmplSup g ν b V - δ < ∑ i, t i ^ r g := by
  obtain ⟨_, ⟨m, Y, c, t, h, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (tmplSup_nonempty hV0) (sub_lt_self (tmplSup g ν b V) hδ)
  exact ⟨m, Y, c, t, h, hlt⟩

/-- `𝒜(V) ≤ c` as soon as every packed list under `V` has weight at most `c`. -/
theorem tmplSup_le (hV0 : ∀ y, 0 ≤ V y) {c : ℝ}
    (h : ∀ (m : ℕ) (Y : Fin m → Plane → ℝ) (c' : Fin m → Plane) (t : Fin m → ℝ),
      PackedList g ν b V m Y c' t → ∑ i, t i ^ r g ≤ c) : tmplSup g ν b V ≤ c :=
  csSup_le (tmplSup_nonempty hV0) (by
    rintro _ ⟨m, Y, c', t, hl, rfl⟩
    exact h m Y c' t hl)

theorem tmplSup_mono (hg : 0 < g) {V' : Plane → ℝ} (hV0 : ∀ y, 0 ≤ V y) (hV' : IsPot g V')
    (hVV' : ∀ y, V y ≤ V' y) : tmplSup g ν b V ≤ tmplSup g ν b V' :=
  tmplSup_le hV0 fun _ _ _ _ h => (h.fam.mono hVV').le_tmplSup hg hV'

theorem rescale_inv_rescale_zero {k : ℝ} (hk : 0 < k) (V : Plane → ℝ) :
    rescale k⁻¹ 0 (rescale k 0 V) = V := by
  have := rescale_rescale_inv (inv_pos.2 hk) V
  rwa [inv_inv] at this

theorem tmplSup_rescale_ge (hg : 0 < g) {k : ℝ} (hk : 0 < k) (hV : IsPot g V) :
    k ^ (-r g) * tmplSup g ν b V ≤ tmplSup g ν b (rescale k 0 V) := by
  have hkr : 0 < k ^ (-r g) := Real.rpow_pos_of_pos hk _
  rw [← le_div_iff₀' hkr]
  refine tmplSup_le hV.nonneg fun m Y c t h => ?_
  rw [le_div_iff₀' hkr, Finset.mul_sum]
  refine le_of_eq_of_le ?_ ((h.fam.dilate hk).le_tmplSup hg (isPot_rescale hg hV hk 0))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.div_rpow (h.t_pos i).le hk.le, Real.rpow_neg hk.le, div_eq_mul_inv, mul_comm]

/-- `𝒜(V_k) = k^{-r} 𝒜(V)`. -/
theorem tmplSup_rescale (hg : 0 < g) {k : ℝ} (hk : 0 < k) (hV : IsPot g V) :
    tmplSup g ν b (rescale k 0 V) = k ^ (-r g) * tmplSup g ν b V := by
  refine le_antisymm ?_ (tmplSup_rescale_ge hg hk hV)
  have h := tmplSup_rescale_ge (ν := ν) (b := b) hg (inv_pos.2 hk) (isPot_rescale hg hV hk 0)
  rw [rescale_inv_rescale_zero hk, Real.inv_rpow hk.le, Real.rpow_neg hk.le, inv_inv] at h
  have hkr : 0 < k ^ r g := Real.rpow_pos_of_pos hk _
  rw [Real.rpow_neg hk.le, ← div_eq_inv_mul, le_div_iff₀' hkr]
  exact h

end Sup

/-! ### The minorant `Π` -/

section Inf

variable {B : ℝ} {V : Plane → ℝ}

/-- `Π(V) = inf_{0 ≤ W ≤ V} [𝒜(W) + B(𝒫(V) - 𝒫(W))]` (paper, line 1023). -/
def tmplInf (g ν b B : ℝ) (V : Plane → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ W : Plane → ℝ, IsPot g W ∧ (∀ y, W y ≤ V y) ∧
    s = tmplSup g ν b W + B * (price g V - price g W)}

theorem tmplInf_nonempty (hV0 : ∀ y, 0 ≤ V y) :
    {s : ℝ | ∃ W : Plane → ℝ, IsPot g W ∧ (∀ y, W y ≤ V y) ∧
      s = tmplSup g ν b W + B * (price g V - price g W)}.Nonempty :=
  ⟨_, 0, isPot_zero, hV0, rfl⟩

theorem tmplInf_bddBelow (hg : 0 < g) (hB : 0 ≤ B) (hV : IsPot g V) :
    BddBelow {s : ℝ | ∃ W : Plane → ℝ, IsPot g W ∧ (∀ y, W y ≤ V y) ∧
      s = tmplSup g ν b W + B * (price g V - price g W)} :=
  ⟨0, by
    rintro _ ⟨W, hW, hWV, rfl⟩
    have h1 := tmplSup_nonneg (ν := ν) (b := b) hg hW
    have h2 := price_mono hg hW.nonneg hV.memLp hV.nonneg hWV hW.measurable.aestronglyMeasurable
    nlinarith⟩

theorem tmplInf_le (hg : 0 < g) (hB : 0 ≤ B) (hV : IsPot g V) {W : Plane → ℝ} (hW : IsPot g W)
    (hWV : ∀ y, W y ≤ V y) :
    tmplInf g ν b B V ≤ tmplSup g ν b W + B * (price g V - price g W) :=
  csInf_le (tmplInf_bddBelow hg hB hV) ⟨W, hW, hWV, rfl⟩

theorem le_tmplInf (hV0 : ∀ y, 0 ≤ V y) {c : ℝ}
    (h : ∀ W : Plane → ℝ, IsPot g W → (∀ y, W y ≤ V y) →
      c ≤ tmplSup g ν b W + B * (price g V - price g W)) : c ≤ tmplInf g ν b B V :=
  le_csInf (tmplInf_nonempty hV0) (by
    rintro _ ⟨W, hW, hWV, rfl⟩
    exact h W hW hWV)

theorem tmplInf_nonneg (hg : 0 < g) (hB : 0 ≤ B) (hV : IsPot g V) : 0 ≤ tmplInf g ν b B V :=
  le_tmplInf hV.nonneg fun W hW hWV => by
    have h1 := tmplSup_nonneg (ν := ν) (b := b) hg hW
    have h2 := price_mono hg hW.nonneg hV.memLp hV.nonneg hWV hW.measurable.aestronglyMeasurable
    nlinarith

theorem tmplInf_le_tmplSup (hg : 0 < g) (hB : 0 ≤ B) (hV : IsPot g V) :
    tmplInf g ν b B V ≤ tmplSup g ν b V := by
  have h := tmplInf_le (ν := ν) (b := b) hg hB hV hV fun _ => le_rfl
  rwa [sub_self, mul_zero, add_zero] at h

theorem tmplInf_zero (hg : 0 < g) (hB : 0 ≤ B) : tmplInf g ν b B 0 = 0 := by
  refine le_antisymm ?_ (tmplInf_nonneg hg hB isPot_zero)
  refine (tmplInf_le_tmplSup hg hB isPot_zero).trans ?_
  exact (tmplSup_le_price hg isPot_zero).trans_eq (price_eq_zero_of_ae hg (ae_eq_refl _))

/-- `𝒫(V') - 𝒫(W ∧ V') ≤ 𝒫(V) - 𝒫(W)` for `V' ≤ V` and `W ≤ V`. -/
theorem price_sub_min_le (hg : 0 < g) {V' W : Plane → ℝ} (hV : IsPot g V) (hV' : IsPot g V')
    (hW : IsPot g W) (hV'V : ∀ y, V' y ≤ V y) (hWV : ∀ y, W y ≤ V y) :
    price g V' - price g (fun y => min (W y) (V' y)) ≤ price g V - price g W := by
  have hM : IsPot g fun y => min (W y) (V' y) :=
    hV'.of_le (hW.measurable.min hV'.measurable) (fun y => le_min (hW.nonneg y) (hV'.nonneg y))
      fun y => min_le_right _ _
  have hVi := integrable_rpow_p hg hV.nonneg hV.memLp
  have hV'i := integrable_rpow_p hg hV'.nonneg hV'.memLp
  have hWi := integrable_rpow_p hg hW.nonneg hW.memLp
  have hMi := integrable_rpow_p hg hM.nonneg hM.memLp
  rw [price_eq, price_eq, price_eq, price_eq, ← mul_sub, ← mul_sub, ← integral_sub hV'i hMi,
    ← integral_sub hVi hWi]
  refine mul_le_mul_of_nonneg_left (integral_mono (hV'i.sub hMi) (hVi.sub hWi) fun y => ?_)
    (L1_nonneg g)
  have hp := (p_pos hg).le
  simp only
  by_cases h : W y ≤ V' y
  · rw [min_eq_left h]
    linarith [Real.rpow_le_rpow (hV'.nonneg y) (hV'V y) hp]
  · rw [min_eq_right (le_of_not_ge h), sub_self]
    linarith [Real.rpow_le_rpow (hW.nonneg y) (hWV y) hp]

/-- `Π` is monotone. -/
theorem tmplInf_mono (hg : 0 < g) (hB : 0 ≤ B) {V' : Plane → ℝ} (hV : IsPot g V)
    (hV' : IsPot g V') (hV'V : ∀ y, V' y ≤ V y) : tmplInf g ν b B V' ≤ tmplInf g ν b B V := by
  refine le_tmplInf hV.nonneg fun W hW hWV => ?_
  have hM : IsPot g fun y => min (W y) (V' y) :=
    hV'.of_le (hW.measurable.min hV'.measurable) (fun y => le_min (hW.nonneg y) (hV'.nonneg y))
      fun y => min_le_right _ _
  have hM' : ∀ y, min (W y) (V' y) ≤ W y := fun y => min_le_left _ _
  calc tmplInf g ν b B V'
      ≤ tmplSup g ν b (fun y => min (W y) (V' y)) +
          B * (price g V' - price g (fun y => min (W y) (V' y))) :=
        tmplInf_le hg hB hV' hM fun y => min_le_right _ _
    _ ≤ tmplSup g ν b W + B * (price g V - price g W) :=
        add_le_add (tmplSup_mono hg hM.nonneg hW hM')
          (mul_le_mul_of_nonneg_left (price_sub_min_le hg hV hV' hW hV'V hWV) hB)

/-- For `V' ≤ V`: `Π(V) ≤ Π(V') + B(𝒫(V) - 𝒫(V'))`. -/
theorem tmplInf_le_add (hg : 0 < g) (hB : 0 ≤ B) {V' : Plane → ℝ} (hV : IsPot g V)
    (hV' : IsPot g V') (hV'V : ∀ y, V' y ≤ V y) :
    tmplInf g ν b B V ≤ tmplInf g ν b B V' + B * (price g V - price g V') := by
  rw [← sub_le_iff_le_add]
  refine le_tmplInf hV'.nonneg fun W hW hWV' => ?_
  have h := tmplInf_le (ν := ν) (b := b) hg hB hV hW fun y => (hWV' y).trans (hV'V y)
  linarith

/-- `Π` is `B`-Lipschitz in `𝒟`. -/
theorem abs_tmplInf_sub_le (hg : 0 < g) (hB : 0 ≤ B) {V' : Plane → ℝ} (hV : IsPot g V)
    (hV' : IsPot g V') :
    |tmplInf g ν b B V - tmplInf g ν b B V'| ≤ B * priceDist g V V' := by
  set M : Plane → ℝ := fun y => min (V y) (V' y) with hMdef
  have hM : IsPot g M :=
    hV.of_le (hV.measurable.min hV'.measurable) (fun y => le_min (hV.nonneg y) (hV'.nonneg y))
      fun y => min_le_left _ _
  have hMV : ∀ y, M y ≤ V y := fun y => min_le_left _ _
  have hMV' : ∀ y, M y ≤ V' y := fun y => min_le_right _ _
  have h1 := tmplInf_le_add (ν := ν) (b := b) hg hB hV hM hMV
  have h2 := tmplInf_le_add (ν := ν) (b := b) hg hB hV' hM hMV'
  have h3 := tmplInf_mono (ν := ν) (b := b) hg hB hV hM hMV
  have h4 := tmplInf_mono (ν := ν) (b := b) hg hB hV' hM hMV'
  -- `𝒟(V, M) + 𝒟(V', M) = 𝒟(V, V')`
  have hd1 := priceDist_eq_sub_of_le hg hV.nonneg hV.memLp hM.nonneg hM.memLp hMV
  have hd2 := priceDist_eq_sub_of_le hg hV'.nonneg hV'.memLp hM.nonneg hM.memLp hMV'
  have hsum : priceDist g V M + priceDist g V' M ≤ priceDist g V V' := by
    have hVi := integrable_rpow_p hg hV.nonneg hV.memLp
    have hV'i := integrable_rpow_p hg hV'.nonneg hV'.memLp
    have hMi := integrable_rpow_p hg hM.nonneg hM.memLp
    have hI1 : Integrable fun x => |V x ^ p g - M x ^ p g| := (hVi.sub hMi).abs
    have hI2 : Integrable fun x => |V' x ^ p g - M x ^ p g| := (hV'i.sub hMi).abs
    rw [priceDist, priceDist, priceDist, ← mul_add, ← integral_add hI1 hI2]
    refine mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae (Eventually.of_forall
      fun y => ?_))) (L1_nonneg g)
    have hp := (p_pos hg).le
    simp only [hMdef]
    by_cases h : V y ≤ V' y
    · rw [min_eq_left h, sub_self, abs_zero, zero_add, abs_sub_comm]
    · rw [min_eq_right (le_of_not_ge h), sub_self, abs_zero, add_zero]
  have hD1 := priceDist_nonneg g V' M
  have hD2 := priceDist_nonneg g V M
  rw [abs_le]
  constructor <;> nlinarith

/-- `Π(V_k) = k^{-r} Π(V)`. -/
theorem tmplInf_rescale (hg : 0 < g) (hB : 0 ≤ B) {k : ℝ} (hk : 0 < k) (hV : IsPot g V) :
    tmplInf g ν b B (rescale k 0 V) = k ^ (-r g) * tmplInf g ν b B V := by
  have hkr : 0 < k ^ (-r g) := Real.rpow_pos_of_pos hk _
  have hVk := isPot_rescale hg hV hk 0
  have hle : ∀ {k : ℝ}, 0 < k → ∀ {V : Plane → ℝ}, IsPot g V →
      k ^ (-r g) * tmplInf g ν b B V ≤ tmplInf g ν b B (rescale k 0 V) := by
    intro k hk V hV
    have hkr : 0 < k ^ (-r g) := Real.rpow_pos_of_pos hk _
    have hVk := isPot_rescale hg hV hk 0
    refine le_tmplInf hVk.nonneg fun W hW hWV => ?_
    set W₀ := rescale k⁻¹ 0 W with hW₀
    have hW₀p : IsPot g W₀ := isPot_rescale hg hW (inv_pos.2 hk) 0
    have hWeq : rescale k 0 W₀ = W := rescale_rescale_inv hk W
    have hW₀V : ∀ y, W₀ y ≤ V y := by
      intro y
      have h1 := hWV (k • y)
      rw [← hWeq] at h1
      simp only [LTFixedRank.rescale, zero_add, smul_smul, inv_mul_cancel₀ hk.ne',
        one_smul] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    have h := tmplInf_le (ν := ν) (b := b) hg hB hV hW₀p hW₀V
    have e1 : tmplSup g ν b W = k ^ (-r g) * tmplSup g ν b W₀ := by
      rw [← hWeq, tmplSup_rescale hg hk hW₀p]
    have e2 : price g W = k ^ (-r g) * price g W₀ := by
      rw [← hWeq, price_rescale hk 0 hW₀p.nonneg]
    have e3 : price g (rescale k 0 V) = k ^ (-r g) * price g V := price_rescale hk 0 hV.nonneg
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left h hkr.le
    linarith
  refine le_antisymm ?_ (hle hk hV)
  have h := hle (inv_pos.2 hk) hVk
  rw [rescale_inv_rescale_zero hk, Real.inv_rpow hk.le, Real.rpow_neg hk.le, inv_inv] at h
  have hkr' : 0 < k ^ r g := Real.rpow_pos_of_pos hk _
  rw [Real.rpow_neg hk.le, ← div_eq_inv_mul, le_div_iff₀' hkr']
  exact h

end Inf

end Local

end LTSmallExp
