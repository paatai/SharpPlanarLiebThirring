import LTFixedRank.Tree.Split.ChildConstruct

/-!
# Geometry of one child in the equality case

Paper, Section 6.3, first paragraph (l.714–716). For a wide node `P` (`L → ∞`) with equality
structure `E` and a class `y`:

* `ChildGeom.eL = L · err + 1`: the error budget `e_L ≥ 1` of the unscaled log matches
  (`abs_log_sep_sub_le`, `abs_log_root_sub_le`, `log_dist_ge`); `e_L = M_L √(err + 1/L)`, so
  `e_L ≪ M_L ≪ L` (`eventually_eL_le_buffer`, `eventually_buffer_le`);
* the assigned ranks: `x_{|F|} = x_{|F|+|G|-1} = y` (`x_off_eq`, `x_top_eq`), hence
  `log(H/w⁺)` and `log(H/w)` are `yL ± e_L`;
* `child_window_subset`: the child window `[log w - 1, log w⁺ + M_L]` lies in the parent window.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ChildGeom

open ChildData TreeNode

variable (P : TreeNode C) (E : WideEq P) (y : ℝ)

/-- The error budget `e_L = L · err + 1`. -/
def eL (n : ℕ) : ℝ := P.width n * errN P E n + 1

theorem errN_nonneg (n : ℕ) : 0 ≤ errN P E n := by
  unfold errN; positivity

theorem tendsto_errN : Tendsto (errN P E) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h1 : Tendsto (fun n => ∑ a, |P.nl n a - E.l a|) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin P.sites.card))
      fun a _ => ((E.tendsto_l a).sub_const (E.l a)).abs
    simpa using this
  have h2 : Tendsto (fun n => ∑ a, |P.nx n a - E.x a|) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin P.sites.card))
      fun a _ => ((E.tendsto_x a).sub_const (E.x a)).abs
    simpa using this
  have h3 : Tendsto (fun n => ∑ a, ∑ b, |P.nd n a b - E.d a b|) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin P.sites.card)) fun a _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin P.sites.card))
        fun b _ => ((E.tendsto_d a b).sub_const (E.d a b)).abs
    simpa using this
  have := (h1.add h2).add h3
  simp only [add_zero] at this
  exact this

variable {P} (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
include hL

theorem eventually_width_pos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.width n :=
  hL.eventually_gt_atTop 0

/-- `√(err + 1/L) → 0`. -/
theorem tendsto_sqrt_err : Tendsto (fun n => Real.sqrt (errN P E n + (P.width n)⁻¹))
    (𝔘 : Filter ℕ) (𝓝 0) := by
  have h : Tendsto (fun n => errN P E n + (P.width n)⁻¹) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (tendsto_errN P E).add hL.inv_tendsto_atTop
    simpa using this
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at this
  exact this

omit hL in
/-- `e_L = M_L √(err + 1/L)`. -/
theorem eL_eq_buffer_mul {n : ℕ} (hn : 0 < P.width n) :
    eL P E n = buffer P E n * Real.sqrt (errN P E n + (P.width n)⁻¹) := by
  unfold eL buffer
  rw [mul_assoc, Real.mul_self_sqrt (by have := errN_nonneg P E n; positivity)]
  field_simp

/-- `e_L ≤ ε M_L` eventually. -/
theorem eventually_eL_le_buffer {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), eL P E n ≤ ε * buffer P E n := by
  filter_upwards [eventually_width_pos hL, (tendsto_order.1 (tendsto_sqrt_err E hL)).2 ε hε]
    with n hn hs
  rw [eL_eq_buffer_mul E hn, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (by unfold buffer; positivity)

/-- `M_L ≤ ε L` eventually. -/
theorem eventually_buffer_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), buffer P E n ≤ ε * P.width n := by
  filter_upwards [eventually_width_pos hL, (tendsto_order.1 (tendsto_sqrt_err E hL)).2 ε hε]
    with n hn hs
  unfold buffer
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le hn.le

/-- `e_L ≤ ε L` eventually. -/
theorem eventually_eL_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), eL P E n ≤ ε * P.width n := by
  filter_upwards [eventually_eL_le_buffer E hL one_pos, eventually_buffer_le E hL hε] with n h1 h2
  linarith

omit hL in
theorem one_le_eL {n : ℕ} (hn : 0 < P.width n) : 1 ≤ eL P E n := by
  have := errN_nonneg P E n
  unfold eL; nlinarith

omit hL in
theorem abs_le_errN_l (n : ℕ) (a : Fin P.sites.card) : |P.nl n a - E.l a| ≤ errN P E n := by
  unfold errN
  have h1 : |P.nl n a - E.l a| ≤ ∑ a, |P.nl n a - E.l a| :=
    Finset.single_le_sum (f := fun a => |P.nl n a - E.l a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ a, |P.nx n a - E.x a| := by positivity
  have h3 : 0 ≤ ∑ a, ∑ b, |P.nd n a b - E.d a b| := by positivity
  linarith

omit hL in
theorem abs_le_errN_x (n : ℕ) (a : Fin P.sites.card) : |P.nx n a - E.x a| ≤ errN P E n := by
  unfold errN
  have h1 : |P.nx n a - E.x a| ≤ ∑ a, |P.nx n a - E.x a| :=
    Finset.single_le_sum (f := fun a => |P.nx n a - E.x a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ a, |P.nl n a - E.l a| := by positivity
  have h3 : 0 ≤ ∑ a, ∑ b, |P.nd n a b - E.d a b| := by positivity
  linarith

omit hL in
theorem abs_le_errN_d (n : ℕ) (a b : Fin P.sites.card) :
    |P.nd n a b - E.d a b| ≤ errN P E n := by
  unfold errN
  have h1 : |P.nd n a b - E.d a b| ≤ ∑ b, |P.nd n a b - E.d a b| :=
    Finset.single_le_sum (f := fun b => |P.nd n a b - E.d a b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)
  have h1' : ∑ b, |P.nd n a b - E.d a b| ≤ ∑ a, ∑ b, |P.nd n a b - E.d a b| :=
    Finset.single_le_sum (f := fun a => ∑ b, |P.nd n a b - E.d a b|)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ a, |P.nl n a - E.l a| := by positivity
  have h3 : 0 ≤ ∑ a, |P.nx n a - E.x a| := by positivity
  linarith

omit hL in
private theorem abs_sub_mul_le {L v w e : ℝ} (hL : 0 < L) (h : |v / L - w| ≤ e) :
    |v - w * L| ≤ L * e + 1 := by
  have : v - w * L = L * (v / L - w) := by field_simp
  rw [this, abs_mul, abs_of_pos hL]
  nlinarith [mul_le_mul_of_nonneg_left h hL.le]

/-- `|log(H/p_a) - l_a L| ≤ e_L`. -/
theorem abs_log_sep_sub_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a : Fin P.sites.card,
    |Real.log (P.root n 1 / P.sep n (P.site a)) - E.l a * P.width n| ≤ eL P E n := by
  filter_upwards [eventually_width_pos hL] with n hn a
  exact abs_sub_mul_le hn (abs_le_errN_l E n a)

/-- `|log(H/H_{a+1}) - x_a L| ≤ e_L`. -/
theorem abs_log_root_sub_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a : Fin P.sites.card,
    |Real.log (P.root n 1 / P.root n (a + 1)) - E.x a * P.width n| ≤ eL P E n := by
  filter_upwards [eventually_width_pos hL] with n hn a
  exact abs_sub_mul_le hn (abs_le_errN_x E n a)

omit hL in
theorem d_le_two (a b : Fin P.sites.card) : E.d a b ≤ 2 := by
  refine le_of_tendsto' (E.tendsto_d a b) fun n => ?_
  unfold TreeNode.nd
  split_ifs
  · norm_num
  · exact min_le_right _ _

/-- `log(H D_ab) ≥ max(l_a, l_b) L - e_L` for `a ≠ b`. -/
theorem log_dist_ge : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b : Fin P.sites.card, a ≠ b →
    max (E.l a) (E.l b) * P.width n - eL P E n ≤ Real.log (P.root n 1 * P.dist n a b) := by
  filter_upwards [eventually_width_pos hL] with n hn a b hab
  have hd := E.d_ge a b hab
  have he := abs_le_errN_d E n a b
  have h1 := one_le_eL E hn
  unfold TreeNode.nd at he
  rw [ite_eq_right_iff.2 (fun h => absurd h hab)] at he
  set v := Real.log (P.root n 1 * P.dist n a b)
  by_cases hv : v / P.width n ≤ 2
  · rw [min_eq_left hv] at he
    have := abs_sub_mul_le hn he
    have hmax : max (E.l a) (E.l b) * P.width n ≤ E.d a b * P.width n :=
      mul_le_mul_of_nonneg_right hd hn.le
    unfold eL
    linarith [(abs_le.1 this).1]
  · push Not at hv
    have h2 := d_le_two E a b
    have : 2 * P.width n < v := by rwa [lt_div_iff₀ hn] at hv
    have hmax : max (E.l a) (E.l b) * P.width n ≤ 2 * P.width n :=
      mul_le_mul_of_nonneg_right (hd.trans h2) hn.le
    linarith

/-! ### The assigned ranks -/

omit hL in
theorem card_x_lt_eq : (Finset.univ.filter (E.x · < y)).card = off P E y := by
  obtain ⟨σ, hσ⟩ := E.perm
  unfold off
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩; rwa [hσ]
  · intro ha; exact ⟨σ.symm a, by rw [← hσ, Equiv.apply_symm_apply]; exact ha, by simp⟩

omit hL in
theorem card_x_le_eq : (Finset.univ.filter (E.x · ≤ y)).card =
    (Finset.univ.filter (E.l · ≤ y)).card := by
  obtain ⟨σ, hσ⟩ := E.perm
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩; rwa [hσ]
  · intro ha; exact ⟨σ.symm a, by rw [← hσ, Equiv.apply_symm_apply]; exact ha, by simp⟩

omit hL in
theorem off_lt_card_le (hy : y ∈ Finset.univ.image E.l) :
    off P E y < (Finset.univ.filter (E.l · ≤ y)).card := by
  unfold off
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hy
  refine Finset.card_lt_card ⟨fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.le, ?_⟩
  intro h
  have := h (show a ∈ Finset.univ.filter (E.l · ≤ y) by simp [ha])
  simp [ha] at this

omit hL in
theorem card_le_le_card : (Finset.univ.filter (E.l · ≤ y)).card ≤ P.sites.card := by
  refine (Finset.card_le_univ _).trans ?_
  simp

omit hL in
/-- `x_{|F|} = x_{|F|+|G|-1} = y` (the top and bottom assigned ranks). -/
theorem x_off_top_eq (hy : y ∈ Finset.univ.image E.l) :
    E.x ⟨off P E y, (off_lt_card_le E y hy).trans_le (card_le_le_card E y)⟩ = y ∧
      E.x ⟨(Finset.univ.filter (E.l · ≤ y)).card - 1,
        by have := off_lt_card_le E y hy; have := card_le_le_card E y; omega⟩ = y := by
  set N₂ := (Finset.univ.filter (E.l · ≤ y)).card
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hge : y ≤ E.x ⟨off P E y, hlt.trans_le hN⟩ := by
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) ≤ off P E y) ⊆
        Finset.univ.filter (E.x · < y) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_le_of_lt (E.mono (Fin.mk_le_mk.2 hb : b ≤ ⟨off P E y, hlt.trans_le hN⟩)) hc
    have hc1 := Finset.card_le_card hsub
    rw [card_x_lt_eq] at hc1
    have : (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) ≤ off P E y).card =
        off P E y + 1 := by
      rw [show (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) ≤ off P E y) =
        Finset.Iic ⟨off P E y, hlt.trans_le hN⟩ by ext b; simp [Fin.le_def]]
      simp
    omega
  have hle : E.x ⟨N₂ - 1, by omega⟩ ≤ y := by
    by_contra hc
    push Not at hc
    have hsub : Finset.univ.filter (E.x · ≤ y) ⊆
        (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) < N₂ - 1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      by_contra hb'
      push Not at hb'
      have := E.mono (Fin.mk_le_mk.2 hb' : (⟨N₂ - 1, by omega⟩ : Fin P.sites.card) ≤ b)
      linarith
    have hc1 := Finset.card_le_card hsub
    rw [card_x_le_eq] at hc1
    have : (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) < N₂ - 1).card = N₂ - 1 := by
      rw [show (Finset.univ.filter fun b : Fin P.sites.card => (b : ℕ) < N₂ - 1) =
        Finset.Iio ⟨N₂ - 1, by omega⟩ by ext b; simp [Fin.lt_def]]
      simp
    omega
  have hmono := E.mono (Fin.mk_le_mk.2 (by omega : off P E y ≤ N₂ - 1) :
    (⟨off P E y, hlt.trans_le hN⟩ : Fin P.sites.card) ≤ ⟨N₂ - 1, by omega⟩)
  exact ⟨by linarith, by linarith⟩

/-- `|log(H/w⁺) - yL| ≤ e_L` and `|log(H/w) - yL| ≤ e_L`. -/
theorem abs_log_w_sub_le (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    |Real.log (P.root n 1 / wHigh P E y n) - y * P.width n| ≤ eL P E n ∧
      |Real.log (P.root n 1 / wLow P E y n) - y * P.width n| ≤ eL P E n := by
  obtain ⟨h1, h2⟩ := x_off_top_eq E y hy
  filter_upwards [abs_log_root_sub_le E hL] with n hn
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  refine ⟨?_, ?_⟩
  · have := hn ⟨off P E y, hlt.trans_le hN⟩
    rw [h1] at this
    exact this
  · have := hn ⟨(Finset.univ.filter (E.l · ≤ y)).card - 1, by omega⟩
    rw [h2] at this
    have e : ((⟨(Finset.univ.filter (E.l · ≤ y)).card - 1, by omega⟩ : Fin P.sites.card) : ℕ) + 1 =
        (Finset.univ.filter (E.l · ≤ y)).card := by simp; omega
    rw [e] at this
    exact this

omit hL in
theorem root_le_of_le (P : TreeNode C) {n : ℕ}
    (hanti : ∀ k, 1 ≤ k → k < P.sites.card → P.root n (k + 1) ≤ P.root n k) {k₁ k₂ : ℕ}
    (h1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ P.sites.card) : P.root n k₂ ≤ P.root n k₁ := by
  induction k₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (hanti k (by omega) (by omega)).trans (ih (by omega))

/-- **The child window lies in the parent window.** -/
theorem child_window_subset (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    Set.Icc (lo P E y n) (hi P E y n) ⊆ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := by
  filter_upwards [P.hyp.window, P.hyp.root_pos, P.hyp.root_anti,
    eventually_buffer_le E hL one_pos] with n hw hpos hanti hbuf
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hcard : 1 ≤ P.sites.card := by omega
  have hroot1 := hpos 1 le_rfl hcard
  have hrootN := hpos P.sites.card hcard le_rfl
  have hw1 : wLow P E y n ≥ P.root n P.sites.card :=
    root_le_of_le P hanti (by omega) hN le_rfl
  have hw2 : wHigh P E y n ≤ P.root n 1 := root_le_of_le P hanti le_rfl (by omega) (by omega)
  have hwpos : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have hlog1 : Real.log (P.root n P.sites.card) ≤ Real.log (wLow P E y n) :=
    Real.log_le_log hrootN hw1
  have hlog2 : Real.log (wHigh P E y n) ≤ Real.log (P.root n 1) := Real.log_le_log hwpos hw2
  have hwidth : P.width n = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) := by
    unfold TreeNode.width; rw [Real.log_div hroot1.ne' hrootN.ne']
  intro t ht
  constructor
  · have := ht.1; unfold lo at this; linarith [hw.1]
  · have := ht.2; unfold hi at this; linarith [hw.2]

/-- **(g1)**: the child window endpoints lie in the parent window. -/
theorem child_window_le (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    P.hyp.lo n ≤ lo P E y n ∧ hi P E y n ≤ P.hyp.hi n := by
  filter_upwards [child_window_subset E y hL hy, P.hyp.window, P.hyp.root_pos, P.hyp.root_anti,
    eventually_buffer_le E hL one_pos] with n hsub hw hpos hanti hbuf
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hcard : 1 ≤ P.sites.card := by omega
  have hroot1 := hpos 1 le_rfl hcard
  have hrootN := hpos P.sites.card hcard le_rfl
  have hw1 : wLow P E y n ≥ P.root n P.sites.card :=
    root_le_of_le P hanti (by omega) hN le_rfl
  have hw2 : wHigh P E y n ≤ P.root n 1 := root_le_of_le P hanti le_rfl (by omega) (by omega)
  have hwpos : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have hlog1 : Real.log (P.root n P.sites.card) ≤ Real.log (wLow P E y n) :=
    Real.log_le_log hrootN hw1
  have hlog2 : Real.log (wHigh P E y n) ≤ Real.log (P.root n 1) := Real.log_le_log hwpos hw2
  have hwidth : P.width n = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) := by
    unfold TreeNode.width; rw [Real.log_div hroot1.ne' hrootN.ne']
  constructor
  · unfold lo; linarith [hw.1]
  · unfold hi; linarith [hw.2]

/-- **(g3)**: `γ L → 0`. -/
theorem isO1_gamma_width : IsO1 fun n => T.γ n * P.width n := by
  have hsw := P.hyp.small_window
  refine squeeze_zero' ?_ ?_ hsw
  · filter_upwards [eventually_width_pos hL] with n hn
    exact mul_nonneg (T.γ_pos n).le hn.le
  · filter_upwards [P.hyp.window, P.hyp.root_pos, P.hyp.root_anti,
      eventually_width_pos hL] with n hw hpos hanti hn
    have hcard : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
    have hroot1 := hpos 1 le_rfl hcard
    have hrootN := hpos P.sites.card hcard le_rfl
    have hle : P.root n P.sites.card ≤ P.root n 1 := root_le_of_le P hanti le_rfl hcard le_rfl
    have hlog : Real.log (P.root n P.sites.card) ≤ Real.log (P.root n 1) :=
      Real.log_le_log hrootN hle
    have hwidth : P.width n = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) := by
      unfold TreeNode.width; rw [Real.log_div hroot1.ne' hrootN.ne']
    have : P.width n ≤ |P.hyp.lo n| + |P.hyp.hi n| := by
      have := hw.1; have := hw.2
      linarith [le_abs_self (P.hyp.hi n), neg_abs_le (P.hyp.lo n)]
    exact mul_le_mul_of_nonneg_left this (T.γ_pos n).le


/-! ### Distances on the child window -/

omit hL in
theorem site_mem (a : Fin P.sites.card) : P.site a ∈ P.sites := Finset.orderEmbOfFin_mem _ _ _

omit hL in
theorem dist_pos (n : ℕ) {a b : Fin P.sites.card} (hab : a ≠ b) : 0 < P.dist n a b := by
  unfold TreeNode.dist
  refine norm_pos_iff.2 (sub_ne_zero.2 ?_)
  exact P.hyp.pos_ne n _ (site_mem a) _ (site_mem b)
    fun h => hab ((Finset.orderEmbOfFin P.sites rfl).injective h)

/-- On the child window, `log(e^t D_ab) ≥ (max(l_a, l_b) - y) L - 2 e_L - 1`. -/
theorem log_dist_window_ge (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t, lo P E y n ≤ t → ∀ a b : Fin P.sites.card, a ≠ b →
      (max (E.l a) (E.l b) - y) * P.width n - 2 * eL P E n - 1 ≤ t + Real.log (P.dist n a b) := by
  filter_upwards [abs_log_w_sub_le E y hL hy, log_dist_ge E hL, P.hyp.root_pos] with
    n hw hd hpos t ht a b hab
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwl : 0 < wLow P E y n := hpos _ (by omega) hN
  have hD := dist_pos n hab
  have h1 := (abs_le.1 hw.2).2
  rw [Real.log_div hH.ne' hwl.ne'] at h1
  have h2 := hd a b hab
  rw [Real.log_mul hH.ne' hD.ne'] at h2
  unfold lo at ht
  nlinarith

omit hL in
theorem besselK0_le_ell {z : ℝ} (hz : 0 < z) : besselK0 z ≤ 12 * ell z := by
  refine (besselK0_le_exp_ell hz).trans ?_
  have hs : 1 ≤ Real.sqrt (1 + z) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have he : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hl : 0 ≤ ell z := by unfold ell; positivity
  gcongr
  calc Real.exp (-z) * ell z / Real.sqrt (1 + z) ≤ Real.exp (-z) * ell z := div_le_self (by positivity) hs
    _ ≤ 1 * ell z := mul_le_mul_of_nonneg_right he hl
    _ = ell z := one_mul _

omit hL in
theorem ell_le_of_log {z m : ℝ} (_hz : 0 < z) (h : -m ≤ Real.log z) : ell z ≤ 1 + max 0 m := by
  unfold ell
  rw [one_div, Real.log_inv]
  gcongr
  linarith

/-- The ell factor on the child window: `ell(e^t D_ab) ≤ 1 + max 0 ((y - max l) L + 2 e_L + 1)`. -/
theorem ell_window_le (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t, lo P E y n ≤ t → ∀ a b : Fin P.sites.card, a ≠ b →
      ell (Real.exp t * P.dist n a b) ≤
        1 + max 0 ((y - max (E.l a) (E.l b)) * P.width n + 2 * eL P E n + 1) := by
  filter_upwards [log_dist_window_ge E y hL hy] with n hn t ht a b hab
  have hD := dist_pos n hab
  refine ell_le_of_log (by positivity) ?_
  rw [Real.log_mul (Real.exp_pos t).ne' hD.ne', Real.log_exp]
  have := hn t ht a b hab
  linarith

omit hL in
theorem mem_fastSites {f : Fin F.q} :
    f ∈ fastSites P E y ↔ ∃ a, E.l a < y ∧ P.site a = f := by
  unfold fastSites TreeNode.sitesWhere
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

omit hL in
theorem mem_childSites {i : Fin F.q} :
    i ∈ childSites P E y ↔ ∃ a, E.l a = y ∧ P.site a = i := by
  unfold childSites TreeNode.sitesWhere
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl


/-- The fast–child log scale `l = 12 (2 + 2 e_L) = o(L)`. -/
def lscale (Q : TreeNode C) (E' : WideEq Q) (n : ℕ) : ℝ := 12 * (2 + 2 * eL Q E' n)

theorem isO1_lscale_div : IsO1 fun n => lscale P E n / P.width n := by
  have h1 : Tendsto (fun n => (P.width n)⁻¹) (𝔘 : Filter ℕ) (𝓝 0) := hL.inv_tendsto_atTop
  have h2 : Tendsto (fun n => errN P E n) (𝔘 : Filter ℕ) (𝓝 0) := tendsto_errN P E
  have e : ∀ᶠ n in (𝔘 : Filter ℕ), lscale P E n / P.width n =
      24 * (P.width n)⁻¹ + 24 * (errN P E n + (P.width n)⁻¹) := by
    filter_upwards [eventually_width_pos hL] with n hn
    unfold lscale eL; field_simp; ring
  unfold IsO1
  refine Tendsto.congr' (EventuallyEq.symm e) ?_
  have := ((h1.const_mul 24).add ((h2.add h1).const_mul 24))
  simpa using this

/-- **(g2)**: Bessel bounds on the child window. With `K_ab = K₀(e^t D_ab)`: fast–child
`K ≤ l = o(L)`, fast–fast `K ≤ C L`, and the weighted sums
`Σ_{g ∈ F, g ≠ f} K_fg K_gk ≤ C L K_fk`, `Σ_{f ∈ F} K_if K_fk ≤ C l K_ik` (via `(3g)`). -/
theorem child_bessel_bounds (hy : y ∈ Finset.univ.image E.l) :
    ∃ l : ℕ → ℝ, IsO1 (fun n => l n / P.width n) ∧ ∃ Cb, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      (∀ i ∈ childSites P E y, ∀ f ∈ fastSites P E y,
        besselK0 (Real.exp t * ‖C.x n i - C.x n f‖) ≤ l n) ∧
      (∀ f ∈ fastSites P E y, ∀ g ∈ fastSites P E y, f ≠ g →
        besselK0 (Real.exp t * ‖C.x n f - C.x n g‖) ≤ Cb * P.width n) ∧
      (∀ f ∈ fastSites P E y, ∀ k ∈ childSites P E y,
        ∑ g ∈ (fastSites P E y).erase f, besselK0 (Real.exp t * ‖C.x n f - C.x n g‖) *
          besselK0 (Real.exp t * ‖C.x n g - C.x n k‖) ≤
            Cb * P.width n * besselK0 (Real.exp t * ‖C.x n f - C.x n k‖)) ∧
      (∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y, i ≠ k →
        ∑ f ∈ fastSites P E y, besselK0 (Real.exp t * ‖C.x n i - C.x n f‖) *
          besselK0 (Real.exp t * ‖C.x n f - C.x n k‖) ≤
            Cb * l n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) := by
  obtain ⟨C3, hC3, h3g⟩ := besselK0_mul_besselK0_le
  set B := |y| + ∑ a, |E.l a|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨lscale P E, isO1_lscale_div E hL, 12 * (B + 4) + F.q * C3 * (B + 6) + F.q * C3, ?_⟩
  filter_upwards [ell_window_le E y hL hy, eventually_eL_le E hL (show (0 : ℝ) < 1 / 4 by norm_num),
    hL.eventually_ge_atTop 4] with n hell heL hL4 t ht
  set L := P.width n
  have hL0 : 0 < L := by linarith
  have he1 := one_le_eL E hL0
  set u := Real.exp t
  have hu : 0 < u := Real.exp_pos t
  -- ell bounds in index form
  have ell_fc : ∀ a b, E.l a < y → E.l b = y → ell (u * P.dist n a b) ≤ 2 + 2 * eL P E n := by
    intro a b ha hb
    have hab : a ≠ b := fun h => by rw [h] at ha; linarith
    have := hell t ht.1 a b hab
    rw [max_eq_right (by linarith : E.l a ≤ E.l b), hb, sub_self, zero_mul, zero_add] at this
    rwa [max_eq_right (by linarith), show 1 + (2 * eL P E n + 1) = 2 + 2 * eL P E n by ring] at this
  have ell_cf : ∀ a b, E.l a = y → E.l b < y → ell (u * P.dist n a b) ≤ 2 + 2 * eL P E n := by
    intro a b ha hb
    have : P.dist n a b = P.dist n b a := by unfold TreeNode.dist; rw [norm_sub_rev]
    rw [this]; exact ell_fc b a hb ha
  have hlB : ∀ a, |E.l a| ≤ ∑ a, |E.l a| := fun a =>
    Finset.single_le_sum (f := fun a => |E.l a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have ell_ff : ∀ a b, a ≠ b → ell (u * P.dist n a b) ≤ (B + 4) * L := by
    intro a b hab
    have := hell t ht.1 a b hab
    refine this.trans ?_
    have h1 : y - max (E.l a) (E.l b) ≤ B := by
      have := le_max_left (E.l a) (E.l b)
      have := neg_abs_le (E.l a); have := le_abs_self y; have := hlB a
      linarith
    have h2 : 0 ≤ (B + 4) * L := by positivity
    rcases le_total 0 ((y - max (E.l a) (E.l b)) * L + 2 * eL P E n + 1) with h | h
    · rw [max_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_right h1 hL0.le]
    · rw [max_eq_left h]; nlinarith
  have hK : ∀ z, 0 < z → besselK0 z ≤ 12 * ell z := fun z hz => besselK0_le_ell hz
  have hl_le : 2 + 2 * eL P E n ≤ L := by linarith
  have hKpos : ∀ z, 0 ≤ besselK0 z := besselK0_nonneg
  have hcard : ∀ S : Finset (Fin F.q), (S.card : ℝ) ≤ F.q := fun S => by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hq0 : (0 : ℝ) ≤ F.q := by positivity
  -- the (3g) step
  have h3 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      besselK0 (u * P.dist n a b) * besselK0 (u * P.dist n b c) ≤
        C3 * besselK0 (u * P.dist n a c) * (ell (u * P.dist n a b) + ell (u * P.dist n b c)) := by
    intro a b c hab hbc hac
    refine h3g _ _ _ (mul_pos hu (dist_pos n hab)) (mul_pos hu (dist_pos n hbc))
      (mul_pos hu (dist_pos n hac)) ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    unfold TreeNode.dist
    calc ‖C.x n (P.site a) - C.x n (P.site c)‖
        = ‖(C.x n (P.site a) - C.x n (P.site b)) + (C.x n (P.site b) - C.x n (P.site c))‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hconst1 : 12 * (B + 4) ≤ 12 * (B + 4) + F.q * C3 * (B + 6) + F.q * C3 := by
    have : 0 ≤ F.q * C3 * (B + 6) := by positivity
    have : 0 ≤ (F.q : ℝ) * C3 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi f hf
    obtain ⟨a, ha, rfl⟩ := (mem_childSites E y).1 hi
    obtain ⟨b, hb, rfl⟩ := (mem_fastSites E y).1 hf
    have hab : a ≠ b := fun h => by rw [h] at ha; linarith
    have := hK _ (mul_pos hu (dist_pos n hab))
    have := ell_cf a b ha hb
    unfold lscale
    change besselK0 (u * P.dist n a b) ≤ _
    linarith
  · intro f hf g hg hfg
    obtain ⟨a, ha, rfl⟩ := (mem_fastSites E y).1 hf
    obtain ⟨b, hb, rfl⟩ := (mem_fastSites E y).1 hg
    have hab : a ≠ b := fun h => hfg (by rw [h])
    have h1 := hK _ (mul_pos hu (dist_pos n hab))
    have h2 := ell_ff a b hab
    change besselK0 (u * P.dist n a b) ≤ _
    calc besselK0 (u * P.dist n a b) ≤ 12 * ((B + 4) * L) := h1.trans (by linarith)
      _ = 12 * (B + 4) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst1 hL0.le
  · intro f hf k hk
    obtain ⟨a, ha, rfl⟩ := (mem_fastSites E y).1 hf
    obtain ⟨c, hc, rfl⟩ := (mem_childSites E y).1 hk
    have hac : a ≠ c := fun h => by rw [h] at ha; linarith
    have hterm : ∀ g ∈ (fastSites P E y).erase (P.site a),
        besselK0 (u * ‖C.x n (P.site a) - C.x n g‖) * besselK0 (u * ‖C.x n g - C.x n (P.site c)‖) ≤
          C3 * (B + 6) * L * besselK0 (u * P.dist n a c) := by
      intro g hg
      obtain ⟨hga, hgF⟩ := Finset.mem_erase.1 hg
      obtain ⟨b, hb, rfl⟩ := (mem_fastSites E y).1 hgF
      have hab : a ≠ b := fun h => hga (by rw [h])
      have hbc : b ≠ c := fun h => by rw [h] at hb; linarith
      have := h3 a b c hab hbc hac
      have e1 := ell_ff a b hab
      have e2 := ell_fc b c hb hc
      change besselK0 (u * P.dist n a b) * besselK0 (u * P.dist n b c) ≤ _
      refine this.trans ?_
      have hKac := hKpos (u * P.dist n a c)
      have : ell (u * P.dist n a b) + ell (u * P.dist n b c) ≤ (B + 6) * L := by nlinarith
      calc C3 * besselK0 (u * P.dist n a c) * (ell (u * P.dist n a b) + ell (u * P.dist n b c))
          ≤ C3 * besselK0 (u * P.dist n a c) * ((B + 6) * L) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = C3 * (B + 6) * L * besselK0 (u * P.dist n a c) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    change _ ≤ _ * L * besselK0 (u * P.dist n a c)
    have hKac := hKpos (u * P.dist n a c)
    have hc' := hcard ((fastSites P E y).erase (P.site a))
    calc (((fastSites P E y).erase (P.site a)).card : ℝ) * (C3 * (B + 6) * L * besselK0 (u * P.dist n a c))
        ≤ F.q * (C3 * (B + 6) * L * besselK0 (u * P.dist n a c)) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = F.q * C3 * (B + 6) * L * besselK0 (u * P.dist n a c) := by ring
      _ ≤ (12 * (B + 4) + F.q * C3 * (B + 6) + F.q * C3) * L * besselK0 (u * P.dist n a c) := by
          gcongr
          have : 0 ≤ 12 * (B + 4) := by positivity
          have : 0 ≤ (F.q : ℝ) * C3 := by positivity
          linarith
  · intro i hi k hk hik
    obtain ⟨a, ha, rfl⟩ := (mem_childSites E y).1 hi
    obtain ⟨c, hc, rfl⟩ := (mem_childSites E y).1 hk
    have hac : a ≠ c := fun h => hik (by rw [h])
    have hterm : ∀ f ∈ fastSites P E y,
        besselK0 (u * ‖C.x n (P.site a) - C.x n f‖) * besselK0 (u * ‖C.x n f - C.x n (P.site c)‖) ≤
          C3 * lscale P E n * besselK0 (u * P.dist n a c) := by
      intro f hf
      obtain ⟨b, hb, rfl⟩ := (mem_fastSites E y).1 hf
      have hab : a ≠ b := fun h => by rw [h] at ha; linarith
      have hbc : b ≠ c := fun h => by rw [h] at hb; linarith
      have := h3 a b c hab hbc hac
      have e1 := ell_cf a b ha hb
      have e2 := ell_fc b c hb hc
      change besselK0 (u * P.dist n a b) * besselK0 (u * P.dist n b c) ≤ _
      refine this.trans ?_
      have hKac := hKpos (u * P.dist n a c)
      have : ell (u * P.dist n a b) + ell (u * P.dist n b c) ≤ lscale P E n := by
        unfold lscale; nlinarith
      calc C3 * besselK0 (u * P.dist n a c) * (ell (u * P.dist n a b) + ell (u * P.dist n b c))
          ≤ C3 * besselK0 (u * P.dist n a c) * lscale P E n :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = C3 * lscale P E n * besselK0 (u * P.dist n a c) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    change _ ≤ _ * lscale P E n * besselK0 (u * P.dist n a c)
    have hKac := hKpos (u * P.dist n a c)
    have hl0 : 0 ≤ lscale P E n := by unfold lscale; positivity
    have hc' := hcard (fastSites P E y)
    calc ((fastSites P E y).card : ℝ) * (C3 * lscale P E n * besselK0 (u * P.dist n a c))
        ≤ F.q * (C3 * lscale P E n * besselK0 (u * P.dist n a c)) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = F.q * C3 * lscale P E n * besselK0 (u * P.dist n a c) := by ring
      _ ≤ (12 * (B + 4) + F.q * C3 * (B + 6) + F.q * C3) * lscale P E n *
            besselK0 (u * P.dist n a c) := by
          gcongr
          have : 0 ≤ 12 * (B + 4) := by positivity
          have : 0 ≤ (F.q : ℝ) * C3 * (B + 6) := by positivity
          linarith


/-- Slow distances seen from the bottom of the window: `w D_{as} / e ≥ 1` for `l_s > y`. -/
theorem eventually_one_le_slow (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ a s : Fin P.sites.card, E.l a ≤ y → y < E.l s →
      1 ≤ wLow P E y n * P.dist n a s / Real.exp 1 := by
  have hev : ∀ s : Fin P.sites.card, ∀ᶠ n in (𝔘 : Filter ℕ), y < E.l s →
      2 * eL P E n + 1 ≤ (E.l s - y) * P.width n := by
    intro s
    by_cases hs : y < E.l s
    · have hg : 0 < E.l s - y := by linarith
      filter_upwards [eventually_eL_le E hL (show 0 < (E.l s - y) / 4 by positivity),
        hL.eventually_ge_atTop (2 / (E.l s - y))] with n h1 h2 _
      have : 1 ≤ (E.l s - y) * P.width n / 2 := by
        rw [div_le_iff₀ hg] at h2; linarith
      nlinarith
    · exact Eventually.of_forall fun _ h => absurd h hs
  filter_upwards [Filter.eventually_all.2 hev, abs_log_w_sub_le E y hL hy, log_dist_ge E hL,
    P.hyp.root_pos, eventually_width_pos hL] with n hev hw hd hpos hL0 a s ha hs
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwl : 0 < wLow P E y n := hpos _ (by omega) hN
  have has : a ≠ s := fun h => by rw [h] at ha; linarith
  have hD := dist_pos n has
  have h1 := (abs_le.1 hw.2).2
  rw [Real.log_div hH.ne' hwl.ne'] at h1
  have h2 := hd a s has
  rw [Real.log_mul hH.ne' hD.ne'] at h2
  have hmax := le_max_right (E.l a) (E.l s)
  have h3 := hev s hs
  have hm : max (E.l a) (E.l s) * P.width n ≥ E.l s * P.width n :=
    mul_le_mul_of_nonneg_right hmax hL0.le
  have hz : 0 < wLow P E y n * P.dist n a s / Real.exp 1 := by positivity
  rw [← Real.log_nonneg_iff hz, Real.log_div (by positivity) (Real.exp_pos 1).ne',
    Real.log_mul hwl.ne' hD.ne', Real.log_exp]
  nlinarith


/-- `d⁰ ≤ L⁻¹ N² K₀(1)²` eventually (every slow distance has `w D / e ≥ 1`). -/
theorem eventually_d0_le (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    0 ≤ d0 P E y n ∧
      d0 P E y n ≤ (P.width n)⁻¹ * ((P.sites.card : ℝ) ^ 2 * besselK0 1 ^ 2) := by
  filter_upwards [eventually_one_le_slow E y hL hy, eventually_width_pos hL] with n hn hL0
  have hK1 := besselK0_nonneg 1
  unfold d0 TreeNode.sitesWhere
  rw [Finset.sum_map]
  simp_rw [Finset.sum_map]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  have hterm : ∀ a ∈ Finset.univ.filter (E.l · ≤ y), ∀ s ∈ Finset.univ.filter (y < E.l ·),
      besselK0 (wLow P E y n * ‖C.x n (P.siteEmb a) - C.x n (P.siteEmb s)‖ / Real.exp 1) ^ 2 ≤
        besselK0 1 ^ 2 := by
    intro a ha s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hs
    have h1 := hn a s ha hs
    have hK := besselK0_antitoneOn (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos h1)) h1
    exact pow_le_pow_left₀ (besselK0_nonneg _) hK 2
  calc ∑ a ∈ Finset.univ.filter (E.l · ≤ y), ∑ s ∈ Finset.univ.filter (y < E.l ·),
        besselK0 (wLow P E y n * ‖C.x n (P.siteEmb a) - C.x n (P.siteEmb s)‖ / Real.exp 1) ^ 2
      ≤ ∑ a ∈ Finset.univ.filter (E.l · ≤ y), ∑ s ∈ Finset.univ.filter (y < E.l ·),
          besselK0 1 ^ 2 :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun s hs => hterm a ha s hs
    _ ≤ ∑ _a : Fin P.sites.card, ∑ _s : Fin P.sites.card, besselK0 1 ^ 2 := by
        refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = (P.sites.card : ℝ) ^ 2 * besselK0 1 ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- **(g4)**: `γ d⁰ → 0` (indeed `d⁰ = O(1/L)`). -/
theorem isO1_gamma_d0 (hy : y ∈ Finset.univ.image E.l) : IsO1 fun n => T.γ n * d0 P E y n := by
  have hinv : Tendsto (fun n => (P.width n)⁻¹ * ((P.sites.card : ℝ) ^ 2 * besselK0 1 ^ 2))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using hL.inv_tendsto_atTop.mul_const ((P.sites.card : ℝ) ^ 2 * besselK0 1 ^ 2)
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_d0_le E y hL hy] with n hn
    exact mul_nonneg (T.γ_pos n).le hn.1
  · filter_upwards [eventually_d0_le E y hL hy, (tendsto_order.1 T.γ_lim).2 1 one_pos] with n hn hγ
    calc T.γ n * d0 P E y n ≤ 1 * d0 P E y n :=
          mul_le_mul_of_nonneg_right hγ.le hn.1
      _ ≤ _ := by rw [one_mul]; exact hn.2


/-- Slow-incident distances on the child window: if `4c ≤ l_s - y` for every slower site, then
`e^{2cL} ≤ e^t D_ab` whenever one endpoint is slower. -/
theorem slow_dist_window_ge (hy : y ∈ Finset.univ.image E.l) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ s : Fin P.sites.card, y < E.l s → 4 * c ≤ E.l s - y) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, lo P E y n ≤ t → ∀ a b : Fin P.sites.card, a ≠ b →
      (y < E.l a ∨ y < E.l b) → Real.exp (2 * c * P.width n) ≤ Real.exp t * P.dist n a b := by
  filter_upwards [log_dist_window_ge E y hL hy, eventually_eL_le E hL (show 0 < c / 2 by positivity),
    hL.eventually_ge_atTop (1 / c), eventually_width_pos hL] with n hn heL hL1 hL0 t ht a b hab hs
  have hD := dist_pos n hab
  have hmax : 4 * c ≤ max (E.l a) (E.l b) - y := by
    rcases hs with h | h
    · exact (hgap a h).trans (by linarith [le_max_left (E.l a) (E.l b)])
    · exact (hgap b h).trans (by linarith [le_max_right (E.l a) (E.l b)])
  have h1 := hn t ht a b hab
  have h2 : 1 ≤ c * P.width n := by rw [div_le_iff₀ hc] at hL1; linarith
  rw [← Real.exp_log (mul_pos (Real.exp_pos t) hD), Real.exp_le_exp,
    Real.log_mul (Real.exp_pos t).ne' hD.ne', Real.log_exp]
  nlinarith [mul_le_mul_of_nonneg_right hmax hL0.le]

/-- Distances in the top third of the child window: from `log w⁺ + M_L/3` on, every pair with an
endpoint in `G` and the other in `F ∪ G` has `e^{M_L/4} ≤ e^t D_ab`. -/
theorem top_dist_window_ge (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t, Real.log (wHigh P E y n) + buffer P E n / 3 ≤ t → ∀ a b : Fin P.sites.card, a ≠ b →
      E.l a = y → E.l b ≤ y → Real.exp (buffer P E n / 4) ≤ Real.exp t * P.dist n a b := by
  filter_upwards [abs_log_w_sub_le E y hL hy, log_dist_ge E hL, P.hyp.root_pos,
    eventually_eL_le_buffer E hL (show (0 : ℝ) < 1 / 24 by norm_num),
    eventually_width_pos hL] with n hw hd hpos heL hL0 t ht a b hab ha hb
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwh : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have hD := dist_pos n hab
  have h1 := (abs_le.1 hw.1).2
  rw [Real.log_div hH.ne' hwh.ne'] at h1
  have h2 := hd a b hab
  rw [Real.log_mul hH.ne' hD.ne'] at h2
  have hmax : y * P.width n ≤ max (E.l a) (E.l b) * P.width n :=
    mul_le_mul_of_nonneg_right (by rw [← ha]; exact le_max_left _ _) hL0.le
  rw [← Real.exp_log (mul_pos (Real.exp_pos t) hD), Real.exp_le_exp,
    Real.log_mul (Real.exp_pos t).ne' hD.ne', Real.log_exp]
  linarith


/-! ### The diagonal completions on the child window -/

omit hL in
/-- `f_i` is differentiable with slope `1 ± ε` on the parent window. -/
theorem eventually_compF_slope {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ i ∈ P.sites, ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      HasDerivAt (P.compF n i) (deriv (P.compF n i) t) t ∧ |deriv (P.compF n i) t - 1| ≤ ε := by
  obtain ⟨K, hK⟩ := P.compF_deriv P.sites subset_rfl
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      P.Good n {i} t := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact eventually_good P {i} (Finset.singleton_subset_iff.2 hi)
  filter_upwards [hK ε hε, hgood, P.hyp.smooth] with n hn hg hsm i hi t ht
  obtain ⟨U, hUo, hWU, hUsm⟩ := hsm
  have hD := smoothAt_singleton (hUsm i hi i hi) hUo (hWU ht)
  exact ⟨(hasDerivAt_compF (hg i hi t ht) hD).differentiableAt.hasDerivAt, (hn t ht i hi).1⟩

omit hL in
/-- Mean value bounds for a function vanishing at `a` with slope in `[1 - ε, 1 + ε]`. -/
theorem mvt_bounds {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x ∧ |deriv f x - 1| ≤ ε) :
    (1 - ε) * (b - a) ≤ f b - f a ∧ f b - f a ≤ (1 + ε) * (b - a) := by
  rcases hab.lt_or_eq with hlt | heq
  · have hc : ContinuousOn f (Set.Icc a b) := fun x hx =>
      (hd x hx).1.continuousAt.continuousWithinAt
    obtain ⟨c, hcI, hcs⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hc
      fun x hx => (hd x (Set.Ioo_subset_Icc_self hx)).1
    have h := (hd c (Set.Ioo_subset_Icc_self hcI)).2
    have hba : 0 < b - a := by linarith
    have e : f b - f a = deriv f c * (b - a) := by rw [hcs]; field_simp
    rw [e]
    constructor <;> nlinarith [abs_le.1 h]
  · subst heq; simp

/-- Fast diagonals on the child window: `|f_f| ≤ C L`. -/
theorem fast_compF_le (hy : y ∈ Finset.univ.image E.l) : ∃ Cf : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ f ∈ fastSites P E y,
      |P.compF n f t| ≤ Cf * P.width n := by
  set B := |y| + ∑ a, |E.l a|
  refine ⟨2 * (B + 3), ?_⟩
  filter_upwards [eventually_compF_slope (P := P) (show (0 : ℝ) < 1 by norm_num),
    child_window_le E y hL hy, P.hyp.sep_window, P.compF_sep, abs_log_sep_sub_le E hL,
    abs_log_w_sub_le E y hL hy, eventually_eL_le E hL (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_buffer_le E hL (show (0 : ℝ) < 1 / 4 by norm_num), hL.eventually_ge_atTop 4,
    P.hyp.root_pos, P.hyp.sep_pos] with n hsl hwin hsw hzero hsep hw heL hbuf hL4 hpos hsp t ht f hf
  obtain ⟨a, ha, rfl⟩ := (mem_fastSites E y).1 hf
  have hmem := site_mem a
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwl : 0 < wLow P E y n := hpos _ (by omega) hN
  have hwh : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have hp := hsw (P.site a) hmem
  -- `log p_f` and `t` are `l_f L` and `y L` below `log H`, up to `e_L` and `M_L`
  have h1 := abs_le.1 (hsep a)
  have h2 := abs_le.1 hw.1
  have h3 := abs_le.1 hw.2
  have hps : 0 < P.sep n (P.site a) := hsp (P.site a) hmem
  rw [Real.log_div hH.ne' hps.ne'] at h1
  rw [Real.log_div hH.ne' hwh.ne'] at h2
  rw [Real.log_div hH.ne' hwl.ne'] at h3
  have htlo := ht.1; have hthi := ht.2
  unfold lo at htlo; unfold hi at hthi
  have hlB : |y - E.l a| ≤ B := by
    have := Finset.single_le_sum (f := fun a => |E.l a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
    calc |y - E.l a| ≤ |y| + |E.l a| := abs_sub _ _
      _ ≤ B := by simp only [B]; linarith
  have hL0 : 0 < P.width n := by linarith
  have hdist : |t - Real.log (P.sep n (P.site a))| ≤ (B + 3) * P.width n := by
    have hyl := abs_le.1 hlB
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hyl.1 hL0.le,
      mul_le_mul_of_nonneg_right hyl.2 hL0.le]
  -- mean value theorem on the segment between `log p_f` and `t`
  set s₀ := Real.log (P.sep n (P.site a))
  have hseg : ∀ x ∈ Set.Icc (min s₀ t) (max s₀ t), x ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := by
    intro x hx
    have ht' := hwin.1; have ht'' := hwin.2
    constructor
    · exact le_trans (le_min hp.1 (by linarith [ht.1])) hx.1
    · exact le_trans hx.2 (max_le hp.2 (by linarith [ht.2]))
  have hmv := mvt_bounds (f := P.compF n (P.site a)) (min_le_max (a := s₀) (b := t))
    fun x hx => hsl (P.site a) hmem x (hseg x hx)
  have hz := hzero (P.site a) hmem
  have hft : |P.compF n (P.site a) t| ≤ 2 * |t - s₀| := by
    rcases le_total s₀ t with hst | hst
    · rw [min_eq_left hst, max_eq_right hst, hz] at hmv
      rw [abs_of_nonneg (by linarith : 0 ≤ t - s₀), abs_le]
      constructor <;> nlinarith
    · rw [min_eq_right hst, max_eq_left hst, hz] at hmv
      rw [abs_of_nonpos (by linarith : t - s₀ ≤ 0), abs_le]
      constructor <;> nlinarith
  calc |P.compF n (P.site a) t| ≤ 2 * |t - s₀| := hft
    _ ≤ 2 * ((B + 3) * P.width n) := by linarith
    _ = 2 * (B + 3) * P.width n := by ring


/-- Child diagonals on the top third: `f_i^P ≥ M_L / 5` from `log w⁺ + M_L/3` on. -/
theorem child_compF_top_ge (hy : y ∈ Finset.univ.image E.l) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (Real.log (wHigh P E y n) + buffer P E n / 3) (hi P E y n),
      ∀ i ∈ childSites P E y, buffer P E n / 5 ≤ P.compF n i t := by
  filter_upwards [eventually_compF_slope (P := P) (show (0 : ℝ) < 1 / 5 by norm_num),
    child_window_le E y hL hy, P.hyp.sep_window, P.compF_sep, abs_log_sep_sub_le E hL,
    abs_log_w_sub_le E y hL hy, eventually_eL_le_buffer E hL (show (0 : ℝ) < 1 / 24 by norm_num),
    P.hyp.root_pos, P.hyp.sep_pos, eventually_width_pos hL] with
    n hsl hwin hsw hzero hsep hw heL hpos hsp hL0 t ht i hi
  obtain ⟨a, ha, rfl⟩ := (mem_childSites E y).1 hi
  have hmem := site_mem a
  have hlt := off_lt_card_le E y hy
  have hN := card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwh : 0 < wHigh P E y n := hpos _ (by omega) (by omega)
  have hps : 0 < P.sep n (P.site a) := hsp (P.site a) hmem
  have hp := hsw (P.site a) hmem
  have h1 := abs_le.1 (hsep a)
  have h2 := abs_le.1 hw.1
  rw [Real.log_div hH.ne' hps.ne', ha] at h1
  rw [Real.log_div hH.ne' hwh.ne'] at h2
  set s₀ := Real.log (P.sep n (P.site a))
  have hgap : buffer P E n / 4 ≤ t - s₀ := by linarith [ht.1]
  have hM0 : 0 ≤ buffer P E n := by unfold buffer; positivity
  have hst : s₀ ≤ t := by linarith
  have hseg : ∀ x ∈ Set.Icc s₀ t, x ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := fun x hx =>
    ⟨hp.1.trans hx.1, hx.2.trans (ht.2.trans hwin.2)⟩
  have hmv := mvt_bounds (f := P.compF n (P.site a)) hst
    fun x hx => hsl (P.site a) hmem x (hseg x hx)
  rw [hzero (P.site a) hmem, sub_zero] at hmv
  nlinarith [hmv.1]

end ChildGeom

end LTFixedRank
