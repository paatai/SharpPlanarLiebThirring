import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Scalar.RankOne

/-!
# Momentum windows of a group and `L₁ ≤ L_j`

Elementary facts on the momenta of a normalized optimizer sequence used by the cut induction:
positivity and monotonicity of `k_i`, a nonzero limiting ratio is bounded below along `𝔘`, a group
without inner zero gap lies in one window `|log(k_i/k_a)| ≤ C_w/γ`, and `L₁ ≤ L_j`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

/-! ### No zero gap inside a group: the group lies in one window -/

lemma stepK_antitone (T : OptSeq j) (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 : kSq (T.V n) 1 ≠ ⊤ := by
    intro h
    have := T.normalized n
    simp [OptSeq.V] at h
    simp [momentum, h] at this
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

lemma stepK_pos (T : OptSeq j) (hj : 1 ≤ j) (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    0 < T.k n i := by
  have h1 : kSq (T.V n) 1 ≠ ⊤ := by
    intro h
    have := T.normalized n
    simp [OptSeq.V] at h
    simp [momentum, h] at this
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hj)
  have hjpos : 0 < T.k n j := Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)
  exact hjpos.trans_le (stepK_antitone T n hi hij)

/-- A nonzero limiting ratio is bounded below along `𝔘`. -/
lemma ratio_ge_of_not_zeroGap {T : OptSeq j} {i : ℕ} (h : ¬ T.ZeroGap i) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.ratio n i := by
  unfold OptSeq.ZeroGap at h
  rw [isO1_iff] at h
  push Not at h
  obtain ⟨ε, hε, hne⟩ := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hne] with n hn
  have h0 : 0 ≤ T.ratio n i := by unfold OptSeq.ratio; exact Real.rpow_nonneg (by
    unfold OptSeq.k momentum; positivity) _
  rwa [abs_of_nonneg h0] at hn

/-- **No zero gap inside the group** `[a, b]`: all `k_i`, `a ≤ i ≤ b`, lie in one window
`|log(k_i/k_a)| ≤ C_w/γ` (the hypothesis `hwin` of `free_counts`). -/
theorem window_of_no_zeroGap (hj : 2 ≤ j) {T : OptSeq j} {a b : ℕ} (ha : 1 ≤ a) (hbj : b ≤ j)
    (hnz : ∀ i, a ≤ i → i < b → ¬ T.ZeroGap i) :
    ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n a) Cw := by
  classical
  have hc : ∀ i ∈ Finset.Ico a b, ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.ratio n i :=
    fun i hi => ratio_ge_of_not_zeroGap (hnz i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)
  choose! c hcpos hcev using hc
  rcases Nat.lt_or_ge a b with hab | hab
  swap
  · refine ⟨0, Eventually.of_forall fun n i hi => ?_⟩
    have hi' := Finset.mem_Icc.1 hi
    have hia : i = a := by omega
    subst hia
    simp [groupWindow]
  have hne : (Finset.Ico a b).Nonempty := ⟨a, Finset.mem_Ico.2 ⟨le_rfl, hab⟩⟩
  set c₀ : ℝ := (Finset.Ico a b).inf' hne c ⊓ 1 with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    refine lt_min ?_ one_pos
    rw [Finset.lt_inf'_iff]
    exact fun i hi => hcpos i hi
  have hc₀1 : c₀ ≤ 1 := min_le_right _ _
  have hc₀le : ∀ i ∈ Finset.Ico a b, c₀ ≤ c i := fun i hi =>
    (min_le_left _ _).trans (Finset.inf'_le _ hi)
  set Lc := -Real.log c₀ with hLc
  have hLc0 : 0 ≤ Lc := by rw [hLc, neg_nonneg]; exact Real.log_nonpos hc₀pos.le hc₀1
  refine ⟨((b : ℝ) - a) * Lc / 2, ?_⟩
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Ico a b, c₀ ≤ T.ratio n i :=
    (Filter.eventually_all_finset _).2 fun i hi => (hcev i hi).mono fun n hn =>
      (hc₀le i hi).trans hn
  filter_upwards [hev] with n hn
  have hγ := T.γ_pos n
  have hstep : ∀ i, a ≤ i → i < b →
      T.k n i * Real.exp (-Lc / (2 * T.γ n)) ≤ T.k n (i + 1) := by
    intro i hai hib
    have hki := stepK_pos T (by omega) n (show 1 ≤ i by omega) (by omega)
    have hr := hn i (Finset.mem_Ico.2 ⟨hai, hib⟩)
    unfold OptSeq.ratio Exps.r at hr
    set x := T.k n (i + 1) / T.k n i
    have hx0 : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) hki.le
    have hxpos : 0 < x := by
      rcases hx0.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by positivity)] at hr; linarith
      · exact h
    have hlog : Real.log c₀ ≤ 2 * T.γ n * Real.log x := by
      have := Real.log_le_log hc₀pos hr
      rwa [Real.log_rpow hxpos] at this
    have hx : Real.exp (-Lc / (2 * T.γ n)) ≤ x := by
      rw [← Real.exp_log hxpos, Real.exp_le_exp, hLc, neg_neg, div_le_iff₀ (by positivity)]
      linarith
    calc T.k n i * Real.exp (-Lc / (2 * T.γ n)) ≤ T.k n i * x :=
          mul_le_mul_of_nonneg_left hx hki.le
      _ = T.k n (i + 1) := by simp only [x]; field_simp
  have hind : ∀ d : ℕ, a + d ≤ b →
      T.k n a * Real.exp (-(d * Lc) / (2 * T.γ n)) ≤ T.k n (a + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (a + d) (by omega) (by omega)
      have e : Real.exp (-(((d + 1 : ℕ) : ℝ) * Lc) / (2 * T.γ n)) =
          Real.exp (-(d * Lc) / (2 * T.γ n)) * Real.exp (-Lc / (2 * T.γ n)) := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [e, ← mul_assoc, show a + (d + 1) = a + d + 1 by omega]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
  intro i hi
  have hi' := Finset.mem_Icc.1 hi
  have hka := stepK_pos T (by omega) n ha (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, i = a + d := ⟨i - a, by omega⟩
  have hd : ((d : ℝ)) ≤ (b : ℝ) - a := by
    have : a + d ≤ b := hi'.2
    have : (a : ℝ) + d ≤ b := by exact_mod_cast this
    linarith
  refine ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hka.le).trans (hind d hi'.2), ?_⟩
  · rw [neg_div, neg_le_neg_iff, show ((b : ℝ) - a) * Lc / 2 / T.γ n =
      ((b : ℝ) - a) * Lc / (2 * T.γ n) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hLc0) (by positivity)
  · calc T.k n (a + d) ≤ T.k n a := stepK_antitone T n ha (by omega)
      _ ≤ T.k n a * Real.exp (((b : ℝ) - a) * Lc / 2 / T.γ n) :=
        le_mul_of_one_le_right hka.le (Real.one_le_exp (by
          have : (0 : ℝ) ≤ (b : ℝ) - a := by
            have : (a : ℝ) ≤ b := by exact_mod_cast hab.le
            linarith
          positivity))

/-! ### The rank-one constant against `L_j` -/

lemma L_one_le_L {γ : ℝ} : ∀ {i : ℕ}, 1 ≤ i → L 1 γ ≤ L i γ
  | 0, h => absurd h (by norm_num)
  | 1, _ => le_rfl
  | i + 2, _ => (L_one_le_L (i := i + 1) (by omega)).trans (by
      simpa using L_pred_le (i + 2) γ)

lemma L_ne_top_of {γ : ℝ} (hγ : 0 < γ) (i : ℕ) : L i γ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top i) (L_one_ne_top hγ))
    (L_le_mul i hγ)

/-- `L₁ ≤ L_j` as real numbers. -/
lemma L1_le_L {γ : ℝ} (hγ : 0 < γ) {i : ℕ} (hi : 1 ≤ i) : L1 γ ≤ (L i γ).toReal :=
  ENNReal.toReal_mono (L_ne_top_of hγ i) (L_one_le_L hi)

lemma eventually_γ_le_one (T : OptSeq j) : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
  T.γ_lim.eventually (ge_mem_nhds (by norm_num))

end LTFixedRank
