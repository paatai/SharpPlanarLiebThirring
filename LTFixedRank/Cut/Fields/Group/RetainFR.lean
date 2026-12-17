import LTFixedRank.Cut.Fields.Group.StageFields
import LTFixedRank.Cut.Fields.Group.GroupRows

/-!
# `(retainF)` with a retained prefix

For the retained prefix `a, …, m` of the selected group `a, …, b` (`m = b`, or a strict gap after
`m`), the fields of levels `a ≤ i + 1 ≤ m` are bounded by the exponentials of the retained sites
only. The sites after `m` ("shallow") have powered ratios `t_{a+l}/t_{i+1} ≤ θ < 1`: their
annular rows are `≤ 1 - c` near the site, `o(1)` far from it, and by the separation of the sites
at most one of them is near a given point.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- `√(xy) ≤ M` for `0 ≤ x, y ≤ M`. -/
lemma sqrt_mul_le_of_le {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : x ≤ M) (hyM : y ≤ M) :
    Real.sqrt (x * y) ≤ M := by
  have hM : 0 ≤ M := hx.trans hxM
  rw [Real.sqrt_le_left hM]
  calc x * y ≤ M * M := mul_le_mul hxM hyM hy hM
    _ = M ^ 2 := by ring

/-- Shallow sites (levels after a strict gap at `m`) are mutually far on the scale of every
retained level `f ≤ m`. -/
theorem shallow_far (hj : 2 ≤ j) (S : GroupStage T) {b m : ℕ} (hm : m < b) (hbj : b ≤ j)
    (Sel : GroupSeeds T S b) {θ : ℝ} (hθ1 : θ < 1)
    (hθ : ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n m ≤ θ)
    (hsep : ∀ l l' : Fin (b + 1 - S.a), l ≠ l' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      2 * T.γ n * Real.log (1 / (T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'))) ≤
        Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
          (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) + ε)
    {f : ℕ} (hf1 : 1 ≤ f) (hfm : f ≤ m) (l l' : Fin (b + 1 - S.a)) (hl : m + 1 ≤ S.a + l)
    (hl' : m + 1 ≤ S.a + l') (hll : l ≠ l') :
    ∀ᶠ n in (𝔘 : Filter ℕ), 7 ≤ T.k n f * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l') := by
  have hj1 : 1 ≤ j := by omega
  set θ' := max θ (1 / 2)
  have hθ'1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set c₀ := -log θ'
  have hc₀ : 0 < c₀ := by simp only [c₀]; linarith [log_neg hθ'0 hθ'1]
  have hγsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 3 * c₀ / (8 * log 7) :=
    T.γ_lim.eventually (ge_mem_nhds (by have := log_pos (by norm_num : (1 : ℝ) < 7); positivity))
  filter_upwards [hθ, hsep l l' hll (c₀ / 4) (by positivity), hγsmall] with n hθn hsn hγn
  have hγ := T.γ_pos n
  have hk : ∀ i, 1 ≤ i → i ≤ j → 0 < T.k n i := fun i h1 h2 => stepK_pos T hj1 n h1 h2
  have hal : (S.a + l : ℕ) ≤ b := by have := l.2; omega
  have hal' : (S.a + l' : ℕ) ≤ b := by have := l'.2; omega
  have hkb := hk b (by omega) hbj
  have hkf := hk f hf1 (by omega)
  have hkm := hk m (by omega) (by omega)
  have hkm1 := hk (m + 1) (by omega) (by omega)
  have hkl := hk (S.a + l) (by omega) (by omega)
  have hkl' := hk (S.a + l') (by omega) (by omega)
  -- the logarithmic gaps
  set Δ : ℕ → ℝ := fun x => 2 * T.γ n * log (T.k n x / T.k n b)
  have hΔ0 : ∀ x, 1 ≤ x → x ≤ b → 0 ≤ Δ x := fun x h1 h2 => by
    have : T.k n b ≤ T.k n x := stepK_antitone T n h1 h2
    exact mul_nonneg (by positivity) (log_nonneg ((one_le_div hkb).2 this))
  have hgap : c₀ ≤ 2 * T.γ n * log (T.k n m / T.k n (m + 1)) := by
    have hr : T.ratio n m = (T.k n (m + 1) / T.k n m) ^ (2 * T.γ n) := rfl
    have hpos : 0 < T.ratio n m := by rw [hr]; exact Real.rpow_pos_of_pos (div_pos hkm1 hkm) _
    have h1 : log (T.ratio n m) ≤ log θ' := log_le_log hpos (hθn.trans (le_max_left _ _))
    rw [hr, Real.log_rpow (div_pos hkm1 hkm)] at h1
    rw [show T.k n m / T.k n (m + 1) = (T.k n (m + 1) / T.k n m)⁻¹ by rw [inv_div], log_inv]
    simp only [c₀]; linarith
  have hΔl : ∀ x, m + 1 ≤ x → x ≤ b → Δ x ≤ Δ f - c₀ := by
    intro x hx1 hxb
    have hkx := hk x (by omega) (by omega)
    have e : Δ f - Δ x = 2 * T.γ n * log (T.k n f / T.k n x) := by
      simp only [Δ]
      rw [← mul_sub, ← log_div (div_pos hkf hkb).ne' (div_pos hkx hkb).ne']
      congr 2; field_simp
    have h2 : log (T.k n m / T.k n (m + 1)) ≤ log (T.k n f / T.k n x) := by
      refine log_le_log (div_pos hkm hkm1) ?_
      exact div_le_div₀ hkf.le (stepK_antitone T n hf1 hfm) hkx (stepK_antitone T n (by omega) hx1)
    nlinarith
  have hsq : Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
      (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) ≤ Δ f - c₀ :=
    sqrt_mul_le_of_le (hΔ0 _ (by omega) hal) (hΔ0 _ (by omega) hal')
      (hΔl _ hl hal) (hΔl _ hl' hal')
  set D := ‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'
  have hR : ∀ l, 0 < Sel.R n l := fun l => by
    unfold GroupSeeds.R
    have := Sel.sel.P_pos n l
    have := hk S.a S.one_le_a S.a_le_j
    unfold refRadius; positivity
  have hD : 0 < D := by have := hR l; have := hR l'; positivity
  have hlog : 2 * T.γ n * log (1 / (T.k n f * D)) ≤ -(3 * c₀ / 4) := by
    have e : log (1 / (T.k n f * D)) = log (1 / (T.k n b * D)) - log (T.k n f / T.k n b) := by
      rw [← log_div (by positivity) (by positivity)]; congr 1; field_simp
    rw [e, mul_sub]
    have : Δ f = 2 * T.γ n * log (T.k n f / T.k n b) := rfl
    linarith
  have h7 : log 7 ≤ log (T.k n f * D) := by
    rw [one_div, log_inv] at hlog
    have h1 : 3 * c₀ / 4 ≤ 2 * T.γ n * log (T.k n f * D) := by linarith
    have h2 : 2 * T.γ n * log 7 ≤ 3 * c₀ / 4 := by
      have hl7 := log_pos (by norm_num : (1 : ℝ) < 7)
      rw [le_div_iff₀ (by positivity)] at hγn
      linarith
    nlinarith
  exact (log_le_log_iff (by norm_num) (by positivity)).1 h7

/-- Shallow sites have powered ratio `(P_l/u)^{2γ} ≤ e^{-c₁}` at every retained level. -/
theorem shallow_q (hj : 2 ≤ j) (S : GroupStage T) {b m : ℕ} (hm : m ≤ b) (hbj : b ≤ j)
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b') (Sel : GroupSeeds T S b) {θ : ℝ}
    (hθ1 : θ < 1) (hθ : m < b → ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n m ≤ θ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 2 ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f, S.a ≤ f → f ≤ m →
      ∀ l : Fin (b + 1 - S.a), m + 1 ≤ S.a + l →
        1 + 2 * T.γ n * log (Sel.sel.P n l / (T.k n f / T.k n S.a)) ≤ 1 - c₁ := by
  have hj1 : 1 ≤ j := by omega
  rcases eq_or_lt_of_le hm with hmb | hmb
  · refine ⟨1 / 2, by norm_num, le_rfl, Eventually.of_forall fun n f _ _ l hl => ?_⟩
    have := l.2; omega
  obtain ⟨Cw0, hwin⟩ := window_of_no_zeroGap hj S.one_le_a hbj hmin
  set Cw := max Cw0 0
  set θ' := max θ (1 / 2)
  have hθ'1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set θ'' := (1 + θ') / 2
  have hθ''1 : θ'' < 1 := by simp only [θ'']; linarith
  have hθ''0 : 0 < θ'' := by simp only [θ'']; linarith
  have hθθ : θ' < θ'' := by simp only [θ'']; linarith
  set c₁ := min (-log θ'') (1 / 2)
  have hc₁ : 0 < c₁ := lt_min (by linarith [log_neg hθ''0 hθ''1]) (by norm_num)
  set ε₁ := (θ'' - θ') * exp (-(2 * Cw))
  have hε₁ : 0 < ε₁ := mul_pos (by linarith) (exp_pos _)
  refine ⟨c₁, hc₁, min_le_right _ _, ?_⟩
  filter_upwards [hwin, hθ hmb, eventually_all.2 fun l =>
    (Sel.sel.momentum l).eventually (Metric.ball_mem_nhds 0 hε₁)] with n hwn hθn hmom
  intro f haf hfm l hl
  have hγ := T.γ_pos n
  have hk : ∀ i, 1 ≤ i → i ≤ j → 0 < T.k n i := fun i h1 h2 => stepK_pos T hj1 n h1 h2
  have hal : (S.a + l : ℕ) ≤ b := by have := l.2; omega
  have hka := hk S.a S.one_le_a S.a_le_j
  have hkf := hk f (by have := S.one_le_a; omega) (by omega)
  have hkm := hk m (by have := S.one_le_a; omega) (by omega)
  have hkm1 := hk (m + 1) (by omega) (by omega)
  have hkl := hk (S.a + l) (by have := S.one_le_a; omega) (by omega)
  have hP := Sel.sel.P_pos n l
  set u := T.k n f / T.k n S.a
  have hu : 0 < u := div_pos hkf hka
  have hr2 : Exps.r (T.γ n) = 2 * T.γ n := rfl
  -- the momentum of the cell
  have hPm : Sel.sel.P n l ^ (2 * T.γ n) ≤ (T.k n (S.a + l) / T.k n S.a) ^ (2 * T.γ n) + ε₁ := by
    have := hmom l
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    simp only [groupUnits, hr2] at this
    linarith [this.2]
  -- the window
  have hwf : T.k n S.a * exp (-(Cw / T.γ n)) ≤ T.k n f := by
    have := (hwn f (Finset.mem_Icc.2 ⟨haf, by omega⟩)).1
    refine le_trans ?_ this
    gcongr; exact le_max_left _ _
  have hua : (T.k n S.a / T.k n f) ^ (2 * T.γ n) ≤ exp (2 * Cw) := by
    have h1 : T.k n S.a / T.k n f ≤ exp (Cw / T.γ n) := by
      rw [div_le_iff₀ hkf]
      have := mul_le_mul_of_nonneg_left hwf (exp_pos (Cw / T.γ n)).le
      rwa [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
        mul_one] at this
    calc (T.k n S.a / T.k n f) ^ (2 * T.γ n) ≤ (exp (Cw / T.γ n)) ^ (2 * T.γ n) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = exp (2 * Cw) := by rw [← exp_mul]; congr 1; field_simp
  have hshallow : (T.k n (S.a + l) / T.k n f) ^ (2 * T.γ n) ≤ θ' := by
    refine le_trans ?_ (hθn.trans (le_max_left _ _))
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact div_le_div₀ hkm1.le (stepK_antitone T n (by omega) hl) hkm
      (stepK_antitone T n (by have := S.one_le_a; omega) hfm)
  have hmain : (Sel.sel.P n l / u) ^ (2 * T.γ n) ≤ θ'' := by
    rw [Real.div_rpow hP.le hu.le]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu _)]
    refine hPm.trans ?_
    have e1 : (T.k n (S.a + l) / T.k n S.a) ^ (2 * T.γ n) =
        (T.k n (S.a + l) / T.k n f) ^ (2 * T.γ n) * u ^ (2 * T.γ n) := by
      rw [← Real.mul_rpow (by positivity) hu.le]; congr 1; simp only [u]; field_simp
    have e2 : (1 : ℝ) = (T.k n S.a / T.k n f) ^ (2 * T.γ n) * u ^ (2 * T.γ n) := by
      rw [← Real.mul_rpow (by positivity) hu.le]
      simp only [u]; rw [show T.k n S.a / T.k n f * (T.k n f / T.k n S.a) = 1 by field_simp,
        Real.one_rpow]
    have hu0 : 0 < u ^ (2 * T.γ n) := Real.rpow_pos_of_pos hu _
    calc (T.k n (S.a + l) / T.k n S.a) ^ (2 * T.γ n) + ε₁
        = ((T.k n (S.a + l) / T.k n f) ^ (2 * T.γ n) +
            ε₁ * (T.k n S.a / T.k n f) ^ (2 * T.γ n)) * u ^ (2 * T.γ n) := by
          rw [add_mul, ← e1, mul_assoc, ← e2, mul_one]
      _ ≤ (θ' + (θ'' - θ')) * u ^ (2 * T.γ n) := by
          gcongr
          calc ε₁ * (T.k n S.a / T.k n f) ^ (2 * T.γ n) ≤ ε₁ * exp (2 * Cw) := by gcongr
            _ = θ'' - θ' := by simp only [ε₁]; rw [mul_assoc, ← exp_add]; simp
      _ = θ'' * u ^ (2 * T.γ n) := by ring
  have hlog : 2 * T.γ n * log (Sel.sel.P n l / u) ≤ log θ'' := by
    rw [← Real.log_rpow (div_pos hP hu)]
    exact log_le_log (Real.rpow_pos_of_pos (div_pos hP hu) _) hmain
  have : log θ'' ≤ -c₁ := by have := min_le_left (-log θ'') (1 / 2); simp only [c₁]; linarith
  linarith

private lemma sum_castLE_filter_r {M b : ℕ} (h : b ≤ M) (f : Fin M → ℝ) :
    ∑ i : Fin b, f (Fin.castLE h i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => (i : ℕ) + 1 ≤ b), f i := by
  refine Finset.sum_bij (fun i _ => Fin.castLE h i) (fun i _ => ?_) (fun i _ i' _ hii' => ?_)
    (fun i hi => ?_) (fun i _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]; omega
  · exact Fin.castLE_injective h hii'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i, by omega⟩, Finset.mem_univ _, Fin.ext (by simp)⟩

private lemma rows_total_le {c₁ δ D N : ℝ} (hc₁ : 0 ≤ c₁) (hδ : δ * (5 * D + 3) = c₁ / 2)
    (hδ0 : 0 < δ) (hN : N ≤ D * (4 * δ) + ((1 + δ) * (1 - c₁) + δ)) :
    δ + (D * δ + N) ≤ 1 - c₁ / 2 := by
  have : (1 + δ) * (1 - c₁) ≤ 1 - c₁ + δ := by nlinarith [mul_nonneg hδ0.le hc₁]
  linarith

/-- `(retainF)` for the retained prefix `a, …, m` of the group `a, …, b`, summed over the retained
sites, given a strict gap after `m` if `m < b` and the separation of the selected sites. -/
theorem group_retainFR (hj : 2 ≤ j) (S : GroupStage T) (b m : ℕ) (ham : S.a ≤ m) (hm : m ≤ b)
    (hbj : b ≤ j) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hθ : ∃ θ < 1, m < b → ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n m ≤ θ)
    (Sel : GroupSeeds T S b)
    (hsep : ∀ l l' : Fin (b + 1 - S.a), l ≠ l' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      2 * T.γ n * Real.log (1 / (T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'))) ≤
        Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
          (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) + ε) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ m → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l : Fin (m + 1 - S.a),
            Real.exp (-((T.el n).κ i * ‖x - Sel.X n (Sel.ret hm l)‖ / 4)) := by
  classical
  set d := b + 1 - S.a with hd
  set e := m + 1 - S.a with he
  have hed : e ≤ d := retainedLE hm
  set cl : Fin e → Fin d := Fin.castLE hed
  have he1 : 1 ≤ e := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (he1.trans hed)
  have : Nonempty (Fin e) := ⟨⟨0, he1⟩⟩
  have hj1 : 1 ≤ j := by omega
  obtain ⟨θ, hθ1, hθev⟩ := hθ
  obtain ⟨c₁, hc₁, hc₁2, hq⟩ := shallow_q hj S hm hbj hmin Sel hθ1 hθev
  obtain ⟨Cw, hCw, Cs, hCs, hstage⟩ := stage_fields hj S hbj hmin
  set δ : ℝ := c₁ / (2 * (5 * d + 3))
  have hδ : 0 < δ := by positivity
  have hδd : δ * (5 * d + 3) = c₁ / 2 := by simp only [δ]; field_simp
  have hδ1 : δ ≤ 1 := by
    simp only [δ]; rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨B₁, hB₁, hrows⟩ := group_rows Sel hCw hδ
  have hrowsf := group_rows_far Sel hδ
  set β : ℝ := 1 - c₁ / 2
  have hβ0 : 0 ≤ β := by simp only [β]; linarith
  have hβ1 : β < 1 := by simp only [β]; linarith
  -- shallow sites are mutually far at every retained level
  have hfar : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f ∈ Finset.Icc S.a m, ∀ l l' : Fin d,
      m + 1 ≤ S.a + l → m + 1 ≤ S.a + l' → l ≠ l' →
        7 ≤ T.k n f * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l') := by
    refine (Finset.eventually_all _).2 fun f hf => eventually_all.2 fun l =>
      eventually_all.2 fun l' => ?_
    by_cases h : m + 1 ≤ S.a + l ∧ m + 1 ≤ S.a + l' ∧ l ≠ l'
    · have hmb : m < b := by have := l.2; omega
      have hf' := Finset.mem_Icc.1 hf
      exact (shallow_far hj S hmb hbj Sel hθ1 (hθev hmb) hsep (by have := S.one_le_a; omega)
        hf'.2 l l' h.1 h.2.1 h.2.2).mono fun n hn _ _ _ => hn
    · exact Eventually.of_forall fun n h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  refine ⟨2 / (1 - β) * e * Cs * B₁, ?_⟩
  filter_upwards [hstage, hrows, hrowsf, hfar, hq] with n hsn hrn hrfn hfarn hqn
  intro i hai him
  have hib : (i : ℕ) + 1 ≤ b := him.trans hm
  obtain ⟨hγ1, hst⟩ := hsn
  obtain ⟨hκeq, hlow, -, hscr, hsup⟩ := hst i hai hib
  set k := T.k n S.a
  have hk : 0 < k := stepK_pos T hj1 n S.one_le_a S.a_le_j
  set κ := (T.el n).κ i
  have hκ : 0 < κ := (T.el n).κ_pos i
  have hγ := T.γ_pos n
  set u := κ / k
  have hu0 : 0 < u := div_pos hκ hk
  have hu : exp (-(Cw / T.γ n)) ≤ u := by
    rw [le_div_iff₀ hk, mul_comm]; exact hlow
  have hR := hrn u hu
  have hRf := hrfn u hu0
  set q : Fin d → ℝ := fun l => 1 + 2 * T.γ n * log (Sel.sel.P n l / u)
  set ret : Fin d → Prop := fun l => (l : ℕ) + 1 ≤ e
  set src : Fin d → Prop := fun l => ret l ∧ δ < q l
  set Yp : Fin e → Plane → ℝ := fun l =>
    if δ < q (cl l) then rescale k⁻¹ 0 (Sel.annPiece n (cl l)) else 0
  set Zk : Plane → ℝ := Sel.unusedPiece n + (∑ l, Sel.outPiece n l +
    ∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l)
  set Zp := rescale k⁻¹ 0 Zk
  set r : Fin e → ℝ := fun l => if δ < q (cl l) then Sel.R n (cl l) else 0
  have hsumM : ∀ {W : Fin d → Plane → ℝ}, (∀ l, Measurable (W l)) →
      Measurable (∑ l, W l) := fun {W} h => by
    convert Finset.measurable_sum Finset.univ (fun l _ => h l) using 1
    ext y; simp [Finset.sum_apply]
  have hYm : ∀ l, Measurable (Yp l) := fun l => by
    simp only [Yp]; split_ifs
    · exact Bootstrap.measurable_rescale (Sel.measurable_annPiece n _)
    · exact measurable_const
  have hY0 : ∀ l y, 0 ≤ Yp l y := fun l y => by
    simp only [Yp]; split_ifs
    · exact Bootstrap.rescale_nonneg (Sel.annPiece_nonneg n _) y
    · exact le_rfl
  have hite_m : ∀ l, Measurable (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) :=
    fun l => by split_ifs; exacts [measurable_const, Sel.measurable_annPiece n l]
  have hite_0 : ∀ l y, 0 ≤ (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) y :=
    fun l y => by split_ifs; exacts [le_rfl, Sel.annPiece_nonneg n l y]
  have hout_0 : ∀ y, 0 ≤ (∑ l, Sel.outPiece n l) y := fun y => by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => Sel.outPiece_nonneg n l y
  have hite_s0 : ∀ y, 0 ≤ (∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l) y :=
    fun y => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => hite_0 l y
  have hZkm : Measurable Zk :=
    (Sel.measurable_unusedPiece n).add ((hsumM fun l =>
      Sel.measurable_outPiece n l).add (hsumM hite_m))
  have hZk0 : ∀ y, 0 ≤ Zk y := fun y =>
    add_nonneg (Sel.unusedPiece_nonneg n y) (add_nonneg (hout_0 y) (hite_s0 y))
  have hZm : Measurable Zp := Bootstrap.measurable_rescale hZkm
  have hZ0 : ∀ y, 0 ≤ Zp y := Bootstrap.rescale_nonneg hZk0
  have hV0 : ∀ y, 0 ≤ T.V n y := (T.opt n).admissible.2.1
  have hdec : ∀ y ∈ S.Ω n, T.V n y ≤ ∑ l, Yp l y + Zp y := by
    intro y hy
    refine le_of_eq ?_
    have hV : T.V n y = k ^ 2 * stageExterior T S n (k • y) := by
      simp only [stageExterior, rescale, zero_add]
      rw [show T.k n S.a = k from rfl, smul_smul, inv_mul_cancel₀ hk.ne', one_smul,
        Set.indicator_of_mem hy]
      field_simp
    have hYp : ∀ l, Yp l y = k ^ 2 *
        (if δ < q (cl l) then Sel.annPiece n (cl l) (k • y) else 0) := by
      intro l; simp only [Yp]; split_ifs
      · rw [Bootstrap.rescale_inv_apply]
      · simp
    have hsrc : ∑ l : Fin e, (if δ < q (cl l) then Sel.annPiece n (cl l) (k • y) else 0) =
        ∑ l : Fin d, (if src l then Sel.annPiece n l (k • y) else 0) := by
      rw [sum_castLE_filter_r hed
        (fun l => if δ < q l then Sel.annPiece n l (k • y) else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [src, ret]
      by_cases h1 : (l : ℕ) + 1 ≤ e <;> by_cases h2 : δ < q l <;> simp [h1, h2]
    rw [hV, Finset.sum_congr rfl (fun l _ => hYp l), ← Finset.mul_sum, hsrc]
    simp only [Zp]
    rw [Bootstrap.rescale_inv_apply, ← mul_add]
    congr 1
    have : ∀ l, Sel.annPiece n l (k • y) = (if src l then Sel.annPiece n l (k • y) else 0) +
        (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) (k • y) := fun l => by
      split_ifs <;> simp
    rw [Sel.stageExterior_decomp n (k • y), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib]
    simp only [Zk, Pi.add_apply, Finset.sum_apply]
    ring
  have hYsupp : ∀ l y, Yp l y ≠ 0 → ‖y - Sel.X n (cl l)‖ ≤ r l := by
    intro l y hy
    simp only [Yp] at hy
    split_ifs at hy with hs
    · simp only [r, hs, ite_true]
      rw [Bootstrap.rescale_inv_apply] at hy
      have hmem : k • y ∈ Sel.annSet n (cl l) ∩ Sel.sel.E n (cl l) := by
        by_contra h
        exact hy (by simp [GroupSeeds.annPiece, Set.indicator_of_notMem h])
      have h2 := hmem.1.2
      have hP := Sel.sel.P_pos n (cl l)
      have he' : Sel.sel.P n (cl l) • (k • y - Sel.sel.x n (cl l)) - 0 =
          (Sel.sel.P n (cl l) * k) • (y - Sel.X n (cl l)) := by
        simp only [GroupSeeds.X, sub_zero, smul_sub, smul_smul, mul_assoc]
        rw [show T.k n S.a = k from rfl, mul_inv_cancel₀ hk.ne', mul_one]
      rw [he', norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      rw [GroupSeeds.R, le_div_iff₀ (by positivity), mul_comm]
      exact h2
    · exact absurd rfl hy
  have hκR : ∀ l, δ < q l → κ * Sel.R n l ≤ 1 := by
    intro l hs
    have := (hR 0).2.2.1 l hs
    have hP := Sel.sel.P_pos n l
    calc κ * Sel.R n l = u * (refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) /
          Sel.sel.P n l) := by
          simp only [GroupSeeds.R, u]; rw [show T.k n S.a = k from rfl]; field_simp
      _ ≤ 1 := this
  have hr : ∀ l, κ * r l ≤ 1 := by
    intro l
    simp only [r]
    split_ifs with hs
    · exact hκR _ hs
    · simp
  have hrowY : ∀ l x, ∫⁻ y, Bootstrap.rowInt κ (Yp l) x y ≤ ENNReal.ofReal B₁ := by
    intro l x
    simp only [Yp]
    split_ifs
    · rw [Bootstrap.lintegral_rowInt_rescale hk (Bootstrap.measurable_rescale
        (Sel.measurable_annPiece n _)) 0 x, Bootstrap.rescale_rescale_inv hk, sub_zero]
      exact (hR (k • x)).1 _
    · rw [Bootstrap.lintegral_rowInt_zero]; exact bot_le
  have hrowZ : ∀ x, ∫⁻ y in S.Ω n, Bootstrap.rowInt κ Zp x y ≤ ENNReal.ofReal β := by
    intro x
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [Bootstrap.lintegral_rowInt_rescale hk hZm 0 x, Bootstrap.rescale_rescale_inv hk,
      sub_zero]
    set ξ := k • x
    obtain ⟨-, hweak, -, hout, hun⟩ := hR ξ
    simp only [Zk]
    rw [Bootstrap.lintegral_rowInt_add (W₂ := ∑ l, Sel.outPiece n l +
        ∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l)
      (Sel.measurable_unusedPiece n) (Sel.unusedPiece_nonneg n)
      (fun y => add_nonneg (hout_0 y) (hite_s0 y)),
      Bootstrap.lintegral_rowInt_add (hsumM fun l => Sel.measurable_outPiece n l) hout_0
        hite_s0,
      Bootstrap.lintegral_rowInt_sum _ (Sel.measurable_outPiece n) (Sel.outPiece_nonneg n),
      Bootstrap.lintegral_rowInt_sum _ hite_m hite_0]
    set A : ℝ := (1 + δ) * (1 - c₁) + δ
    have hA0 : 0 ≤ A := add_nonneg (mul_nonneg (by linarith) (by linarith)) hδ.le
    set near : Fin d → Prop := fun l => ¬ src l ∧ δ < q l ∧
      u * (‖ξ - Sel.sel.x n l‖ -
        refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) < 1
    have hite : ∀ l, ∫⁻ y, Bootstrap.rowInt u
        (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) ξ y ≤
        ENNReal.ofReal (4 * δ + if near l then A else 0) := by
      intro l
      split_ifs with hs hn hn
      · exact absurd hs hn.1
      · rw [Bootstrap.lintegral_rowInt_zero]; exact bot_le
      · -- active shallow and near
        refine (hRf ξ l).1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hsh : m + 1 ≤ S.a + l := by
          by_contra h; exact hn.1 ⟨by simp only [ret]; omega, hn.2.1⟩
        have hql := hqn ((i : ℕ) + 1) hai him l hsh
        rw [← hκeq] at hql
        have : max 0 (q l) ≤ 1 - c₁ := max_le (by linarith) hql
        simp only [A]
        nlinarith
      · by_cases hql : q l ≤ δ
        · exact (hweak l hql).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
        · push Not at hql
          have hfar' : 1 ≤ u * (‖ξ - Sel.sel.x n l‖ -
              refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) := by
            by_contra h; push Not at h; exact hn ⟨hs, hql, h⟩
          exact ((hRf ξ l).2 hfar').trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hone : (Finset.univ.filter near).card ≤ 1 := by
      refine Finset.card_le_one.2 fun l hl l' hl' => ?_
      by_contra hll
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
      have hsh : ∀ l, near l → m + 1 ≤ S.a + l := fun l h => by
        by_contra h'; exact h.1 ⟨by simp only [ret]; omega, h.2.1⟩
      have h7 := hfarn ((i : ℕ) + 1) (Finset.mem_Icc.2 ⟨hai, him⟩) l l' (hsh l hl) (hsh l' hl')
        hll
      rw [← hκeq] at h7
      have h1 := hκR l hl.2.1
      have h2 := hκR l' hl'.2.1
      have hRl : u * (refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) =
          κ * Sel.R n l := by
        simp only [GroupSeeds.R, u]; rw [show T.k n S.a = k from rfl]; field_simp
      have hRl' : u * (refRadius (T.γ n) * exp (Sel.sel.v n l' / T.γ n) / Sel.sel.P n l') =
          κ * Sel.R n l' := by
        simp only [GroupSeeds.R, u]; rw [show T.k n S.a = k from rfl]; field_simp
      have hn1 := hl.2.2
      have hn2 := hl'.2.2
      rw [mul_sub, hRl] at hn1
      rw [mul_sub, hRl'] at hn2
      have hX : κ * ‖Sel.X n l - Sel.X n l'‖ ≤
          u * ‖ξ - Sel.sel.x n l‖ + u * ‖ξ - Sel.sel.x n l'‖ := by
        have e1 : Sel.X n l - Sel.X n l' = k⁻¹ • ((ξ - Sel.sel.x n l') - (ξ - Sel.sel.x n l)) := by
          simp only [GroupSeeds.X]; rw [show T.k n S.a = k from rfl, smul_sub, smul_sub,
            smul_sub]; abel
        rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), ← mul_assoc,
          show κ * k⁻¹ = u by simp only [u]; ring, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [add_comm])) hu0.le
      have hR0 : 0 ≤ κ * Sel.R n l := by
        have := Sel.sel.P_pos n l
        unfold GroupSeeds.R refRadius; positivity
      have hR0' : 0 ≤ κ * Sel.R n l' := by
        have := Sel.sel.P_pos n l'
        unfold GroupSeeds.R refRadius; positivity
      nlinarith
    have hg0 : ∀ l, 0 ≤ 4 * δ + (if near l then A else 0) := fun l =>
      add_nonneg (by positivity) (by split_ifs; exacts [hA0, le_rfl])
    have hS0 : 0 ≤ ∑ l : Fin d, (4 * δ + if near l then A else 0) :=
      Finset.sum_nonneg fun l _ => hg0 l
    calc _ ≤ ENNReal.ofReal δ + (∑ _l : Fin d, ENNReal.ofReal δ +
          ∑ l : Fin d, ENNReal.ofReal (4 * δ + if near l then A else 0)) := by
          gcongr with l _ l _
          · exact hout l
          · exact hite l
      _ = ENNReal.ofReal (δ + (d * δ + ∑ l : Fin d, (4 * δ + if near l then A else 0))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le),
            ← ENNReal.ofReal_sum_of_nonneg (fun l _ => hg0 l),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) hδ.le) hS0,
            ← ENNReal.ofReal_add hδ.le (add_nonneg (mul_nonneg (by positivity) hδ.le) hS0)]
      _ ≤ ENNReal.ofReal β := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum : ∑ l : Fin d, (4 * δ + if near l then A else 0) ≤ d * (4 * δ) + A := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_filter]
            gcongr
            calc ∑ l ∈ Finset.univ.filter near, A = (Finset.univ.filter near).card * A := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hone) hA0
              _ = A := one_mul A
          exact rows_total_le hc₁.le hδd hδ hsum
  have hgood : ∀ᵐ x ∂volume, x ∈ S.Ω n → |elField (T.el n) i x| ≤ Cs * κ ^ T.γ n ∧
      ENNReal.ofReal |elField (T.el n) i x| ≤
        ∫⁻ y in S.Ω n, ENNReal.ofReal (freeKernel κ (x - y) * T.V n y *
          |elField (T.el n) i y|) := by
    filter_upwards [hscr, hsup] with x h1 h2 hx using ⟨h2 hx, h1 hx⟩
  have hboot := Bootstrap.bootstrap_lt (S.Ω_meas n) hβ0 hβ1 (F := elField (T.el n) i)
    (V := T.V n) (fun l => Sel.X n (cl l)) r hκ (by positivity) hB₁ hZm hYm hY0 hZ0 hV0 hdec
    hYsupp hr hrowY hrowZ hgood
  filter_upwards [hboot] with x hx hxΩ
  refine (hx hxΩ).trans (le_of_eq ?_)
  simp only [Bootstrap.expSum, Fintype.card_fin, cl, GroupSeeds.ret]
  ring

end LTFixedRank
