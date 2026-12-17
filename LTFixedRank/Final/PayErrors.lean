import LTFixedRank.Final.PayErrors.Convert
import LTFixedRank.Final.PayErrors.Arith
import LTFixedRank.Shallow.Cells

/-!
# Paying the errors of the disjoint cells

Paper, Section 7. With the decay `(fieldtail)` and the separation `X ≥ c/γ`, the disjoint
enlarged cells `E_i = Ω ∩ B(x_i, X/(8 v_i))`, the budget `(physicalbudget)` and the one-cell
comparisons `(convert)` give `𝒮 ≤ C r ξ / h²`, contradicting the lower bound
`𝒮 ≥ c r (1+B)⁻¹ e^{-C'X}`.

* `pair_bound`: for `i ≠ k`, `J(c_{ik} p_i D_{ik}) ≤ M_i + L₀(δ_i + σ_i)`, from the marks and the
  matching (`mark_{ik}/a_{π i} → 0`, or `c_{ik} = 1` and `log(mark_{ik}/p_i) ≤ σ_i + δ_i`);
* `pay_errors_false`: `Q_top ≤ Σ (b_i^r - p_i^r) ≤ 6 r Σ δ_i` by `(physicalbudget)`, then
  `(convert)`, absorption (`ε (1 + B) → 0`), `(total)` and `(discard)` give
  `𝒮 ≤ 48 q C r ξ e^{2B}`; with the lower bound for `𝒮` at a pair attaining `X`,
  `c ≤ C q (1 + B) e^{2B - a/γ - (a/(8γ) - C') X} → 0`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

theorem exp_neg_le_one_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- The marked bound for one ordered pair. -/
theorem pair_bound (A : TreeAccount C) (P : PayCells A) (i k : Fin F.q) :
    ∀ᶠ n in (𝔘 : Filter ℕ), i ≠ k →
      besselJ (A.cfac n (P.p n i) k * P.p n i * C.D n i k) ≤
        A.M n i + 2 * besselK0 1 * (P.δ n i + A.σ n i) := by
  by_cases hik : i = k
  · exact Eventually.of_forall fun _ h => absurd hik h
  obtain ⟨cs, hcs, hsep⟩ := A.sep
  have hK1 : 0 < besselK0 1 := besselK0_pos one_pos
  have hratio : ∀ᶠ n in (𝔘 : Filter ℕ), P.p n i / F.a n (A.π i) ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    (P.p_ratio i).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hγ : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < cs / 2 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  have hbase : ∀ᶠ n in (𝔘 : Filter ℕ), F.a n (A.π i) / 2 ≤ P.p n i ∧ P.p n i ≤ 2 * F.a n (A.π i) ∧
      0 ≤ P.δ n i ∧ 0 ≤ A.σ n i ∧ 0 < A.mark n i k ∧
      besselJ (A.mark n i k * C.D n i k) ≤ A.M n i ∧ 0 < C.D n i k ∧ 1 ≤ P.p n i * C.D n i k := by
    filter_upwards [hratio, P.δ_nonneg, A.σ_nonneg, A.mark_pos, A.mark_le, hsep, hγ] with
      n hr hδ hσ hm hml hs hγn
    have ha := F.a_pos n (A.π i)
    have hγ0 := T.γ_pos n
    rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha] at hr
    have h2 : 2 ≤ min (A.v n i) (A.v n k) * C.D n i k := by
      refine le_trans ?_ (hs i k hik)
      rw [le_div_iff₀ hγ0]; linarith
    have hvi := A.v_pos n i
    have hvk := A.v_pos n k
    have hD0 : 0 ≤ C.D n i k := norm_nonneg _
    have hmin : min (A.v n i) (A.v n k) ≤ F.a n (A.π i) := (min_le_left _ _).trans (A.v_le n i).2
    have hD : 0 < C.D n i k := by
      by_contra h
      have : C.D n i k = 0 := le_antisymm (not_lt.1 h) hD0
      rw [this, mul_zero] at h2; linarith
    refine ⟨by linarith, by linarith, hδ i, hσ i, hm i k, hml i k hik, hD, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hmin hD0]
  rcases A.mark_case i k hik with h1 | ⟨⟨Ac, hAc⟩, hlog⟩
  · have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), A.mark n i k / F.a n (A.π i) < 1 / 4 :=
      h1.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hbase, hsmall] with n hb hs _
    obtain ⟨hp1, -, hδ, hσ, hm, hml, hD, -⟩ := hb
    have ha := F.a_pos n (A.π i)
    rw [div_lt_iff₀ ha] at hs
    have hc : 7 / 8 ≤ A.cfac n (P.p n i) k := by
      unfold TreeAccount.cfac; split_ifs <;> norm_num
    have hle : A.mark n i k * C.D n i k ≤ A.cfac n (P.p n i) k * P.p n i * C.D n i k := by
      refine mul_le_mul_of_nonneg_right ?_ hD.le
      nlinarith
    have := besselJ_antitone (mul_pos hm hD) hle
    nlinarith
  · set Ac' := max Ac 1
    have hγA : ∀ᶠ n in (𝔘 : Filter ℕ), (8 * Ac') * T.γ n < A.a :=
      T.eventually_mul_γ_lt _ A.a_pos
    filter_upwards [hbase, hAc, hlog, hγA, P.p_pos, P.root] with n hb hA hl hγn hpp hroot _
    obtain ⟨-, hp2, hδ, hσ, hm, hml, hD, hpD⟩ := hb
    have hγ0 := T.γ_pos n
    have hvk := A.v_pos n k
    have hp := hpp i
    have hA' : F.a n (A.π i) ≤ Ac' * A.v n k :=
      hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hvk.le)
    have hc : A.cfac n (P.p n i) k = 1 := by
      have hcond : 2 * P.p n i ≤ A.a * A.v n k / (2 * T.γ n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [le_max_right Ac 1]
      unfold TreeAccount.cfac
      exact ite_eq_left_iff.2 fun h => absurd hcond h
    rw [hc, one_mul]
    have hlog' : Real.log (A.mark n i k * C.D n i k / (P.p n i * C.D n i k)) ≤
        P.δ n i + A.σ n i := by
      rw [mul_div_mul_right _ _ hD.ne']
      have hb : A.mark n i k / P.p n i = A.mark n i k / C.sepRoot n i * Real.exp (P.δ n i) := by
        rw [hroot i]; field_simp
      rw [hb, Real.log_mul (div_pos hm (by rw [hroot i]; positivity)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      linarith
    have := besselJ_le_add hpD (mul_pos hm hD) (add_nonneg hδ hσ) hlog'
    linarith

set_option maxHeartbeats 1600000 in
/-- Section 7: the final contradiction for `q ≥ 2`. -/
theorem pay_errors_false (hq : 2 ≤ F.q) (A : TreeAccount C) (P : PayCells A) : False := by
  obtain ⟨Kc, hKc, hconv⟩ := P.convert
  obtain ⟨KM, hKM, hMsum⟩ := A.M_sum
  obtain ⟨cS, hcS, A', hA', hSlow⟩ := A.S_lower
  obtain ⟨cX, hcX, hX⟩ := A.X_lower
  set a := A.a with ha_def
  have ha : 0 < a := A.a_pos
  set L0 := 2 * besselK0 1 with hL0_def
  have hL0 : 0 < L0 := by have := besselK0_pos one_pos; positivity
  set c1 := (Real.exp (-2) / 3) ^ 2 with hc1_def
  have hc1 : 0 < c1 := by positivity
  set q : ℝ := (F.q : ℝ) with hq_def
  have hq2 : (2 : ℝ) ≤ q := by rw [hq_def]; exact_mod_cast hq
  have hpair : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
      besselJ (A.cfac n (P.p n i) k * P.p n i * C.D n i k) ≤ A.M n i + L0 * (P.δ n i + A.σ n i) :=
    eventually_all.2 fun i => eventually_all.2 fun k => pair_bound A P i k
  have hratio : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, P.p n i / F.a n (A.π i) < 2 :=
    eventually_all.2 fun i => (P.p_ratio i).eventually (Iio_mem_nhds (by norm_num))
  have hδ1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, P.δ n i < 1 :=
    eventually_all.2 fun i => (P.δ_lim i).eventually (Iio_mem_nhds (by norm_num))
  have hγB : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * F.B n < a / 6 :=
    (gamma_mul_B F).eventually (Iio_mem_nhds (by positivity))
  have g2 := T.eventually_mul_γ_lt 2 (ε := 1) one_pos
  have g3 := T.eventually_mul_γ_lt ((q - 1) * L0 * Kc * 3 / a) (ε := 1 / 2) (by norm_num)
  have g4 := T.eventually_mul_γ_lt (12 * (q - 1) * (KM + L0 / 4) * Kc * 3 / a) (ε := 1 / 4)
    (by norm_num)
  have g5 := T.eventually_mul_γ_lt (24 * A') ha
  have g6 := T.eventually_mul_γ_lt (96 * q * Kc / a) (mul_pos hcS hc1)
  have hbud := physical_budget F
  have hdis := A.discard_sup hq
  refine false_of_eventually_false ?_
  filter_upwards [hpair, hratio, hδ1, P.δ_nonneg, A.σ_nonneg, A.total, hMsum, hSlow, hconv, hdis,
    P.test, hbud, hX, hγB, g2, g3, g4, g5, g6, P.p_pos, P.root] with n hpair hratio hδ1 hδ0 hσ0 htot
    hMs hSl hconv hdis htest hbud hX hγB g2 g3 g4 g5 g6 hpp hroot
  -- the data at `n`
  have hγ := T.γ_pos n
  set γ := T.γ n with hγ_def
  set r := Exps.r γ with hr_def
  have hr : r = 2 * γ := rfl
  have hr0 : 0 < r := by rw [hr]; positivity
  set B := F.B n with hB_def
  have hB0 : 0 ≤ B := F.B_nonneg n
  set S := A.S n
  set ξ := A.ξ n with hξ_def
  have hξ0 : 0 < ξ := Real.exp_pos _
  have hh : 1 / F.h n ^ 2 = Real.exp (2 * B) := F.inv_h_sq n
  set E := Real.exp (-(a / (2 * γ))) with hE_def
  have hE0 : 0 < E := Real.exp_pos _
  have hXn := hX hq
  have hX0 : 0 < A.X n := lt_of_lt_of_le (div_pos hcX hγ) hXn
  -- the physical budget for the enlarged cells
  have hbud' : ∑ i, P.p n i ^ r ≤ ∑ i, F.a n i ^ r :=
    hbud (Fin F.q) (A.cell n) (fun i => (A.cell n i).indicator (F.U n)) (P.p n)
      (A.cell_meas n) (A.cell_subset n) (A.cell_disjoint n)
      (fun i => (P.U_meas n).indicator (A.cell_meas n i))
      (fun i x => ⟨Set.indicator_nonneg (fun x _ => F.U_nonneg n x) x, le_rfl⟩)
      (fun i => (htest i).1) (fun i => (htest i).2)
  -- `Q_top ≤ 6 r Σ δ_i`
  have hQ : ∑ i, C.sepRoot n i ^ r - ∑ i, F.a n i ^ r ≤ 6 * r * ∑ i, P.δ n i := by
    have hterm : ∀ i, C.sepRoot n i ^ r - P.p n i ^ r ≤ 6 * r * P.δ n i := by
      intro i
      have hai := F.a_pos n (A.π i)
      have hp2 : P.p n i ≤ 2 := by
        have := hratio i
        rw [div_lt_iff₀ hai] at this
        linarith [F.a_le_one n (A.π i)]
      rw [hroot i]
      exact rpow_mul_exp_sub_le (hpp i) hp2 (hδ0 i) (hδ1 i).le hr0 (by rw [hr]; linarith)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linarith
  -- `(convert)` at `ξ`
  have hconv' := hconv ξ hξ0.le hdis
  have hsumJ : ∀ i, ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n (P.p n i) k * P.p n i * C.D n i k)
      ≤ (q - 1) * (A.M n i + L0 * (P.δ n i + A.σ n i)) := by
    intro i
    have := Finset.sum_le_sum fun k (hk : k ∈ Finset.univ.erase i) =>
      hpair i k (Finset.ne_of_mem_erase hk).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at this
    simpa [hq_def] using this
  have hδi : ∀ i, P.δ n i ≤ Kc * ξ * Real.exp (2 * B) +
      Kc * E * ((q - 1) * (A.M n i + L0 * (P.δ n i + A.σ n i))) := by
    intro i
    have h := hconv' i
    have : Kc * ξ / F.h n ^ 2 = Kc * ξ * Real.exp (2 * B) := by
      rw [← hh]; ring
    rw [this] at h
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsumJ i) (mul_nonneg hKc.le hE0.le)))
  set Sδ := ∑ i, P.δ n i
  set Sσ := ∑ i, A.σ n i
  set SM := ∑ i, A.M n i
  have hsumδ : Sδ ≤ q * (Kc * ξ * Real.exp (2 * B)) + Kc * E * (q - 1) * (SM + L0 * Sδ + L0 * Sσ) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hδi i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at this
    have hs : ∑ i, (q - 1) * (A.M n i + L0 * (P.δ n i + A.σ n i)) =
        (q - 1) * (SM + L0 * Sδ + L0 * Sσ) := by
      rw [← Finset.mul_sum]; congr 1
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; simp only [SM, Sδ, Sσ]; ring
    rw [hs] at this
    calc Sδ ≤ _ := this
      _ = _ := by rw [hq_def]; ring
  -- positivity of `𝒮` and the pair attaining `X`
  obtain ⟨i0, k0, hik0, hXeq⟩ := A.exists_X_eq hq n
  have hSl0 := hSl i0 k0 hik0
  rw [← hXeq] at hSl0
  have hJX := besselJ_ge (mul_pos hA' hX0)
  have hS0 : 0 < S := by
    have : 0 < (1 + B) * S := lt_of_lt_of_le
      (mul_pos (mul_pos hcS hr0) (lt_of_lt_of_le (mul_pos hc1 (Real.exp_pos _)) hJX)) hSl0
    exact pos_of_mul_pos_right this (by linarith)
  -- smallness of `ε (1 + B)`
  have hBle : B < a / (6 * γ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hEB : E * (1 + B) ≤ 3 * γ / a := by
    have h1 : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    calc E * (1 + B) ≤ E * Real.exp B := mul_le_mul_of_nonneg_left h1 hE0.le
      _ = Real.exp (-(a / (3 * γ)) - (a / (6 * γ) - B)) := by
          rw [hE_def, ← Real.exp_add]; congr 1; field_simp; ring
      _ ≤ Real.exp (-(a / (3 * γ))) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / (a / (3 * γ)) := exp_neg_le_one_div (by positivity)
      _ = 3 * γ / a := by field_simp
  have hE1 : E ≤ 3 * γ / a := le_trans (le_mul_of_one_le_right hE0.le (by linarith)) hEB
  -- absorption
  have hab1 : Kc * E * (q - 1) * L0 ≤ 1 / 2 := by
    have : Kc * E * (q - 1) * L0 ≤ (q - 1) * L0 * Kc * 3 / a * γ := by
      have h := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ Kc * (q - 1) * L0 from
        mul_nonneg (mul_nonneg hKc.le (by linarith)) hL0.le)
      calc Kc * E * (q - 1) * L0 = Kc * (q - 1) * L0 * E := by ring
        _ ≤ Kc * (q - 1) * L0 * (3 * γ / a) := h
        _ = _ := by ring
    linarith
  have hab2 : 12 * (Kc * E * (q - 1) * (KM * (1 + B) + L0 / 4)) ≤ 1 / 4 := by
    have hq1 : 0 ≤ q - 1 := by linarith
    have : Kc * E * (q - 1) * (KM * (1 + B) + L0 / 4) ≤
        (q - 1) * (KM + L0 / 4) * Kc * (E * (1 + B)) := by
      have : KM * (1 + B) + L0 / 4 ≤ (KM + L0 / 4) * (1 + B) := by nlinarith [mul_nonneg hL0.le hB0]
      have hKE : 0 ≤ Kc * E * (q - 1) := mul_nonneg (mul_nonneg hKc.le hE0.le) hq1
      calc Kc * E * (q - 1) * (KM * (1 + B) + L0 / 4) ≤
          Kc * E * (q - 1) * ((KM + L0 / 4) * (1 + B)) := mul_le_mul_of_nonneg_left this hKE
        _ = _ := by ring
    have h2 : (q - 1) * (KM + L0 / 4) * Kc * (E * (1 + B)) ≤
        (q - 1) * (KM + L0 / 4) * Kc * (3 * γ / a) :=
      mul_le_mul_of_nonneg_left hEB
        (mul_nonneg (mul_nonneg hq1 (add_nonneg hKM.le (by linarith))) hKc.le)
    have h3 : 12 * ((q - 1) * (KM + L0 / 4) * Kc * (3 * γ / a)) =
        12 * (q - 1) * (KM + L0 / 4) * Kc * 3 / a * γ := by ring
    linarith
  -- `𝒮 ≤ 48 q K r ξ e^{2B}`
  have hrSδ : r * Sδ ≤ 2 * (q * Kc * r * ξ * Real.exp (2 * B)) +
      2 * (Kc * E * (q - 1) * (KM * (1 + B) + L0 / 4)) * S := by
    have h1 := mul_le_mul_of_nonneg_left hsumδ hr0.le
    have hq1 : 0 ≤ q - 1 := by linarith
    have hKE : 0 ≤ Kc * E * (q - 1) := mul_nonneg (mul_nonneg hKc.le hE0.le) hq1
    have hσ' := htot.2
    have h2 : Kc * E * (q - 1) * (r * SM) ≤ Kc * E * (q - 1) * (KM * (1 + B) * S) :=
      mul_le_mul_of_nonneg_left hMs hKE
    have h3 : Kc * E * (q - 1) * (L0 * (r * Sσ)) ≤ Kc * E * (q - 1) * (L0 * (S / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ' hL0.le) hKE
    have h4 : Kc * E * (q - 1) * L0 * (r * Sδ) ≤ 1 / 2 * (r * Sδ) := by
      have : 0 ≤ r * Sδ := mul_nonneg hr0.le (Finset.sum_nonneg fun i _ => hδ0 i)
      exact mul_le_mul_of_nonneg_right hab1 this
    have : r * Sδ ≤ q * Kc * r * ξ * Real.exp (2 * B) + Kc * E * (q - 1) * (r * SM) +
        Kc * E * (q - 1) * L0 * (r * Sδ) + Kc * E * (q - 1) * (L0 * (r * Sσ)) := by
      calc r * Sδ ≤ r * (q * (Kc * ξ * Real.exp (2 * B)) +
            Kc * E * (q - 1) * (SM + L0 * Sδ + L0 * Sσ)) := h1
        _ = _ := by ring
    linarith
  have hSup : S ≤ 48 * (q * Kc * r * ξ * Real.exp (2 * B)) := by
    have h1 := htot.1
    have h2 : 6 * r * Sδ = 6 * (r * Sδ) := by ring
    have h3 := mul_le_mul_of_nonneg_right hab2 hS0.le
    linarith
  -- the lower bound at the pair attaining `X`
  have hlow : cS * r * (c1 * Real.exp (-(3 * (A' * A.X n)))) ≤
      (1 + B) * (48 * (q * Kc * r * ξ * Real.exp (2 * B))) := by
    have hSl1 : cS * r * besselJ (A' * A.X n) ≤ (1 + B) * S := hSl0
    have hB1 : (0 : ℝ) ≤ 1 + B := by linarith
    have hm1 : (1 + B) * S ≤ (1 + B) * (48 * (q * Kc * r * ξ * Real.exp (2 * B))) :=
      mul_le_mul_of_nonneg_left hSup hB1
    have hm2 : cS * r * (c1 * Real.exp (-(3 * (A' * A.X n)))) ≤ cS * r * besselJ (A' * A.X n) :=
      mul_le_mul_of_nonneg_left hJX (mul_pos hcS hr0).le
    exact hm2.trans (hSl1.trans hm1)
  have hξ' : ξ ≤ Real.exp (-(a / γ)) * Real.exp (-(3 * (A' * A.X n))) := by
    rw [hξ_def, TreeAccount.ξ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : 24 * A' * γ < a := by linarith
    have : 3 * (A' * A.X n) ≤ a * (A.X n / 8) / γ := by
      rw [le_div_iff₀ hγ]; nlinarith [mul_le_mul_of_nonneg_right h5.le hX0.le]
    have he : a * (1 + A.X n / 8) / γ = a / γ + a * (A.X n / 8) / γ := by ring
    rw [he]; linarith
  have hfin : cS * c1 ≤ 48 * q * Kc * ((1 + B) * Real.exp (2 * B) * Real.exp (-(a / γ))) := by
    have he3 : 0 < Real.exp (-(3 * (A' * A.X n))) := Real.exp_pos _
    have h1 : cS * r * (c1 * Real.exp (-(3 * (A' * A.X n)))) ≤
        (1 + B) * (48 * (q * Kc * r * (Real.exp (-(a / γ)) * Real.exp (-(3 * (A' * A.X n)))) *
          Real.exp (2 * B))) := by
      have hq0 : 0 ≤ q := by linarith
      have hcoef : 0 ≤ (1 + B) * (48 * (q * Kc * r)) * Real.exp (2 * B) :=
        mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg hq0 hKc.le) hr0.le))) (Real.exp_pos _).le
      calc _ ≤ _ := hlow
        _ = ((1 + B) * (48 * (q * Kc * r)) * Real.exp (2 * B)) * ξ := by ring
        _ ≤ ((1 + B) * (48 * (q * Kc * r)) * Real.exp (2 * B)) *
            (Real.exp (-(a / γ)) * Real.exp (-(3 * (A' * A.X n)))) :=
          mul_le_mul_of_nonneg_left hξ' hcoef
        _ = _ := by ring
    have h2 : (cS * c1) * (r * Real.exp (-(3 * (A' * A.X n)))) ≤
        (48 * q * Kc * ((1 + B) * Real.exp (2 * B) * Real.exp (-(a / γ)))) *
          (r * Real.exp (-(3 * (A' * A.X n)))) := by
      calc (cS * c1) * (r * Real.exp (-(3 * (A' * A.X n)))) =
          cS * r * (c1 * Real.exp (-(3 * (A' * A.X n)))) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (mul_pos hr0 (Real.exp_pos _))
  have hlast : (1 + B) * Real.exp (2 * B) * Real.exp (-(a / γ)) ≤ 2 * γ / a := by
    have h1 : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    calc (1 + B) * Real.exp (2 * B) * Real.exp (-(a / γ)) ≤
        Real.exp B * Real.exp (2 * B) * Real.exp (-(a / γ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (-(a / (2 * γ)) - (a / (2 * γ) - 3 * B)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
      _ ≤ Real.exp (-(a / (2 * γ))) := Real.exp_le_exp.2 (by
          have : 3 * B ≤ a / (2 * γ) := by
            have := hBle.le
            have : a / (6 * γ) * 3 = a / (2 * γ) := by field_simp; ring
            linarith
          linarith)
      _ ≤ 1 / (a / (2 * γ)) := exp_neg_le_one_div (by positivity)
      _ = 2 * γ / a := by field_simp
  have : cS * c1 ≤ 96 * q * Kc / a * γ := by
    calc cS * c1 ≤ 48 * q * Kc * ((1 + B) * Real.exp (2 * B) * Real.exp (-(a / γ))) := hfin
      _ ≤ 48 * q * Kc * (2 * γ / a) :=
          mul_le_mul_of_nonneg_left hlast (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hKc.le)
      _ = 96 * q * Kc / a * γ := by ring
  linarith

theorem q_ge_two_false (hj : 2 ≤ j) (F : FinalStage T) (hq : 2 ≤ F.q) : False := by
  obtain ⟨C⟩ := exists_shallowCells F hq
  obtain ⟨A⟩ := exists_treeAccount hj C hq
  obtain ⟨P⟩ := exists_payCells hj hq A
  exact pay_errors_false hq A P

end LTFixedRank
