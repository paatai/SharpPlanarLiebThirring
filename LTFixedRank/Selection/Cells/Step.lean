import LTFixedRank.Selection.Cells.Core
import LTFixedRank.Selection.Cells.Schur

/-!
# One selection step in the original units

Paper, Section 2.1, "At step `j` boost the unused potential". The unused potential `U` with
counts `λ_{i-j+1}(B_U(a_i)) ≥ 1 - ε` (`i ≥ j`) is boosted to `Z = U/(1-ε)`; its ground momentum
`P = k₁(Z) ≥ a_j` has `‖B_Z(P)‖ = 1`. The Schur test gives a row centre `x₀`, and the
ground-unit step `core_step` applied to `rescale P x₀ Z` gives the inner disc
`E = B(x₀, R/P)`. Undoing the rescaling and the boost gives `step_at`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Cells

theorem selB_pos {γ : ℝ} (hγ : 0 < γ) : 0 < selB γ := Real.rpow_pos_of_pos hγ _

theorem price_nonneg (γ : ℝ) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (A : Set Plane) :
    0 ≤ price γ V A :=
  mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun x => Real.rpow_nonneg (hV0 x) _))

theorem step_at (C1 c : ℝ) (hC1 : 0 < C1) (hc : 0 < c) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ U : Plane → ℝ, Measurable U → (∀ x, 0 ≤ U x) → MemLp U (ENNReal.ofReal (1 + γ)) →
      price γ U Set.univ ≤ C1 →
      ∀ (d : ℕ) (a : Fin d → ℝ) (j : Fin d), (∀ i, 0 < a i) → Antitone a →
      (∀ i, c ≤ a i ^ Exps.r γ) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ i : Fin d, j ≤ i → 1 - ε ≤ eig (bsMul U (a i)) ((i : ℕ) - j + 1)) →
      ∃ (E : Set Plane) (x₀ : Plane) (P : ℝ), MeasurableSet E ∧ 0 < P ∧ a j ≤ P ∧
        P ^ Exps.r γ ≤ 4 * C1 ∧
        (1 - ε) * (1 - e γ) ≤ ∫ y in E, freeKernel P (x₀ - y) * U y ∧
        (1 - ε) ^ Exps.p γ * (1 - e γ) * P ^ Exps.r γ ≤ price γ U E ∧
        ∀ i : Fin d, j < i →
          (1 - ε) * (1 - e γ) ≤ eig (bsMul (Eᶜ.indicator U) (a i)) ((i : ℕ) - j) := by
  obtain ⟨e, he, hev⟩ := core_step (4 * C1 / c) (c / (4 * C1)) (by positivity)
  refine ⟨e, he, ?_⟩
  have h1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev, self_mem_nhdsWithin, h1] with γ hcore hγ hγ1
  have hγ : 0 < γ := hγ
  intro U hUm hU0 hUp hUC d a j ha hanti hca ε hε0 hε hcount
  set β := (1 - ε)⁻¹ with hβdef
  have hε1 : 0 < 1 - ε := by linarith
  have hβ : 0 < β := inv_pos.2 hε1
  have hβ2 : β ≤ 2 := by
    rw [hβdef, inv_le_comm₀ hε1 (by norm_num)]; linarith
  have hβε : β * (1 - ε) = 1 := inv_mul_cancel₀ hε1.ne'
  set Z : Plane → ℝ := fun x => β * U x with hZdef
  have hUne : ¬ U =ᵐ[volume] 0 := by
    intro h
    have := hcount j le_rfl
    rw [bsMul_eq_zero_of_ae h, eig_zero_op] at this
    linarith
  have hU : Admissible γ U := ⟨hUm, hU0, hUp, hUne⟩
  have hZ : Admissible γ Z := admissible_const_mul hU hβ
  have hZeig : ∀ i : Fin d, j ≤ i → 1 ≤ eig (bsMul Z (a i)) ((i : ℕ) - j + 1) := by
    intro i hi
    rw [eig_bsMul_const_mul hγ hUm hU0 hUp (ha i) hβ.le]
    calc (1 : ℝ) = β * (1 - ε) := hβε.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcount i hi) hβ.le
  -- the ground momentum
  have hj1 : 1 ≤ eig (bsMul Z (a j)) 1 := by simpa using hZeig j le_rfl
  have hk : ENNReal.ofReal (a j ^ 2) ≤ kSq Z 1 := (bs_count hγ hZ (ha j) le_rfl).2 hj1
  have hktop : kSq Z 1 ≠ ⊤ := kSq_ne_top hγ hZ le_rfl
  set P := Real.sqrt (kSq Z 1).toReal with hPdef
  have hP2 : P ^ 2 = (kSq Z 1).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hkP : kSq Z 1 = ENNReal.ofReal (P ^ 2) := by rw [hP2, ENNReal.ofReal_toReal hktop]
  have hajP : a j ≤ P := by
    have : a j ^ 2 ≤ P ^ 2 := by
      rw [hkP] at hk; exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hk
    exact (pow_le_pow_iff_left₀ (ha j).le (Real.sqrt_nonneg _) two_ne_zero).1 this
  have hP : 0 < P := lt_of_lt_of_le (ha j) hajP
  have heigP : eig (bsMul Z P) 1 = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) ((bs_count hγ hZ hP le_rfl).1 hkP.symm.le)
    have := (bs_count_lt hγ hZ hP le_rfl).2 h
    rw [hkP] at this
    exact lt_irrefl _ this
  have hnormP : ‖bsMul Z P‖ = 1 := by
    rw [norm_bsMul_eq_eig hγ hZ.1 hZ.2.1 hZ.2.2.1 hP, heigP]
  have hp1 : 1 < Exps.p γ := Exps.one_lt_p hγ
  have hp2 : Exps.p γ ≤ 2 := by simp only [Exps.p]; linarith
  have hβp : β ^ Exps.p γ ≤ 4 := by
    calc β ^ Exps.p γ ≤ 2 ^ Exps.p γ := Real.rpow_le_rpow hβ.le hβ2 (by linarith)
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by norm_num
  have hpU0 := price_nonneg γ hU0 Set.univ
  have hpZ : price γ Z Set.univ = β ^ Exps.p γ * price γ U Set.univ :=
    price_const_mul hβ.le hU0 _
  have hpZle : price γ Z Set.univ ≤ 4 * C1 := by
    rw [hpZ]
    calc β ^ Exps.p γ * price γ U Set.univ ≤ 4 * price γ U Set.univ :=
          mul_le_mul_of_nonneg_right hβp hpU0
      _ ≤ 4 * C1 := by linarith
  have hPr : P ^ Exps.r γ ≤ 4 * C1 := by
    have := scalar_bound hγ hZ hP
    rw [hnormP, Real.one_rpow, mul_one] at this
    linarith
  have hr : 0 < Exps.r γ := Exps.r_pos hγ
  have hcPr : c ≤ P ^ Exps.r γ := (hca j).trans (Real.rpow_le_rpow (ha j).le hajP hr.le)
  have hPr0 : 0 < P ^ Exps.r γ := Real.rpow_pos_of_pos hP _
  -- the row centre and the ground units
  obtain ⟨x₀, hrow⟩ := exists_row_centre hγ hZ hP hnormP.ge (selB_pos hγ)
  set Zg := rescale P x₀ Z with hZgdef
  have hZg := admissible_rescale hγ hP x₀ hZ
  have hZg1 : ‖bsMul Zg 1‖ = 1 := by
    rw [norm_bsMul_eq_eig hγ hZg.1 hZg.2.1 hZg.2.2.1 one_pos,
      eig_bsMul_rescale hγ hP x₀ hZ one_pos le_rfl, mul_one, heigP]
  have hZgp : price γ Zg Set.univ ≤ 4 * C1 / c := by
    rw [price_rescale hP x₀ hZ.2.1, Real.rpow_neg hP.le]
    have hpZ0 : 0 ≤ price γ Z Set.univ := price_nonneg γ hZ.2.1 _
    calc (P ^ Exps.r γ)⁻¹ * price γ Z Set.univ ≤ c⁻¹ * (4 * C1) :=
          mul_le_mul (inv_anti₀ hc hcPr) hpZle hpZ0 (inv_nonneg.2 hc.le)
      _ = 4 * C1 / c := by ring
  have hZgrow : 1 - selB γ ≤ ∫ x, freeKernel 1 x * Zg x := by
    rw [hZgdef, row_rescale hP]; exact hrow
  obtain ⟨R, hR, hrowR, hpriceR, hcountR⟩ := hcore Zg hZg hZg1 hZgp hZgrow
  set E := closedBall x₀ (R / P) with hEdef
  have hEm : MeasurableSet E := measurableSet_closedBall
  have hindE : (closedBall (0 : Plane) R).indicator Zg = rescale P x₀ (E.indicator Z) := by
    rw [hZgdef, indicator_rescale hP, unscaleSet_closedBall hP]
  refine ⟨E, x₀, P, hEm, hP, hajP, hPr, ?_, ?_, ?_⟩
  · -- the row
    have key : ∫ x in closedBall 0 R, freeKernel 1 x * Zg x =
        β * ∫ y in E, freeKernel P (x₀ - y) * U y := by
      rw [setIntegral_mul_eq_integral_indicator _ measurableSet_closedBall, hindE,
        row_rescale hP, ← setIntegral_mul_eq_integral_indicator _ hEm, ← integral_const_mul]
      congr 1; ext y; simp only [hZdef]; ring
    rw [key] at hrowR
    calc (1 - ε) * (1 - e γ) ≤ (1 - ε) * (β * ∫ y in E, freeKernel P (x₀ - y) * U y) :=
          mul_le_mul_of_nonneg_left hrowR hε1.le
      _ = _ := by rw [← mul_assoc, mul_comm (1 - ε) β, hβε, one_mul]
  · -- the price
    have key : price γ Zg (closedBall 0 R) =
        P ^ (-Exps.r γ) * (β ^ Exps.p γ * price γ U E) := by
      rw [← price_indicator hγ measurableSet_closedBall, hindE, price_rescale hP x₀
        (fun x => Set.indicator_nonneg (fun y _ => hZ.2.1 y) x), price_indicator hγ hEm,
        price_const_mul hβ.le hU0]
    rw [key] at hpriceR
    have hfac : (1 - ε) ^ Exps.p γ * P ^ Exps.r γ * (P ^ (-Exps.r γ) * β ^ Exps.p γ) = 1 := by
      have h1 : (1 - ε) ^ Exps.p γ * β ^ Exps.p γ = 1 := by
        rw [← Real.mul_rpow hε1.le hβ.le, mul_comm, hβε, Real.one_rpow]
      rw [Real.rpow_neg hP.le]
      calc (1 - ε) ^ Exps.p γ * P ^ Exps.r γ * ((P ^ Exps.r γ)⁻¹ * β ^ Exps.p γ)
          = ((1 - ε) ^ Exps.p γ * β ^ Exps.p γ) * (P ^ Exps.r γ * (P ^ Exps.r γ)⁻¹) := by ring
        _ = 1 := by rw [h1, mul_inv_cancel₀ hPr0.ne', one_mul]
    have hnn : 0 ≤ (1 - ε) ^ Exps.p γ * P ^ Exps.r γ := by positivity
    calc (1 - ε) ^ Exps.p γ * (1 - e γ) * P ^ Exps.r γ
        = (1 - ε) ^ Exps.p γ * P ^ Exps.r γ * (1 - e γ) := by ring
      _ ≤ (1 - ε) ^ Exps.p γ * P ^ Exps.r γ * (P ^ (-Exps.r γ) * (β ^ Exps.p γ * price γ U E)) :=
          mul_le_mul_of_nonneg_left hpriceR hnn
      _ = price γ U E := by
          rw [← mul_assoc (P ^ (-Exps.r γ)), ← mul_assoc, hfac, one_mul]
  · -- the counts
    intro i hi
    have hai : 0 < a i := ha i
    have haij : a i ≤ a j := hanti hi.le
    set σ := a i / P with hσdef
    have hσ : 0 < σ := div_pos hai hP
    have hσ1 : σ ≤ 1 := (div_le_one hP).2 (haij.trans hajP)
    have hPσ : P * σ = a i := by rw [hσdef]; field_simp
    have hσr : c / (4 * C1) ≤ σ ^ Exps.r γ := by
      rw [hσdef, Real.div_rpow hai.le hP.le]
      exact div_le_div₀ (Real.rpow_nonneg hai.le _) (hca i) hPr0 hPr
    have hn : 2 ≤ (i : ℕ) - j + 1 := by
      have : (j : ℕ) < i := hi
      omega
    have hZgσ : 1 ≤ eig (bsMul Zg σ) ((i : ℕ) - j + 1) := by
      rw [hZgdef, eig_bsMul_rescale hγ hP x₀ hZ hσ (by omega), hPσ]
      exact hZeig i hi.le
    have h := hcountR σ hσ hσ1 hσr _ hn hZgσ
    rw [Nat.add_sub_cancel, hZgdef, indicator_rescale hP, unscaleSet_compl,
      unscaleSet_closedBall hP, ← hEdef] at h
    have hEcm : Measurable (Eᶜ.indicator U) := hUm.indicator hEm.compl
    have hEc0 : ∀ x, 0 ≤ Eᶜ.indicator U x := fun x => Set.indicator_nonneg (fun y _ => hU0 y) x
    have hEcp : MemLp (Eᶜ.indicator U) (ENNReal.ofReal (1 + γ)) := hUp.indicator hEm.compl.nullMeasurableSet
    have hEcp' : MemLp (fun x => β * Eᶜ.indicator U x) (ENNReal.ofReal (1 + γ)) :=
      hEcp.const_mul β
    have hn1 : 1 ≤ (i : ℕ) - j := by
      have : (j : ℕ) < i := hi
      omega
    rw [hZdef, indicator_const_mul', eig_bsMul_rescale' hγ hP x₀
      (hEcm.const_mul β) (fun x => mul_nonneg hβ.le (hEc0 x)) hEcp' hσ hn1,
      hPσ, eig_bsMul_const_mul hγ hEcm hEc0 hEcp hai hβ.le] at h
    calc (1 - ε) * (1 - e γ) ≤ (1 - ε) * (β * eig (bsMul (Eᶜ.indicator U) (a i)) ((i : ℕ) - j)) :=
          mul_le_mul_of_nonneg_left h hε1.le
      _ = _ := by rw [← mul_assoc, mul_comm (1 - ε) β, hβε, one_mul]

end Cells

end LTFixedRank
