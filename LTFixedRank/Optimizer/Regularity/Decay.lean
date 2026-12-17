import LTFixedRank.Optimizer.Regularity.IntegralEq
import LTFixedRank.Optimizer.Existence.Basic
import LTFixedRank.Analysis.Young
import LTFixedRank.Bessel.Norms
import LTFixedRank.Basic.Exponents

/-!
# Boundedness and exponential decay of eigenfunctions

For a potential `V ≥ 0` in `L^{1+γ}` and a weak eigenfunction `e` at `-κ²`, the integral
equation `e = G_κ * (V e)` gives
* boundedness: `|e(x)| ≤ ½ (∫ G_κ(x-y)² V(y) dy + ∫ V e²)`, bounded by Hölder;
* exponential decay `|e(x)| ≤ C e^{-κ|x|/4}`: with the truncated weights
  `e^{(κ/4) min(|x|, M)}`, the far part of `V` has small `Lᵖ` norm, so the weighted
  supremum `s_M` satisfies `s_M ≤ A + s_M / 2` with `A` independent of `M`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- A nonnegative measurable function with integrable `s`-th power is in `L^s`. -/
lemma memLp_of_integrable_rpow {f : Plane → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {s : ℝ} (hs : 0 < s) (h : Integrable fun x => f x ^ s) : MemLp f (ENNReal.ofReal s) := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hs)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le]
  have e : ∀ x, ‖f x‖ₑ ^ s = ENNReal.ofReal (f x ^ s) := fun x => by
    rw [Real.eNorm_of_nonneg (h0 x), ENNReal.ofReal_rpow_of_nonneg (h0 x) hs.le]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun x =>
    Real.rpow_nonneg (h0 x) _)]
  exact ENNReal.ofReal_lt_top

/-- Hölder for a translated kernel: `∫ k(x-y) W(y) dy ≤ ‖k‖_Q ‖W‖_p`. -/
lemma integral_translate_mul_le {γ : ℝ} (hγ : 0 < γ) {k W : Plane → ℝ} (hk : Measurable k)
    (hk0 : ∀ z, 0 ≤ k z) (hkQ : Integrable fun z => k z ^ ((1 + γ) / γ)) (hW : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWp : Integrable fun y => W y ^ (1 + γ)) (x : Plane) :
    Integrable (fun y => k (x - y) * W y) ∧
    ∫ y, k (x - y) * W y ≤
      (∫ z, k z ^ ((1 + γ) / γ)) ^ (1 / ((1 + γ) / γ)) * (∫ y, W y ^ (1 + γ)) ^ (1 / (1 + γ)) := by
  have hpq : ((1 + γ) / γ).HolderConjugate (1 + γ) := (Exps.holderConjugate hγ).symm
  have hq : 0 < (1 + γ) / γ := by positivity
  have hkx : Measurable fun y => k (x - y) := hk.comp (measurable_const.sub measurable_id)
  have hkxQ : Integrable fun y => k (x - y) ^ ((1 + γ) / γ) :=
    hkQ.comp_sub_left x
  have h1 : MemLp (fun y => k (x - y)) (ENNReal.ofReal ((1 + γ) / γ)) :=
    memLp_of_integrable_rpow hkx (fun y => hk0 _) hq hkxQ
  have h2 : MemLp W (ENNReal.ofReal (1 + γ)) :=
    memLp_of_integrable_rpow hW hW0 (by linarith) hWp
  have : ENNReal.HolderTriple (ENNReal.ofReal ((1 + γ) / γ)) (ENNReal.ofReal (1 + γ)) 1 :=
    hpq.ennrealOfReal
  refine ⟨h1.integrable_mul h2, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall fun y => hk0 (x - y))
    (Eventually.of_forall hW0) h1 h2
  have e : ∫ y, k (x - y) ^ ((1 + γ) / γ) = ∫ z, k z ^ ((1 + γ) / γ) :=
    integral_sub_left_eq_self (fun z => k z ^ ((1 + γ) / γ)) volume x
  rwa [e] at h

lemma integrable_rpow_of_isPot {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) :
    Integrable fun y => V y ^ (1 + γ) := by
  have := hV.2.2.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (hV.2.1 x), ENNReal.toReal_ofReal (by linarith)]

lemma integrable_freeKernel_sq_rpow {κ : ℝ} (hκ : 0 < κ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable fun z => (freeKernel κ z ^ 2) ^ ((1 + γ) / γ) := by
  have h := integrable_freeKernel_rpow hκ (s := 2 * ((1 + γ) / γ)) (by
    have : 1 ≤ (1 + γ) / γ := by rw [le_div_iff₀ hγ]; linarith
    linarith)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul (freeKernel_nonneg κ z)]
  norm_num

variable {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) (hVb : FormBounded V)
  {κ : ℝ} (hκ : 0 < κ) {e : H1} (he : IsEigenfunction V κ e)
include hγ hV hVb hκ he

/-- **Boundedness of eigenfunctions.** -/
theorem eigen_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume, |toL2 e x| ≤ B := by
  set f : Plane → ℝ := (toL2 e : Plane → ℝ) with hf
  have hfm : Measurable f := (Lp.stronglyMeasurable (toL2 e)).measurable
  have hVp := integrable_rpow_of_isPot hγ hV
  have hk := integrable_freeKernel_sq_rpow hκ hγ
  have hkm : Measurable fun z => freeKernel κ z ^ 2 := (measurable_freeKernel κ).pow_const 2
  set A := (∫ z, (freeKernel κ z ^ 2) ^ ((1 + γ) / γ)) ^ (1 / ((1 + γ) / γ)) *
    (∫ y, V y ^ (1 + γ)) ^ (1 / (1 + γ)) with hA
  have hVf : Integrable fun y => V y * f y ^ 2 := by
    refine (hVb.1 e e).congr (Eventually.of_forall fun y => ?_)
    simp only [hf]; ring
  set I := ∫ y, V y * f y ^ 2 with hI
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun z =>
    Real.rpow_nonneg (sq_nonneg _) _) _) (Real.rpow_nonneg (integral_nonneg fun y =>
    Real.rpow_nonneg (hV.2.1 y) _) _)
  have hI0 : 0 ≤ I := integral_nonneg fun y => mul_nonneg (hV.2.1 y) (sq_nonneg _)
  refine ⟨(A + I) / 2, by positivity, ?_⟩
  filter_upwards [eigen_integral_eq hV.1 hVb hκ e he] with x hx
  obtain ⟨hint, hle⟩ := integral_translate_mul_le hγ hkm (fun z => sq_nonneg _) hk hV.1 hV.2.1
    hVp x
  rw [hf, hx, convPot]
  calc |∫ y, freeKernel κ (x - y) * (V y * toL2 e y)|
      ≤ ∫ y, |freeKernel κ (x - y) * (V y * toL2 e y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 / 2) * (freeKernel κ (x - y) ^ 2 * V y + V y * f y ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          ((hint.add hVf).const_mul _) (Eventually.of_forall fun y => ?_)
        simp only [hf]
        have hG := freeKernel_nonneg κ (x - y)
        have hVy := hV.2.1 y
        rw [abs_mul, abs_mul, abs_of_nonneg hG, abs_of_nonneg hVy]
        nlinarith [sq_nonneg (freeKernel κ (x - y) - |toL2 e y|), sq_abs (toL2 e y),
          mul_nonneg hVy (sq_nonneg (freeKernel κ (x - y) - |toL2 e y|))]
    _ = (1 / 2) * ((∫ y, freeKernel κ (x - y) ^ 2 * V y) + I) := by
        rw [integral_const_mul, integral_add hint hVf]
    _ ≤ (A + I) / 2 := by
        have := hle
        linarith

omit hVb hκ he in
/-- The far part of `V` has small `Lᵖ` norm. -/
lemma tendsto_integral_tail :
    Tendsto (fun n : ℕ => ∫ y, ((Metric.ball (0 : Plane) n)ᶜ.indicator V y) ^ (1 + γ)) atTop
      (𝓝 0) := by
  have hp : 0 < 1 + γ := by linarith
  have := tendsto_integral_of_dominated_convergence (fun y => V y ^ (1 + γ))
    (F := fun n : ℕ => fun y => ((Metric.ball (0 : Plane) n)ᶜ.indicator V y) ^ (1 + γ))
    (f := fun _ => 0)
    (fun n => ((hV.1.indicator measurableSet_ball.compl).pow_const _).aestronglyMeasurable)
    (integrable_rpow_of_isPot hγ hV)
    (fun n => Eventually.of_forall fun y => by
      have h0 : 0 ≤ (Metric.ball (0 : Plane) n)ᶜ.indicator V y :=
        Set.indicator_nonneg (fun z _ => hV.2.1 z) y
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
      refine Real.rpow_le_rpow h0 ?_ hp.le
      by_cases hy : y ∈ (Metric.ball (0 : Plane) n)ᶜ
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; exact hV.2.1 y)
    (Eventually.of_forall fun y => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hy : y ∉ (Metric.ball (0 : Plane) n)ᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hN (by exact_mod_cast hn)
      rw [Set.indicator_of_notMem hy, Real.zero_rpow hp.ne'])
  simpa using this

omit hγ hV hVb hκ he in
lemma min_norm_le (M : ℝ) (x y : Plane) : min ‖x‖ M ≤ ‖x - y‖ + min ‖y‖ M := by
  rcases le_total ‖y‖ M with h | h
  · rw [min_eq_left h]
    calc min ‖x‖ M ≤ ‖x‖ := min_le_left _ _
      _ ≤ ‖x - y‖ + ‖y‖ := by
          have := norm_add_le (x - y) y
          rwa [sub_add_cancel] at this
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- **Exponential decay of eigenfunctions**: `|e(x)| ≤ C e^{-κ|x|/4}`. -/
theorem eigen_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume, |toL2 e x| ≤ C * Real.exp (-(κ / 4 * ‖x‖)) := by
  have hp : 0 < 1 + γ := by linarith
  have hQ : 1 ≤ (1 + γ) / γ := by rw [le_div_iff₀ hγ]; linarith
  set f : Plane → ℝ := (toL2 e : Plane → ℝ) with hf
  obtain ⟨B, hB0, hB⟩ := eigen_bounded hγ hV hVb hκ he
  set c := κ / 4 with hc
  set w : Plane → ℝ := fun z => Real.exp (κ * ‖z‖ / 4) * freeKernel κ z with hw
  have hwm : Measurable w :=
    ((measurable_norm.const_mul κ).div_const 4).exp.mul (measurable_freeKernel κ)
  have hw0 : ∀ z, 0 ≤ w z := fun z => mul_nonneg (Real.exp_pos _).le (freeKernel_nonneg κ z)
  obtain ⟨Cw, -, hCw⟩ := integral_exp_mul_freeKernel_rpow_le
  have hwQ : Integrable fun z => w z ^ ((1 + γ) / γ) := (hCw _ κ hQ hκ).1
  have hVp := integrable_rpow_of_isPot hγ hV
  set WQ := (∫ z, w z ^ ((1 + γ) / γ)) ^ (1 / ((1 + γ) / γ)) with hWQ
  set PV := (∫ y, V y ^ (1 + γ)) ^ (1 / (1 + γ)) with hPV
  have hWQ0 : 0 ≤ WQ := Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (hw0 z) _) _
  have hPV0 : 0 ≤ PV := Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hV.2.1 y) _) _
  -- choose the radius of the near part
  set Vout : ℕ → Plane → ℝ := fun n => (Metric.ball (0 : Plane) n)ᶜ.indicator V with hVout
  have hVoutm : ∀ n, Measurable (Vout n) := fun n => hV.1.indicator measurableSet_ball.compl
  have hVout0 : ∀ n y, 0 ≤ Vout n y := fun n y => Set.indicator_nonneg (fun z _ => hV.2.1 z) y
  have hVoutp : ∀ n, Integrable fun y => Vout n y ^ (1 + γ) := fun n =>
    hVp.mono' ((hVoutm n).pow_const _).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hVout0 n y) _)]
      refine Real.rpow_le_rpow (hVout0 n y) ?_ hp.le
      by_cases hy : y ∈ (Metric.ball (0 : Plane) n)ᶜ
      · simp [hVout, Set.indicator_of_mem hy]
      · simp only [hVout, Set.indicator_of_notMem hy]; exact hV.2.1 y)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, WQ * (∫ y, Vout R y ^ (1 + γ)) ^ (1 / (1 + γ)) ≤ 1 / 2 := by
    have ht := tendsto_integral_tail hγ hV
    have h2 := ((Real.continuousAt_rpow_const 0 (1 / (1 + γ)) (Or.inr (by positivity))).tendsto.comp
      ht).const_mul WQ
    rw [Real.zero_rpow (by positivity), mul_zero] at h2
    obtain ⟨R, hR⟩ := (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨R, hR.le⟩
  set T := (∫ y, Vout R y ^ (1 + γ)) ^ (1 / (1 + γ)) with hT
  set A := Real.exp (c * R) * B * (WQ * PV) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the good set
  set P : Plane → Prop := fun x => f x = convPot κ V e x ∧ |f x| ≤ B with hPdef
  have hP : ∀ᵐ x ∂volume, P x := by
    filter_upwards [eigen_integral_eq hV.1 hVb hκ e he, hB] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨x₀, hx₀⟩ := hP.exists
  set h : ℕ → Plane → ℝ := fun M x => Real.exp (c * min ‖x‖ M) * |f x| with hh
  have hh0 : ∀ M x, 0 ≤ h M x := fun M x => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hhb : ∀ M x, P x → h M x ≤ Real.exp (c * M) * B := fun M x hx =>
    mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
      hx.2 (abs_nonneg _) (Real.exp_pos _).le
  set S : ℕ → Set ℝ := fun M => {t | ∃ x, P x ∧ t = h M x} with hS
  have hSne : ∀ M, (S M).Nonempty := fun M => ⟨h M x₀, x₀, hx₀, rfl⟩
  have hSbdd : ∀ M, BddAbove (S M) := fun M => ⟨Real.exp (c * M) * B, by
    rintro _ ⟨x, hx, rfl⟩; exact hhb M x hx⟩
  have hle_s : ∀ M x, P x → h M x ≤ sSup (S M) := fun M x hx =>
    le_csSup (hSbdd M) ⟨x, hx, rfl⟩
  have hs0 : ∀ M, 0 ≤ sSup (S M) := fun M => (hh0 M x₀).trans (hle_s M x₀ hx₀)
  -- the key estimate
  have hkey : ∀ M x, P x → h M x ≤ A + sSup (S M) / 2 := by
    intro M x hx
    obtain ⟨hi1, hl1⟩ := integral_translate_mul_le hγ hwm hw0 hwQ hV.1 hV.2.1 hVp x
    obtain ⟨hi2, hl2⟩ := integral_translate_mul_le hγ hwm hw0 hwQ (hVoutm R) (hVout0 R)
      (hVoutp R) x
    have hbound : ∀ᵐ y ∂volume, Real.exp (c * min ‖x‖ M) *
        |freeKernel κ (x - y) * (V y * toL2 e y)| ≤
        Real.exp (c * R) * B * (w (x - y) * V y) + sSup (S M) * (w (x - y) * Vout R y) := by
      filter_upwards [hP] with y hy
      have hG := freeKernel_nonneg κ (x - y)
      have hVy := hV.2.1 y
      have hexp : Real.exp (c * min ‖x‖ M) ≤
          Real.exp (κ * ‖x - y‖ / 4) * Real.exp (c * min ‖y‖ M) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := min_norm_le M x y
        rw [hc]
        nlinarith
      have h1 : Real.exp (c * min ‖x‖ M) * |freeKernel κ (x - y) * (V y * toL2 e y)| ≤
          w (x - y) * V y * h M y := by
        rw [abs_mul, abs_mul, abs_of_nonneg hG, abs_of_nonneg hVy, hw, hh]
        simp only
        calc Real.exp (c * min ‖x‖ M) * (freeKernel κ (x - y) * (V y * |toL2 e y|))
            ≤ (Real.exp (κ * ‖x - y‖ / 4) * Real.exp (c * min ‖y‖ M)) *
                (freeKernel κ (x - y) * (V y * |toL2 e y|)) :=
              mul_le_mul_of_nonneg_right hexp (by positivity)
          _ = _ := by rw [hf]; ring
      refine h1.trans ?_
      have hwV : 0 ≤ w (x - y) * V y := mul_nonneg (hw0 _) hVy
      by_cases hyR : ‖y‖ < R
      · have hyin : y ∉ (Metric.ball (0 : Plane) R)ᶜ := by
          rw [Set.notMem_compl_iff, Metric.mem_ball, dist_zero_right]; exact hyR
        have hho : h M y ≤ Real.exp (c * R) * B := by
          refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            ((min_le_left _ _).trans hyR.le) (by positivity))) hy.2 (abs_nonneg _)
            (Real.exp_pos _).le
        have hz : Vout R y = 0 := by simp [hVout, Set.indicator_of_notMem hyin]
        rw [hz, mul_zero, mul_zero, add_zero]
        calc w (x - y) * V y * h M y ≤ w (x - y) * V y * (Real.exp (c * R) * B) :=
              mul_le_mul_of_nonneg_left hho hwV
          _ = _ := by ring
      · have hyout : y ∈ (Metric.ball (0 : Plane) R)ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]; exact hyR
        have hz : Vout R y = V y := by simp [hVout, Set.indicator_of_mem hyout]
        rw [hz]
        have h2 : w (x - y) * V y * h M y ≤ sSup (S M) * (w (x - y) * V y) := by
          rw [mul_comm (sSup (S M))]
          exact mul_le_mul_of_nonneg_left (hle_s M y hy) hwV
        have h3 : 0 ≤ Real.exp (c * R) * B * (w (x - y) * V y) := by positivity
        linarith
    calc h M x = Real.exp (c * min ‖x‖ M) * |convPot κ V e x| := by
          show Real.exp (c * min ‖x‖ M) * |f x| = _
          rw [hx.1]
      _ ≤ Real.exp (c * min ‖x‖ M) * ∫ y, |freeKernel κ (x - y) * (V y * toL2 e y)| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ = ∫ y, Real.exp (c * min ‖x‖ M) * |freeKernel κ (x - y) * (V y * toL2 e y)| :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ y, (Real.exp (c * R) * B * (w (x - y) * V y) +
            sSup (S M) * (w (x - y) * Vout R y)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y =>
            mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
            ((hi1.const_mul _).add (hi2.const_mul _)) hbound
      _ = (Real.exp (c * R) * B * ∫ y, w (x - y) * V y) +
            sSup (S M) * ∫ y, w (x - y) * Vout R y := by
          rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ Real.exp (c * R) * B * (WQ * PV) + sSup (S M) * (WQ * T) :=
          add_le_add (mul_le_mul_of_nonneg_left hl1
            (mul_nonneg (Real.exp_pos _).le hB0))
            (mul_le_mul_of_nonneg_left hl2 (hs0 M))
      _ ≤ A + sSup (S M) / 2 := by
          have : sSup (S M) * (WQ * T) ≤ sSup (S M) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hR (hs0 M)
          rw [hA]; linarith
  have hsM : ∀ M, sSup (S M) ≤ 2 * A := fun M => by
    have : sSup (S M) ≤ A + sSup (S M) / 2 :=
      csSup_le (hSne M) (by rintro _ ⟨x, hx, rfl⟩; exact hkey M x hx)
    linarith
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [hP] with x hx
  set M := ⌈‖x‖⌉₊ with hM
  have hmin : min ‖x‖ (M : ℝ) = ‖x‖ := min_eq_left (Nat.le_ceil _)
  have h1 : Real.exp (c * ‖x‖) * |f x| ≤ 2 * A := by
    have := (hle_s M x hx).trans (hsM M)
    simpa [hh, hmin] using this
  have hpos := Real.exp_pos (c * ‖x‖)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h1

end LTFixedRank
