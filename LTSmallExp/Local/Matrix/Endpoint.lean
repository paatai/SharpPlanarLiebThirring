import LTSmallExp.Trace.Lemma
import LTSmallExp.Local.Matrix.Defs

/-!
# The endpoint inequality (endpoint) (paper, Section 4, lines 567–580)

For marks `s̄_i ≥ -S` on a collection of `m` sites with separation `csep`, `0 < k₀ ≤ 1`
(`a = log k₀`), and `U ≥ U₀ + log⁺(1/csep) + S + |a|` with `rU ≤ ε₀` (constants of Lemma `trace`):

    m k₀^r + ∫_{k₀}^1 n₊M̄(k) d(k^r) + (c/U) r ∫_a^∞ e^{rz} H(z) dz
      ≤ Σ_i e^{r s̄_i} + r k₀^r tr M̄(k₀)₋                                   (`endpoint_damped`).

The damping term on the left is the one retained in (iteration) (line 785); dropping it gives the
paper's (endpoint) (`endpoint_main`, the statement `Local.endpoint` of `Matrix/Outputs.lean`). In
the variable `z = log k`, `∫_{k₀}^1 f d(k^r) = ∫_a^0 r e^{rz} f(e^z) dz` (`dkr_eq_integral`).

Proof (lines 568–572). Lemma `trace` at `a` (the separation hypothesis holds since
`log(e^{-s̄_i}/D_ij) ≤ S + log⁺(1/csep)`): there is no clipping at `a` (`s̄_i - a ≥ -2U`), so
`H(a) = tr M̄(k₀)₋ - Σ_i (a - s̄_i)₊` (`Trace.traceGap_eq_negTrace`), and
`r ∫_a^∞ e^{rz} #{s̄_i > z} dz = Σ_i (e^{r max(a, s̄_i)} - e^{ra})`. Adding `m e^{ra}`, a site with
`s̄_i ≥ a` contributes `e^{r s̄_i}`, and a site with `s̄_i < a` contributes
`e^{ra} - r e^{ra}(a - s̄_i) ≤ e^{r s̄_i}` (convexity).
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Local

universe u

open LTSmallExp.Trace

section MarkCount

variable {ι : Type*} [Fintype ι]

/-- `e^{rz} #{s_i > z} = Σ_i 1_{z < s_i} e^{rz}`. -/
theorem exp_mul_markCount_eq (r : ℝ) (s : ι → ℝ) (z : ℝ) :
    Real.exp (r * z) * (markCount s z : ℝ) =
      ∑ i, (Iio (s i)).indicator (fun z => Real.exp (r * z)) z := by
  simp only [markCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum, indicator, mem_Iio, mul_ite, mul_one, mul_zero]

theorem integral_exp_mul_Ioo {r a b : ℝ} (hr : 0 < r) :
    r * ∫ z in Ioo a b, Real.exp (r * z) = Real.exp (r * max a b) - Real.exp (r * a) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.2 hba), Measure.restrict_empty, integral_zero_measure,
      max_eq_left hba]
    ring
  · rw [max_eq_right hab.le, ← intervalIntegral.integral_of_le hab.le |>.trans
      (integral_Ioc_eq_integral_Ioo)]
    have hderiv : ∀ z ∈ uIcc a b, HasDerivAt (fun z => Real.exp (r * z) / r) (Real.exp (r * z)) z :=
      fun z _ => by
        have h := ((hasDerivAt_id z).const_mul r).exp.div_const r
        simpa [hr.ne', mul_comm] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun z : ℝ => Real.exp (r * z)).intervalIntegrable a b)]
    field_simp

theorem integrableOn_indicator_exp_mul (r a b : ℝ) :
    IntegrableOn ((Iio b).indicator fun z => Real.exp (r * z)) (Ioi a) := by
  have h : IntegrableOn (fun z => Real.exp (r * z)) (Iio b ∩ Ioi a) :=
    ((by fun_prop : Continuous fun z : ℝ => Real.exp (r * z)).integrableOn_Icc
      (a := a) (b := b)).mono_set fun z hz => ⟨hz.2.le, hz.1.le⟩
  show Integrable _ (volume.restrict (Ioi a))
  rw [integrable_indicator_iff measurableSet_Iio]
  show Integrable _ ((volume.restrict (Ioi a)).restrict (Iio b))
  rwa [Measure.restrict_restrict measurableSet_Iio]

theorem integrableOn_exp_mul_markCount (r a : ℝ) (s : ι → ℝ) :
    IntegrableOn (fun z => Real.exp (r * z) * (markCount s z : ℝ)) (Ioi a) := by
  simp_rw [exp_mul_markCount_eq]
  exact integrable_finsetSum _ fun i _ => integrableOn_indicator_exp_mul r a (s i)

theorem mul_integral_exp_mul_markCount {r : ℝ} (hr : 0 < r) (a : ℝ) (s : ι → ℝ) :
    r * ∫ z in Ioi a, Real.exp (r * z) * (markCount s z : ℝ) =
      ∑ i, (Real.exp (r * max a (s i)) - Real.exp (r * a)) := by
  simp_rw [exp_mul_markCount_eq]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_exp_mul_Ioo hr]
  · exact fun i _ => integrableOn_indicator_exp_mul r a (s i)

end MarkCount

/-- `e^{ra} - r e^{ra} (a - s)₊ ≤ e^{r max(a, s)} - r e^{ra}(a - s)₊ ≤ e^{rs}` termwise:
the per-site inequality of (endpoint). -/
theorem exp_max_sub_le (r a s : ℝ) :
    Real.exp (r * max a s) - r * Real.exp (r * a) * max (a - s) 0 ≤ Real.exp (r * s) := by
  rcases le_total a s with has | hsa
  · rw [max_eq_right has, max_eq_right (by linarith)]
    simp
  · rw [max_eq_left hsa, max_eq_left (by linarith)]
    have h := Real.add_one_le_exp (r * s - r * a)
    have he : Real.exp (r * s) = Real.exp (r * a) * Real.exp (r * s - r * a) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    nlinarith [Real.exp_pos (r * a)]

/-- **(endpoint)** (paper, lines 567–580), with the damping term of (damp) retained. -/
theorem endpoint_damped : ∃ U₀ c ε₀ : ℝ, 0 < U₀ ∧ 0 < c ∧ 0 < ε₀ ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (x : ι → Plane) (csep : ℝ), 0 < csep →
      (∀ i j, i ≠ j → csep ≤ ‖x i - x j‖) → ∀ (s : ι → ℝ) (S a r U : ℝ), 0 ≤ S →
      (∀ i, -S ≤ s i) → a ≤ 0 → 0 ≤ r →
      U₀ + max 0 (Real.log (1 / csep)) + S + |a| ≤ U → r * U ≤ ε₀ →
      (Fintype.card ι : ℝ) * Real.exp (r * a) +
          (∫ z in a..0, r * Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) +
          c / U * (r * ∫ z in Ioi a, Real.exp (r * z) * traceGap U s x z) ≤
        ∑ i, Real.exp (r * s i) + r * Real.exp (r * a) * negTrace (markMatrix s x a) := by
  obtain ⟨U₀, c, ε₀, hU₀, hc, hε₀, H⟩ := lemma_trace.{u}
  refine ⟨U₀, c, ε₀, hU₀, hc, hε₀, ?_⟩
  intro ι _ _ x csep hcsep hsep s S a r U hS hs ha hr hU hrU
  have hx : Function.Injective x := fun i j hij => by
    by_contra h
    have := hsep i j h
    rw [hij, sub_self, norm_zero] at this
    linarith
  have hmax := le_max_left 0 (Real.log (1 / csep))
  have hU₀U : U₀ ≤ U := by linarith [abs_nonneg a]
  have hsepU : ∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U := by
    intro i j hij
    have hD : csep ≤ ‖x i - x j‖ := hsep i j hij
    have hDpos : 0 < ‖x i - x j‖ := hcsep.trans_le hD
    rw [Real.log_div (Real.exp_pos _).ne' hDpos.ne', Real.log_exp]
    have h1 : -Real.log ‖x i - x j‖ ≤ Real.log (1 / csep) := by
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      exact Real.log_le_log hcsep hD
    linarith [hs i, le_max_right 0 (Real.log (1 / csep)), abs_nonneg a]
  obtain ⟨-, -, hint⟩ := H x hx s U r hU₀U hsepU hrU
  obtain ⟨hIH, hIN, hdamp⟩ := hint a
  have hclip : ∀ i, -(2 * U) ≤ s i - a := fun i => by
    have := hs i
    have := abs_nonneg a
    have := neg_abs_le a
    linarith [abs_nonneg a, le_abs_self a]
  have hHa := traceGap_eq_negTrace U s x hclip
  rcases hr.lt_or_eq with hr | hr
  swap
  · subst hr
    simp
  -- the integrals of the counts
  have hIM := integrableOn_exp_mul_markCount r a s
  have hIP : IntegrableOn
      (fun z => Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) (Ioi a) := by
    refine (hIN.add hIM).congr_fun (fun z _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have hsplit : ∫ z in Ioi a, Real.exp (r * z) *
        (((posIndex (markMatrix s x z)).toNat : ℝ) - markCount s z) =
      (∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) -
        ∫ z in Ioi a, Real.exp (r * z) * (markCount s z : ℝ) := by
    simp_rw [mul_sub]
    exact integral_sub hIP hIM
  have hlow : ∫ z in a..0, r * Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ) ≤
      r * ∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ) := by
    rw [intervalIntegral.integral_of_le ha, ← integral_const_mul]
    simp_rw [mul_assoc]
    exact setIntegral_mono_set (hIP.const_mul r)
      (ae_of_all _ fun z => mul_nonneg hr.le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
      Ioc_subset_Ioi_self.eventuallySubset
  have hcount := mul_integral_exp_mul_markCount hr a s
  rw [hsplit, hHa] at hdamp
  have hterm : ∑ i, Real.exp (r * max a (s i)) -
      r * Real.exp (r * a) * ∑ i, max (a - s i) 0 ≤ ∑ i, Real.exp (r * s i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => exp_max_sub_le r a (s i)
  have hcard : (Fintype.card ι : ℝ) * Real.exp (r * a) = ∑ _i : ι, Real.exp (r * a) := by
    simp
  rw [Finset.sum_sub_distrib] at hcount
  have h1 : r * (∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) -
      r * (∫ z in Ioi a, Real.exp (r * z) * (markCount s z : ℝ)) ≤
      r * Real.exp (r * a) * negTrace (markMatrix s x a) -
        r * Real.exp (r * a) * ∑ i, max (a - s i) 0 -
        c / U * (r * ∫ z in Ioi a, Real.exp (r * z) * traceGap U s x z) := by
    have h := mul_le_mul_of_nonneg_left hdamp hr.le
    linarith
  linarith

/-- `∫_{(k₀, 1]} f d(k^ρ) = ∫_{log k₀}^0 ρ e^{ρz} f(e^z) dz` for `0 < k₀ ≤ 1`. -/
theorem dkr_eq_integral (ρ : ℝ) (f : ℝ → ℝ) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ 1) :
    dkr ρ f k₀ 1 = ∫ z in Real.log k₀..0, ρ * Real.exp (ρ * z) * f (Real.exp z) := by
  have hle : Real.log k₀ ≤ 0 := Real.log_nonpos hk₀.le hk₁
  have himg : Real.exp '' Ioc (Real.log k₀) 0 = Ioc k₀ 1 := by
    ext k
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · calc k₀ = Real.exp (Real.log k₀) := (Real.exp_log hk₀).symm
          _ < Real.exp z := Real.exp_lt_exp.2 hz1
      · calc Real.exp z ≤ Real.exp 0 := Real.exp_le_exp.2 hz2
          _ = 1 := Real.exp_zero
    · rintro ⟨hk1, hk2⟩
      have hk : 0 < k := hk₀.trans hk1
      exact ⟨Real.log k, ⟨Real.log_lt_log hk₀ hk1, Real.log_nonpos hk.le hk2⟩, Real.exp_log hk⟩
  rw [dkr, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) Real.exp_injective.injOn,
    intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos z)]
  rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp]
  have h : Real.exp z * Real.exp (z * (ρ - 1)) = Real.exp (ρ * z) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (f (Real.exp z) * ρ) * h

/-- **(endpoint)** (paper, lines 567–580): the statement `Local.endpoint` of
`Matrix/Outputs.lean`. -/
theorem endpoint_main : ∀ csep : ℝ, 0 < csep → ∃ C ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane) (S k₀ ρ : ℝ),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) → (∀ i, |s i| ≤ S) →
      0 < k₀ → k₀ ≤ 1 → 0 < ρ → ρ * (C + S + |Real.log k₀|) ≤ ε₁ →
      (Fintype.card ι : ℝ) * k₀ ^ ρ + dkr ρ (fun k => posIdx (markMat s x k)) k₀ 1 ≤
        ∑ i, Real.exp (ρ * s i) + ρ * k₀ ^ ρ * Trace.negTrace (markMat s x k₀) := by
  intro csep hcsep
  obtain ⟨U₀, c, ε₀, hU₀, hc, hε₀, H⟩ := endpoint_damped.{0}
  refine ⟨U₀ + max 0 (Real.log (1 / csep)), ε₀, by positivity, hε₀, ?_⟩
  intro ι _ _ s x S k₀ ρ hsep hs hk₀ hk₁ hρ hρU
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have h0 : ∀ k, posIdx (markMat s x k) = 0 := fun k => by
      rw [posIdx, markMat, posIndex_eq_card (markMatrix_isHermitian s x _)]
      simp [Finset.univ_eq_empty]
    simp [h0, dkr, negTrace]
  have hS : 0 ≤ S := (abs_nonneg _).trans (hs i₀)
  have ha : Real.log k₀ ≤ 0 := Real.log_nonpos hk₀.le hk₁
  have h := H x csep hcsep (fun i j hij => by rw [← dist_eq_norm]; exact hsep i j hij) s S
    (Real.log k₀) ρ (U₀ + max 0 (Real.log (1 / csep)) + S + |Real.log k₀|) hS
    (fun i => (abs_le.1 (hs i)).1) ha hρ.le le_rfl hρU
  have hpow : k₀ ^ ρ = Real.exp (ρ * Real.log k₀) := by
    rw [Real.rpow_def_of_pos hk₀, mul_comm]
  have hdamp : 0 ≤ c / (U₀ + max 0 (Real.log (1 / csep)) + S + |Real.log k₀|) *
      (ρ * ∫ z in Ioi (Real.log k₀), Real.exp (ρ * z) *
        traceGap (U₀ + max 0 (Real.log (1 / csep)) + S + |Real.log k₀|) s x z) := by
    refine mul_nonneg (div_nonneg hc.le (by positivity)) (mul_nonneg hρ.le ?_)
    exact setIntegral_nonneg measurableSet_Ioi fun z _ =>
      mul_nonneg (Real.exp_pos _).le (traceGap_nonneg _ _ _ _)
  have hdkr : dkr ρ (fun k => posIdx (markMat s x k)) k₀ 1 =
      ∫ z in Real.log k₀..0, ρ * Real.exp (ρ * z) *
        ((posIndex (markMatrix s x z)).toNat : ℝ) := by
    rw [dkr_eq_integral ρ _ hk₀ hk₁]
    simp only [posIdx, markMat, Real.log_exp]
  rw [hdkr, hpow]
  exact le_trans (by linarith) h

end LTSmallExp.Local
