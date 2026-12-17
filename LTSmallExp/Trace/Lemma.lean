import LTSmallExp.Trace.Gap
import LTSmallExp.Trace.LowerBound
import LTSmallExp.Trace.Pin
import LTSmallExp.Trace.Deriv
import LTSmallExp.Trace.Semicontinuity

/-!
# Lemma `trace`

Paper, Section 4, lines 466–525. There are absolute constants `U₀, c, ε₀ > 0` such that for every
configuration of pairwise distinct points `x : ι → Plane` with real marks `s : ι → ℝ` (any finite
index type), every `U` with `U ≥ U₀ + log₊(e^{-s_i}/|x_i - x_j|)` for all `i ≠ j`, and every real
`r` with `rU ≤ ε₀`:

* `H(z) = tr(M^c(z))₊ - Σ_i (b_i(z))₊ ≥ 0` for all `z`;
* for every real `a` the functions `z ↦ e^{rz} H(z)` and `z ↦ e^{rz}(n₊ M(e^z) - #{s_i > z})` are
  integrable on `(a, ∞)`, and
  `∫_a^∞ e^{rz}(n₊ M(e^z) - #{s_i > z}) dz ≤ e^{ra} H(a) - (c/U) ∫_a^∞ e^{rz} H(z) dz`  (damp);
* `M^c(z) ⪰ -3U` for all `z` (the circle argument, lines 512–515, quoted at line 717).

The paper's hypothesis `U ≥ U₀ + max_i log₊(e^{-s_i}/D_i)` with `D_i = min_{j≠i} |x_i - x_j|` is
the conjunction of `U₀ ≤ U` and `U₀ + log(e^{-s_i}/|x_i - x_j|) ≤ U` for all `i ≠ j`. The sign of
`r` is arbitrary. Blueprint: `docs/blueprint/trace.md`.

## Proof (blueprint §7)

With `c₁` the constant of (pin) and `U₁` that of the circle bound, take
`U₀ = max(1, U₁, 1/(2c₁))` and `c = ε₀ = c₁/12`. `H` is Lipschitz, hence absolutely continuous,
and vanishes together with `n₊ M(e^z) - #{s_i > z}` for `z ≥ Z` (`eventually_traceGap_eq_zero`).
At almost every `z` the differential inequality `H' ≤ #{s_i > z} - n₊ M(e^z) - (c₁/(6U)) H` holds
(`deriv_traceGap_le`). Multiplying by `e^{rz}`, integrating over `[a, b]` with `b > Z` and
integrating `∫ e^{rz} H'` by parts gives (damp), since `r - c₁/(6U) ≤ -c₁/(12U)` for `rU ≤ ε₀`.
-/

open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace LTSmallExp.Trace

universe u

/-- **Lemma `trace`** (paper, lines 466–475), with the circle bound `M^c(z) ⪰ -3U`
(lines 512–515). -/
theorem lemma_trace : ∃ U₀ c ε₀ : ℝ, 0 < U₀ ∧ 0 < c ∧ 0 < ε₀ ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (x : ι → Plane), Function.Injective x →
      ∀ (s : ι → ℝ) (U r : ℝ), U₀ ≤ U →
        (∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U) → r * U ≤ ε₀ →
        (∀ z, 0 ≤ traceGap U s x z) ∧
        (∀ z, (clipMatrix U s x z + (3 * U) • (1 : Matrix ι ι ℝ)).PosSemidef) ∧
        ∀ a : ℝ,
          IntegrableOn (fun z => Real.exp (r * z) * traceGap U s x z) (Ioi a) ∧
          IntegrableOn (fun z => Real.exp (r * z) *
            (((posIndex (markMatrix s x z)).toNat : ℝ) - markCount s z)) (Ioi a) ∧
          ∫ z in Ioi a, Real.exp (r * z) *
              (((posIndex (markMatrix s x z)).toNat : ℝ) - markCount s z) ≤
            Real.exp (r * a) * traceGap U s x a -
              c / U * ∫ z in Ioi a, Real.exp (r * z) * traceGap U s x z := by
  obtain ⟨cp, hcp, hpin⟩ := pin.{u}
  obtain ⟨U₁, -, hlow⟩ := clipMatrix_add_posSemidef.{u}
  refine ⟨max (max 1 U₁) (1 / (2 * cp)), cp / 12, cp / 12,
    lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)), by positivity,
    by positivity, ?_⟩
  intro ι _ _ x hx s U r hU hsep hr
  set U₀ := max (max 1 U₁) (1 / (2 * cp)) with hU₀def
  have h1U₀ : 1 ≤ U₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hU₁U₀ : U₁ ≤ U₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hU1 : 1 ≤ U := h1U₀.trans hU
  have hUpos : 0 < U := by linarith
  have hUcp : 1 ≤ 2 * cp * U := by
    have h := (le_max_right (max 1 U₁) (1 / (2 * cp))).trans hU
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hlow' : ∀ z, (clipMatrix U s x z + (3 * U) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    hlow x hx s U (hU₁U₀.trans hU) fun i j hij => by linarith [hsep i j hij]
  refine ⟨traceGap_nonneg U s x, hlow', fun a => ?_⟩
  obtain ⟨Z, hZ⟩ := eventually_traceGap_eq_zero hx s hUpos
  set b := max a Z + 1 with hbdef
  have hab : a < b := by linarith [le_max_left a Z]
  have hZb : Z < b := by linarith [le_max_right a Z]
  set n : ℝ → ℝ := fun z => ((posIndex (markMatrix s x z)).toNat : ℝ) - markCount s z with hndef
  have hcexp : Continuous fun z => Real.exp (r * z) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcH : Continuous fun z => Real.exp (r * z) * traceGap U s x z :=
    hcexp.mul (continuous_traceGap U s x)
  have hHv : ∀ z ∈ Ioi b, Real.exp (r * z) * traceGap U s x z = 0 := fun z hz => by
    rw [(hZ z (hZb.le.trans (le_of_lt hz))).1, mul_zero]
  have hnv : ∀ z ∈ Ioi b, Real.exp (r * z) * n z = 0 := fun z hz => by
    obtain ⟨-, h2, h3⟩ := hZ z (hZb.le.trans (le_of_lt hz))
    simp [hndef, h2, h3]
  have hmn : Measurable n := by
    have hM : ∀ i j, Continuous fun z => markMatrix s x z i j := fun i j =>
      continuous_yukawaMatrix_apply (ℓ := fun t i => s i - t)
        (fun i => continuous_const.sub continuous_id) x i j
    have h1 := (lowerSemicontinuous_posIndex hM (markMatrix_isHermitian s x)).measurable
    have h2 : Measurable fun z => (markCount s z : ℝ) := by
      have e : (fun z => (markCount s z : ℝ)) = fun z => ∑ i, if z < s i then (1 : ℝ) else 0 := by
        funext z; simp [markCount, Finset.sum_boole]
      rw [e]
      exact Finset.measurable_sum _ fun i _ =>
        Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact h1.sub h2
  have hnb : ∀ z, |n z| ≤ Fintype.card ι := fun z => by
    have h1 : ((posIndex (markMatrix s x z)).toNat : ℝ) ≤ Fintype.card ι := by
      rw [posIndex_eq_card (markMatrix_isHermitian s x z), ENat.toNat_natCast]
      exact_mod_cast Finset.card_le_univ _
    have h2 : (markCount s z : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_univ _
    have h3 : (0 : ℝ) ≤ ((posIndex (markMatrix s x z)).toNat : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (markCount s z : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> simp only [hndef] <;> linarith
  have hiH : IntegrableOn (fun z => Real.exp (r * z) * traceGap U s x z) (Ioc a b) :=
    hcH.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun z => Real.exp (r * z) * n z) (Ioc a b) := by
    refine Measure.integrableOn_of_bounded (M := Real.exp (|r| * (|a| + |b|)) * Fintype.card ι)
      measure_Ioc_lt_top.ne (hcexp.measurable.mul hmn).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hz' : |z| ≤ |a| + |b| := abs_le.2
      ⟨by linarith [neg_abs_le a, abs_nonneg b, hz.1], by linarith [le_abs_self b, abs_nonneg a, hz.2]⟩
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hnb z) (abs_nonneg _) (Real.exp_pos _).le
    calc r * z ≤ |r * z| := le_abs_self _
      _ = |r| * |z| := abs_mul _ _
      _ ≤ |r| * (|a| + |b|) := mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have hvan : ∀ f : ℝ → ℝ, (∀ z ∈ Ioi b, f z = 0) → IntegrableOn f (Ioc a b) →
      IntegrableOn f (Ioi a) ∧ ∫ z in Ioi a, f z = ∫ z in a..b, f z := by
    intro f hf hfi
    refine ⟨?_, ?_⟩
    · rw [← Ioc_union_Ioi_eq_Ioi hab.le]
      exact hfi.union (integrableOn_zero.congr_fun (fun z hz => (hf z hz).symm) measurableSet_Ioi)
    · rw [intervalIntegral.integral_of_le hab.le]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun z hz => hf z ?_
      have h1 : a < z := hz.1
      have h2 : ¬ (a < z ∧ z ≤ b) := hz.2
      push Not at h2
      exact h2 h1
  obtain ⟨hH1, hH2⟩ := hvan _ hHv hiH
  obtain ⟨hn1, hn2⟩ := hvan _ hnv hin
  refine ⟨hH1, hn1, ?_⟩
  rw [hH2, hn2]
  -- the differential inequality, integrated over `[a, b]`
  have hAC : AbsolutelyContinuousOnInterval (traceGap U s x) a b :=
    ((lipschitzWith_traceGap U s x).lipschitzOnWith).absolutelyContinuousOnInterval
  have hACexp : AbsolutelyContinuousOnInterval (fun z => Real.exp (r * z)) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hdexp : ∀ z, deriv (fun z => Real.exp (r * z)) z = r * Real.exp (r * z) := fun z => by
    have h := ((hasDerivAt_id' z).const_mul r).exp
    rw [h.deriv]; ring
  have hibp := hACexp.integral_mul_deriv_eq_deriv_mul hAC
  have hHb : traceGap U s x b = 0 := (hZ b hZb.le).1
  rw [hHb, mul_zero, zero_sub] at hibp
  have hI1 : ∫ z in a..b, deriv (fun z => Real.exp (r * z)) z * traceGap U s x z =
      r * ∫ z in a..b, Real.exp (r * z) * traceGap U s x z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hdexp]; ring
  rw [hI1] at hibp
  set k := cp / 6 / U with hkdef
  set g : ℝ → ℝ := fun z => -(Real.exp (r * z) * deriv (traceGap U s x) z) -
    k * (Real.exp (r * z) * traceGap U s x z) with hgdef
  have hiD : IntervalIntegrable (fun z => Real.exp (r * z) * deriv (traceGap U s x) z) volume a b :=
    hAC.intervalIntegrable_deriv.continuousOn_mul hcexp.continuousOn
  have hiH' : IntervalIntegrable (fun z => Real.exp (r * z) * traceGap U s x z) volume a b :=
    hcH.intervalIntegrable a b
  have hig : IntervalIntegrable g volume a b := hiD.neg.sub (hiH'.const_mul k)
  have hin' : IntervalIntegrable (fun z => Real.exp (r * z) * n z) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hin
  have hB : (range s ∪ range fun i => s i + 2 * U).Countable :=
    (countable_range s).union (countable_range _)
  have hae : ∀ᵐ z ∂volume, z ∈ Icc a b → Real.exp (r * z) * n z ≤ g z := by
    filter_upwards [hAC.ae_differentiableAt, hB.ae_notMem volume] with z hdz hzB hz
    have hd := hdz (by rwa [uIcc_of_le hab.le])
    have hz' : ∀ i, s i ≠ z ∧ s i - z ≠ -(2 * U) := fun i => by
      refine ⟨fun h => hzB (Or.inl ⟨i, h⟩), fun h => hzB (Or.inr ⟨i, by linarith⟩)⟩
    have hder := deriv_traceGap_le hcp (by linarith) hU1 hUcp
      (fun y δ hδ hδy P hP => hpin y δ hδ hδy P hP) hx s hsep (hlow' z) hz' hd
    have h1 : n z ≤ -deriv (traceGap U s x) z - k * traceGap U s x z := by
      simp only [hndef]; linarith
    calc Real.exp (r * z) * n z
        ≤ Real.exp (r * z) * (-deriv (traceGap U s x) z - k * traceGap U s x z) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = g z := by simp only [hgdef]; ring
  have hmono := intervalIntegral.integral_mono_ae_restrict hab.le hin' hig
    ((ae_restrict_iff' measurableSet_Icc).2 hae)
  have hgint : ∫ z in a..b, g z = -(∫ z in a..b, Real.exp (r * z) * deriv (traceGap U s x) z) -
      k * ∫ z in a..b, Real.exp (r * z) * traceGap U s x z := by
    have h1 := intervalIntegral.integral_sub (μ := volume)
      (f := fun z => -(Real.exp (r * z) * deriv (traceGap U s x) z))
      (g := fun z => k * (Real.exp (r * z) * traceGap U s x z)) hiD.neg (hiH'.const_mul k)
    simp only [hgdef]
    rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hI1nn : 0 ≤ ∫ z in a..b, Real.exp (r * z) * traceGap U s x z :=
    intervalIntegral.integral_nonneg hab.le fun z _ =>
      mul_nonneg (Real.exp_pos _).le (traceGap_nonneg U s x z)
  have hrk : r - k ≤ -(cp / 12 / U) := by
    have h1 : r ≤ cp / 12 / U := by rw [le_div_iff₀ hUpos]; exact hr
    have h2 : k = 2 * (cp / 12 / U) := by simp only [hkdef]; ring
    linarith
  have hfin : (r - k) * ∫ z in a..b, Real.exp (r * z) * traceGap U s x z ≤
      -(cp / 12 / U) * ∫ z in a..b, Real.exp (r * z) * traceGap U s x z :=
    mul_le_mul_of_nonneg_right hrk hI1nn
  linarith

end LTSmallExp.Trace
