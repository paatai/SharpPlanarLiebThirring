import LTSmallExp.Comparison.TraceExp.IndexLog
import LTSmallExp.Comparison.TraceExp.IndexAux

/-!
# Section 10, the index identity on the band

(paper, lines 1791–1809.) Under the hypotheses of the index identity (`IndexHyp`), the trace
logarithm `f(z) = ∫₀¹ tr(D_t(z)⁻¹H(z)) dt` on the closed region
`R = {|Re z| ≤ 13d/20, 0 < Im z ≤ 3d/5}` (where `Im D_t ≤ −y/2`):
* is continuous on `R` and holomorphic inside (a continuous logarithm of
  `det(D + H)/det D`);
* equals `Λ(D + H) − Λ(D)`, so `Im f(x + iε) → π(n_+(D(x) + H(x)) − n_+(D(x)))` as `ε → 0+`
  for every real `x` off the poles, the marks and the (countably many) real zeros of
  `det(D + H)`;
* satisfies `|Im f| ≤ Nπ`, `|Re f| ≤ C₁ + C₂|log y|` and `|f| ≤ C/y²`.
Green's formula for `w̃ f` on `[−13d/20, 13d/20] × [ε, 3d/5]` and the limit `ε → 0+` give the
two sides of the identity.
-/

open Matrix Complex MeasureTheory Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- The hypotheses of the index identity (paper, lines 1791–1797). -/
structure IndexHyp (d : ℝ) (zm : Fin N → ℝ) (H : ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Finset ℝ) :
    Prop where
  pos : 0 < d
  diff : DifferentiableOn ℂ H (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ)))
  herm : ∀ x : ℝ, |x| < 7 / 10 * d → x ∉ P → (H x).IsHermitian
  im : ∀ z ∈ upperRect d, |z.re| ≤ 13 / 20 * d → z.im ≤ 3 / 5 * d →
    ∀ t ∈ Icc (0 : ℝ) 1, ImLe (z.im / 2) (markDiag zm z + (t : ℂ) • H z)
  growth : ∃ C : ℝ, ∀ z ∈ upperRect d, specNorm (H z) ≤ C / z.im

/-- The closed region `R = {|Re z| ≤ 13d/20, 0 < Im z ≤ 3d/5}` of the upper half rectangle. -/
def idxRegion (d : ℝ) : Set ℂ := {z | |z.re| ≤ 13 / 20 * d ∧ 0 < z.im ∧ z.im ≤ 3 / 5 * d}

theorem idxRegion_subset_upperRect {d : ℝ} (hd : 0 < d) : idxRegion d ⊆ upperRect d :=
  fun _ hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2]⟩

theorem idxRegion_subset_dom {d : ℝ} (hd : 0 < d) (P : Finset ℝ) :
    idxRegion d ⊆ bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ)) := by
  intro z hz
  refine ⟨⟨by linarith [hz.1], by rw [abs_of_pos hz.2.1]; linarith [hz.2.2]⟩, ?_⟩
  rintro ⟨x, -, rfl⟩
  have := hz.2.1
  simp at this

theorem isOpen_dom (d : ℝ) (P : Finset ℝ) :
    IsOpen (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))) :=
  (isOpen_bandRect d).sdiff ((P.finite_toSet.image _).isClosed)

theorem ofReal_mem_dom {d : ℝ} (hd : 0 < d) {P : Finset ℝ} {x : ℝ} (hx : |x| < 7 / 10 * d)
    (hxP : x ∉ P) : (x : ℂ) ∈ bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ)) := by
  refine ⟨⟨by simpa using hx, by simp; positivity⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  exact hxP (ofReal_injective hyx ▸ hy)

theorem measurableSet_idxRegion (d : ℝ) : MeasurableSet (idxRegion d) := by
  have h1 : Measurable fun z : ℂ => |z.re| := by fun_prop
  have h2 : Measurable fun z : ℂ => z.im := by fun_prop
  show MeasurableSet ({z : ℂ | |z.re| ≤ 13 / 20 * d} ∩
    ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im ≤ 3 / 5 * d}))
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_le h2 measurable_const))

theorem measurableSet_reProdIm_Icc (a b c e : ℝ) : MeasurableSet (Icc a b ×ℂ Icc c e) :=
  (measurable_re measurableSet_Icc).inter (measurable_im measurableSet_Icc)

theorem continuous_markDiag (zm : Fin N → ℝ) : Continuous (markDiag zm) :=
  Continuous.matrix_diagonal (continuous_pi fun _ => by fun_prop)

theorem differentiable_markDiag_apply (zm : Fin N → ℝ) (i j : Fin N) :
    Differentiable ℂ (fun z => markDiag zm z i j) := by
  unfold markDiag
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq]
    fun_prop
  · simp only [diagonal_apply_ne _ h]
    fun_prop

theorem differentiableOn_det_of_apply {K : ℂ → Matrix (Fin N) (Fin N) ℂ} {U : Set ℂ}
    (hK : ∀ i j, DifferentiableOn ℂ (fun z => K z i j) U) :
    DifferentiableOn ℂ (fun z => (K z).det) U := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have := hK
  fun_prop

theorem isHermitian_markDiag_ofReal (zm : Fin N → ℝ) (x : ℝ) :
    (markDiag zm x).IsHermitian := by
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  rw [IsSelfAdjoint]
  funext i
  simp

/-- If `|log m|` is controlled by a lower bound `(y/2)^n/n!` and an upper bound `n! (a/y)^n`. -/
theorem abs_log_le_of_bounds {m y a : ℝ} {n : ℕ} (hy : 0 < y) (ha : 0 < a)
    (hlo : (y / 2) ^ n / n.factorial ≤ m) (hhi : m ≤ n.factorial * (a / y) ^ n) :
    |Real.log m| ≤ Real.log n.factorial + n * Real.log 2 + n * |Real.log a| +
      n * |Real.log y| := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hlo0 : 0 < (y / 2) ^ n / n.factorial := by positivity
  have hm : 0 < m := lt_of_lt_of_le hlo0 hlo
  have h1 : Real.log ((y / 2) ^ n / n.factorial) ≤ Real.log m := Real.log_le_log hlo0 hlo
  have h2 : Real.log m ≤ Real.log (n.factorial * (a / y) ^ n) := Real.log_le_log hm hhi
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_div hy.ne' two_ne_zero] at h1
  rw [Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_div ha.ne' hy.ne'] at h2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlf : 0 ≤ Real.log n.factorial :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : (n : ℝ) * Real.log a ≤ n * |Real.log a| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hn
  have e2 : (n : ℝ) * -Real.log y ≤ n * |Real.log y| :=
    mul_le_mul_of_nonneg_left (neg_le_abs _) hn
  have e3 : (n : ℝ) * Real.log y ≤ n * |Real.log y| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hn
  have e4 : 0 ≤ (n : ℝ) * |Real.log a| := mul_nonneg hn (abs_nonneg _)
  have e5 : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg hn hl2
  rw [abs_le]
  constructor <;> nlinarith

namespace IndexHyp

variable {d : ℝ} {zm : Fin N → ℝ} {H : ℂ → Matrix (Fin N) (Fin N) ℂ} {P : Finset ℝ}
  (hp : IndexHyp d zm H P)
include hp

/-- On `R`, `Im D_t(z) ≤ −y/2` for `t ∈ [0, 1]`. -/
theorem imLe {z : ℂ} (hz : z ∈ idxRegion d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ImLe (z.im / 2) (markDiag zm z + (t : ℂ) • H z) :=
  hp.im z (idxRegion_subset_upperRect hp.pos hz) hz.1 hz.2.2 t ht

theorem imLe_one {z : ℂ} (hz : z ∈ idxRegion d) : ImLe (z.im / 2) (markDiag zm z + H z) := by
  simpa using hp.imLe hz (t := 1) ⟨zero_le_one, le_rfl⟩

theorem imLe_zero {z : ℂ} (hz : z ∈ idxRegion d) : ImLe (z.im / 2) (markDiag zm z) := by
  simpa using hp.imLe hz (t := 0) ⟨le_rfl, zero_le_one⟩

theorem det_ne_zero {z : ℂ} (hz : z ∈ idxRegion d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (markDiag zm z + (t : ℂ) • H z).det ≠ 0 :=
  (hp.imLe hz ht).det_ne_zero (half_pos hz.2.1)

theorem continuousOn_H : ContinuousOn H (idxRegion d) :=
  hp.diff.continuousOn.mono (idxRegion_subset_dom hp.pos P)

theorem continuousAt_H_ofReal {x : ℝ} (hx : |x| < 7 / 10 * d) (hxP : x ∉ P) :
    ContinuousAt H x :=
  (hp.diff.differentiableAt ((isOpen_dom d P).mem_nhds (ofReal_mem_dom hp.pos hx hxP))).continuousAt

theorem differentiableOn_det :
    DifferentiableOn ℂ (fun z => (markDiag zm z + H z).det)
      (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))) :=
  differentiableOn_det_of_apply fun i j =>
    (differentiable_markDiag_apply zm i j).differentiableOn.add
      (differentiableOn_pi.1 (differentiableOn_pi.1 hp.diff i) j)

/-- The trace logarithm `f` is continuous on `R`. -/
theorem continuousOn_traceLog :
    ContinuousOn (fun z => traceLog (markDiag zm z) (H z)) (idxRegion d) :=
  LTSmallExp.Comparison.continuousOn_traceLog (continuous_markDiag zm).continuousOn
    hp.continuousOn_H fun _ hz _ ht => hp.det_ne_zero hz ht

/-- On `R`, `exp f = det(D + H)/det D`. -/
theorem exp_traceLog {z : ℂ} (hz : z ∈ idxRegion d) :
    exp (traceLog (markDiag zm z) (H z)) = (markDiag zm z + H z).det / (markDiag zm z).det := by
  have h := det_add_eq_det_mul_exp_traceLog fun t ht => hp.det_ne_zero hz ht
  have h0 := (hp.imLe_zero hz).det_ne_zero (half_pos hz.2.1)
  rw [h]
  field_simp

/-- `f` is holomorphic in the interior of `R`: near `z₀` it coincides with the logarithm
`f(z₀) + log(q(z)/q(z₀))` of `q = det(D + H)/det D`, since `f − log(q/q(z₀))` is continuous with
values in `2πiℤ` along segments from `z₀`. -/
theorem differentiableAt_traceLog {z : ℂ} (h1 : |z.re| < 13 / 20 * d) (h2 : 0 < z.im)
    (h3 : z.im < 3 / 5 * d) :
    DifferentiableAt ℂ (fun z => traceLog (markDiag zm z) (H z)) z := by
  set f : ℂ → ℂ := fun z => traceLog (markDiag zm z) (H z) with hf
  set q : ℂ → ℂ := fun z => (markDiag zm z + H z).det / (markDiag zm z).det with hq
  set V : Set ℂ := {u | |u.re| < 13 / 20 * d ∧ 0 < u.im ∧ u.im < 3 / 5 * d} with hV
  have hVo : IsOpen V := by
    have c1 : Continuous fun u : ℂ => |u.re| := by fun_prop
    show IsOpen ({u : ℂ | |u.re| < 13 / 20 * d} ∩
      ({u : ℂ | 0 < u.im} ∩ {u : ℂ | u.im < 3 / 5 * d}))
    exact (isOpen_lt c1 continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hVR : V ⊆ idxRegion d := fun u hu => ⟨hu.1.le, hu.2.1, hu.2.2.le⟩
  have hzV : z ∈ V := ⟨h1, h2, h3⟩
  have hq0 : ∀ u ∈ idxRegion d, q u ≠ 0 := fun u hu =>
    div_ne_zero ((hp.imLe_one hu).det_ne_zero (half_pos hu.2.1))
      ((hp.imLe_zero hu).det_ne_zero (half_pos hu.2.1))
  have hqd : DifferentiableOn ℂ q V := by
    refine (hp.differentiableOn_det.mono ((hVR.trans (idxRegion_subset_dom hp.pos P)))).div
      (differentiableOn_det_of_apply fun i j =>
        (differentiable_markDiag_apply zm i j).differentiableOn) fun u hu => ?_
    exact (hp.imLe_zero (hVR hu)).det_ne_zero (half_pos (hVR hu).2.1)
  have hqc : ∀ u ∈ V, ContinuousAt q u := fun u hu =>
    (hqd.differentiableAt (hVo.mem_nhds hu)).continuousAt
  have hqz := hq0 z (hVR hzV)
  have hslit_z : q z / q z ∈ slitPlane := by
    rw [div_self hqz]
    exact one_mem_slitPlane
  have hW : {u | u ∈ V ∧ q u / q z ∈ slitPlane} ∈ 𝓝 z :=
    Filter.inter_mem (hVo.mem_nhds hzV)
      (((hqc z hzV).div_const (q z)).preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit_z))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  set L : ℂ → ℂ := fun u => f z + Complex.log (q u / q z) with hL
  have hLc : ∀ u ∈ Metric.ball z r, ContinuousAt L u := fun u hu =>
    continuousAt_const.add (((hqc u (hball hu).1).div_const (q z)).clog (hball hu).2)
  have hexpL : ∀ u ∈ Metric.ball z r, exp (L u) = q u := by
    intro u hu
    have hu0 : q u / q z ≠ 0 := div_ne_zero (hq0 u (hVR (hball hu).1)) hqz
    have hfz : exp (f z) = q z := hp.exp_traceLog (hVR hzV)
    rw [hL, Complex.exp_add, Complex.exp_log hu0, hfz]
    field_simp
  have hfL : ∀ u ∈ Metric.ball z r, f u = L u := by
    intro u hu
    set γ : ℝ → ℂ := fun τ => z + (τ : ℂ) * (u - z) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγb : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Metric.ball z r := by
      intro τ hτ
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have e : γ τ - z = (τ : ℂ) * (u - z) := by rw [hγ]; ring
      rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      calc τ * ‖u - z‖ ≤ 1 * ‖u - z‖ := by gcongr; exact hτ.2
        _ < r := by rw [one_mul]; exact hu
    have hgc : ContinuousOn (fun τ => f (γ τ) - L (γ τ)) (Icc 0 1) := by
      refine ContinuousOn.sub ?_ ?_
      · exact hp.continuousOn_traceLog.comp hγc.continuousOn
          fun τ hτ => hVR (hball (hγb τ hτ)).1
      · exact fun τ hτ => ((hLc (γ τ) (hγb τ hτ)).comp hγc.continuousAt).continuousWithinAt
    have hge : ∀ τ ∈ Icc (0 : ℝ) 1, exp (f (γ τ) - L (γ τ)) = 1 := by
      intro τ hτ
      have hmem := hγb τ hτ
      have hfγ : exp (f (γ τ)) = q (γ τ) := hp.exp_traceLog (hVR (hball hmem).1)
      rw [Complex.exp_sub, hexpL _ hmem, hfγ]
      exact div_self (hq0 _ (hVR (hball hmem).1))
    have hg0 : f (γ 0) - L (γ 0) = 0 := by
      simp only [hγ, ofReal_zero, zero_mul, add_zero, hL, div_self hqz, Complex.log_one]
      ring
    have := eq_zero_of_exp_eq_one hgc hge hg0
    simp only [hγ, ofReal_one, one_mul, add_sub_cancel] at this
    exact sub_eq_zero.1 this
  have hLd : DifferentiableAt ℂ L z :=
    (differentiableAt_const _).add
      (((hqd.differentiableAt (hVo.mem_nhds hzV)).div_const (q z)).clog hslit_z)
  exact hLd.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) hfL)

/-- On `R`, `f = Λ(D + H) − Λ(D)`. -/
theorem traceLog_eq_canonLog {z : ℂ} (hz : z ∈ idxRegion d) :
    traceLog (markDiag zm z) (H z) = canonLog (markDiag zm z + H z) - canonLog (markDiag zm z) :=
  traceLog_eq_canonLog_sub (half_pos hz.2.1) fun _ ht => hp.imLe hz ht

/-- On `R`, `|Im f| ≤ Nπ`. -/
theorem abs_im_traceLog_le {z : ℂ} (hz : z ∈ idxRegion d) :
    |(traceLog (markDiag zm z) (H z)).im| ≤ N * Real.pi :=
  LTSmallExp.Comparison.abs_im_traceLog_le fun _ ht => hp.det_ne_zero hz ht

/-- `|Re f| = |log |det(D + H)| − log |det D||` is at most `C₁ + C₂ |log y|`, from
`(y/2)^N/N! ≤ |det| ≤ N! (C/y)^N`. -/
theorem exists_abs_re_traceLog_le : ∃ C₁ C₂ : ℝ, ∀ z ∈ idxRegion d,
    |(traceLog (markDiag zm z) (H z)).re| ≤ C₁ + C₂ * |Real.log z.im| := by
  have hd := hp.pos
  obtain ⟨C, hC⟩ := hp.growth
  set C' := max C 0
  set A : ℝ := ∑ i, |zm i| + 13 / 20 * d + 3 / 5 * d + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ i, |zm i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [hA]
    linarith
  set a : ℝ := A * (3 / 5 * d) + C' with ha_def
  have ha : 0 < a := by
    have : 0 ≤ C' := le_max_right _ _
    rw [ha_def]
    nlinarith
  set c : ℝ := Real.log N.factorial + N * Real.log 2 + N * |Real.log a|
  refine ⟨2 * c, 2 * N, fun z hz => ?_⟩
  have hy : 0 < z.im := hz.2.1
  have hyY : z.im ≤ 3 / 5 * d := hz.2.2
  have hD : ∀ i j, ‖markDiag zm z i j‖ ≤ A := by
    intro i j
    unfold markDiag
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq]
      have h1 : |zm i| ≤ ∑ k, |zm k| :=
        Finset.single_le_sum (f := fun k => |zm k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have h3 : |z.im| = z.im := abs_of_pos hy
      calc ‖(zm i : ℂ) - z‖ ≤ ‖(zm i : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ A := by rw [norm_real, Real.norm_eq_abs, hA]; linarith [hz.1]
    · rw [diagonal_apply_ne _ hij, norm_zero]
      linarith
  have hHe : ∀ i j, ‖H z i j‖ ≤ C' / z.im := fun i j =>
    (norm_apply_le_specNorm _ i j).trans ((hC z (idxRegion_subset_upperRect hd hz)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hy.le))
  have hAy : A ≤ A * (3 / 5 * d) / z.im := by
    rw [le_div_iff₀ hy]
    nlinarith
  have hentry1 : ∀ i j, ‖(markDiag zm z + H z) i j‖ ≤ a / z.im := by
    intro i j
    rw [Matrix.add_apply]
    calc ‖markDiag zm z i j + H z i j‖ ≤ ‖markDiag zm z i j‖ + ‖H z i j‖ := norm_add_le _ _
      _ ≤ A * (3 / 5 * d) / z.im + C' / z.im := add_le_add ((hD i j).trans hAy) (hHe i j)
      _ = a / z.im := by rw [ha_def, add_div]
  have hentry0 : ∀ i j, ‖markDiag zm z i j‖ ≤ a / z.im := by
    intro i j
    refine (hD i j).trans (hAy.trans ?_)
    rw [ha_def]
    gcongr
    linarith [le_max_right C 0]
  have hb1 := abs_log_le_of_bounds hy ha
    (by simpa [div_pow] using (hp.imLe_one hz).le_norm_det (half_pos hy))
    (norm_det_le_of_apply hentry1)
  have hb0 := abs_log_le_of_bounds hy ha
    (by simpa [div_pow] using (hp.imLe_zero hz).le_norm_det (half_pos hy))
    (norm_det_le_of_apply hentry0)
  have hre : (traceLog (markDiag zm z) (H z)).re =
      Real.log ‖(markDiag zm z + H z).det‖ - Real.log ‖(markDiag zm z).det‖ := by
    have he := hp.exp_traceLog hz
    have h0 : ‖(markDiag zm z).det‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((hp.imLe_zero hz).det_ne_zero (half_pos hy))
    have h1 : ‖(markDiag zm z + H z).det‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((hp.imLe_one hz).det_ne_zero (half_pos hy))
    rw [← Real.log_div h1 h0, ← norm_div, ← he, Complex.norm_exp, Real.log_exp]
  rw [hre]
  have := abs_le.1 hb1
  have := abs_le.1 hb0
  rw [abs_le]
  constructor <;> linarith

/-- `|f| ≤ C/y²`, from `|tr((D + tH)⁻¹H)| ≤ N (2/y) ‖H‖`. -/
theorem exists_norm_traceLog_le : ∃ C : ℝ, ∀ z ∈ idxRegion d,
    ‖traceLog (markDiag zm z) (H z)‖ ≤ C / z.im ^ 2 := by
  obtain ⟨C, hC⟩ := hp.growth
  set C' := max C 0
  refine ⟨2 * N * C', fun z hz => ?_⟩
  have hy : 0 < z.im := hz.2.1
  have hH : specNorm (H z) ≤ C' / z.im :=
    (hC z (idxRegion_subset_upperRect hp.pos hz)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hy.le)
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖((markDiag zm z + (t : ℂ) • H z)⁻¹ * H z).trace‖ ≤
      2 * N * C' / z.im ^ 2 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    refine ((hp.imLe hz ⟨ht.1.le, ht.2⟩).norm_trace_inv_mul_le (half_pos hy) (H z)).trans ?_
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (N : ℝ) * ((z.im / 2)⁻¹ * specNorm (H z)) ≤ N * ((z.im / 2)⁻¹ * (C' / z.im)) := by
          gcongr
      _ = 2 * N * C' / z.im ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [traceLog] using this

/-- The boundary values of the imaginary part of the trace logarithm (paper, line 1806). -/
theorem tendsto_im_traceLog {x : ℝ} (hx : |x| < 13 / 20 * d) (hxP : x ∉ P)
    (hxm : ∀ i, zm i ≠ x) (hdet : (markDiag zm x + H x).det ≠ 0) :
    Tendsto (fun ε : ℝ => (traceLog (markDiag zm (x + ε * I)) (H (x + ε * I))).im) (𝓝[>] 0)
      (𝓝 (Real.pi * ((posIdx (markDiag zm x + H x) : ℝ) - posIdx (markDiag zm x)))) := by
  have hd := hp.pos
  set S := {M : Matrix (Fin N) (Fin N) ℂ | ImLe 0 M ∧ M.det ≠ 0}
  have hγ : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (x : ℂ) + ε * I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, (x : ℂ) + ε * I ∈ idxRegion d := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 / 5 * d by positivity)] with ε hε
    exact ⟨by simpa using hx.le, by simpa using hε.1, by simpa using hε.2.le⟩
  have hHx : (H x).IsHermitian := hp.herm x (by linarith) hxP
  have hDx : (markDiag zm x).IsHermitian := isHermitian_markDiag_ofReal zm x
  have hDHx : (markDiag zm x + H x).IsHermitian := hDx.add hHx
  have hDx0 : (markDiag zm x).det ≠ 0 := by
    rw [markDiag, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (by exact_mod_cast hxm i)
  have hcH : ContinuousAt H x := hp.continuousAt_H_ofReal (by linarith) hxP
  have hlim1 : Tendsto (fun ε : ℝ => markDiag zm ((x : ℂ) + ε * I) + H ((x : ℂ) + ε * I))
      (𝓝[>] 0) (𝓝[S] (markDiag zm x + H x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(((continuous_markDiag zm).tendsto _).comp hγ).add (hcH.tendsto.comp hγ), ?_⟩
    filter_upwards [hmem] with ε hε
    have := hp.imLe_one hε
    exact ⟨this.mono (by linarith [hε.2.1]), this.det_ne_zero (by linarith [hε.2.1])⟩
  have hlim2 : Tendsto (fun ε : ℝ => markDiag zm ((x : ℂ) + ε * I)) (𝓝[>] 0)
      (𝓝[S] (markDiag zm x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_markDiag zm).tendsto _).comp hγ, ?_⟩
    filter_upwards [hmem] with ε hε
    have := hp.imLe_zero hε
    exact ⟨this.mono (by linarith [hε.2.1]), this.det_ne_zero (by linarith [hε.2.1])⟩
  have hc1 := ((continuousOn_canonLog (N := N)) (markDiag zm x + H x)
    ⟨imLe_zero_of_isHermitian hDHx, hdet⟩).tendsto.comp hlim1
  have hc2 := ((continuousOn_canonLog (N := N)) (markDiag zm x)
    ⟨imLe_zero_of_isHermitian hDx, hDx0⟩).tendsto.comp hlim2
  have hlim := (Complex.continuous_im.tendsto _).comp (hc1.sub hc2)
  have htarget : (canonLog (markDiag zm x + H x) - canonLog (markDiag zm x)).im =
      Real.pi * ((posIdx (markDiag zm x + H x) : ℝ) - posIdx (markDiag zm x)) := by
    rw [sub_im, im_canonLog_of_isHermitian hDHx hdet, im_canonLog_of_isHermitian hDx hDx0,
      posIdx_sub_posIdx hDHx hDx hdet hDx0]
    ring
  rw [← htarget]
  refine hlim.congr' ?_
  filter_upwards [hmem] with ε hε
  simp only [Function.comp_apply]
  rw [hp.traceLog_eq_canonLog hε]

/-- The real zeros of `det(D + H)` off the poles are isolated (identity theorem: `det(D + H)` does
not vanish in the upper half), hence countable. -/
theorem countable_det_eq_zero :
    {x : ℝ | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0}.Countable := by
  have hd := hp.pos
  set Z := {x : ℝ | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0}
  set F : ℂ → ℂ := fun z => (markDiag zm z + H z).det
  refine (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  have hxU := ofReal_mem_dom hd (by linarith [hx.1] : |x| < 7 / 10 * d) hx.2.1
  have hFa : AnalyticAt ℂ F x := hp.differentiableOn_det.analyticAt ((isOpen_dom d P).mem_nhds hxU)
  have hne : ∀ᶠ z in 𝓝[≠] (x : ℂ), F z ≠ 0 := by
    rcases hFa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hγ : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
        have hc : Continuous (fun ε : ℝ => (x : ℂ) + ε * I) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 := hγ.eventually h
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, F ((x : ℂ) + ε * I) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 / 5 * d by positivity)] with ε hε
        have hz : (x : ℂ) + ε * I ∈ idxRegion d :=
          ⟨by simpa using hx.1.le, by simpa using hε.1, by simpa using hε.2.le⟩
        exact (hp.imLe_one hz).det_ne_zero (half_pos hz.2.1)
      obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
      exact hε2 hε1
    · exact h
  have hmap : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => hy (ofReal_injective h)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hmap.eventually hne] with y hy hyZ
  exact hy hyZ.2.2

variable {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
  (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
include hw hws

/-- Green's formula on `[−13d/20, 13d/20] × [ε, 3d/5]` (paper, line 1802). -/
theorem green {ε : ℝ} (hε : 0 < ε) (hεd : ε < 3 / 5 * d) :
    ∫ x in -(13 / 20 * d)..(13 / 20 * d),
        aaExt w d (x + ε * I) * traceLog (markDiag zm (x + ε * I)) (H (x + ε * I)) =
      2 * I * ∫ z in Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d),
        dbar (aaExt w d) z * traceLog (markDiag zm z) (H z) := by
  have hd := hp.pos
  set f : ℂ → ℂ := fun z => traceLog (markDiag zm z) (H z) with hf
  set F : ℂ → ℂ := fun z => aaExt w d z * f z with hF
  set F' : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    f z • fderiv ℝ (aaExt w d) z + aaExt w d z • (fderiv ℂ f z).restrictScalars ℝ with hF'
  have ha : -(13 / 20 * d) ≤ 13 / 20 * d := by linarith
  have hεY : ε ≤ 3 / 5 * d := hεd.le
  have hrectR : Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d) ⊆ idxRegion d := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨abs_le.2 ⟨h1, h2⟩, lt_of_lt_of_le hε h3, h4⟩
  have hwt : ContDiff ℝ 1 (aaExt w d) := contDiff_aaExt hw
  have hfc : ContinuousOn f (idxRegion d) := hp.continuousOn_traceLog
  have hcpt : IsCompact (Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hgc : ContinuousOn (fun z => dbar (aaExt w d) z * f z)
      (Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d)) :=
    (continuous_dbar_aaExt hw _).continuousOn.mul (hfc.mono hrectR)
  have hkey : ∀ z, I • F' z 1 - F' z I = 2 * I * (dbar (aaExt w d) z * f z) := by
    intro z
    have hL : (fderiv ℂ f z) I = I * (fderiv ℂ f z) 1 := by
      have h := (fderiv ℂ f z).map_smul I 1
      rwa [smul_eq_mul, smul_eq_mul, mul_one] at h
    simp only [hF', dbar, add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_eq_mul, hL]
    linear_combination (-(f z * (fderiv ℝ (aaExt w d) z) I)) * I_sq
  have hFc : ContinuousOn F (uIcc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ uIcc ε (3 / 5 * d)) := by
    rw [uIcc_of_le ha, uIcc_of_le hεY]
    exact hwt.continuous.continuousOn.mul (hfc.mono hrectR)
  have hFd : ∀ x ∈ Ioo (min (-(13 / 20 * d)) (13 / 20 * d)) (max (-(13 / 20 * d)) (13 / 20 * d))
      ×ℂ Ioo (min ε (3 / 5 * d)) (max ε (3 / 5 * d)) \ ∅, HasFDerivAt F (F' x) x := by
    intro x hx
    rw [min_eq_left ha, max_eq_right ha, min_eq_left hεY, max_eq_right hεY, sdiff_empty] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have hfd : DifferentiableAt ℂ f x :=
      hp.differentiableAt_traceLog (abs_lt.2 ⟨h1, h2⟩) (hε.trans h3) h4
    have hw1 : HasFDerivAt (aaExt w d) (fderiv ℝ (aaExt w d) x) x :=
      ((hwt.differentiable one_ne_zero) x).hasFDerivAt
    convert hw1.mul (hfd.hasFDerivAt.restrictScalars ℝ) using 1
    simp only [hF']
    rw [add_comm]
  have hint : IntegrableOn (fun z => I • F' z 1 - F' z I)
      (uIcc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ uIcc ε (3 / 5 * d)) := by
    rw [uIcc_of_le ha, uIcc_of_le hεY]
    simp_rw [hkey]
    exact (continuousOn_const.mul hgc).integrableOn_compact hcpt
  have hG := Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable F F'
    ⟨-(13 / 20 * d), ε⟩ ⟨13 / 20 * d, 3 / 5 * d⟩ ∅ countable_empty hFc hFd hint
  dsimp only at hG
  have htop : ∀ x : ℝ, F (x + ((3 / 5 * d : ℝ) : ℂ) * I) = 0 := by
    intro x
    simp only [hF]
    rw [aaExt_eq_zero_of_le_abs_im hd (by simp [abs_of_pos (by positivity : (0 : ℝ) < 3 / 5 * d)]),
      zero_mul]
  have hright : ∀ y : ℝ, F (((13 / 20 * d : ℝ) : ℂ) + y * I) = 0 := by
    intro y
    simp only [hF]
    rw [aaExt_eq_zero_of_lt_abs_re hws (by
      simp [abs_of_pos (by positivity : (0 : ℝ) < 13 / 20 * d)]; linarith), zero_mul]
  have hleft : ∀ y : ℝ, F (((-(13 / 20 * d) : ℝ) : ℂ) + y * I) = 0 := by
    intro y
    simp only [hF]
    rw [aaExt_eq_zero_of_lt_abs_re hws (by
      simp [abs_of_pos (by positivity : (0 : ℝ) < 13 / 20 * d)]; linarith), zero_mul]
  simp only [htop, hright, hleft, intervalIntegral.integral_zero, smul_zero, sub_zero,
    add_zero, hkey, intervalIntegral.integral_const_mul] at hG
  rw [setIntegral_reProdIm ha hεY (hgc.integrableOn_compact hcpt)]
  exact hG

/-- The area integral over the upper half rectangle is the limit of those over the rectangles
`[−13d/20, 13d/20] × [ε, 3d/5]`. -/
theorem tendsto_integral_rect :
    Tendsto (fun ε : ℝ => ∫ z in Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d),
        dbar (aaExt w d) z * traceLog (markDiag zm z) (H z)) (𝓝[>] 0)
      (𝓝 (∫ z in upperRect d, dbar (aaExt w d) z * traceLog (markDiag zm z) (H z))) := by
  have hd := hp.pos
  set g : ℂ → ℂ := fun z => dbar (aaExt w d) z * traceLog (markDiag zm z) (H z) with hg
  have hRm := measurableSet_idxRegion d
  have hgc : ContinuousOn g (idxRegion d) :=
    (continuous_dbar_aaExt hw _).continuousOn.mul hp.continuousOn_traceLog
  have h1 : ∫ z in upperRect d, g z = ∫ z in idxRegion d, g z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_upperRect d)
      (idxRegion_subset_upperRect hd) fun z hz => ?_
    obtain ⟨⟨-, hz2, -⟩, hz4⟩ := hz
    have hout : 11 / 20 * d < |z.re| ∨ 3 / 5 * d < |z.im| := by
      by_contra hcon
      push Not at hcon
      rw [abs_of_pos hz2] at hcon
      exact hz4 ⟨by linarith [hcon.1], hz2, hcon.2⟩
    simp only [hg]
    rw [dbar_aaExt_eq_zero hd hws hout, zero_mul]
  rw [h1]
  obtain ⟨K, hK0, hK⟩ := exists_norm_dbar_aaExt_le_of_support hd hw hws
  obtain ⟨C, hC⟩ := hp.exists_norm_traceLog_le
  set B : ℝ := K * |C| * (3 / 5 * d) ^ 4 with hB
  have hbound : ∀ z ∈ idxRegion d, ‖g z‖ ≤ B := by
    intro z hz
    have hy := hz.2.1
    simp only [hg]
    rw [norm_mul]
    calc ‖dbar (aaExt w d) z‖ * ‖traceLog (markDiag zm z) (H z)‖
        ≤ (K * |z.im| ^ 6) * (|C| / z.im ^ 2) :=
          mul_le_mul (hK z) ((hC z hz).trans (div_le_div_of_nonneg_right (le_abs_self C)
            (by positivity))) (norm_nonneg _) (by positivity)
      _ = K * |C| * z.im ^ 4 := by rw [abs_of_pos hy]; field_simp
      _ ≤ B := by
          have : z.im ^ 4 ≤ (3 / 5 * d) ^ 4 := pow_le_pow_left₀ hy.le hz.2.2 4
          have : 0 ≤ K * |C| := by positivity
          rw [hB]
          gcongr
  have hfin : volume (idxRegion d) ≠ ⊤ := by
    have hsub : idxRegion d ⊆ Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc 0 (3 / 5 * d) :=
      fun z hz => ⟨abs_le.1 hz.1, hz.2.1.le, hz.2.2⟩
    exact (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top).ne
  have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ z in idxRegion d,
      (Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d)).indicator g z =
        ∫ z in Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d), g z := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsub : Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d) ⊆ idxRegion d := by
      rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨abs_le.2 ⟨h1, h2⟩, lt_of_lt_of_le hε h3, h4⟩
    rw [setIntegral_indicator (measurableSet_reProdIm_Icc _ _ _ _), inter_eq_right.2 hsub]
  have hDCT : Tendsto (fun ε : ℝ => ∫ z in idxRegion d,
      (Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d)).indicator g z) (𝓝[>] 0)
      (𝓝 (∫ z in idxRegion d, g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε =>
        (hgc.aestronglyMeasurable hRm).indicator (measurableSet_reProdIm_Icc _ _ _ _)
    · exact Eventually.of_forall fun ε => ae_restrict_of_forall_mem hRm fun z hz =>
        (norm_indicator_le_norm_self _ _).trans (hbound z hz)
    · exact integrableOn_const hfin
    · refine ae_restrict_of_forall_mem hRm fun z hz => tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hz.2.1] with ε hε
      exact (indicator_of_mem (⟨abs_le.1 hz.1, hε.2.le, hz.2.2⟩ :
        z ∈ Icc (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Icc ε (3 / 5 * d)) g).symm
  exact hDCT.congr' hcongr

/-- The boundary integrals converge to `π` times the weighted index excess. -/
theorem tendsto_im_boundary :
    Tendsto (fun ε : ℝ => (∫ x in -(13 / 20 * d)..(13 / 20 * d),
        aaExt w d (x + ε * I) * traceLog (markDiag zm (x + ε * I)) (H (x + ε * I))).im) (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ x : ℝ, w x * ((posIdx (markDiag zm x + H x) : ℝ) -
        posIdx (markDiag zm x)))) := by
  have hd := hp.pos
  set a : ℝ := 13 / 20 * d with ha_def
  have ha0 : 0 < a := by positivity
  set f : ℂ → ℂ := fun z => traceLog (markDiag zm z) (H z) with hf
  obtain ⟨M, hM0, hM⟩ := exists_norm_aaExt_sub_le hd hw hws
  obtain ⟨C₁, C₂, hC⟩ := hp.exists_abs_re_traceLog_le
  obtain ⟨W, hW⟩ := exists_bound_iteratedDeriv hw hws 0
  obtain ⟨hW0, hW⟩ := hW (by norm_num)
  simp only [iteratedDeriv_zero] at hW
  set ε₀ : ℝ := min (3 / 10 * d) 1 with hε₀
  have hε₀pos : 0 < ε₀ := lt_min (by positivity) one_pos
  have hseg : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x ∈ Icc (-a) a, (x : ℂ) + ε * I ∈ idxRegion d := by
    intro ε hε x hx
    have h3 : ε ≤ 3 / 10 * d := hε.2.le.trans (min_le_left _ _)
    refine ⟨by simpa [abs_le] using hx, by simpa using hε.1, ?_⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    linarith
  have hbnds : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x ∈ Icc (-a) a,
      |(aaExt w d (x + ε * I)).im| ≤ M * ε ∧ ‖aaExt w d (x + ε * I)‖ ≤ W + M ∧
        |(f (x + ε * I)).re| ≤ |C₁| + |C₂| * |Real.log ε| ∧
          |(f (x + ε * I)).im| ≤ N * Real.pi := by
    intro ε hε x hx
    have hz := hseg ε hε x hx
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
    have hε3 : ε ≤ 3 / 10 * d := hε.2.le.trans (min_le_left _ _)
    have hMx := hM x ε hε.1.le hε3 hε1
    refine ⟨?_, ?_, ?_, hp.abs_im_traceLog_le hz⟩
    · calc |(aaExt w d (x + ε * I)).im| = |(aaExt w d (x + ε * I) - w x).im| := by simp
        _ ≤ ‖aaExt w d (x + ε * I) - w x‖ := abs_im_le_norm _
        _ ≤ M * ε := hMx
    · have h1 := norm_sub_norm_le (aaExt w d (x + ε * I)) (w x)
      have h2 : ‖((w x : ℝ) : ℂ)‖ ≤ W := by rw [norm_real, Real.norm_eq_abs]; exact hW x
      have h3 : M * ε ≤ M := mul_le_of_le_one_right hM0 hε1
      linarith
    · have h := hC _ hz
      have him : ((x : ℂ) + ε * I).im = ε := by simp
      rw [him] at h
      have : C₂ * |Real.log ε| ≤ |C₂| * |Real.log ε| :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      linarith [le_abs_self C₁]
  have hGc : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ContinuousOn (fun x : ℝ => aaExt w d (x + ε * I) * f (x + ε * I)) (Icc (-a) a) := by
    intro ε hε
    have hγ : Continuous (fun x : ℝ => (x : ℂ) + ε * I) := by fun_prop
    exact ((contDiff_aaExt hw).continuous.comp hγ).continuousOn.mul
      (hp.continuousOn_traceLog.comp hγ.continuousOn (hseg ε hε))
  have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ x in -a..a, (aaExt w d (x + ε * I) * f (x + ε * I)).im =
        (∫ x in -a..a, aaExt w d (x + ε * I) * f (x + ε * I)).im := by
    filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
    have hint := (hGc ε hε).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint
    simpa using this
  have htarget : Real.pi * ∫ x : ℝ, w x * ((posIdx (markDiag zm x + H x) : ℝ) -
      posIdx (markDiag zm x)) = ∫ x in -a..a, w x * (Real.pi * ((posIdx (markDiag zm x + H x) : ℝ) -
      posIdx (markDiag zm x))) := by
    have h0 : ∀ x ∉ Ioc (-a) a, w x * ((posIdx (markDiag zm x + H x) : ℝ) -
        posIdx (markDiag zm x)) = 0 := by
      intro x hx
      have hx' : x ∉ Icc (-(11 / 20 * d)) (11 / 20 * d) := fun h =>
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Function.notMem_support.1 (fun h => hx' (hws h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [htarget]
  refine Tendsto.congr' hcongr ?_
  set B : ℝ := (W + M) * (N * Real.pi) + M * (|C₁| + |C₂|) with hB
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
    refine ContinuousOn.aestronglyMeasurable ((continuous_im.comp_continuousOn (hGc ε hε)).mono ?_)
      measurableSet_uIoc
    rw [uIoc_of_le (by linarith)]
    exact Ioc_subset_Icc_self
  · filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hbnds ε hε x (Ioc_subset_Icc_self hx)
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
    have hlog : ε * |Real.log ε| ≤ 1 := by
      have := Real.abs_log_mul_self_lt ε hε.1 hε1
      rw [abs_mul, abs_of_pos hε.1] at this
      linarith
    have hre := abs_re_le_norm (aaExt w d (x + ε * I))
    rw [Real.norm_eq_abs, mul_im]
    calc |(aaExt w d (x + ε * I)).re * (f (x + ε * I)).im +
          (aaExt w d (x + ε * I)).im * (f (x + ε * I)).re|
        ≤ |(aaExt w d (x + ε * I)).re| * |(f (x + ε * I)).im| +
          |(aaExt w d (x + ε * I)).im| * |(f (x + ε * I)).re| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (W + M) * (N * Real.pi) + (M * ε) * (|C₁| + |C₂| * |Real.log ε|) :=
          add_le_add (mul_le_mul (hre.trans h2) h4 (abs_nonneg _) (by linarith))
            (mul_le_mul h1 h3 (abs_nonneg _) (mul_nonneg hM0 hε.1.le))
      _ = (W + M) * (N * Real.pi) + M * (|C₁| * ε + |C₂| * (ε * |Real.log ε|)) := by ring
      _ ≤ (W + M) * (N * Real.pi) + M * (|C₁| + |C₂|) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hε1)
              (mul_le_of_le_one_right (abs_nonneg _) hlog)) hM0) _
  · set E : Set ℝ := (P : Set ℝ) ∪ Set.range zm ∪
      {x | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0} ∪ {a} with hE
    have hEc : E.Countable :=
      ((P.countable_toSet.union (Set.countable_range zm)).union hp.countable_det_eq_zero).union
        (Set.countable_singleton a)
    filter_upwards [hEc.ae_notMem volume] with x hxE hx
    rw [uIoc_of_le (by linarith)] at hx
    have hxa : |x| < a := by
      refine abs_lt.2 ⟨hx.1, lt_of_le_of_ne hx.2 fun h => hxE (Or.inr h)⟩
    have hxP : x ∉ P := fun h => hxE (Or.inl (Or.inl (Or.inl h)))
    have hxm : ∀ i, zm i ≠ x := fun i h => hxE (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
    have hdet : (markDiag zm x + H x).det ≠ 0 := fun h => hxE (Or.inl (Or.inr ⟨hxa, hxP, h⟩))
    have hlimf := hp.tendsto_im_traceLog hxa hxP hxm hdet
    have hlimw : Tendsto (fun ε : ℝ => aaExt w d (x + ε * I)) (𝓝[>] 0) (𝓝 (w x : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hMε : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => M * ε) (𝓝 0) (𝓝 (M * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hMε
      filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
      exact hM x ε hε.1.le (hε.2.le.trans (min_le_left _ _)) (hε.2.le.trans (min_le_right _ _))
    have hxlog : Tendsto (fun ε : ℝ => ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_mul_log.tendsto 0
      have h2 := h1.abs.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [abs_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < ε from hε)]
    have hlim0 : Tendsto (fun ε : ℝ => (aaExt w d (x + ε * I)).im * (f (x + ε * I)).re)
        (𝓝[>] 0) (𝓝 0) := by
      have hg : Tendsto (fun ε : ℝ => M * |C₁| * ε + M * |C₂| * (ε * |Real.log ε|))
          (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (h1.const_mul (M * |C₁|)).add (hxlog.const_mul (M * |C₂|))
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
      obtain ⟨h1, -, h3, -⟩ := hbnds ε hε x (Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_mul]
      calc |(aaExt w d (x + ε * I)).im| * |(f (x + ε * I)).re|
          ≤ (M * ε) * (|C₁| + |C₂| * |Real.log ε|) :=
            mul_le_mul h1 h3 (abs_nonneg _) (mul_nonneg hM0 hε.1.le)
        _ = M * |C₁| * ε + M * |C₂| * (ε * |Real.log ε|) := by ring
    have hfin := (((continuous_re.tendsto _).comp hlimw).mul hlimf).add hlim0
    rw [ofReal_re, add_zero] at hfin
    refine hfin.congr' (Eventually.of_forall fun ε => ?_)
    simp only [Function.comp_apply, mul_im]
    rfl

end IndexHyp

end LTSmallExp.Comparison
