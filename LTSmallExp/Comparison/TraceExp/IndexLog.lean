import LTSmallExp.Comparison.TraceExp.IndexMatrix

/-!
# Section 10, the index identity: the canonical logarithm of the determinant

(paper, lines 1803–1806.) The change of the trace logarithm
`traceLog A B = ∫₀¹ tr((A + tB)⁻¹B) dt` exponentiates to `det(A + B)/det A` (Jacobi's formula
`(d/dt) det(A + tB) = det(A + tB) tr((A + tB)⁻¹B)` and uniqueness for `t ↦ det(A + tB) e^{−∫₀ᵗ}`).
Its imaginary part is at most `Nπ` in absolute value: `p(t) = det(A + tB)` is a polynomial of
degree at most `N` with no zero on `[0, 1]`, `tr((A + tB)⁻¹B) = p′/p = Σ_r 1/(t − r)` over its
roots, and each `|Im ∫₀¹ dt/(t − r)| < π`.

On `{Im M ≤ 0, det M ≠ 0}` put `Λ(M) = N log(−i) + ∫₀¹ tr(M_s⁻¹(M + i)) ds`, `M_s = −i + s(M + i)`
(`canonLog`); all `M_s` are invertible since `Im M_s ≤ −(1 − s)`. Then
* `exp Λ(M) = det M`, and `Λ` is continuous on `{Im M ≤ 0, det M ≠ 0}`;
* for `M` Hermitian invertible, diagonalizing, `Im Λ(M) = −π n_−(M)` (the continuous branch of
  `log` along the segment from `−i` to `λ` ends at `log|λ| − iπ·1[λ < 0]`);
* if `Im(D + tH) ≤ −c < 0` for `t ∈ [0, 1]`, then `traceLog D H = Λ(D + H) − Λ(D)`: both sides
  exponentiate to `det(D + H)/det D`, and replacing `H` by `τH`, `τ ∈ [0, 1]`, their difference is
  a continuous function with values in `2πiℤ`, zero at `τ = 0`.
-/

open Matrix Complex Set Filter Topology MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- `(d/dt) det(1 + tC) = tr C` at `t = 0`. -/
theorem hasDerivAt_det_one_add_smul (C : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • C).det) C.trace 0 := by
  have h := Polynomial.hasDerivAt
    (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • C.map Polynomial.C)) 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  convert h using 1
  funext t
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Jacobi's formula along a line: `(d/dt) det(A + tB) = det(A + tB) tr((A + tB)⁻¹B)` at
invertible points. -/
theorem hasDerivAt_det_add_smul (A B : Matrix (Fin N) (Fin N) ℂ) {t₀ : ℝ}
    (h : (A + (t₀ : ℂ) • B).det ≠ 0) :
    HasDerivAt (fun t : ℝ => (A + (t : ℂ) • B).det)
      ((A + (t₀ : ℂ) • B).det * ((A + (t₀ : ℂ) • B)⁻¹ * B).trace) t₀ := by
  set M₀ := A + (t₀ : ℂ) • B with hM₀
  have hfac : ∀ u : ℂ, A + u • B = M₀ * (1 + (u - t₀) • (M₀⁻¹ * B)) := by
    intro u
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul, hM₀, sub_smul]
    abel
  have h0 : HasDerivAt (fun t : ℂ => (1 + t • (M₀⁻¹ * B)).det) (M₀⁻¹ * B).trace
      ((t₀ : ℂ) - t₀) := by
    rw [sub_self]
    exact hasDerivAt_det_one_add_smul _
  have h1 := ((h0.comp_sub_const _ _).const_mul M₀.det).comp_ofReal (z := t₀)
  convert h1 using 1
  funext t
  rw [hfac, det_mul]

/-- Continuity of a parametric integral over `[0, 1]` whose integrand is jointly continuous on
`S × [0, 1]`. -/
theorem continuousOn_intervalIntegral_of_continuousOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} {φ : X → ℝ → E}
    (h : ContinuousOn (Function.uncurry φ) (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, φ x t) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  set ψ : S → ℝ → E := fun x t => φ x (projIcc (0 : ℝ) 1 zero_le_one t)
  have hψ : Continuous (Function.uncurry ψ) := by
    have e : Function.uncurry ψ = Function.uncurry φ ∘
        fun p : S × ℝ => ((p.1 : X), (projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)) := rfl
    rw [e]
    refine h.comp_continuous ?_ fun p => ⟨p.1.2, (projIcc (0 : ℝ) 1 zero_le_one p.2).2⟩
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have e : S.domRestrict (fun x => ∫ t in (0 : ℝ)..1, φ x t) =
      fun x => ∫ t in (0 : ℝ)..1, ψ x t := by
    funext x
    show ∫ t in (0 : ℝ)..1, φ x t = ∫ t in (0 : ℝ)..1, ψ x t
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [ψ, projIcc_of_mem zero_le_one ht]
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hψ 0 1

/-- The trace logarithm depends continuously on its arguments where the segment stays
invertible. -/
theorem continuousOn_traceLog {X : Type*} [TopologicalSpace X] {S : Set X}
    {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hdet : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, (A x + (t : ℂ) • B x).det ≠ 0) :
    ContinuousOn (fun x => traceLog (A x) (B x)) S := by
  unfold traceLog
  refine continuousOn_intervalIntegral_of_continuousOn
    (φ := fun x t => ((A x + (t : ℂ) • B x)⁻¹ * B x).trace) ?_
  have hB' : ContinuousOn (fun p : X × ℝ => B p.1) (S ×ˢ Icc 0 1) :=
    hB.comp continuousOn_fst fun p hp => hp.1
  have hA' : ContinuousOn (fun p : X × ℝ => A p.1) (S ×ˢ Icc 0 1) :=
    hA.comp continuousOn_fst fun p hp => hp.1
  have hM : ContinuousOn (fun p : X × ℝ => A p.1 + (p.2 : ℂ) • B p.1) (S ×ˢ Icc 0 1) :=
    hA'.add ((continuous_ofReal.comp continuous_snd).continuousOn.smul hB')
  have hinv : ContinuousOn (fun p : X × ℝ => (A p.1 + (p.2 : ℂ) • B p.1)⁻¹) (S ×ˢ Icc 0 1) := by
    intro p hp
    refine ContinuousAt.comp_continuousWithinAt (g := Inv.inv) ?_ (hM p hp)
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hdet p.1 hp.1 p.2 hp.2)
  exact (continuous_id.matrix_trace).comp_continuousOn (hinv.mul hB')

/-- The integrand of `traceLog A B` is continuous on `[0, 1]` when the segment stays
invertible. -/
theorem continuousOn_trace_inv_mul_Icc {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (A + (t : ℂ) • B).det ≠ 0) :
    ContinuousOn (fun t : ℝ => ((A + (t : ℂ) • B)⁻¹ * B).trace) (Icc 0 1) := by
  have hM : Continuous (fun t : ℝ => A + (t : ℂ) • B) := by fun_prop
  have hinv : ContinuousOn (fun t : ℝ => (A + (t : ℂ) • B)⁻¹) (Icc 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := Inv.inv) ?_ hM.continuousAt)
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (h t ht)
  exact (continuous_id.matrix_trace).comp_continuousOn (hinv.mul continuousOn_const)

/-- `det(A + B) = det A · exp(∫₀¹ tr((A + tB)⁻¹B) dt)` when the segment stays invertible. -/
theorem det_add_eq_det_mul_exp_traceLog {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (A + (t : ℂ) • B).det ≠ 0) :
    (A + B).det = A.det * exp (traceLog A B) := by
  set g' : ℝ → ℂ := fun t =>
    ((A + ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) • B)⁻¹ * B).trace with hg'
  have hg'c : Continuous g' :=
    (continuousOn_trace_inv_mul_Icc h).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hgg' : ∀ t ∈ Icc (0 : ℝ) 1, g' t = ((A + (t : ℂ) • B)⁻¹ * B).trace := fun t ht => by
    simp [hg', projIcc_of_mem zero_le_one ht]
  set G : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, g' t with hG
  set Φ : ℝ → ℂ := fun t => (A + (t : ℂ) • B).det * exp (-G t) with hΦ
  have hΦd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
    intro t ht
    have h1 := hasDerivAt_det_add_smul A B (h t ht)
    have h2 := ((hg'c.integral_hasStrictDerivAt 0 t).hasDerivAt.neg).cexp
    convert h1.mul h2 using 1
    rw [hgg' t ht]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := Φ) (a := 0) (b := 1)
    (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hΦd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hG1 : G 1 = traceLog A B := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hgg' t ht
  have hΦ1 : Φ 1 = (A + B).det * exp (-traceLog A B) := by
    simp only [hΦ, ofReal_one, one_smul, hG1]
  have hΦ0 : Φ 0 = A.det := by
    simp [hΦ, hG]
  rw [hΦ1, hΦ0] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A continuous function on `[0, 1]` with values in `2πiℤ` vanishing at `0` vanishes at `1`. -/
theorem eq_zero_of_exp_eq_one {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, exp (g τ) = 1) (h0 : g 0 = 0) : g 1 = 0 := by
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ n : ℤ,
      (g τ).im = n * (2 * Real.pi) ∧ g τ = n * (2 * Real.pi * I) := by
    intro τ hτ
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (he τ hτ)
    exact ⟨n, by rw [hn]; simp, hn⟩
  have hπ := Real.pi_pos
  have hno : ∀ τ ∈ Icc (0 : ℝ) 1, (g τ).im ≠ Real.pi ∧ (g τ).im ≠ -Real.pi := by
    intro τ hτ
    obtain ⟨n, hn, -⟩ := hint τ hτ
    constructor <;> intro h <;> rw [hn] at h
    · have h2 : ((2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h3
        omega
      · linarith
    · have h2 : ((2 * n + 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h3
        omega
      · linarith
  have him : ContinuousOn (fun τ => (g τ).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn hc
  obtain ⟨n, hn, hn'⟩ := hint 1 ⟨zero_le_one, le_rfl⟩
  have hg0 : (g 0).im = 0 := by simp [h0]
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hn1 : (n : ℝ) ≤ -1 := by
      have : n ≤ -1 := by omega
      exact_mod_cast this
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' zero_le_one him
      (show -Real.pi ∈ Icc (g 1).im (g 0).im from ⟨by rw [hn]; nlinarith, by rw [hg0]; linarith⟩)
    exact (hno τ hτ).2 hτe
  · rw [hn', hzero]
    simp
  · exfalso
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc zero_le_one him
      (show Real.pi ∈ Icc (g 0).im (g 1).im from ⟨by rw [hg0]; linarith, by rw [hn]; nlinarith⟩)
    exact (hno τ hτ).1 hτe

theorem intervalIntegrable_inv_sub {r : ℂ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ≠ r) :
    IntervalIntegrable (fun t : ℝ => ((t : ℂ) - r)⁻¹) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (ContinuousOn.inv₀ (by fun_prop) fun t ht => sub_ne_zero.2 (hr t ht))

/-- `|Im ∫₀¹ dt/(t − r)| ≤ π` for `r ∉ [0, 1]`: the integral of `Im 1/(t − r) = b/((t − a)² + b²)`,
`r = a + ib`, is a difference of two values of `arctan((t − a)/b)`. -/
theorem abs_im_integral_inv_sub_le {r : ℂ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ≠ r) :
    |(∫ t in (0 : ℝ)..1, ((t : ℂ) - r)⁻¹).im| ≤ Real.pi := by
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
    (intervalIntegrable_inv_sub hr)
  simp only [Complex.imCLM_apply] at hcomm
  have him : (∫ t in (0 : ℝ)..1, ((t : ℂ) - r)⁻¹).im =
      ∫ t in (0 : ℝ)..1, r.im / ((t - r.re) ^ 2 + r.im ^ 2) := by
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.inv_im, Complex.normSq_apply, sub_im, ofReal_im, sub_re, ofReal_re]
    ring
  rw [him]
  rcases eq_or_ne r.im 0 with h0 | h0
  · simp [h0, Real.pi_pos.le]
  · have hpos : ∀ t : ℝ, 0 < (t - r.re) ^ 2 + r.im ^ 2 := fun t => by positivity
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.arctan ((t - r.re) / r.im))
        (r.im / ((t - r.re) ^ 2 + r.im ^ 2)) t := by
      intro t _
      have := ((hasDerivAt_id' t |>.sub_const r.re).div_const r.im).arctan
      convert this using 1
      have := hpos t
      field_simp
      ring
    have hint : IntervalIntegrable (fun t : ℝ => r.im / ((t - r.re) ^ 2 + r.im ^ 2)) volume 0 1 :=
      (continuous_const.div (by fun_prop) fun t => (hpos t).ne').intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, abs_le]
    have := Real.arctan_lt_pi_div_two ((1 - r.re) / r.im)
    have := Real.neg_pi_div_two_lt_arctan ((1 - r.re) / r.im)
    have := Real.arctan_lt_pi_div_two ((0 - r.re) / r.im)
    have := Real.neg_pi_div_two_lt_arctan ((0 - r.re) / r.im)
    constructor <;> linarith

/-- Logarithmic derivative of `t ↦ Π_r (t − r)`. -/
theorem hasDerivAt_multiset_prod_sub (s : Multiset ℂ) {t : ℝ} (ht : ∀ r ∈ s, (t : ℂ) ≠ r) :
    HasDerivAt (fun u : ℝ => (s.map fun r => (u : ℂ) - r).prod)
      ((s.map fun r => (t : ℂ) - r).prod * (s.map fun r => ((t : ℂ) - r)⁻¹).sum) t := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | cons a s ih =>
    have ha : (t : ℂ) - a ≠ 0 := sub_ne_zero.2 (ht a (Multiset.mem_cons_self a s))
    have ih' := ih fun r hr => ht r (Multiset.mem_cons_of_mem hr)
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) - a) 1 t :=
      ((hasDerivAt_id (t : ℂ)).comp_ofReal).sub_const a
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    convert h1.mul ih' using 1
    field_simp

theorem abs_im_integral_multiset_sum_le (s : Multiset ℂ)
    (hs : ∀ r ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ≠ r) :
    IntervalIntegrable (fun t : ℝ => (s.map fun r => ((t : ℂ) - r)⁻¹).sum) volume 0 1 ∧
      |(∫ t in (0 : ℝ)..1, (s.map fun r => ((t : ℂ) - r)⁻¹).sum).im| ≤
        Multiset.card s * Real.pi := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨hi, hb⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha := intervalIntegrable_inv_sub (hs a (Multiset.mem_cons_self a s))
    have hb' := abs_im_integral_inv_sub_le (hs a (Multiset.mem_cons_self a s))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    refine ⟨ha.add hi, ?_⟩
    rw [intervalIntegral.integral_add ha hi, add_im]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

/-- `|Im ∫₀¹ tr((A + tB)⁻¹B) dt| ≤ Nπ` when the segment stays invertible. -/
theorem abs_im_traceLog_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (A + (t : ℂ) • B).det ≠ 0) :
    |(traceLog A B).im| ≤ N * Real.pi := by
  set P : Polynomial ℂ := ((Polynomial.X : Polynomial ℂ) • B.map Polynomial.C +
    A.map Polynomial.C : Matrix (Fin N) (Fin N) (Polynomial ℂ)).det with hP
  have hPeval : ∀ z : ℂ, P.eval z = (A + z • B).det := by
    intro z
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [add_comm]
    ring
  have hdeg : Multiset.card P.roots ≤ N :=
    (Polynomial.card_roots' P).trans ((Polynomial.natDegree_det_X_add_C_le B A).trans (by simp))
  have hfac : ∀ z : ℂ, P.eval z = P.leadingCoeff * (P.roots.map fun r => z - r).prod := by
    intro z
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hroots : ∀ r ∈ P.roots, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ≠ r := by
    intro r hr t ht htr
    have := (Polynomial.mem_roots'.1 hr).2
    rw [Polynomial.IsRoot, hPeval, ← htr] at this
    exact h t ht this
  have hsum : ∀ t ∈ Icc (0 : ℝ) 1, ((A + (t : ℂ) • B)⁻¹ * B).trace =
      (P.roots.map fun r => ((t : ℂ) - r)⁻¹).sum := by
    intro t ht
    have h1 := hasDerivAt_det_add_smul A B (h t ht)
    have h2 := (hasDerivAt_multiset_prod_sub P.roots fun r hr => hroots r hr t ht).const_mul
      P.leadingCoeff
    have e : (fun u : ℝ => (A + (u : ℂ) • B).det) =
        fun u : ℝ => P.leadingCoeff * (P.roots.map fun r => (u : ℂ) - r).prod := by
      funext u
      rw [← hPeval, hfac]
    rw [e] at h1
    have h3 := h1.unique h2
    rw [← mul_assoc, ← hfac, hPeval] at h3
    exact mul_left_cancel₀ (h t ht) h3
  have htl : traceLog A B = ∫ t in (0 : ℝ)..1, (P.roots.map fun r => ((t : ℂ) - r)⁻¹).sum := by
    unfold traceLog
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hsum t ht
  rw [htl]
  refine (abs_im_integral_multiset_sum_le P.roots hroots).2.trans ?_
  have : (Multiset.card P.roots : ℝ) ≤ N := by exact_mod_cast hdeg
  nlinarith [Real.pi_pos]

/-- The canonical logarithm of the determinant on `{Im M ≤ 0, det M ≠ 0}`:
`Λ(M) = N log(−i) + ∫₀¹ tr(M_s⁻¹(M + i)) ds` along `M_s = −i + s(M + i)`. -/
def canonLog (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (N : ℂ) * Complex.log (-I) + traceLog (-I • (1 : Matrix (Fin N) (Fin N) ℂ)) (M + I • 1)

theorem neg_I_smul_one_add (M : Matrix (Fin N) (Fin N) ℂ) :
    -I • (1 : Matrix (Fin N) (Fin N) ℂ) + (M + I • 1) = M := by
  rw [neg_smul]
  abel

/-- The segment `M_s = −i + s(M + i)` stays invertible. -/
theorem det_canonSeg_ne_zero {M : Matrix (Fin N) (Fin N) ℂ} (h0 : ImLe 0 M) (hdet : M.det ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (-I • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • (M + I • 1)).det ≠ 0 := by
  rcases hs.2.lt_or_eq with hs1 | hs1
  · have hM : ImLe 0 (-I • (1 : Matrix (Fin N) (Fin N) ℂ) + (M + I • 1)) := by
      rwa [neg_I_smul_one_add]
    exact (imLe_neg_I_smul_one.add_smul hM hs).det_ne_zero (by linarith)
  · rw [hs1, ofReal_one, one_smul, neg_I_smul_one_add]
    exact hdet

/-- `exp Λ(M) = det M`. -/
theorem exp_canonLog {M : Matrix (Fin N) (Fin N) ℂ} (h0 : ImLe 0 M) (hdet : M.det ≠ 0) :
    exp (canonLog M) = M.det := by
  have h := det_add_eq_det_mul_exp_traceLog (A := -I • (1 : Matrix (Fin N) (Fin N) ℂ))
    (B := M + I • 1) fun s hs => det_canonSeg_ne_zero h0 hdet hs
  rw [neg_I_smul_one_add, det_smul, det_one, mul_one, Fintype.card_fin] at h
  rw [canonLog, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log (neg_ne_zero.2 I_ne_zero),
    h]

/-- `Λ` is continuous on `{Im M ≤ 0, det M ≠ 0}`. -/
theorem continuousOn_canonLog :
    ContinuousOn (canonLog (N := N)) {M | ImLe 0 M ∧ M.det ≠ 0} := by
  have := continuousOn_traceLog (S := {M : Matrix (Fin N) (Fin N) ℂ | ImLe 0 M ∧ M.det ≠ 0})
    (A := fun _ => -I • (1 : Matrix (Fin N) (Fin N) ℂ)) (B := fun M => M + I • 1)
    continuousOn_const (continuousOn_id.add continuousOn_const)
    fun M hM s hs => det_canonSeg_ne_zero hM.1 hM.2 hs
  exact continuousOn_const.add this

theorem canonSeg_scalar_ne_zero {l : ℝ} (hl : l ≠ 0) (s : ℝ) :
    -I + (s : ℂ) * ((l : ℂ) + I) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [add_re, neg_re, I_re, mul_re, ofReal_re, ofReal_im, add_im, neg_im, I_im, mul_im,
    zero_re, zero_im] at h1 h2
  have hs : s = 1 := by linarith
  rw [hs] at h1
  apply hl
  linarith

/-- The scalar case of the Hermitian computation: along `s ↦ −i + s(λ + i)` from `−i` to `λ ≠ 0`,
`Im ∫₀¹ (λ + i)/(−i + s(λ + i)) ds = ±π/2` according to the sign of `λ`. -/
theorem im_integral_canonSeg_scalar {l : ℝ} (hl : l ≠ 0) :
    (∫ s in (0 : ℝ)..1, (-I + (s : ℂ) * ((l : ℂ) + I))⁻¹ * ((l : ℂ) + I)).im =
      if 0 < l then Real.pi / 2 else -(Real.pi / 2) := by
  set p : ℝ → ℂ := fun s => -I + (s : ℂ) * ((l : ℂ) + I) with hp_def
  show (∫ s in (0 : ℝ)..1, (p s)⁻¹ * ((l : ℂ) + I)).im = _
  have hp : ∀ s : ℝ, HasDerivAt p ((l : ℂ) + I) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 s := (hasDerivAt_id (s : ℂ)).comp_ofReal
    have := (h1.mul_const ((l : ℂ) + I)).const_add (-I)
    rw [one_mul] at this
    exact this
  have hre : ∀ s : ℝ, (p s).re = s * l := by
    intro s
    simp only [hp_def, add_re, neg_re, I_re, mul_re, ofReal_re, ofReal_im, add_im, I_im]
    ring
  have him : ∀ s : ℝ, (p s).im = s - 1 := by
    intro s
    simp only [hp_def, add_im, neg_im, I_im, mul_im, ofReal_re, ofReal_im, add_re, I_re]
    ring
  have hint : IntervalIntegrable (fun s : ℝ => (p s)⁻¹ * ((l : ℂ) + I)) volume 0 1 :=
    ((Continuous.inv₀ (by fun_prop) (canonSeg_scalar_ne_zero hl)).mul
      continuous_const).intervalIntegrable 0 1
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have hslit : ∀ s ∈ uIcc (0 : ℝ) 1, -p s ∈ slitPlane := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_slitPlane_iff, neg_re, neg_im, hre, him]
      rcases hs.2.lt_or_eq with h | h
      · right
        linarith
      · left
        rw [h]
        linarith
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => Complex.log (-p s))
        ((p s)⁻¹ * ((l : ℂ) + I)) s := by
      intro s hs
      have := ((hp s).neg).clog_real (hslit s hs)
      convert this using 1
      rw [Pi.neg_apply, neg_div_neg_eq, div_eq_inv_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ite_eq_right (not_lt.2 hneg.le)]
    have e1 : -p 1 = ((-l : ℝ) : ℂ) := by
      simp only [hp_def, ofReal_one, one_mul, ofReal_neg]
      ring
    have e0 : -p 0 = I := by
      simp only [hp_def, ofReal_zero, zero_mul, add_zero, neg_neg]
    rw [e1, e0, sub_im, log_im, log_im, arg_ofReal_of_nonneg (by linarith), arg_I]
    ring
  · have hslit : ∀ s ∈ uIcc (0 : ℝ) 1, p s ∈ slitPlane := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_slitPlane_iff, hre, him]
      rcases hs.2.lt_or_eq with h | h
      · right
        linarith
      · left
        rw [h]
        linarith
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => Complex.log (p s))
        ((p s)⁻¹ * ((l : ℂ) + I)) s := by
      intro s hs
      have := (hp s).clog_real (hslit s hs)
      convert this using 1
      rw [div_eq_inv_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ite_eq_left hpos]
    have e1 : p 1 = ((l : ℝ) : ℂ) := by
      simp only [hp_def, ofReal_one, one_mul]
      ring
    have e0 : p 0 = -I := by
      simp only [hp_def, ofReal_zero, zero_mul, add_zero]
    rw [e1, e0, sub_im, log_im, log_im, arg_ofReal_of_nonneg hpos.le, arg_neg_I]
    ring

theorem trace_conj_unitary {U : Matrix (Fin N) (Fin N) ℂ} (hU : star U * U = 1)
    (Y : Matrix (Fin N) (Fin N) ℂ) : (U * Y * star U).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- For `M` Hermitian invertible, `Im Λ(M) = −π n_−(M)`. -/
theorem im_canonLog_of_isHermitian {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (hdet : M.det ≠ 0) : (canonLog M).im = -Real.pi * negIdx M := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  set lam := hM.eigenvalues
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have hMd : M = U * diagonal (fun k => (lam k : ℂ)) * star U := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hl0 : ∀ k, lam k ≠ 0 := eigenvalues_ne_zero hM hdet
  have e1 : M + I • (1 : Matrix (Fin N) (Fin N) ℂ) =
      U * diagonal (fun k => (lam k : ℂ) + I) * star U := by
    have : diagonal (fun k => (lam k : ℂ) + I) =
        diagonal (fun k => (lam k : ℂ)) + I • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_add]
    rw [this, Matrix.mul_add, Matrix.add_mul, ← hMd, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU2]
  have htr : ∀ s : ℝ, ((-I • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • (M + I • 1))⁻¹ *
      (M + I • 1)).trace = ∑ k, (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹ * ((lam k : ℂ) + I) := by
    intro s
    have e2 : -I • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • (M + I • 1) =
        U * diagonal (fun k => -I + (s : ℂ) * ((lam k : ℂ) + I)) * star U := by
      have : diagonal (fun k => -I + (s : ℂ) * ((lam k : ℂ) + I)) =
          -I • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • diagonal (fun k => (lam k : ℂ) + I) := by
        ext i j
        by_cases h : i = j
        · subst h
          simp
          ring
        · simp [h]
      rw [this, e1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU2]
    have hDinv : (diagonal (fun k => -I + (s : ℂ) * ((lam k : ℂ) + I)))⁻¹ =
        diagonal (fun k => (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹) := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      exact inv_mul_cancel₀ (canonSeg_scalar_ne_zero (hl0 k) s)
    rw [e2, e1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU2, inv_eq_left_inv hU1,
      hDinv]
    have : U * (diagonal (fun k => (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹) * star U) *
        (U * diagonal (fun k => (lam k : ℂ) + I) * star U) =
        U * (diagonal (fun k => (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹) *
          diagonal (fun k => (lam k : ℂ) + I)) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
    rw [this, trace_conj_unitary hU1, diagonal_mul_diagonal, trace_diagonal]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun s : ℝ => (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹ * ((lam k : ℂ) + I)) volume 0 1 :=
    fun k _ => ((Continuous.inv₀ (by fun_prop) (canonSeg_scalar_ne_zero (hl0 k))).mul
      continuous_const).intervalIntegrable 0 1
  have hTL : traceLog (-I • (1 : Matrix (Fin N) (Fin N) ℂ)) (M + I • 1) =
      ∑ k, ∫ s in (0 : ℝ)..1, (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹ * ((lam k : ℂ) + I) := by
    unfold traceLog
    simp_rw [htr]
    exact intervalIntegral.integral_finsetSum hint
  have hsum : ∑ k, (∫ s in (0 : ℝ)..1,
      (-I + (s : ℂ) * ((lam k : ℂ) + I))⁻¹ * ((lam k : ℂ) + I)).im =
      posIdx M * (Real.pi / 2) - negIdx M * (Real.pi / 2) := by
    rw [Finset.sum_congr rfl fun k _ => im_integral_canonSeg_scalar (hl0 k), Finset.sum_ite,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have e3 : (Finset.univ.filter fun k => 0 < lam k).card = posIdx M := by
      rw [posIdx, dite_eq_left hM]
    have e4 : (Finset.univ.filter fun k => ¬0 < lam k).card = negIdx M := by
      rw [negIdx, dite_eq_left hM]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hl0 k), fun h => h.le⟩
    rw [e3, e4]
    ring
  rw [canonLog, add_im, hTL, im_sum, hsum]
  have hN : (N : ℝ) = posIdx M + negIdx M := by exact_mod_cast (posIdx_add_negIdx hM hdet).symm
  simp only [mul_im, natCast_re, natCast_im, log_im, arg_neg_I, zero_mul, add_zero]
  rw [hN]
  ring

/-- If `Im(D + tH) ≤ −c < 0` for `t ∈ [0, 1]`, then `∫₀¹ tr((D + tH)⁻¹H) dt = Λ(D + H) − Λ(D)`. -/
theorem traceLog_eq_canonLog_sub {D H : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ImLe c (D + (t : ℂ) • H)) :
    traceLog D H = canonLog (D + H) - canonLog D := by
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, (D + (t : ℂ) • H).det ≠ 0 :=
    fun t ht => (h t ht).det_ne_zero hc
  have hD : ImLe c D := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (D + (t : ℂ) • ((τ : ℂ) • H)).det ≠ 0 := by
    intro τ hτ t ht
    rw [smul_smul, ← ofReal_mul]
    exact hdet _ ⟨mul_nonneg ht.1 hτ.1, by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
  have hS : ∀ τ ∈ Icc (0 : ℝ) 1,
      D + (τ : ℂ) • H ∈ {M : Matrix (Fin N) (Fin N) ℂ | ImLe 0 M ∧ M.det ≠ 0} :=
    fun τ hτ => ⟨(h τ hτ).mono hc.le, hdet τ hτ⟩
  set g : ℝ → ℂ := fun τ => traceLog D ((τ : ℂ) • H) - canonLog (D + (τ : ℂ) • H) + canonLog D
    with hg
  have hgc : ContinuousOn g (Icc 0 1) := by
    have h1 := continuousOn_traceLog (S := Icc (0 : ℝ) 1) (A := fun _ => D)
      (B := fun τ : ℝ => (τ : ℂ) • H) continuousOn_const (by fun_prop) hseg
    have h2 : ContinuousOn (fun τ : ℝ => canonLog (D + (τ : ℂ) • H)) (Icc 0 1) :=
      continuousOn_canonLog.comp (by fun_prop) hS
    exact (h1.sub h2).add continuousOn_const
  have hge : ∀ τ ∈ Icc (0 : ℝ) 1, exp (g τ) = 1 := by
    intro τ hτ
    have h1 := det_add_eq_det_mul_exp_traceLog (hseg τ hτ)
    have h2 := exp_canonLog (hS τ hτ).1 (hS τ hτ).2
    have h3 := exp_canonLog (hD.mono hc.le) (hD.det_ne_zero hc)
    have hD0 := hD.det_ne_zero hc
    simp only [hg]
    rw [Complex.exp_add, Complex.exp_sub, h2, h3, h1]
    have := Complex.exp_ne_zero (traceLog D ((τ : ℂ) • H))
    field_simp
  have hg0 : g 0 = 0 := by
    simp [hg, traceLog]
  have h1 := eq_zero_of_exp_eq_one hgc hge hg0
  simp only [hg, ofReal_one, one_smul] at h1
  linear_combination h1

end LTSmallExp.Comparison
