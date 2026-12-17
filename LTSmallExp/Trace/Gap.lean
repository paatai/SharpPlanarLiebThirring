import LTSmallExp.Trace.MatrixFacts
import LTFixedRank.Bessel.Norms

/-!
# Lemma `trace`: elementary properties of `H`

Paper, Section 4 (lines 466–475 and their uses at lines 570, 706–712). For a configuration
`(x, s)` on a finite index type and `H(z) = traceGap U s x z`:

* `traceGap_nonneg`: `H ≥ 0` (test the variational formula for `tr(M^c)₊` with the coordinate
  projection onto `{b_i > 0}`);
* `traceGap_comp_le`: restriction monotonicity `H_I ≤ H_J` for `I ⊆ J`, in the form of an
  injective reindexing `f : κ → ι` (line 710, "adjoining positive diagonal entries to a test
  projection");
* `eventually_traceGap_eq_zero`: above some `Z`, `H = 0`, `n₊ M(e^z) = 0` and `#{s_i > z} = 0`;
* `traceGap_eq_negTrace`: without clipping at `a`, `H(a) = tr(M(e^a))₋ - Σ_i (a - s_i)₊`
  (line 570, from `tr P₊ - tr P₋ = tr P`);
* `continuous_traceGap`: `H` is continuous.
-/

open Matrix Filter Topology Set

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Yukawa matrix -/

omit [Fintype ι] in
theorem yukawaMatrix_apply_self (ℓ : ι → ℝ) (x : ι → Plane) (t : ℝ) (i : ι) :
    yukawaMatrix ℓ x t i i = ℓ i := by
  simp [yukawaMatrix]

omit [Fintype ι] in
theorem yukawaMatrix_apply_of_ne (ℓ : ι → ℝ) (x : ι → Plane) (t : ℝ) {i j : ι} (h : i ≠ j) :
    yukawaMatrix ℓ x t i j = besselK0 (Real.exp t * ‖x i - x j‖) := by
  simp [yukawaMatrix, h]

omit [Fintype ι] in
theorem yukawaMatrix_apply_comm (ℓ : ι → ℝ) (x : ι → Plane) (t : ℝ) (i j : ι) :
    yukawaMatrix ℓ x t i j = yukawaMatrix ℓ x t j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [yukawaMatrix_apply_of_ne _ _ _ h, yukawaMatrix_apply_of_ne _ _ _ (Ne.symm h),
      norm_sub_rev]

omit [Fintype ι] in
theorem yukawaMatrix_isHermitian (ℓ : ι → ℝ) (x : ι → Plane) (t : ℝ) :
    (yukawaMatrix ℓ x t).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact yukawaMatrix_apply_comm ℓ x t j i

omit [Fintype ι] in
theorem clipMatrix_isHermitian (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) :
    (clipMatrix U s x z).IsHermitian :=
  yukawaMatrix_isHermitian _ _ _

omit [Fintype ι] in
theorem markMatrix_isHermitian (s : ι → ℝ) (x : ι → Plane) (z : ℝ) :
    (markMatrix s x z).IsHermitian :=
  yukawaMatrix_isHermitian _ _ _

theorem continuousOn_besselK0 : ContinuousOn besselK0 (Ioi 0) := fun _ ht =>
  (LTFixedRank.hasDerivAt_besselK0 ht).continuousAt.continuousWithinAt

theorem tendsto_besselK0_atTop : Tendsto besselK0 atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.log (1 + 2 / t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 1 + 2 / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall LTFixedRank.besselK0_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using LTFixedRank.besselK0_le_log ht

omit [Fintype ι] in
/-- Each entry of `yukawaMatrix ℓ x t` is continuous in `t` when the diagonal is. -/
theorem continuous_yukawaMatrix_apply {ℓ : ℝ → ι → ℝ} (hℓ : ∀ i, Continuous fun t => ℓ t i)
    (x : ι → Plane) (i j : ι) : Continuous fun t => yukawaMatrix (ℓ t) x t i j := by
  by_cases h : i = j
  · subst h; simpa only [yukawaMatrix_apply_self] using hℓ i
  · simp only [yukawaMatrix_apply_of_ne _ _ _ h]
    rcases (norm_nonneg (x i - x j)).eq_or_lt with h0 | h0
    · simp only [← h0, mul_zero]; exact continuous_const
    · exact continuousOn_besselK0.comp_continuous (Real.continuous_exp.mul continuous_const)
        fun t => mul_pos (Real.exp_pos t) h0

/-! ### A Gershgorin-type test for negative semidefiniteness -/

/-- If the diagonal is at most `-c` and the off-diagonal entries are at most `ε` in modulus with
`ε · #ι ≤ c`, then the quadratic form is nonpositive. -/
theorem quadForm_nonpos_of_diag {A : Matrix ι ι ℝ} {c ε : ℝ} (hdiag : ∀ i, A i i ≤ -c)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ ε) (hε : 0 ≤ ε) (hc : ε * Fintype.card ι ≤ c)
    (v : ι → ℝ) : v ⬝ᵥ A *ᵥ v ≤ 0 := by
  have key : ∀ i j, v i * (A i j * v j) ≤
      ε * (v i ^ 2 + v j ^ 2) / 2 - if i = j then (c + ε) * v i ^ 2 else 0 := by
    intro i j
    split_ifs with h
    · subst h
      have := hdiag i
      nlinarith [sq_nonneg (v i)]
    · have h1 : v i * (A i j * v j) ≤ |A i j| * |v i * v j| := by
        rw [show v i * (A i j * v j) = A i j * (v i * v j) by ring, ← abs_mul]
        exact le_abs_self _
      have h2 : 2 * |v i * v j| ≤ v i ^ 2 + v j ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
      have h4 : |A i j| * |v i * v j| ≤ ε * |v i * v j| :=
        mul_le_mul_of_nonneg_right (hoff i j h) (abs_nonneg _)
      nlinarith [abs_nonneg (v i * v j)]
  have hS : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc v ⬝ᵥ A *ᵥ v = ∑ i, ∑ j, v i * (A i j * v j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (ε * (v i ^ 2 + v j ^ 2) / 2 - if i = j then (c + ε) * v i ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = (ε * Fintype.card ι - (c + ε)) * ∑ i, v i ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS

/-- Above all marks (by `2U`), once the off-diagonal entries are small, both `M(e^z)` and
`M^c(z)` are negative semidefinite. -/
theorem quadForm_yukawa_nonpos {U : ℝ} (hU : 0 < U) {ℓ : ι → ℝ} (hℓ : ∀ i, ℓ i ≤ -(2 * U))
    {x : ι → Plane} {t : ℝ}
    (hK : ∀ i j, i ≠ j → besselK0 (Real.exp t * ‖x i - x j‖) ≤ 2 * U / (Fintype.card ι + 1))
    (v : ι → ℝ) : v ⬝ᵥ yukawaMatrix ℓ x t *ᵥ v ≤ 0 := by
  have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine quadForm_nonpos_of_diag (c := 2 * U) (ε := 2 * U / (Fintype.card ι + 1))
    (fun i => by rw [yukawaMatrix_apply_self]; exact hℓ i) (fun i j h => ?_) (by positivity) ?_ v
  · rw [yukawaMatrix_apply_of_ne _ _ _ h, abs_of_nonneg (LTFixedRank.besselK0_nonneg _)]
    exact hK i j h
  · rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith

/-! ### The five properties -/

/-- `H ≥ 0` (paper, line 471). -/
theorem traceGap_nonneg (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) : 0 ≤ traceGap U s x z := by
  have h := sum_max_diag_le_posTrace (clipMatrix_isHermitian U s x z)
  simp only [clipMatrix, yukawaMatrix_apply_self] at h
  rw [traceGap, clipMatrix]
  linarith

/-- Restriction monotonicity (paper, line 710): for an injective `f : κ → ι` (e.g. the inclusion
of a subset `I ⊆ J`), `H_{f(κ)}(z) ≤ H(z)`. Test `tr(M^c(z))₊` with `J(M^c_I(z))` on `f(κ)` plus
the coordinate projection onto `{i ∉ f(κ) : b_i(z) > 0}`. -/
theorem traceGap_comp_le {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) :
    traceGap U (s ∘ f) (x ∘ f) z ≤ traceGap U s x z := by
  set b := clipDiag U s z with hb
  set P := clipMatrix U s x z with hP
  have hPh : P.IsHermitian := clipMatrix_isHermitian U s x z
  set Pκ := clipMatrix U (s ∘ f) (x ∘ f) z with hPκ
  have hPκh : Pκ.IsHermitian := clipMatrix_isHermitian _ _ _ z
  have hsub : Pκ = P.submatrix f f := by
    ext a c
    by_cases h : a = c
    · subst h
      simp only [hPκ, hP, clipMatrix, submatrix_apply, yukawaMatrix_apply_self, clipDiag,
        Function.comp_apply]
    · rw [hPκ, hP, clipMatrix, clipMatrix, submatrix_apply, yukawaMatrix_apply_of_ne _ _ _ h,
        yukawaMatrix_apply_of_ne _ _ _ (hf.ne h)]
      rfl
  set R := Finset.univ.image f with hR
  set E : Matrix ι κ ℝ := Matrix.of fun i a => if i = f a then 1 else 0 with hE
  have hEP : Eᵀ * P * E = Pκ := by
    rw [hsub]
    ext a c
    simp only [hE, Matrix.mul_apply, transpose_apply, of_apply, submatrix_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hEE : E * Eᵀ = diagonal fun i => if i ∈ R then (1 : ℝ) else 0 := by
    ext i j
    simp only [hE, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
    by_cases hi : i ∈ R
    · obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hi
      simp only [hf.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, hi]
      by_cases h : f a₀ = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · have hne : ∀ a, i ≠ f a := fun a h =>
        hi (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
      simp [hne, hi]
  set d : ι → ℝ := fun i => if i ∉ R ∧ 0 < b i then 1 else 0 with hd
  set J := posProj Pκ with hJ
  set Q := E * J * Eᵀ + diagonal d with hQdef
  have hQ : Q.PosSemidef := by
    refine PosSemidef.add ?_ (PosSemidef.diagonal fun i => ?_)
    · have := (posProj_posSemidef hPκh).mul_mul_conjTranspose_same E
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    · simp only [hd]; split_ifs <;> norm_num
  have hQ1 : (1 - Q).PosSemidef := by
    have h1 : E * (1 - J) * Eᵀ = diagonal (fun i => if i ∈ R then (1 : ℝ) else 0) - E * J * Eᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hEE]
    have h2 : diagonal (fun i => 1 - (if i ∈ R then (1 : ℝ) else 0) - d i) =
        1 - diagonal (fun i => if i ∈ R then (1 : ℝ) else 0) - diagonal d := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
    have e : 1 - Q = E * (1 - J) * Eᵀ + diagonal (fun i => 1 - (if i ∈ R then (1 : ℝ) else 0) - d i) := by
      rw [h1, h2, hQdef]; abel
    rw [e]
    refine PosSemidef.add ?_ (PosSemidef.diagonal fun i => ?_)
    · have := (one_sub_posProj_posSemidef hPκh).mul_mul_conjTranspose_same E
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    · simp only [hd]
      by_cases hi : i ∈ R
      · simp [hi]
      · split_ifs with h <;> simp_all
  have htr : (Q * P).trace = posTrace Pκ + ∑ i, if i ∈ R then 0 else max (b i) 0 := by
    rw [hQdef, Matrix.add_mul, trace_add]
    congr 1
    · rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hEP, trace_mul_comm,
        trace_posProj_mul hPκh]
    · simp only [trace, diag, diagonal_mul, hP, clipMatrix, yukawaMatrix_apply_self]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hd, ← hb]
      by_cases hi : i ∈ R
      · simp [hi]
      · by_cases h : 0 < b i
        · simp [hi, h, max_eq_left h.le]
        · simp [hi, h, max_eq_right (not_lt.1 h)]
  have hle := trace_mul_le_posTrace hPh hQ hQ1
  have hsplit : ∑ i, max (b i) 0 =
      ∑ a, max (b (f a)) 0 + ∑ i, if i ∈ R then 0 else max (b i) 0 := by
    have h1 : ∑ i, max (b i) 0 =
        (∑ i, if i ∈ R then max (b i) 0 else 0) + ∑ i, if i ∈ R then 0 else max (b i) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter, hR,
      Finset.sum_image fun a _ c _ h => hf h]
  have hκ : traceGap U (s ∘ f) (x ∘ f) z = posTrace Pκ - ∑ a, max (b (f a)) 0 := rfl
  have hι : traceGap U s x z = posTrace P - ∑ i, max (b i) 0 := rfl
  rw [hκ, hι]
  linarith

/-- Compact upper support (paper, line 524): for distinct points and `U > 0` there is `Z` with
`H(z) = 0`, `n₊ M(e^z) = 0` and `#{s_i > z} = 0` for all `z ≥ Z` (all off-diagonal entries tend to
zero while the diagonal of `M(e^z)` tends to `-∞` and that of `M^c(z)` is eventually `-2U`). -/
theorem eventually_traceGap_eq_zero {x : ι → Plane} (hx : Function.Injective x) (s : ι → ℝ)
    {U : ℝ} (hU : 0 < U) :
    ∃ Z : ℝ, ∀ z, Z ≤ z →
      traceGap U s x z = 0 ∧ posIndex (markMatrix s x z) = 0 ∧ markCount s z = 0 := by
  set ε := 2 * U / (Fintype.card ι + 1)
  have hε : 0 < ε := by positivity
  have hK : ∀ᶠ z in atTop, ∀ i j, i ≠ j → besselK0 (Real.exp z * ‖x i - x j‖) ≤ ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have hd : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
      have ht : Tendsto (fun z => Real.exp z * ‖x i - x j‖) atTop atTop :=
        Real.tendsto_exp_atTop.atTop_mul_const hd
      filter_upwards [(tendsto_order.1 (tendsto_besselK0_atTop.comp ht)).2 ε hε] with z hz _
      exact hz.le
  have hs : ∀ᶠ z in atTop, ∀ i, s i + 2 * U ≤ z :=
    eventually_all.2 fun i => eventually_ge_atTop _
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hK.and hs)
  refine ⟨Z, fun z hz => ?_⟩
  obtain ⟨hKz, hsz⟩ := hZ z hz
  have hdiag : ∀ i, s i - z ≤ -(2 * U) := fun i => by linarith [hsz i]
  have hclip : ∀ i, clipDiag U s z i = -(2 * U) := fun i => max_eq_right (hdiag i)
  have hneg_c := quadForm_yukawa_nonpos hU (fun i => (hclip i).le) hKz
  have hneg_m := quadForm_yukawa_nonpos hU hdiag hKz
  refine ⟨?_, ?_, ?_⟩
  · rw [traceGap, posTrace_eq_zero_of_quadForm_nonpos (clipMatrix_isHermitian U s x z) hneg_c]
    simp only [hclip]
    simp [max_eq_right (by linarith : -(2 * U) ≤ 0)]
  · exact posIndex_eq_zero_of_quadForm_nonpos (markMatrix_isHermitian s x z) hneg_m
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 ?_)
    linarith [hsz i]

/-- Without clipping at `a` (all `s_i - a ≥ -2U`), `M^c(a) = M(e^a)` and
`H(a) = tr(M(e^a))₋ - Σ_i (a - s_i)₊` (paper, line 570), since `tr P₊ - tr P₋ = tr P`. -/
theorem traceGap_eq_negTrace (U : ℝ) (s : ι → ℝ) (x : ι → Plane) {a : ℝ}
    (ha : ∀ i, -(2 * U) ≤ s i - a) :
    traceGap U s x a = negTrace (markMatrix s x a) - ∑ i, max (a - s i) 0 := by
  have hc : clipDiag U s a = fun i => s i - a := funext fun i => max_eq_left (ha i)
  have hM : clipMatrix U s x a = markMatrix s x a := by rw [clipMatrix, hc]; rfl
  have h := posTrace_sub_negTrace (markMatrix_isHermitian s x a)
  have htr : (markMatrix s x a).trace = ∑ i, (s i - a) := by
    simp [trace, markMatrix, yukawaMatrix_apply_self]
  have hsum : ∑ i, max (s i - a) 0 - ∑ i, (s i - a) = ∑ i, max (a - s i) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (s i) a with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [traceGap, hM, hc]
  linarith

/-- `H` is continuous. -/
theorem continuous_traceGap (U : ℝ) (s : ι → ℝ) (x : ι → Plane) :
    Continuous (traceGap U s x) := by
  have hdiag : ∀ i, Continuous fun z => clipDiag U s z i := fun i =>
    (continuous_const.sub continuous_id).max continuous_const
  have hentry : ∀ i j, Continuous fun z => clipMatrix U s x z i j := fun i j =>
    continuous_yukawaMatrix_apply hdiag x i j
  have hpos : Continuous fun z => posTrace (clipMatrix U s x z) := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg : Continuous fun z => ∑ i, ∑ j, |clipMatrix U s x z i j - clipMatrix U s x z₀ i j| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hentry i j).sub continuous_const).abs
    have h0 := hg.tendsto z₀
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h0
    rw [Real.norm_eq_abs]
    exact abs_posTrace_sub_le (clipMatrix_isHermitian U s x z) (clipMatrix_isHermitian U s x z₀)
  exact hpos.sub (continuous_finsetSum _ fun i _ => (hdiag i).max continuous_const)

end LTSmallExp.Trace
