import LTSmallExp.Comparison.TraceExp.ElimTraceIBP
import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTSmallExp.Comparison.Fields.Band

/-!
# Section 9: Caccioppoli's inequality on unit squares

(paper, lines 1594–1600.) Gradient bounds on unit squares for solutions of
`(−Δ + s + q)v = f` on `L²(ℝ²; ℂ)`, `Re s > 0`, `0 ≤ q` bounded, written as `v = G(s)(f − qv)`;
then `∂_jv = ∂_jG(s)(f − qv)` (`hasWeakDeriv_freeResC`).

* *Weak form.* For `v = G(s)h` and `φ` with weak derivatives `∂_kφ`,
  `Σ_k ⟪∂_kφ, ∂_kv⟫ + s⟪φ, v⟫ = ⟪φ, h⟫`, by `Σ_k ∂_k∂_kG(s) = sG(s) − 1` and integration by
  parts.
* *Energy estimate.* For real `χ ∈ C¹` with `|χ| ≤ 1` and `∇χ` bounded, the test function
  `φ = χ²v`, `∂_kφ = χ²∂_kv + 2χ∂_kχ v`, gives
  `Σ_k (‖χ∂_kv‖² + 2⟪∂_kχ v, χ∂_kv⟫) + s‖χv‖² + ‖√q χv‖² = ⟪χv, χf⟫`. Taking real parts and
  `2ab ≤ a²/2 + 2b²`: `Σ_k ‖χ∂_kv‖² ≤ 2‖χv‖‖χf‖ + 4 Σ_k ‖∂_kχ v‖²`.
* *Cutoffs.* `χ_n(y) = χ₀(y − c_n)`, with one bump `χ₀ = 1` on `B̄(0, 3/4)` supported in
  `B̄(0, 5/4)` and `c_n` the center of `Q_n = n + [0,1)²`. Then `χ_n = 1` on `Q_n` (half-diagonal
  `√2/2 < 3/4`), `χ_n` and `∇χ_n` vanish off `B̄(c_n, 5/4) ⊆ {dist(·, Q_n) < 2}`, and `∇χ_n` is
  bounded uniformly in `n`.

`caccioppoli_square`: if `|v| ≤ A` and `|f| ≤ B` almost everywhere on `{dist(·, Q_n) < 2}`, then
`∫_{Q_n} |∇v|² ≤ C(AB + A²)` with an absolute constant `C`.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

namespace BandDataGrad

/-! ### Cutoffs of unit squares -/

/-- The bump `χ₀`: `1` on `B̄(0, 3/4)`, supported in `B̄(0, 5/4)`. -/
def bump₀ : ContDiffBump (0 : Plane) := ⟨3 / 4, 5 / 4, by norm_num, by norm_num⟩

/-- The center `c_n = n + (1/2, 1/2)` of the unit square `n + [0,1)²`. -/
def center (n : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun a => (n a : ℝ) + 1 / 2

/-- The cutoff `χ_n(y) = χ₀(y − c_n)` of the unit square `n + [0,1)²`. -/
def cutoff (n : Fin 2 → ℤ) (y : Plane) : ℝ := bump₀ (y - center n)

theorem center_apply (n : Fin 2 → ℤ) (a : Fin 2) : center n a = (n a : ℝ) + 1 / 2 := rfl

theorem center_mem (n : Fin 2 → ℤ) : center n ∈ unitSquare n := fun a => by
  rw [center_apply]
  constructor <;> linarith

theorem infDist_lt_two_of_mem {n : Fin 2 → ℤ} {y : Plane}
    (hy : y ∈ closedBall (center n) (5 / 4)) : infDist y (unitSquare n) < 2 :=
  (infDist_le_dist_of_mem (center_mem n)).trans_lt (by rw [mem_closedBall] at hy; linarith)

theorem contDiff_cutoff (n : Fin 2 → ℤ) : ContDiff ℝ 1 (cutoff n) :=
  bump₀.contDiff.comp (contDiff_id.sub contDiff_const)

theorem abs_cutoff_le_one (n : Fin 2 → ℤ) (y : Plane) : |cutoff n y| ≤ 1 :=
  abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (bump₀.nonneg' (y - center n)), bump₀.le_one⟩

/-- `χ_n = 1` on the square: its points are within `√2/2 < 3/4` of the center. -/
theorem cutoff_eq_one {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n) : cutoff n y = 1 := by
  refine bump₀.one_of_mem_closedBall ?_
  show y - center n ∈ closedBall 0 (3 / 4)
  rw [mem_closedBall_zero_iff]
  have h2 := EuclideanSpace.norm_sq_eq (y - center n)
  simp only [Fin.sum_univ_two, PiLp.sub_apply, center_apply, Real.norm_eq_abs, sq_abs] at h2
  obtain ⟨h0, h0'⟩ := hy 0
  obtain ⟨h1, h1'⟩ := hy 1
  have hle : ‖y - center n‖ ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [h2]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hle

theorem mem_closedBall_of_cutoff_ne_zero {n : Fin 2 → ℤ} {y : Plane} (h : cutoff n y ≠ 0) :
    y ∈ closedBall (center n) (5 / 4) := by
  have hy : y - center n ∈ Function.support bump₀ := h
  rw [bump₀.support_eq, mem_ball_zero_iff] at hy
  rw [mem_closedBall, dist_eq_norm]
  exact hy.le

theorem fderiv_cutoff (n : Fin 2 → ℤ) (y : Plane) :
    fderiv ℝ (cutoff n) y = fderiv ℝ bump₀ (y - center n) :=
  fderiv_comp_sub (center n)

theorem mem_closedBall_of_partialR_ne_zero {n : Fin 2 → ℤ} {k : Fin 2} {y : Plane}
    (h : partialR (cutoff n) k y ≠ 0) : y ∈ closedBall (center n) (5 / 4) := by
  have hd : fderiv ℝ bump₀ (y - center n) ≠ 0 := fun h0 => h (by
    rw [partialR, fderiv_cutoff, h0, zero_apply])
  have hy := support_fderiv_subset ℝ hd
  rw [bump₀.tsupport_eq, mem_closedBall, dist_zero_right] at hy
  rw [mem_closedBall, dist_eq_norm]
  exact hy

/-- `∇χ_n` is bounded uniformly in `n`. -/
theorem exists_bound_fderiv_cutoff : ∃ C : ℝ, ∀ n y, ‖fderiv ℝ (cutoff n) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((bump₀.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (bump₀.hasCompactSupport.fderiv ℝ)
  exact ⟨C, fun n y => (fderiv_cutoff n y).symm ▸ hC _⟩

/-! ### `L²` bounds -/

/-- The weak form of `(−Δ + s) G(s)h = h`: `Σ_k ⟪∂_kφ, ∂_kG(s)h⟫ + s⟪φ, G(s)h⟫ = ⟪φ, h⟫`. -/
theorem weak_form_freeResC {s : ℂ} (hs : 0 < s.re) (h : L2C) {φ : L2C} {φ' : Fin 2 → L2C}
    (hφ : ∀ k, HasWeakDeriv k φ (φ' k)) :
    ∑ k, ⟪φ' k, freeGradC k s h⟫_ℂ + s * ⟪φ, freeResC s h⟫_ℂ = ⟪φ, h⟫_ℂ := by
  have e : ∀ k, ⟪φ' k, freeGradC k s h⟫_ℂ = -⟪φ, freeHessC k s h⟫_ℂ :=
    fun k => (hφ k).inner_eq_neg (hasWeakDeriv_freeGradC hs k h)
  simp_rw [e]
  rw [Finset.sum_neg_distrib, ← inner_sum, sum_freeHessC hs h, inner_sub_right, inner_smul_right]
  ring

theorem integrable_norm_sq (g : L2C) : Integrable (fun y => ‖(g : Plane → ℂ) y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

/-- `‖mg‖² ≤ (MK)²|E|` if `|m| ≤ M`, `m` vanishes off `E` and `|g| ≤ K` a.e. on `E`. -/
theorem norm_sq_mulL2C_le {m : Plane → ℝ} {M K : ℝ} (hm : Measurable m) (hmb : ∀ y, |m y| ≤ M)
    {E : Set Plane} (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (hsupp : ∀ y, m y ≠ 0 → y ∈ E)
    {g : L2C} (hg : ∀ᵐ y ∂volume, y ∈ E → ‖(g : Plane → ℂ) y‖ ≤ K) :
    ‖mulL2C (fun y => (m y : ℂ)) g‖ ^ 2 ≤ (M * K) ^ 2 * volume.real E := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hmb 0)
  have hm' : Measurable fun y => (m y : ℂ) := Complex.measurable_ofReal.comp hm
  calc ‖mulL2C (fun y => (m y : ℂ)) g‖ ^ 2
      = ∫ y, ‖(mulL2C (fun y => (m y : ℂ)) g : Plane → ℂ) y‖ ^ 2 := LTFixedRank.norm_sq_L2 _
    _ ≤ ∫ y, E.indicator (fun _ => (M * K) ^ 2) y := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
        ((integrable_indicator_iff hE).2 (integrableOn_const hEf)) ?_
      filter_upwards [coeFn_mulL2C hm' (norm_ofReal_comp_le hmb) g, hg] with y h1 h2
      rw [h1]
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hmb y) (h2 hy) (norm_nonneg _) hM) 2
      · have : m y = 0 := by_contra fun h => hy (hsupp y h)
        rw [indicator_of_notMem hy, this]
        simp
    _ = (M * K) ^ 2 * volume.real E := by
      rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]

/-- If `χ = 1` on `S` and `|χ| ≤ 1`, then `∫_S Σ_j |g_j|² ≤ Σ_j ‖χg_j‖²`. -/
theorem setIntegral_le_sum_norm_sq {χ : Plane → ℝ} (hχm : Measurable χ) (hχb : ∀ y, |χ y| ≤ 1)
    {S : Set Plane} (hS : MeasurableSet S) (hχS : ∀ y ∈ S, χ y = 1) (g : Fin 2 → L2C) :
    ∫ y in S, ∑ j, ‖(g j : Plane → ℂ) y‖ ^ 2 ≤
      ∑ j, ‖mulL2C (fun y => (χ y : ℂ)) (g j)‖ ^ 2 := by
  have hχm' : Measurable fun y => (χ y : ℂ) := Complex.measurable_ofReal.comp hχm
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 2)), Integrable
      (fun y => ‖(mulL2C (fun y => (χ y : ℂ)) (g j) : Plane → ℂ) y‖ ^ 2) volume :=
    fun j _ => integrable_norm_sq _
  calc ∫ y in S, ∑ j, ‖(g j : Plane → ℂ) y‖ ^ 2
      = ∫ y in S, ∑ j, ‖(mulL2C (fun y => (χ y : ℂ)) (g j) : Plane → ℂ) y‖ ^ 2 := by
        refine setIntegral_congr_ae hS ?_
        filter_upwards [ae_all_iff.2 fun j =>
          coeFn_mulL2C hχm' (norm_ofReal_comp_le hχb) (g j)] with y hy hyS
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy j, hχS y hyS, Complex.ofReal_one, one_mul]
    _ ≤ ∫ y, ∑ j, ‖(mulL2C (fun y => (χ y : ℂ)) (g j) : Plane → ℂ) y‖ ^ 2 :=
        setIntegral_le_integral (integrable_finsetSum _ hint)
          (ae_of_all _ fun y => by positivity)
    _ = ∑ j, ‖mulL2C (fun y => (χ y : ℂ)) (g j)‖ ^ 2 := by
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun j _ => (LTFixedRank.norm_sq_L2 _).symm

/-! ### The energy estimate -/

/-- `∂_k(χ²) = 2χ ∂_kχ`. -/
theorem partialR_mul_self {χ : Plane → ℝ} (hχ : Differentiable ℝ χ) (k : Fin 2) (y : Plane) :
    partialR (fun y => χ y * χ y) k y = 2 * χ y * partialR χ k y := by
  rw [partialR, fderiv_fun_mul (hχ y) (hχ y), partialR]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem norm_fderiv_mul_self_le {χ : Plane → ℝ} (hχ : Differentiable ℝ χ)
    (hχb : ∀ y, |χ y| ≤ 1) {C : ℝ} (hχd : ∀ y, ‖fderiv ℝ χ y‖ ≤ C) (y : Plane) :
    ‖fderiv ℝ (fun y => χ y * χ y) y‖ ≤ 2 * C := by
  rw [fderiv_fun_mul (hχ y) (hχ y)]
  have h : ‖χ y • fderiv ℝ χ y‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul (hχb y) (hχd y) (norm_nonneg _) zero_le_one
  linarith [norm_add_le (χ y • fderiv ℝ χ y) (χ y • fderiv ℝ χ y)]

/-- **Energy estimate.** If `v = G(s)(f − qv)` with `Re s > 0` and `0 ≤ q` bounded, and `χ ∈ C¹`
with `|χ| ≤ 1` and `∇χ` bounded, then testing with `χ²v` gives
`Σ_k ‖χ ∂_kv‖² ≤ 2‖χv‖‖χf‖ + 4 Σ_k ‖∂_kχ v‖²`. -/
theorem energy_estimate {s : ℂ} (hs : 0 < s.re) {q : Plane → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (Set.range q)) {f v : L2C}
    (hv : v = freeResC s (f - mulL2C (fun y => (q y : ℂ)) v)) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ y, |χ y| ≤ 1) {C : ℝ} (hχd : ∀ y, ‖fderiv ℝ χ y‖ ≤ C) :
    ∑ k : Fin 2, ‖mulL2C (fun y => (χ y : ℂ))
        (freeGradC k s (f - mulL2C (fun y => (q y : ℂ)) v))‖ ^ 2 ≤
      2 * (‖mulL2C (fun y => (χ y : ℂ)) v‖ * ‖mulL2C (fun y => (χ y : ℂ)) f‖) +
        4 * ∑ k : Fin 2, ‖mulL2C (fun y => (partialR χ k y : ℂ)) v‖ ^ 2 := by
  have hχD : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hχm : Measurable fun y => (χ y : ℂ) := measurable_ofReal_comp hχ.continuous
  have hχb' : ∀ y, ‖(χ y : ℂ)‖ ≤ 1 := norm_ofReal_comp_le hχb
  have hDm : ∀ k, Measurable fun y => (partialR χ k y : ℂ) := fun k =>
    measurable_ofReal_comp (continuous_partialR hχ k)
  have hDb : ∀ k y, ‖(partialR χ k y : ℂ)‖ ≤ C := fun k => norm_partialR_ofReal_le hχd k
  have hqm : Measurable fun y => (q y : ℂ) := Complex.measurable_ofReal.comp hq
  obtain ⟨bq, hbq⟩ := hqb
  have hqb' : ∀ y, ‖(q y : ℂ)‖ ≤ bq := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq0 y)]
    exact hbq ⟨y, rfl⟩
  have hMM : mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) =
      mulL2C (fun y => (χ y : ℂ)) ∘L mulL2C (fun y => (χ y : ℂ)) := by
    rw [mulL2C_comp_mulL2C hχm hχb' hχm hχb']
    congr 1
    funext y
    push_cast
    ring
  have hMD : ∀ k, mulL2C (fun y => (partialR (fun y => χ y * χ y) k y : ℂ)) =
      (2 : ℂ) • (mulL2C (fun y => (χ y : ℂ)) ∘L mulL2C (fun y => (partialR χ k y : ℂ))) := by
    intro k
    rw [mulL2C_comp_mulL2C hχm hχb' (hDm k) (hDb k),
      ← mulL2C_const_mul 2 (m := fun y => (χ y : ℂ) * (partialR χ k y : ℂ)) (hχm.mul (hDm k))
        (b := 1 * C) fun y => by
          rw [norm_mul]; exact mul_le_mul (hχb' y) (hDb k y) (norm_nonneg _) zero_le_one]
    congr 1
    funext y
    rw [partialR_mul_self hχD]
    push_cast
    ring
  have hMs : ∀ x y : L2C, ⟪mulL2C (fun y => (χ y : ℂ)) x, y⟫_ℂ =
      ⟪x, mulL2C (fun y => (χ y : ℂ)) y⟫_ℂ :=
    inner_mulL2C_ofReal hχ.continuous.measurable hχb
  have hMQ : ∀ x : L2C, mulL2C (fun y => (χ y : ℂ)) (mulL2C (fun y => (q y : ℂ)) x) =
      mulL2C (fun y => (q y : ℂ)) (mulL2C (fun y => (χ y : ℂ)) x) := by
    intro x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      mulL2C_comp_mulL2C hχm hχb' hqm hqb', mulL2C_comp_mulL2C hqm hqb' hχm hχb']
    congr 2
    funext y
    ring
  have hQ : ∀ x : L2C, ⟪x, mulL2C (fun y => (q y : ℂ)) x⟫_ℂ =
      ⟪sqrtMulC q x, sqrtMulC q x⟫_ℂ := by
    intro x
    rw [← sqrtMulC_comp_sqrtMulC hq hq0 ⟨bq, hbq⟩, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_sqrtMulC]
  set h := f - mulL2C (fun y => (q y : ℂ)) v with hh
  have hφ : ∀ k, HasWeakDeriv k (mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) v)
      (mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) (freeGradC k s h) +
        mulL2C (fun y => (partialR (fun y => χ y * χ y) k y : ℂ)) v) := fun k => by
    have := (hasWeakDeriv_freeResC hs k h).mul_ofReal (hχ.mul hχ) (M := 1)
      (fun y => by rw [abs_mul]; nlinarith [abs_nonneg (χ y), hχb y])
      (norm_fderiv_mul_self_le hχD hχb hχd)
    rwa [← hv] at this
  have hW := weak_form_freeResC hs h hφ
  rw [← hv] at hW
  have e1 : ∀ k, ⟪mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) (freeGradC k s h) +
        mulL2C (fun y => (partialR (fun y => χ y * χ y) k y : ℂ)) v, freeGradC k s h⟫_ℂ =
      ((‖mulL2C (fun y => (χ y : ℂ)) (freeGradC k s h)‖ ^ 2 : ℝ) : ℂ) +
        2 * ⟪mulL2C (fun y => (partialR χ k y : ℂ)) v,
          mulL2C (fun y => (χ y : ℂ)) (freeGradC k s h)⟫_ℂ := by
    intro k
    rw [inner_add_left, hMM, hMD, ContinuousLinearMap.comp_apply, hMs _ (freeGradC k s h),
      smul_apply, ContinuousLinearMap.comp_apply, inner_smul_left, map_ofNat,
      hMs (mulL2C (fun y => (partialR χ k y : ℂ)) v), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e2 : ⟪mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) v, v⟫_ℂ =
      ((‖mulL2C (fun y => (χ y : ℂ)) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hMM, ContinuousLinearMap.comp_apply, hMs _ v, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e3 : ⟪mulL2C (fun y => ((χ y * χ y : ℝ) : ℂ)) v, h⟫_ℂ =
      ⟪mulL2C (fun y => (χ y : ℂ)) v, mulL2C (fun y => (χ y : ℂ)) f⟫_ℂ -
        ((‖sqrtMulC q (mulL2C (fun y => (χ y : ℂ)) v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hMM, ContinuousLinearMap.comp_apply, hMs _ h, hh, map_sub, inner_sub_right, hMQ, hQ,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun k _ => e1 k, e2, e3, Fin.sum_univ_two] at hW
  have hre := congrArg Complex.re hW
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at hre
  have hc : ∀ k, -(⟪mulL2C (fun y => (partialR χ k y : ℂ)) v,
      mulL2C (fun y => (χ y : ℂ)) (freeGradC k s h)⟫_ℂ).re ≤
      ‖mulL2C (fun y => (partialR χ k y : ℂ)) v‖ *
        ‖mulL2C (fun y => (χ y : ℂ)) (freeGradC k s h)‖ :=
    fun k => (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hb : (⟪mulL2C (fun y => (χ y : ℂ)) v, mulL2C (fun y => (χ y : ℂ)) f⟫_ℂ).re ≤
      ‖mulL2C (fun y => (χ y : ℂ)) v‖ * ‖mulL2C (fun y => (χ y : ℂ)) f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsb : 0 ≤ s.re * ‖mulL2C (fun y => (χ y : ℂ)) v‖ ^ 2 := by positivity
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [hc 0, hc 1, sq_nonneg (‖mulL2C (fun y => (χ y : ℂ)) (freeGradC 0 s h)‖ -
      2 * ‖mulL2C (fun y => (partialR χ 0 y : ℂ)) v‖),
    sq_nonneg (‖mulL2C (fun y => (χ y : ℂ)) (freeGradC 1 s h)‖ -
      2 * ‖mulL2C (fun y => (partialR χ 1 y : ℂ)) v‖),
    sq_nonneg ‖sqrtMulC q (mulL2C (fun y => (χ y : ℂ)) v)‖]

end BandDataGrad

open BandDataGrad in
/-- Caccioppoli's inequality on unit squares for `(−Δ + s + q)v = f`, `Re s > 0`, `q ≥ 0`. -/
theorem caccioppoli_square : ∃ Cc : ℝ, 0 < Cc ∧
    ∀ (s : ℂ), 0 < s.re → ∀ (q : Plane → ℝ), Measurable q → (∀ y, 0 ≤ q y) →
      BddAbove (Set.range q) →
    ∀ (f v : L2C), v = freeResC s (f - mulL2C (fun y => (q y : ℂ)) v) →
    ∀ (n : Fin 2 → ℤ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ᵐ y ∂volume, Metric.infDist y (unitSquare n) < 2 → ‖(v : Plane → ℂ) y‖ ≤ A) →
      (∀ᵐ y ∂volume, Metric.infDist y (unitSquare n) < 2 → ‖(f : Plane → ℂ) y‖ ≤ B) →
      ∫ y in unitSquare n, ∑ j : Fin 2,
          ‖(freeGradC j s (f - mulL2C (fun y => (q y : ℂ)) v) : Plane → ℂ) y‖ ^ 2 ≤
        Cc * (A * B + A ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_fderiv_cutoff
  set V := volume.real (closedBall (0 : Plane) (5 / 4))
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨2 * V + 8 * C₀ ^ 2 * V + 1, by positivity, ?_⟩
  intro s hs q hq hq0 hqb f v hv n A B hA hB hvA hfB
  have hE : MeasurableSet (closedBall (center n) (5 / 4)) := measurableSet_closedBall
  have hEf : volume (closedBall (center n) (5 / 4)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hEV : volume.real (closedBall (center n) (5 / 4)) = V :=
    Measure.addHaar_real_closedBall_center volume (center n) (5 / 4)
  have hvA' : ∀ᵐ y ∂volume, y ∈ closedBall (center n) (5 / 4) → ‖(v : Plane → ℂ) y‖ ≤ A := by
    filter_upwards [hvA] with y hy hyE using hy (infDist_lt_two_of_mem hyE)
  have hfB' : ∀ᵐ y ∂volume, y ∈ closedBall (center n) (5 / 4) → ‖(f : Plane → ℂ) y‖ ≤ B := by
    filter_upwards [hfB] with y hy hyE using hy (infDist_lt_two_of_mem hyE)
  have hcm : Measurable (cutoff n) := (contDiff_cutoff n).continuous.measurable
  have hb := norm_sq_mulL2C_le hcm (abs_cutoff_le_one n) hE hEf
    (fun _ => mem_closedBall_of_cutoff_ne_zero) hvA'
  have hf := norm_sq_mulL2C_le hcm (abs_cutoff_le_one n) hE hEf
    (fun _ => mem_closedBall_of_cutoff_ne_zero) hfB'
  have hc : ∀ k, ‖mulL2C (fun y => (partialR (cutoff n) k y : ℂ)) v‖ ^ 2 ≤
      (C₀ * A) ^ 2 * V := fun k => by
    rw [← hEV]
    exact norm_sq_mulL2C_le (continuous_partialR (contDiff_cutoff n) k).measurable
      (fun y => (abs_partialR_le _ k y).trans (hC₀ n y)) hE hEf
      (fun _ => mem_closedBall_of_partialR_ne_zero) hvA'
  rw [hEV] at hb hf
  have hbf : ‖mulL2C (fun y => (cutoff n y : ℂ)) v‖ * ‖mulL2C (fun y => (cutoff n y : ℂ)) f‖ ≤
      A * B * V := by
    have h1 : (‖mulL2C (fun y => (cutoff n y : ℂ)) v‖ *
        ‖mulL2C (fun y => (cutoff n y : ℂ)) f‖) ^ 2 ≤ (A * B * V) ^ 2 := by
      rw [mul_pow, show (A * B * V) ^ 2 = ((1 * A) ^ 2 * V) * ((1 * B) ^ 2 * V) by ring]
      exact mul_le_mul hb hf (sq_nonneg _) (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  calc _ ≤ _ := setIntegral_le_sum_norm_sq hcm (abs_cutoff_le_one n)
        (measurableSet_unitSquare n) (fun _ hy => cutoff_eq_one hy)
        (fun j => freeGradC j s (f - mulL2C (fun y => (q y : ℂ)) v))
    _ ≤ _ := energy_estimate hs hq hq0 hqb hv (contDiff_cutoff n) (abs_cutoff_le_one n) (hC₀ n)
    _ ≤ 2 * (A * B * V) + 4 * ((C₀ * A) ^ 2 * V + (C₀ * A) ^ 2 * V) := by
      rw [Fin.sum_univ_two]
      linarith [hc 0, hc 1]
    _ ≤ (2 * V + 8 * C₀ ^ 2 * V + 1) * (A * B + A ^ 2) := by
      nlinarith [mul_nonneg hA hB, sq_nonneg A, mul_nonneg hV (mul_nonneg hA hB),
        mul_nonneg hV (sq_nonneg A), mul_nonneg (mul_nonneg (sq_nonneg C₀) hV) (mul_nonneg hA hB)]

end LTSmallExp.Comparison
