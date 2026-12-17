import LTSmallExp.Comparison.TraceExp.Defs

/-!
# Section 10: the almost analytic extension

Elementary properties of the cutoff `aaCut` and of the almost analytic extension `aaExt w d`
(paper, lines 1800–1801): regularity, support, the boundary values `w̃(x) = w(x)`, and the
explicit formula
`∂̄w̃(x + iy) = χ(y/d) w⁽⁷⁾(x) (iy)⁶/(2·6!) + (i/(2d)) χ′(y/d) Σ_{k ≤ 6} w⁽ᵏ⁾(x) (iy)ᵏ/k!`,
whose first term is the telescoped `∂̄` of the Taylor polynomial and whose second term lives where
`3d/10 ≤ |y| ≤ 3d/5`. This gives `|∂̄w̃(z)| ≤ K W d⁻⁷ |y|⁶`.
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- The bump function defining `aaCut`. -/
def aaBump : ContDiffBump (0 : ℝ) :=
  { rIn := 3 / 10, rOut := 3 / 5, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

theorem aaCut_eq_aaBump : aaCut = ⇑aaBump := rfl

theorem aaCut_contDiff {n : ℕ∞} : ContDiff ℝ n aaCut := aaBump.contDiff

theorem aaCut_nonneg (t : ℝ) : 0 ≤ aaCut t := aaBump.nonneg

theorem aaCut_le_one (t : ℝ) : aaCut t ≤ 1 := aaBump.le_one

theorem aaCut_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 10) : aaCut t = 1 :=
  aaBump.one_of_mem_closedBall (by simpa [Real.dist_eq, aaBump] using ht)

theorem aaCut_of_le_abs {t : ℝ} (ht : 3 / 5 ≤ |t|) : aaCut t = 0 :=
  aaBump.zero_of_le_dist (by simpa [Real.dist_eq, aaBump] using ht)

theorem deriv_aaCut_of_abs_lt {t : ℝ} (ht : |t| < 3 / 10) : deriv aaCut t = 0 := by
  have h : aaCut =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    aaBump.eventuallyEq_one_of_mem_ball (by simpa [Real.dist_eq, aaBump] using ht)
  rw [h.deriv_eq, deriv_const]

theorem deriv_aaCut_of_lt_abs {t : ℝ} (ht : 3 / 5 < |t|) : deriv aaCut t = 0 := by
  have h : aaCut =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    have ho : IsOpen {s : ℝ | 3 / 5 < |s|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds ht] with s hs
    exact aaCut_of_le_abs (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem exists_bound_deriv_aaCut : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv aaCut t| ≤ C := by
  obtain ⟨C, hC⟩ := (aaCut_contDiff (n := 1)).continuous_deriv le_rfl
    |>.bounded_above_of_compact_support (aaBump.hasCompactSupport.deriv)
  exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

/-! ### The weight and the Taylor polynomial -/

variable {w : ℝ → ℝ} {d : ℝ}

/-- The Taylor polynomial `Σ_{k ≤ 6} w⁽ᵏ⁾(x) (iy)ᵏ/k!` of the almost analytic extension. -/
def aaPoly (w : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 7, ((iteratedDeriv k w x : ℝ) : ℂ) * (I * y) ^ k / (k.factorial : ℂ)

theorem aaExt_eq (w : ℝ → ℝ) (d : ℝ) (z : ℂ) :
    aaExt w d z = (aaCut (z.im / d) : ℂ) * aaPoly w z.re z.im := rfl

theorem iteratedDeriv_eq_zero_of_notMem {s : Set ℝ} (hs : IsClosed s)
    (hws : Function.support w ⊆ s) {x : ℝ} (hx : x ∉ s) (k : ℕ) : iteratedDeriv k w x = 0 := by
  have hx' : x ∉ tsupport w := fun h => hx (closure_minimal hws hs h)
  have h0 : iteratedFDeriv ℝ k w x = 0 := by
    by_contra h
    exact hx' (support_iteratedFDeriv_subset k (Function.mem_support.2 h))
  rw [iteratedDeriv_eq_iteratedFDeriv, h0]
  rfl

/-- The derivatives of a weight supported in `[−11d/20, 11d/20]` vanish outside. -/
theorem iteratedDeriv_weight_eq_zero (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {x : ℝ} (hx : 11 / 20 * d < |x|) (k : ℕ) : iteratedDeriv k w x = 0 :=
  iteratedDeriv_eq_zero_of_notMem isClosed_Icc hws (fun h => by
    have := abs_le.2 ⟨h.1, h.2⟩; linarith) k

theorem weight_eq_zero (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {x : ℝ} (hx : 11 / 20 * d < |x|) : w x = 0 := by
  simpa using iteratedDeriv_weight_eq_zero hws hx 0

theorem aaPoly_eq_zero (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {x : ℝ} (hx : 11 / 20 * d < |x|) (y : ℝ) : aaPoly w x y = 0 := by
  unfold aaPoly
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [iteratedDeriv_weight_eq_zero hws hx k]
  simp

theorem aaExt_eq_zero_of_re (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {z : ℂ} (hz : 11 / 20 * d < |z.re|) : aaExt w d z = 0 := by
  rw [aaExt_eq, aaPoly_eq_zero hws hz, mul_zero]

theorem aaExt_eq_zero_of_im (hd : 0 < d) {z : ℂ} (hz : 3 / 5 * d ≤ |z.im|) :
    aaExt w d z = 0 := by
  rw [aaExt_eq, aaCut_of_le_abs, ofReal_zero, zero_mul]
  rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]
  linarith

/-- `w̃(x) = w(x)` on the real axis. -/
theorem aaExt_ofReal (w : ℝ → ℝ) (d : ℝ) (x : ℝ) : aaExt w d x = w x := by
  have h0 : aaCut 0 = 1 := aaCut_of_abs_le (by norm_num)
  rw [aaExt_eq]
  simp [aaPoly, Finset.sum_range_succ, h0]

theorem dbar_eq_zero_of_eventuallyEq {f : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] fun _ => 0) :
    dbar f z = 0 := by
  unfold dbar
  rw [h.fderiv_eq]
  simp

/-- `∂̄w̃` vanishes for `|x| > 11d/20` and for `|y| > 3d/5`. -/
theorem dbar_aaExt_eq_zero (hd : 0 < d)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {z : ℂ}
    (hz : 11 / 20 * d < |z.re| ∨ 3 / 5 * d < |z.im|) : dbar (aaExt w d) z = 0 := by
  apply dbar_eq_zero_of_eventuallyEq
  have ho : IsOpen {u : ℂ | 11 / 20 * d < |u.re| ∨ 3 / 5 * d < |u.im|} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_re)).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_im))
  filter_upwards [ho.mem_nhds hz] with u hu
  rcases hu with hu | hu
  · exact aaExt_eq_zero_of_re hws hu
  · exact aaExt_eq_zero_of_im hd hu.le

/-! ### Regularity and the explicit `∂̄` -/

theorem contDiff_iteratedDeriv_of_le (hw : ContDiff ℝ 7 w) {k : ℕ} (hk : k ≤ 6) :
    ContDiff ℝ 1 (iteratedDeriv k w) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' 1 k (hw.of_le (by exact_mod_cast (by omega : 1 + k ≤ 7)))

theorem hasDerivAt_iteratedDeriv (hw : ContDiff ℝ 7 w) {k : ℕ} (hk : k ≤ 6) (x : ℝ) :
    HasDerivAt (iteratedDeriv k w) (iteratedDeriv (k + 1) w x) x := by
  rw [iteratedDeriv_succ]
  exact ((hw.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < 7))) x).hasDerivAt

theorem aaPoly_contDiff (hw : ContDiff ℝ 7 w) :
    ContDiff ℝ 1 (fun z : ℂ => aaPoly w z.re z.im) := by
  unfold aaPoly
  refine ContDiff.sum fun k hk => ?_
  have hk6 : k ≤ 6 := by simp at hk; omega
  refine ContDiff.div_const (ContDiff.mul ?_ ?_) _
  · exact ofRealCLM.contDiff.comp ((contDiff_iteratedDeriv_of_le hw hk6).comp reCLM.contDiff)
  · exact (contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).pow k

/-- The almost analytic extension of a `C⁷` weight is `C¹`. -/
theorem aaExt_contDiff (hw : ContDiff ℝ 7 w) (d : ℝ) : ContDiff ℝ 1 (aaExt w d) := by
  have h1 : ContDiff ℝ 1 (fun z : ℂ => ((aaCut (z.im / d) : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (aaCut_contDiff.comp (imCLM.contDiff.div_const d))
  exact h1.mul (aaPoly_contDiff hw)

/-- A real derivative evaluated in the direction `v` is the derivative along the line `z + tv`. -/
theorem fderiv_apply_of_hasDerivAt_line {f : ℂ → ℂ} {z v L : ℂ} (hf : DifferentiableAt ℝ f z)
    (hL : HasDerivAt (fun t : ℝ => f (z + t * v)) L 0) : fderiv ℝ f z v = L := by
  have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add z
    simpa using this
  have h3 : z + (((0 : ℝ) : ℂ)) * v = z := by simp
  have h2 : HasDerivAt (fun t : ℝ => f (z + t * v)) (fderiv ℝ f z v) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (((0 : ℝ) : ℂ)) * v) := by
      rw [h3]; exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (0 : ℝ) h1
  exact h2.unique hL

theorem fderiv_aaExt_one (hw : ContDiff ℝ 7 w) (d : ℝ) (z : ℂ) :
    fderiv ℝ (aaExt w d) z 1 = (aaCut (z.im / d) : ℂ) *
      ∑ k ∈ Finset.range 7,
        ((iteratedDeriv (k + 1) w z.re : ℝ) : ℂ) * (I * z.im) ^ k / (k.factorial : ℂ) := by
  apply fderiv_apply_of_hasDerivAt_line ((aaExt_contDiff hw d).differentiable one_ne_zero z)
  have hfun : (fun t : ℝ => aaExt w d (z + t * 1)) = fun t => (aaCut (z.im / d) : ℂ) *
      ∑ k ∈ Finset.range 7,
        ((iteratedDeriv k w (z.re + t) : ℝ) : ℂ) * (I * z.im) ^ k / (k.factorial : ℂ) := by
    funext t
    simp [aaExt_eq, aaPoly]
  rw [hfun]
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k hk => ?_)
  have hk6 : k ≤ 6 := by simp at hk; omega
  have := ((hasDerivAt_iteratedDeriv hw hk6 (z.re + 0)).comp_const_add z.re 0).ofReal_comp
  simpa using (this.mul_const ((I * z.im) ^ k)).div_const (k.factorial : ℂ)

theorem fderiv_aaExt_I (hw : ContDiff ℝ 7 w) (d : ℝ) (z : ℂ) :
    fderiv ℝ (aaExt w d) z I = ((deriv aaCut (z.im / d) / d : ℝ) : ℂ) * aaPoly w z.re z.im +
      (aaCut (z.im / d) : ℂ) * ∑ k ∈ Finset.range 7, ((iteratedDeriv k w z.re : ℝ) : ℂ) *
        ((k : ℂ) * (I * z.im) ^ (k - 1) * I) / (k.factorial : ℂ) := by
  apply fderiv_apply_of_hasDerivAt_line ((aaExt_contDiff hw d).differentiable one_ne_zero z)
  have hfun : (fun t : ℝ => aaExt w d (z + t * I)) = fun t => (aaCut ((z.im + t) / d) : ℂ) *
      ∑ k ∈ Finset.range 7, ((iteratedDeriv k w z.re : ℝ) : ℂ) *
        (I * ((z.im + t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) := by
    funext t
    simp [aaExt_eq, aaPoly]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => ((aaCut ((z.im + t) / d) : ℝ) : ℂ))
      ((deriv aaCut (z.im / d) / d : ℝ) : ℂ) 0 := by
    have ha : HasDerivAt (fun t : ℝ => (z.im + t) / d) (1 / d) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add z.im).div_const d
    have hb : HasDerivAt aaCut (deriv aaCut ((z.im + 0) / d)) ((z.im + 0) / d) :=
      ((aaCut_contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have := (hb.comp (0 : ℝ) ha).ofReal_comp
    simpa [div_eq_mul_inv] using this
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range 7, ((iteratedDeriv k w z.re : ℝ) : ℂ) *
        (I * ((z.im + t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
      (∑ k ∈ Finset.range 7, ((iteratedDeriv k w z.re : ℝ) : ℂ) *
        ((k : ℂ) * (I * z.im) ^ (k - 1) * I) / (k.factorial : ℂ)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hc : HasDerivAt (fun t : ℝ => I * ((z.im + t : ℝ) : ℂ)) I 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add z.im).ofReal_comp).const_mul I
      simpa using this
    have := ((hc.fun_pow k).const_mul ((iteratedDeriv k w z.re : ℝ) : ℂ)).div_const
      (k.factorial : ℂ)
    simpa [mul_assoc] using this
  have := h1.mul h2
  convert this using 1
  simp [aaPoly]

/-- The telescoping identity `∂̄ Σ_{k ≤ 6} cₖ (iy)ᵏ/k! = c₇ (iy)⁶/(2·6!)` (times two). -/
theorem telescope_aaPoly (c : ℕ → ℂ) (y : ℂ) :
    (∑ k ∈ Finset.range 7, c (k + 1) * (I * y) ^ k / (k.factorial : ℂ)) +
      I * ∑ k ∈ Finset.range 7, c k * ((k : ℂ) * (I * y) ^ (k - 1) * I) / (k.factorial : ℂ) =
    c 7 * (I * y) ^ 6 / 720 := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h5 : I ^ 5 = I := by rw [pow_succ, I_pow_four, one_mul]
  have h6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, I_pow_four, I_sq, one_mul]
  have h7 : I ^ 7 = -I := by rw [pow_succ, h6]; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring_nf
  simp only [I_sq, h3, I_pow_four, h5, h6, h7]
  ring

/-- The explicit `∂̄` of the almost analytic extension (paper, line 1801). -/
theorem dbar_aaExt (hw : ContDiff ℝ 7 w) (d : ℝ) (z : ℂ) :
    dbar (aaExt w d) z = (aaCut (z.im / d) : ℂ) * ((iteratedDeriv 7 w z.re : ℝ) : ℂ) *
        (I * z.im) ^ 6 / 1440 +
      I * ((deriv aaCut (z.im / d) / d : ℝ) : ℂ) * aaPoly w z.re z.im / 2 := by
  unfold dbar
  rw [fderiv_aaExt_one hw, fderiv_aaExt_I hw]
  have key := telescope_aaPoly (fun k => ((iteratedDeriv k w z.re : ℝ) : ℂ)) (z.im : ℂ)
  linear_combination (aaCut (z.im / d) : ℂ) / 2 * key

/-! ### Bounds -/

theorem pow_le_of_three_tenths_le {r : ℝ} (hr : 3 / 10 ≤ r) {k : ℕ} (hk : k ≤ 6) :
    r ^ k ≤ (10 / 3) ^ 6 * r ^ 6 := by
  have h1 : r ^ 6 = r ^ k * r ^ (6 - k) := by rw [← pow_add]; congr 1; omega
  have h2 : (3 / 10 : ℝ) ^ 6 ≤ r ^ (6 - k) :=
    calc (3 / 10 : ℝ) ^ 6 ≤ (3 / 10) ^ (6 - k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ r ^ (6 - k) := pow_le_pow_left₀ (by norm_num) hr _
  have h3 : (10 / 3 : ℝ) ^ 6 * (3 / 10) ^ 6 = 1 := by norm_num
  have hrk : 0 ≤ r ^ k := pow_nonneg (by linarith) k
  calc r ^ k = r ^ k * ((10 / 3) ^ 6 * (3 / 10) ^ 6) := by rw [h3, mul_one]
    _ ≤ r ^ k * ((10 / 3) ^ 6 * r ^ (6 - k)) := by gcongr
    _ = (10 / 3) ^ 6 * r ^ 6 := by rw [h1]; ring

/-- Where the cutoff varies, `|y| ≥ 3d/10` and the Taylor polynomial is `O(W d⁻⁶ |y|⁶)`. -/
theorem norm_aaPoly_le (hd : 0 < d) {W : ℝ}
    (hW : ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) (x y : ℝ) (hy : 3 / 10 * d ≤ |y|) :
    ‖aaPoly w x y‖ ≤ 7 * (10 / 3) ^ 6 * W * |y| ^ 6 / d ^ 6 := by
  have hterm : ∀ k ∈ Finset.range 7,
      ‖((iteratedDeriv k w x : ℝ) : ℂ) * (I * y) ^ k / (k.factorial : ℂ)‖ ≤
        (10 / 3) ^ 6 * W * |y| ^ 6 / d ^ 6 := by
    intro k hk
    have hk6 : k ≤ 6 := by simp at hk; omega
    have hfac : (1 : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    have hr : 3 / 10 ≤ |y| / d := by rw [le_div_iff₀ hd]; linarith
    have hpow := pow_le_of_three_tenths_le hr hk6
    have hWk := hW k (by omega) x
    have hdk : 0 < d ^ k := pow_pos hd k
    rw [norm_div, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    calc |iteratedDeriv k w x| * |y| ^ k / k.factorial ≤ |iteratedDeriv k w x| * |y| ^ k :=
          div_le_self (by positivity) hfac
      _ = (d ^ k * |iteratedDeriv k w x|) * (|y| / d) ^ k := by
          rw [div_pow]; field_simp
      _ ≤ W * ((10 / 3) ^ 6 * (|y| / d) ^ 6) :=
          mul_le_mul hWk hpow (by positivity) (le_trans (by positivity) hWk)
      _ = (10 / 3) ^ 6 * W * |y| ^ 6 / d ^ 6 := by rw [div_pow]; ring
  calc ‖aaPoly w x y‖
      ≤ ∑ k ∈ Finset.range 7, ‖((iteratedDeriv k w x : ℝ) : ℂ) * (I * y) ^ k /
          (k.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range 7, (10 / 3) ^ 6 * W * |y| ^ 6 / d ^ 6 := Finset.sum_le_sum hterm
    _ = 7 * (10 / 3) ^ 6 * W * |y| ^ 6 / d ^ 6 := by simp; ring

/-- `|∂̄w̃(z)| ≤ K W d⁻⁷ |Im z|⁶` (paper, line 1801); the constant depends only on `sup |χ′|`. -/
theorem exists_norm_dbar_aaExt_le : ∃ K : ℝ, 0 < K ∧ ∀ (d W : ℝ) (w : ℝ → ℝ), 0 < d →
    ContDiff ℝ 7 w → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
    ∀ z : ℂ, ‖dbar (aaExt w d) z‖ ≤ K * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_aaCut
  refine ⟨1 + 5000 * C, by positivity, fun d W w hd hw hW z => ?_⟩
  have hW0 : 0 ≤ W := le_trans (by positivity) (hW 0 (by norm_num) 0)
  have hd7 : 0 < d ^ 7 := pow_pos hd 7
  have hy6 : 0 ≤ |z.im| ^ 6 := by positivity
  rw [dbar_aaExt hw]
  have h1 : ‖(aaCut (z.im / d) : ℂ) * ((iteratedDeriv 7 w z.re : ℝ) : ℂ) * (I * z.im) ^ 6 /
      1440‖ ≤ W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (aaCut_nonneg _)]
    have hw7 : |iteratedDeriv 7 w z.re| ≤ W * (d ^ 7)⁻¹ := by
      rw [le_mul_inv_iff₀ hd7, mul_comm]; exact hW 7 le_rfl z.re
    have hc := aaCut_le_one (z.im / d)
    have hc0 := aaCut_nonneg (z.im / d)
    calc aaCut (z.im / d) * |iteratedDeriv 7 w z.re| * |z.im| ^ 6 / ‖(1440 : ℂ)‖
        ≤ aaCut (z.im / d) * |iteratedDeriv 7 w z.re| * |z.im| ^ 6 :=
          div_le_self (by positivity) (by norm_num)
      _ ≤ 1 * (W * (d ^ 7)⁻¹) * |z.im| ^ 6 := by gcongr
      _ = W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by ring
  have h2 : ‖I * ((deriv aaCut (z.im / d) / d : ℝ) : ℂ) * aaPoly w z.re z.im / 2‖ ≤
      5000 * C * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by
    by_cases hz : |z.im / d| < 3 / 10
    · rw [deriv_aaCut_of_abs_lt hz]
      simp only [zero_div, ofReal_zero, mul_zero, zero_mul, norm_zero]
      positivity
    · have hz' := not_lt.1 hz
      have hy : 3 / 10 * d ≤ |z.im| := by
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd] at hz'; linarith
      have hP := norm_aaPoly_le hd hW z.re z.im hy
      rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hd]
      have hCd : |deriv aaCut (z.im / d)| / d ≤ C / d := by gcongr; exact hC _
      calc |deriv aaCut (z.im / d)| / d * ‖aaPoly w z.re z.im‖ / ‖(2 : ℂ)‖
          ≤ C / d * (7 * (10 / 3) ^ 6 * W * |z.im| ^ 6 / d ^ 6) / 2 := by
            rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
            gcongr
        _ = (7 / 2 * (10 / 3) ^ 6) * C * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by
            field_simp
        _ ≤ 5000 * C * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by
            gcongr
            norm_num
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ W * (d ^ 7)⁻¹ * |z.im| ^ 6 + 5000 * C * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := add_le_add h1 h2
    _ = (1 + 5000 * C) * W * (d ^ 7)⁻¹ * |z.im| ^ 6 := by ring

end LTSmallExp.Comparison
