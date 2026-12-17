import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Matrix.Field

/-!
# The Schur complement in the strip (paper, Section 4, lines 641–668)

For marks `s`, points `x`, a finite set `J` and a site `i ∉ J`, the bordered matrix `M_{J ∪ {i}}(e^z)`
has Schur complement `S(z) = M_ii - b(z)ᵀ M_J(z)⁻¹ b(z)` with respect to `M_J(z)`, where
`b_j = K₀(e^z |x_i - x_j|)`. For `0 < Im z < π/4` and `Re z ≤ 1` the imaginary part of `M(e^z)` is
negative definite (`neg_im_form_ge`), so `det M_J(z) ≠ 0` and `Im S(z) < 0`.

* `differentiableAt_det`: determinants of holomorphic matrix functions are holomorphic;
* sector facts for `k = e^z`: `|Im k| < Re k` for `0 ≤ Im z < π/4`, `|k| ≤ 4` for `Re z ≤ 1`,
  `Im k² > 0` for `0 < Im z < π/2`, `arg k = Im z`;
* `im_form_eq`: for a complex symmetric matrix `M`, `Im(w* M w) = w*(Im M) w`;
* `countable_real_zeros_of_frequently`: the real zeros of a holomorphic function which does not
  vanish just above them are countable;
* `det_ne_zero_of_neg_im_form`, `norm_border_form_le`: a symmetric matrix with negative definite
  imaginary part is invertible, and `|bᵀ N⁻¹ b| ≤ 2π K / Im k²` when `|∑ a_j b_j|² ≤ K ‖field‖²`
  (by (field));
* `norm_log_sub_log_le`, `sq_mul_norm_log_sub_log_le`, `norm_log_sub_log_le_of_small`: for
  `a = s_i - z` with `Im a = -y` and a perturbation `β` with `|β| ≤ Q/y`, the two regimes
  `|β| ≤ |a|/2` (then `|log(a - β) - log a| ≤ 3|β|/(2|a|)`) and `y < √(2Q)` (then a logarithmic
  bound), giving `y² |log(a - β) - log a| ≤ 3Q/2 + 1_{y < √(2Q)} (2LQ + 3√(2Q))`.
-/

open MeasureTheory Filter Topology Set Complex Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

/-! ### Holomorphic matrix functions -/

theorem differentiableAt_det {n : Type*} [Fintype n] [DecidableEq n] {A : ℂ → Matrix n n ℂ}
    {z : ℂ} (hA : ∀ a b, DifferentiableAt ℂ (fun w => A w a b) z) :
    DifferentiableAt ℂ (fun w => (A w).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (DifferentiableAt.fun_finsetProd fun a _ => hA (σ a) a).const_mul _

/-! ### The sector for `k = e^z` -/

theorem abs_exp_im_lt_re {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im < π / 4) :
    |(Complex.exp z).im| < (Complex.exp z).re := by
  rw [Complex.exp_re, Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hs : 0 ≤ Real.sin z.im :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hs]
  have hc : 0 < Real.cos (z.im + π / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at hc
  have h2 : 0 < Real.sqrt 2 / 2 := by positivity
  nlinarith

theorem norm_exp_le_four {z : ℂ} (h : z.re ≤ 1) : ‖Complex.exp z‖ ≤ 4 := by
  rw [Complex.norm_exp]
  calc Real.exp z.re ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 4 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem exp_sq_im_eq (z : ℂ) :
    ((Complex.exp z) ^ 2).im = Real.exp (2 * z.re) * Real.sin (2 * z.im) := by
  rw [sq, ← Complex.exp_add, Complex.exp_im]
  simp only [add_re, add_im]
  ring_nf

theorem exp_sq_im_pos {z : ℂ} (h0 : 0 < z.im) (h1 : z.im < π / 2) :
    0 < ((Complex.exp z) ^ 2).im := by
  rw [exp_sq_im_eq]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Jordan's inequality for `Im k²`: `Im e^{2z} ≥ (4/π) e^{2 Re z} Im z` for `0 ≤ Im z ≤ π/4`. -/
theorem exp_sq_im_ge {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ π / 4) :
    4 / π * Real.exp (2 * z.re) * z.im ≤ ((Complex.exp z) ^ 2).im := by
  rw [exp_sq_im_eq]
  have := Real.mul_le_sin (x := 2 * z.im) (by linarith) (by linarith)
  have he := Real.exp_pos (2 * z.re)
  calc 4 / π * Real.exp (2 * z.re) * z.im = Real.exp (2 * z.re) * (2 / π * (2 * z.im)) := by
        ring
    _ ≤ Real.exp (2 * z.re) * Real.sin (2 * z.im) := mul_le_mul_of_nonneg_left this he.le

theorem arg_exp_eq {z : ℂ} (h0 : -π < z.im) (h1 : z.im ≤ π) : arg (Complex.exp z) = z.im := by
  rw [Complex.arg_exp, toIocMod_eq_self]
  exact ⟨h0, by linarith⟩

/-! ### Complex symmetric matrices -/

/-- For a complex symmetric matrix, `Im(w* M w) = w* (Im M) w`. -/
theorem im_form_eq {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : ∀ a b, M a b = M b a)
    (w : n → ℂ) :
    (∑ a, ∑ b, star (w a) * M a b * w b).im =
      (∑ a, ∑ b, conj (w a) * w b * ((M a b).im : ℂ)).re := by
  set A : ℂ := ∑ a, ∑ b, conj (w a) * w b * ((M a b).re : ℂ) with hA
  set B : ℂ := ∑ a, ∑ b, conj (w a) * w b * ((M a b).im : ℂ) with hB
  have hsplit : ∑ a, ∑ b, star (w a) * M a b * w b = A + I * B := by
    rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [← Complex.re_add_im (M a b)]
    simp only [RCLike.star_def]
    ring
  have hAreal : conj A = A := by
    rw [hA, map_sum]
    simp_rw [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hM b a]
    ring
  have hAim : A.im = 0 := Complex.conj_eq_iff_im.1 hAreal
  rw [hsplit, add_im, hAim, zero_add, Complex.I_mul_im]

/-! ### Real zeros -/

/-- The real zeros of a holomorphic function which does not vanish identically just above
them form a countable set. -/
theorem countable_real_zeros_of_frequently {f : ℂ → ℂ} {U : Set ℂ} {S : Set ℝ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U)
    (hH : ∀ t ∈ S, ∃ᶠ (ε : ℝ) in 𝓝[>] 0, f ((t : ℂ) + (ε : ℂ) * I) ≠ 0)
    (hSU : ∀ t ∈ S, (t : ℂ) ∈ U) :
    {t : ℝ | t ∈ S ∧ f t = 0}.Countable := by
  set Z := {t : ℝ | t ∈ S ∧ f t = 0}
  suffices hsub : Z ⊆ {x ∈ Z | 𝓝[Z ∩ Ioi x] x = ⊥} from
    countable_setOfPred_isolated_right_within.mono hsub
  intro t₀ ht₀
  refine ⟨ht₀, ?_⟩
  obtain ⟨hS, h0⟩ := ht₀
  have han : AnalyticAt ℂ f t₀ := hf.analyticAt (hU.mem_nhds (hSU t₀ hS))
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have htend : Tendsto (fun ε : ℝ => (t₀ : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (t₀ : ℂ)) := by
      have hc : Continuous (fun ε : ℝ => (t₀ : ℂ) + (ε : ℂ) * I) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    obtain ⟨ε, hne, heq⟩ := ((hH t₀ hS).and_eventually (htend.eventually h)).exists
    exact hne heq
  · have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => by simpa using hs⟩
    have h' : ∀ᶠ s : ℝ in 𝓝[≠] t₀, f (s : ℂ) ≠ 0 := htend.eventually h
    rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h'
    refine ⟨u, hu, fun s hs => ?_⟩
    obtain ⟨hsu, hsZ, hst⟩ := hs
    exact hsub ⟨hsu, (show t₀ < s from hst).ne'⟩ hsZ.2

/-! ### The complex point matrix -/

section MarkMat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem markMatC_symm (s : ι → ℝ) (x : ι → Plane) (z : ℂ) (a b : ι) :
    markMatC s x z a b = markMatC s x z b a := by
  unfold markMatC
  simp only [Matrix.of_apply]
  by_cases h : a = b
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, norm_sub_rev]

omit [Fintype ι] in
theorem markMatC_diag (s : ι → ℝ) (x : ι → Plane) (z : ℂ) (a : ι) :
    markMatC s x z a a = (s a : ℂ) - z := by
  simp [markMatC]

omit [Fintype ι] in
theorem markMatC_off (s : ι → ℝ) (x : ι → Plane) (z : ℂ) {a b : ι} (h : a ≠ b) :
    markMatC s x z a b = besselK0C (Complex.exp z * ‖x a - x b‖) := by
  simp [markMatC, h]

omit [Fintype ι] in
/-- The entries of `M(e^z)` are holomorphic in the strip `|Im z| < π/2`. -/
theorem differentiableAt_markMatC (s : ι → ℝ) (x : ι → Plane) {z : ℂ} (hz : |z.im| < π / 2)
    (a b : ι) : DifferentiableAt ℂ (fun w => markMatC s x w a b) z := by
  by_cases h : a = b
  · subst h
    simp only [markMatC_diag]
    fun_prop
  · simp only [markMatC_off s x _ h]
    rcases (norm_nonneg (x a - x b)).lt_or_eq with hρ | hρ
    · have hre : 0 < (Complex.exp z * ((‖x a - x b‖ : ℝ) : ℂ)).re := by
        rw [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.exp_re]
        refine mul_pos (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)) hρ
        · linarith [neg_abs_le z.im]
        · linarith [le_abs_self z.im]
      have hK : DifferentiableAt ℂ besselK0C (Complex.exp z * ((‖x a - x b‖ : ℝ) : ℂ)) :=
        LTFixedRank.differentiableOn_besselK0C.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
      exact DifferentiableAt.comp (g := besselK0C) z hK (Complex.differentiableAt_exp.mul_const _)
    · simp only [← hρ, ofReal_zero, mul_zero]
      exact differentiableAt_const _

omit [Fintype ι] in
/-- On the real axis `M(e^t)` is the real matrix `markMat s x (e^t)`. -/
theorem markMatC_ofReal (s : ι → ℝ) (x : ι → Plane) (t : ℝ) :
    markMatC s x (t : ℂ) = (markMat s x (Real.exp t)).map Complex.ofRealHom := by
  ext a b
  simp only [markMatC, markMat, Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply,
    Matrix.map_apply, Real.log_exp, Complex.ofRealHom_eq_coe]
  split_ifs with h
  · push_cast; ring
  · rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]

end MarkMat

/-! ### Negative definite imaginary part -/

/-- A complex symmetric matrix whose imaginary part is negative definite is invertible. -/
theorem det_ne_zero_of_neg_im_form {κ : Type*} [Fintype κ] [DecidableEq κ] {N : Matrix κ κ ℂ}
    (hsym : ∀ p q, N p q = N q p) {c : ℝ} (hc : 0 < c)
    (hN : ∀ a : κ → ℂ,
      c * ∑ p, ‖a p‖ ^ 2 ≤ -(∑ p, ∑ q, conj (a p) * a q * ((N p q).im : ℂ)).re) :
    N.det ≠ 0 := by
  intro h0
  obtain ⟨a, ha, hNa⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hform : ∑ p, ∑ q, star (a p) * N p q * a q = 0 := by
    have : ∀ p, ∑ q, star (a p) * N p q * a q = star (a p) * (N *ᵥ a) p := by
      intro p
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [this, hNa, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have him := im_form_eq N hsym a
  rw [hform, zero_im] at him
  have h1 := hN a
  rw [← him, neg_zero] at h1
  have hsum0 : 0 ≤ ∑ p, ‖a p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h2 : ∑ p, ‖a p‖ ^ 2 = 0 := le_antisymm (by nlinarith) hsum0
  refine ha (funext fun p => ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg ‖a p‖)).1 h2 p
    (Finset.mem_univ _)
  simpa using this

/-- **The bordering form.** Let `N` have off-diagonal entries `K₀(k|y_p - y_q|)`, diagonal
imaginary parts `-arg k`, and `-a*(Im N)a ≥ c Im(k²)|a|²`, and let `b_p = K₀(k|x₀ - y_p|)`. If
`|Ψ_a(x₀)|² ≤ K ‖Ψ_a‖₂²` for the square integrable fields `Ψ_a = Σ_p a_p K₀(k|· - y_p|)`, then
`|bᵀ N⁻¹ b| ≤ 2π K / Im k²`.

With `u = N⁻¹b`, `bᵀu = Ψ_u(x₀)` and `u*b = u*Nu = Ψ_ū(x₀)`, whose imaginary part is
`-(2π)⁻¹ Im(k²) ‖Ψ_ū‖₂²` by (field); `‖Ψ_u‖₂ = ‖Ψ_ū‖₂`. -/
theorem norm_border_form_le {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℂ} (hk : |k.im| < k.re)
    {y : κ → Plane} (hy : Function.Injective y) {x₀ : Plane} {N : Matrix κ κ ℂ}
    (hoff : ∀ p q, p ≠ q → N p q = besselK0C (k * ‖y p - y q‖))
    (hdiag : ∀ p, (N p p).im = -Complex.arg k) {c K : ℝ} (hc : 0 < c) (hkim : 0 < (k ^ 2).im)
    (hK : 0 ≤ K)
    (hN : ∀ a : κ → ℂ, c * (k ^ 2).im * ∑ p, ‖a p‖ ^ 2 ≤
      -(∑ p, ∑ q, conj (a p) * a q * ((N p q).im : ℂ)).re)
    (hP : ∀ a : κ → ℂ, Integrable (fun z : Plane => ‖∑ j, a j * besselK0C (k * ‖z - y j‖)‖ ^ 2) →
      ‖∑ j, a j * besselK0C (k * ‖x₀ - y j‖)‖ ^ 2 ≤
        K * ∫ z : Plane, ‖∑ j, a j * besselK0C (k * ‖z - y j‖)‖ ^ 2) :
    ‖∑ p, besselK0C (k * ‖x₀ - y p‖) * (N⁻¹ *ᵥ fun q => besselK0C (k * ‖x₀ - y q‖)) p‖ ≤
      2 * π * K / (k ^ 2).im := by
  set b : κ → ℂ := fun q => besselK0C (k * ‖x₀ - y q‖) with hb
  have hsym : ∀ p q, N p q = N q p := by
    intro p q
    by_cases h : p = q
    · rw [h]
    · rw [hoff p q h, hoff q p (Ne.symm h), norm_sub_rev]
  have hdet : N.det ≠ 0 :=
    det_ne_zero_of_neg_im_form hsym (mul_pos hc hkim) hN
  set u := N⁻¹ *ᵥ b with hu
  have hNu : N *ᵥ u = b := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hRHS : 0 ≤ 2 * π * K / (k ^ 2).im := by positivity
  by_cases hu0 : u = 0
  · rw [hu0]
    simpa using hRHS
  -- the field identity for `u`
  set Q := ∫ z : Plane, ‖∑ i, conj (u i) * besselK0C (k * ‖z - y i‖)‖ ^ 2 with hQ
  have hfield := field_identity hk y hy N hoff hdiag u
  have hform : ∑ p, ∑ q, star (u p) * N p q * u q = ∑ p, conj (u p) * b p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∑ q, star (u p) * N p q * u q = star (u p) * (N *ᵥ u) p := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [this, hNu]
    rfl
  have him := im_form_eq N hsym u
  rw [hform] at him
  set V := ∑ p, conj (u p) * b p with hV
  have hVim : V.im = -((2 * π)⁻¹ * (k ^ 2).im * Q) := by rw [him, ← hfield]; ring
  -- positivity of `‖Ψ_ū‖₂²`
  have hsum : 0 < ∑ p, ‖u p‖ ^ 2 := by
    by_contra hneg
    push Not at hneg
    have h0 : ∑ p, ‖u p‖ ^ 2 = 0 := le_antisymm hneg (Finset.sum_nonneg fun p _ => sq_nonneg _)
    refine hu0 (funext fun p => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg ‖u p‖)).1 h0 p
      (Finset.mem_univ _)
    simpa using this
  have hQpos : 0 < Q := by
    have h1 := hN u
    rw [hfield] at h1
    have h2 : 0 < c * (k ^ 2).im * ∑ p, ‖u p‖ ^ 2 := by positivity
    have h3 : 0 < (2 * π)⁻¹ * (k ^ 2).im * Q := h2.trans_le h1
    have h4 : 0 < (2 * π)⁻¹ * (k ^ 2).im := by positivity
    by_contra hQ0
    push Not at hQ0
    nlinarith
  have hint : Integrable (fun z : Plane => ‖∑ i, conj (u i) * besselK0C (k * ‖z - y i‖)‖ ^ 2) := by
    by_contra hni
    rw [hQ, integral_undef hni] at hQpos
    exact lt_irrefl _ hQpos
  have hconj := integral_norm_field_conj hk y hy u
  rw [← hQ] at hconj
  have hint' : Integrable (fun z : Plane => ‖∑ i, u i * besselK0C (k * ‖z - y i‖)‖ ^ 2) := by
    by_contra hni
    rw [integral_undef hni] at hconj
    rw [hconj] at hQpos
    exact lt_irrefl _ hQpos
  -- the centre bounds
  have hPV := hP (fun j => conj (u j)) hint
  have hPW := hP u hint'
  rw [← hconj] at hPW
  have hVeq : ∑ j, conj (u j) * besselK0C (k * ‖x₀ - y j‖) = V := rfl
  rw [hVeq] at hPV
  set W := ∑ j, u j * besselK0C (k * ‖x₀ - y j‖) with hW
  have hβ : (2 * π)⁻¹ * (k ^ 2).im * Q ≤ ‖V‖ := by
    have := Complex.abs_im_le_norm V
    rw [hVim, abs_neg, abs_of_pos (by positivity)] at this
    exact this
  have hQle : (2 * π)⁻¹ * (k ^ 2).im * ((2 * π)⁻¹ * (k ^ 2).im * Q) ≤ K := by
    have h1 : ((2 * π)⁻¹ * (k ^ 2).im * Q) ^ 2 ≤ K * Q :=
      (pow_le_pow_left₀ (by positivity) hβ 2).trans hPV
    have h2 : ((2 * π)⁻¹ * (k ^ 2).im * Q) ^ 2 =
        ((2 * π)⁻¹ * (k ^ 2).im * ((2 * π)⁻¹ * (k ^ 2).im * Q)) * Q := by ring
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 hQpos
  have hWsq : ‖W‖ ^ 2 ≤ (2 * π * K / (k ^ 2).im) ^ 2 := by
    refine hPW.trans ?_
    have hA : 0 < (2 * π)⁻¹ * (k ^ 2).im := by positivity
    have hQ' : Q ≤ K / ((2 * π)⁻¹ * (k ^ 2).im) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc K * Q ≤ K * (K / ((2 * π)⁻¹ * (k ^ 2).im) ^ 2) := mul_le_mul_of_nonneg_left hQ' hK
      _ = (2 * π * K / (k ^ 2).im) ^ 2 := by field_simp
  have hWle : ‖W‖ ≤ 2 * π * K / (k ^ 2).im :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS (by norm_num : (2 : ℕ) ≠ 0)).1 hWsq
  have hbW : ∑ p, b p * u p = W := Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hbW]
  exact hWle

/-! ### The two regimes for the logarithm -/

/-- If `Im a < 0`, `Im(a - β) < 0` and `|β| ≤ |a|/2`, then
`|log(a - β) - log a| ≤ (3/2)|β|/|a|`. -/
theorem norm_log_sub_log_le {a β : ℂ} (ha : a.im < 0) (hS : (a - β).im < 0)
    (hβ : ‖β‖ ≤ ‖a‖ / 2) :
    ‖Complex.log (a - β) - Complex.log a‖ ≤ 3 / 2 * (‖β‖ / ‖a‖) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_im] at ha; exact lt_irrefl _ ha
  have hS0 : a - β ≠ 0 := fun h => by rw [h, zero_im] at hS; exact lt_irrefl _ hS
  have hnorm : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hexp : Complex.exp (Complex.log (a - β) - Complex.log a) = 1 + -(β / a) := by
    rw [Complex.exp_sub, Complex.exp_log hS0, Complex.exp_log ha0]
    field_simp
    ring
  have h1 := Complex.arg_neg_iff.2 hS
  have h2 := Complex.arg_neg_iff.2 ha
  have h3 := Complex.neg_pi_lt_arg (a - β)
  have h4 := Complex.neg_pi_lt_arg a
  have hF : Complex.log (a - β) - Complex.log a = Complex.log (1 + -(β / a)) := by
    rw [← hexp, Complex.log_exp]
    · simp only [sub_im, Complex.log_im]; linarith
    · simp only [sub_im, Complex.log_im]; linarith
  have hε : ‖-(β / a)‖ = ‖β‖ / ‖a‖ := by rw [norm_neg, norm_div]
  rw [hF]
  refine (Complex.norm_log_one_add_half_le_self ?_).trans (le_of_eq (by rw [hε]))
  rw [hε, div_le_iff₀ hnorm]
  linarith

theorem norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  gcongr
  exact abs_le.2 ⟨by linarith [Complex.neg_pi_lt_arg w], Complex.arg_le_pi w⟩

theorem abs_log_le_of_mem_Icc {m M t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hM : 1 ≤ M)
    (ht : m ≤ t) (htM : t ≤ M) : |Real.log t| ≤ -Real.log m + Real.log M := by
  have hlm : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [abs_le]
  constructor
  · have := Real.log_le_log hm ht; linarith
  · have := Real.log_le_log (hm.trans_le ht) htM; linarith

/-- `∫₀^h (A + K 1_{y < η}) ≤ Ah + Kη`. -/
theorem integral_ite_lt_le {A K η h : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hh : 0 ≤ h) :
    ∫ y in (0 : ℝ)..h, (if y < η then A + K else A) ≤ A * h + K * η := by
  have hanti : Antitone fun y : ℝ => if y < η then A + K else A := by
    intro y₁ y₂ hy
    by_cases h2 : y₂ < η
    · simp [h2, hy.trans_lt h2]
    · by_cases h1 : y₁ < η
      · simp [h1, h2, hK]
      · simp [h1, h2]
  have hbound : ∀ a b : ℝ, a ≤ b →
      ∫ y in a..b, (if y < η then A + K else A) ≤ (b - a) * (A + K) := by
    intro a b hab
    calc _ ≤ ∫ y in a..b, (A + K) :=
          intervalIntegral.integral_mono_on hab (hanti.intervalIntegrable) intervalIntegrable_const
            fun y _ => by split_ifs <;> linarith
      _ = (b - a) * (A + K) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  by_cases hηh : η ≤ h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := η) hanti.intervalIntegrable
      hanti.intervalIntegrable]
    have h1 := hbound 0 η hη
    have h2 : ∫ y in η..h, (if y < η then A + K else A) = (h - η) * A := by
      rw [intervalIntegral.integral_congr (g := fun _ => A) fun y hy => by
        rw [uIcc_of_le hηh] at hy
        simp [not_lt.2 hy.1]]
      simp
    rw [h2]
    nlinarith
  · push Not at hηh
    have := hbound 0 h hh
    nlinarith

/-- **The two regimes.** Let `Im a = -y`, `|a| ≤ A`, `Im(a - β) ≤ -m y` and `|β| ≤ Q/y`, with
`0 < y ≤ 1 ≤ A`, `0 < m ≤ 1` and `0 ≤ Q ≤ C₂`. Then `F = log(a - β) - log a` satisfies
`y² |F| ≤ (3/2) Q + 1_{y < √(2Q)} (2 L Q + 3 √(2Q))`, `L = -log m + log(A + C₂) + log A + 2π`.

If `|β| ≤ |a|/2`, then `|F| ≤ (3/2)|β|/|a| ≤ (3/2) Q/y²`. Otherwise `y/2 ≤ |a|/2 < Q/y`, so
`y² < 2Q`, and `|F| ≤ |log |a - β|| + |log |a|| + 2π ≤ L - 3 log y` from `m y ≤ |a - β| ≤
(A + C₂)/y` and `y ≤ |a| ≤ A`; finally `y |log y| ≤ 1`. -/
theorem sq_mul_norm_log_sub_log_le {a β : ℂ} {y m A Q C₂ : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (ha : a.im = -y) (hA : ‖a‖ ≤ A) (hA1 : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (hS : (a - β).im ≤ -(m * y)) (hQ : 0 ≤ Q) (hQC : Q ≤ C₂) (hβ : ‖β‖ ≤ Q / y) :
    y ^ 2 * ‖Complex.log (a - β) - Complex.log a‖ ≤
      3 / 2 * Q + (if y < Real.sqrt (2 * Q) then
        2 * (-Real.log m + Real.log (A + C₂) + Real.log A + 2 * π) * Q +
          3 * Real.sqrt (2 * Q) else 0) := by
  set L := -Real.log m + Real.log (A + C₂) + Real.log A + 2 * π with hL
  have hlm : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hlAC : 0 ≤ Real.log (A + C₂) := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := by rw [hL]; linarith [Real.pi_pos]
  have hif0 : 0 ≤ (if y < Real.sqrt (2 * Q) then 2 * L * Q + 3 * Real.sqrt (2 * Q) else 0) := by
    split_ifs <;> positivity
  have haim : a.im < 0 := by rw [ha]; linarith
  have hSim : (a - β).im < 0 := by nlinarith
  have hay : y ≤ ‖a‖ := by
    have := Complex.abs_im_le_norm a
    rwa [ha, abs_neg, abs_of_pos hy] at this
  have ha0 : 0 < ‖a‖ := hy.trans_le hay
  by_cases hreg : ‖β‖ ≤ ‖a‖ / 2
  · have h1 := norm_log_sub_log_le haim hSim hreg
    have h2 : ‖β‖ / ‖a‖ ≤ Q / y / y := by
      calc ‖β‖ / ‖a‖ ≤ (Q / y) / ‖a‖ := div_le_div_of_nonneg_right hβ ha0.le
        _ ≤ Q / y / y := div_le_div_of_nonneg_left (by positivity) hy hay
    have h3 : y ^ 2 * ‖Complex.log (a - β) - Complex.log a‖ ≤ 3 / 2 * Q := by
      calc y ^ 2 * ‖Complex.log (a - β) - Complex.log a‖ ≤ y ^ 2 * (3 / 2 * (Q / y / y)) :=
            mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
        _ = 3 / 2 * Q := by field_simp
    linarith
  · push Not at hreg
    have hy2 : y ^ 2 < 2 * Q := by
      have : y / 2 < Q / y := by linarith
      rw [lt_div_iff₀ hy] at this
      nlinarith
    have hyη : y < Real.sqrt (2 * Q) := Real.lt_sqrt_of_sq_lt hy2
    simp only [hyη, ↓reduceIte]
    -- the crude bound
    have hlogy : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
    have hSlo : m * y ≤ ‖a - β‖ := by
      have := Complex.abs_im_le_norm (a - β)
      rw [abs_of_neg hSim] at this
      linarith
    have hShi : ‖a - β‖ ≤ (A + C₂) / y := by
      rw [le_div_iff₀ hy]
      have h1 : ‖a - β‖ ≤ A + Q / y := (norm_sub_le _ _).trans (by linarith)
      have h2 : (A + Q / y) * y ≤ A + C₂ := by
        rw [add_mul, div_mul_cancel₀ _ hy.ne']
        nlinarith
      nlinarith
    have hlS : |Real.log ‖a - β‖| ≤ -Real.log (m * y) + Real.log ((A + C₂) / y) :=
      abs_log_le_of_mem_Icc (by positivity) (by nlinarith) (by rw [le_div_iff₀ hy]; linarith)
        hSlo hShi
    have hla : |Real.log ‖a‖| ≤ -Real.log y + Real.log A :=
      abs_log_le_of_mem_Icc hy hy1 hA1 hay hA
    rw [Real.log_mul hm.ne' hy.ne', Real.log_div (by linarith) hy.ne'] at hlS
    have hF : ‖Complex.log (a - β) - Complex.log a‖ ≤ L - 3 * Real.log y := by
      calc ‖Complex.log (a - β) - Complex.log a‖
          ≤ ‖Complex.log (a - β)‖ + ‖Complex.log a‖ := norm_sub_le _ _
        _ ≤ (|Real.log ‖a - β‖| + π) + (|Real.log ‖a‖| + π) :=
            add_le_add (norm_log_le _) (norm_log_le _)
        _ ≤ L - 3 * Real.log y := by rw [hL]; linarith
    have hyl : -(y * Real.log y) ≤ 1 := by
      have := Real.abs_log_mul_self_lt y hy hy1
      rw [abs_lt] at this
      linarith
    have hsq : 0 ≤ Real.sqrt (2 * Q) := Real.sqrt_nonneg _
    calc y ^ 2 * ‖Complex.log (a - β) - Complex.log a‖ ≤ y ^ 2 * (L - 3 * Real.log y) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = y ^ 2 * L + 3 * y * (-(y * Real.log y)) := by ring
      _ ≤ 2 * Q * L + 3 * Real.sqrt (2 * Q) * 1 := by
          have h1 : y ^ 2 * L ≤ 2 * Q * L := mul_le_mul_of_nonneg_right hy2.le hL0
          have h2 : 0 ≤ -(y * Real.log y) := by nlinarith
          have h3 : 3 * y * (-(y * Real.log y)) ≤ 3 * Real.sqrt (2 * Q) * 1 :=
            mul_le_mul (by linarith) hyl h2 (by positivity)
          linarith
      _ ≤ 3 / 2 * Q + (2 * L * Q + 3 * Real.sqrt (2 * Q)) := by nlinarith

/-- At a height `y` with `Q/y ≤ y/2` only the first regime occurs. -/
theorem norm_log_sub_log_le_of_small {a β : ℂ} {y m Q : ℝ} (hy : 0 < y) (ha : a.im = -y)
    (hm : 0 < m) (hS : (a - β).im ≤ -(m * y)) (hβ : ‖β‖ ≤ Q / y) (hQ : Q / y ≤ y / 2) :
    ‖Complex.log (a - β) - Complex.log a‖ ≤ 3 / 2 * Q / y ^ 2 := by
  have haim : a.im < 0 := by rw [ha]; linarith
  have hSim : (a - β).im < 0 := by nlinarith
  have hay : y ≤ ‖a‖ := by
    have := Complex.abs_im_le_norm a
    rwa [ha, abs_neg, abs_of_pos hy] at this
  have ha0 : 0 < ‖a‖ := hy.trans_le hay
  have hreg : ‖β‖ ≤ ‖a‖ / 2 := by linarith
  have hQ0 : 0 ≤ Q / y := (norm_nonneg _).trans hβ
  refine (norm_log_sub_log_le haim hSim hreg).trans ?_
  calc 3 / 2 * (‖β‖ / ‖a‖) ≤ 3 / 2 * ((Q / y) / y) := by
        have : ‖β‖ / ‖a‖ ≤ Q / y / y :=
          (div_le_div_of_nonneg_right hβ ha0.le).trans (div_le_div_of_nonneg_left hQ0 hy hay)
        linarith
    _ = 3 / 2 * Q / y ^ 2 := by field_simp

end LTSmallExp.Local
