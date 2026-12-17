import LTSmallExp.Local.Matrix.StripIndex
import LTSmallExp.Local.Matrix.StripSchur
import LTSmallExp.Trace.Gap

/-!
# The Schur complement in the strip: holomorphy, boundary values and bounds
(paper, Section 4, lines 641–668)

For marks `s`, points `x`, a finite set `J` and `i ∉ J`, let
`S(z) = M_ii(e^z) - b(z)ᵀ M_J(e^z)⁻¹ b(z)` (`schurZ`) be the Schur complement of `i` against `J`
in `M(e^z)`, `b_j = K₀(e^z |x_i - x_j|)`. In the region `0 < Im z < π/4`, `Re z ≤ 1`, with
`k = e^z` and `csep`-separated points:

* `detZ_ne_zero`, `schurZ_im_le`: `det M_K(e^z) ≠ 0` for every `K`, and
  `Im S(z) ≤ -c Im k²` (the form of `M_{J ∪ {i}}` at the vector `e_i - M_J⁻¹ b`);
* `differentiableAt_schurZ`: `S = det M_{J ∪ {i}} / det M_J` is holomorphic where
  `det M_J ≠ 0`;
* `schurZ_ofReal`, `detZ_ofReal`, `subIdx_insert_sub_eq`: on the real axis `S(t)` is the real
  Schur complement of `M(e^t)`, and `n₊(M_{J ∪ {i}}(e^t)) - n₊(M_J(e^t)) = 1_{S(t) > 0}`;
* `norm_schurZ_sub_le`: `|M_ii - S(z)| = |bᵀ M_J⁻¹ b| ≤ 2π C |k|² e^{-2 Re(k) D} / Im k²` when
  `|x_i - x_j| ≥ D` for `j ∈ J` (by `norm_border_form_le` and the bound for exterior fields).
-/

open MeasureTheory Filter Topology Set Complex Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

/-- The conclusion of `neg_im_form_ge` with the constant `c`. -/
def NegImForm (csep c : ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (y : κ → Plane), (∀ i j, i ≠ j → csep ≤ ‖y i - y j‖) →
    ∀ k : ℂ, |k.im| < k.re → ‖k‖ ≤ 4 → 0 ≤ (k ^ 2).im → ∀ M : Matrix κ κ ℂ,
      (∀ i j, i ≠ j → M i j = besselK0C (k * ‖y i - y j‖)) →
      (∀ i, (M i i).im = -Complex.arg k) → ∀ a : κ → ℂ,
        c * (k ^ 2).im * ∑ i, ‖a i‖ ^ 2 ≤
          -(∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ)).re

/-- The conclusion of `norm_sq_field_center_le` with the constants `c₁` and `C`. -/
def FieldCentre (c₁ C : ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (y : κ → Plane) (x₀ : Plane) (D : ℝ) (k : ℂ) (c : κ → ℂ),
    0 < D → (∀ j, D ≤ ‖x₀ - y j‖) → 0 < k.re → |k.im| ≤ c₁ * k.re → 1 ≤ ‖k‖ * D →
    Integrable (fun z : Plane => ‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2) →
    ‖∑ j, c j * besselK0C (k * ‖x₀ - y j‖)‖ ^ 2 ≤
      C * ‖k‖ ^ 2 * Real.exp (-(2 * k.re * D)) *
        ∫ z : Plane, ‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2

/-- Boundary values of `arg` from the lower half-plane at a nonzero real point. -/
theorem tendsto_arg_of_tendsto_real {g : ℝ → ℂ} {w : ℝ} (hw : w ≠ 0)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 (w : ℂ))) (hgim : ∀ᶠ y in 𝓝[>] (0 : ℝ), (g y).im < 0) :
    Tendsto (fun y => Complex.arg (g y)) (𝓝[>] 0) (𝓝 (if 0 < w then 0 else -π)) := by
  rcases hw.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, ↓reduceIte]
    have h := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (w : ℂ))
      (by simpa using hneg) (by simp)
    exact h.comp (tendsto_nhdsWithin_iff.2 ⟨hg, hgim⟩)
  · simp only [hpos, ↓reduceIte]
    have hslit : (w : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hpos
    have h := (Complex.continuousAt_arg hslit).tendsto
    rw [Complex.arg_ofReal_of_nonneg hpos.le] at h
    exact h.comp hg

/-- Boundary values of `Im (log g₁ - log g₂)` from the lower half-plane. -/
theorem tendsto_im_log_sub_log {g₁ g₂ : ℝ → ℂ} {w₁ w₂ : ℝ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hg₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 (w₁ : ℂ))) (hg₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 (w₂ : ℂ)))
    (h₁ : ∀ᶠ y in 𝓝[>] (0 : ℝ), (g₁ y).im < 0) (h₂ : ∀ᶠ y in 𝓝[>] (0 : ℝ), (g₂ y).im < 0) :
    Tendsto (fun y => (Complex.log (g₁ y) - Complex.log (g₂ y)).im) (𝓝[>] 0)
      (𝓝 (π * ((if 0 < w₁ then 1 else 0) - (if 0 < w₂ then 1 else 0)))) := by
  have h := (tendsto_arg_of_tendsto_real hw₁ hg₁ h₁).sub (tendsto_arg_of_tendsto_real hw₂ hg₂ h₂)
  simp only [Complex.sub_im, Complex.log_im]
  convert h using 2
  split_ifs <;> ring

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `S(z)`, the Schur complement of `i` against `J` in `M(e^z)`. -/
def schurZ (s : ι → ℝ) (x : ι → Plane) (J : Finset ι) (i : ι) (z : ℂ) : ℂ :=
  schurCompl (markMatC s x z) J i

/-- `det M_K(e^z)`. -/
def detZ (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) (z : ℂ) : ℂ :=
  ((markMatC s x z).submatrix (Subtype.val : K → ι) Subtype.val).det

omit [Fintype ι] in
theorem differentiableAt_detZ (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) {z : ℂ}
    (hz : |z.im| < π / 2) : DifferentiableAt ℂ (detZ s x K) z :=
  differentiableAt_det fun p q => differentiableAt_markMatC s x hz p q

omit [Fintype ι] in
/-- The data of `M_K(e^z)` in the form required by (field) and `neg_im_form_ge`. -/
theorem markMatC_submatrix_off (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) (z : ℂ) (p q : K)
    (hpq : p ≠ q) :
    (markMatC s x z).submatrix (Subtype.val : K → ι) Subtype.val p q =
      besselK0C (Complex.exp z * ‖x p - x q‖) :=
  markMatC_off s x z fun h => hpq (Subtype.ext h)

omit [Fintype ι] in
theorem markMatC_submatrix_diag_im (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) {z : ℂ}
    (h0 : -π < z.im) (h1 : z.im ≤ π) (p : K) :
    ((markMatC s x z).submatrix (Subtype.val : K → ι) Subtype.val p p).im =
      -Complex.arg (Complex.exp z) := by
  rw [Matrix.submatrix_apply, markMatC_diag, arg_exp_eq h0 h1]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem sep_val {csep : ℝ} {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖)
    (K : Finset ι) : ∀ p q : K, p ≠ q → csep ≤ ‖x p - x q‖ :=
  fun p q hpq => hsep p q fun h => hpq (Subtype.ext h)

omit [Fintype ι] in
/-- In the region `0 < Im z < π/4`, `Re z ≤ 1`, every principal submatrix of `M(e^z)` is
invertible. -/
theorem detZ_ne_zero {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) (K : Finset ι) {z : ℂ}
    (hy0 : 0 < z.im) (hy1 : z.im < π / 4) (hx1 : z.re ≤ 1) : detZ s x K z ≠ 0 := by
  have hk : |(Complex.exp z).im| < (Complex.exp z).re := abs_exp_im_lt_re hy0.le hy1
  have hk4 : ‖Complex.exp z‖ ≤ 4 := norm_exp_le_four hx1
  have hkim : 0 < ((Complex.exp z) ^ 2).im := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
  refine det_ne_zero_of_neg_im_form (fun p q => markMatC_symm s x z p q) (mul_pos hc hkim) ?_
  exact hN (fun p : K => x p) (sep_val hsep K) _ hk hk4 hkim.le _
    (markMatC_submatrix_off s x K z)
    (markMatC_submatrix_diag_im s x K (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

/-- `Im S(z) ≤ -c Im k²` in the region. -/
theorem schurZ_im_le {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι} {i : ι}
    (hi : i ∉ J) {z : ℂ} (hy0 : 0 < z.im) (hy1 : z.im < π / 4) (hx1 : z.re ≤ 1) :
    (schurZ s x J i z).im ≤ -(c * ((Complex.exp z) ^ 2).im) := by
  set X := markMatC s x z with hX
  have hJ : (X.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0 :=
    detZ_ne_zero hc hN hsep J hy0 hy1 hx1
  have hk : |(Complex.exp z).im| < (Complex.exp z).re := abs_exp_im_lt_re hy0.le hy1
  have hk4 : ‖Complex.exp z‖ ≤ 4 := norm_exp_le_four hx1
  have hkim : 0 < ((Complex.exp z) ^ 2).im := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
  have him := im_form_eq (X.submatrix (Subtype.val : ↥(insert i J) → ι) Subtype.val)
    (fun p q => markMatC_symm s x z p q) (fun a => schurVec X J i a)
  have hneg := hN (fun p : ↥(insert i J) => x p) (sep_val hsep _) _ hk hk4 hkim.le _
    (markMatC_submatrix_off s x _ z)
    (markMatC_submatrix_diag_im s x _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    (fun a => schurVec X J i a)
  simp only [Matrix.submatrix_apply] at him hneg
  rw [schurCompl_eq_form hi hJ] at him
  have hone : 1 ≤ ∑ a : ↥(insert i J), ‖schurVec X J i a‖ ^ 2 := by
    have h1 : ‖schurVec X J i ((⟨i, Finset.mem_insert_self i J⟩ : ↥(insert i J)) : ι)‖ ^ 2 = 1 := by
      simp [schurVec]
    rw [← h1]
    exact Finset.single_le_sum (f := fun a : ↥(insert i J) => ‖schurVec X J i a‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  have hS : (schurZ s x J i z).im = (schurCompl X J i).im := rfl
  rw [hS, him]
  have hck : 0 < c * ((Complex.exp z) ^ 2).im := mul_pos hc hkim
  nlinarith

/-- Schur's formula: `S = det M_{J ∪ {i}} / det M_J` where `det M_J ≠ 0`. -/
theorem schurZ_eq_div {s : ι → ℝ} {x : ι → Plane} {J : Finset ι} {i : ι} (hi : i ∉ J) {z : ℂ}
    (hJ : detZ s x J z ≠ 0) : schurZ s x J i z = detZ s x (insert i J) z / detZ s x J z := by
  rw [detZ, detZ, det_insert_eq_mul_schurCompl _ hi hJ]
  exact (mul_div_cancel_left₀ (schurCompl (markMatC s x z) J i) hJ).symm

theorem differentiableAt_schurZ (s : ι → ℝ) (x : ι → Plane) {J : Finset ι} {i : ι} (hi : i ∉ J)
    {z : ℂ} (hz : |z.im| < π / 2) (hJ : detZ s x J z ≠ 0) :
    DifferentiableAt ℂ (schurZ s x J i) z := by
  have hD := differentiableAt_detZ s x J hz
  have hP := differentiableAt_detZ s x (insert i J) hz
  have hev : schurZ s x J i =ᶠ[𝓝 z] fun w => detZ s x (insert i J) w / detZ s x J w := by
    filter_upwards [hD.continuousAt.eventually_ne hJ] with w hw
    exact schurZ_eq_div hi hw
  exact (hP.div hD hJ).congr_of_eventuallyEq hev

/-- On the real axis `S(t)` is the real Schur complement of `M(e^t)`. -/
theorem schurZ_ofReal (s : ι → ℝ) (x : ι → Plane) (J : Finset ι) (i : ι) (t : ℝ) :
    schurZ s x J i (t : ℂ) = ((schurCompl (markMat s x (Real.exp t)) J i : ℝ) : ℂ) := by
  rw [schurZ, markMatC_ofReal, schurCompl_map]
  rfl

omit [Fintype ι] in
theorem detZ_ofReal (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) (t : ℝ) :
    detZ s x K (t : ℂ) =
      (((markMat s x (Real.exp t)).submatrix (Subtype.val : K → ι) Subtype.val).det : ℂ) := by
  rw [detZ, markMatC_ofReal, Matrix.submatrix_map]
  exact (RingHom.map_det Complex.ofRealHom _).symm

/-- `n₊(M_{J ∪ {i}}(e^t)) - n₊(M_J(e^t)) = 1_{S(t) > 0}` where `det M_J(e^t) ≠ 0`. -/
theorem subIdx_insert_sub_eq {s : ι → ℝ} {x : ι → Plane} {J : Finset ι} {i : ι} (hi : i ∉ J)
    {t : ℝ}
    (hJ : ((markMat s x (Real.exp t)).submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) :
    subIdx (markMat s x (Real.exp t)) (insert i J) - subIdx (markMat s x (Real.exp t)) J =
      if 0 < schurCompl (markMat s x (Real.exp t)) J i then 1 else 0 := by
  have hX : (markMat s x (Real.exp t)).IsHermitian := Trace.markMatrix_isHermitian s x _
  rw [subIdx_insert_eq hX hi hJ]
  ring

omit [Fintype ι] in
/-- The real points `t ≤ 1` where `det M_K(e^t) = 0` form a countable set. -/
theorem countable_detZ_zero {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) (K : Finset ι) :
    {t : ℝ | t ∈ Iic (1 : ℝ) ∧ detZ s x K t = 0}.Countable := by
  refine countable_real_zeros_of_frequently (U := {z : ℂ | |z.im| < π / 2}) ?_ ?_ ?_ ?_
  · exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  · intro z hz
    exact (differentiableAt_detZ s x K hz).differentiableWithinAt
  · intro t ht
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 4)] with ε hε
    exact detZ_ne_zero hc hN hsep K (by simpa using hε.1) (by simpa using hε.2)
      (by simpa using ht)
  · intro t _
    simp [Real.pi_pos]

theorem tendsto_ofReal_add_mul_I (t : ℝ) :
    Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
  have hc : Continuous (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Boundary values of `Im (log S(z) - log (s_i - z))` at a real point `t ≤ 1` off the zeros of
`det M_J`, `det M_{J ∪ {i}}` and off `s_i`. -/
theorem tendsto_im_log_schurZ {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι} {i : ι}
    (hi : i ∉ J) {t : ℝ} (ht : t ≤ 1) (hJ : detZ s x J t ≠ 0) (hP : detZ s x (insert i J) t ≠ 0)
    (hσ : t ≠ s i) :
    Tendsto (fun y : ℝ => (Complex.log (schurZ s x J i ((t : ℂ) + (y : ℂ) * I)) -
        Complex.log ((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I))).im) (𝓝[>] 0)
      (𝓝 (π * ((if 0 < schurCompl (markMat s x (Real.exp t)) J i then 1 else 0) -
        (if t < s i then 1 else 0)))) := by
  set Sr := schurCompl (markMat s x (Real.exp t)) J i with hSr_def
  have hSr : Sr ≠ 0 := by
    intro h0
    have h := schurZ_eq_div hi hJ
    rw [schurZ_ofReal, ← hSr_def, h0, Complex.ofReal_zero, eq_comm, div_eq_zero_iff] at h
    tauto
  have hS : Tendsto (fun y : ℝ => schurZ s x J i ((t : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (Sr : ℂ)) := by
    rw [hSr_def, ← schurZ_ofReal]
    exact ((differentiableAt_schurZ s x hi (by simp [Real.pi_pos]) hJ).continuousAt.tendsto).comp
      (tendsto_ofReal_add_mul_I t)
  have hσt : Tendsto (fun y : ℝ => (s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 ((s i - t : ℝ) : ℂ)) := by
    have h := (tendsto_const_nhds (x := (s i : ℂ))).sub (tendsto_ofReal_add_mul_I t)
    simpa using h
  have h₁ : ∀ᶠ (y : ℝ) in 𝓝[>] 0, (schurZ s x J i ((t : ℂ) + (y : ℂ) * I)).im < 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 4)] with y hy
    have hy0 : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simpa using hy.1
    have hy1 : ((t : ℂ) + (y : ℂ) * I).im < π / 4 := by simpa using hy.2
    have h := schurZ_im_le (s := s) hc hN hsep hi hy0 hy1 (by simpa using ht)
    have hk := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
    nlinarith [mul_pos hc hk]
  have h₂ : ∀ᶠ (y : ℝ) in 𝓝[>] 0, ((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    simpa using hy'
  have h := tendsto_im_log_sub_log hSr (sub_ne_zero.2 hσ.symm) hS hσt h₁ h₂
  simpa [sub_pos] using h

omit [Fintype ι] in
/-- `M_ii(e^z) - S(z) = bᵀ M_J(e^z)⁻¹ b` with `b_j = K₀(e^z |x_i - x_j|)`. -/
theorem sub_schurZ_eq (s : ι → ℝ) (x : ι → Plane) {J : Finset ι} {i : ι} (hi : i ∉ J) (z : ℂ) :
    ((s i : ℂ) - z) - schurZ s x J i z =
      ∑ p : J, besselK0C (Complex.exp z * ‖x i - x p‖) *
        (((markMatC s x z).submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ *ᵥ
          fun q : J => besselK0C (Complex.exp z * ‖x i - x q‖)) p := by
  have hne : ∀ p : J, i ≠ (p : ι) := fun p h => hi (h ▸ p.2)
  simp only [schurZ, schurCompl, markMatC_diag, sub_sub_cancel, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [markMatC_off s x z (hne p), markMatC_off s x z (hne q).symm, norm_sub_rev (x q) (x i)]
  ring

omit [Fintype ι] in
/-- `|M_ii(e^z) - S(z)| ≤ 2π C_P |k|² e^{-2 Re(k) D} / Im k²` when `|x_i - x_j| ≥ D` on `J`. -/
theorem norm_sub_schurZ_le {csep cN c₁ CP : ℝ} (hcsep : 0 < csep) (hcN : 0 < cN)
    (hNeg : NegImForm csep cN) (hCP : 0 < CP) (hField : FieldCentre c₁ CP) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι} {i : ι}
    (hi : i ∉ J) {D : ℝ} (hD : 0 < D) (hDJ : ∀ j ∈ J, D ≤ ‖x i - x j‖) {z : ℂ}
    (hy0 : 0 < z.im) (hy1 : z.im < π / 4) (hx1 : z.re ≤ 1)
    (hc₁ : |(Complex.exp z).im| ≤ c₁ * (Complex.exp z).re) (hkD : 1 ≤ ‖Complex.exp z‖ * D) :
    ‖((s i : ℂ) - z) - schurZ s x J i z‖ ≤
      2 * π * (CP * ‖Complex.exp z‖ ^ 2 * Real.exp (-(2 * (Complex.exp z).re * D))) /
        ((Complex.exp z) ^ 2).im := by
  rw [sub_schurZ_eq s x hi z]
  have hk : |(Complex.exp z).im| < (Complex.exp z).re := abs_exp_im_lt_re hy0.le hy1
  have hk4 : ‖Complex.exp z‖ ≤ 4 := norm_exp_le_four hx1
  have hkim : 0 < ((Complex.exp z) ^ 2).im := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
  have hkre : 0 < (Complex.exp z).re := (abs_nonneg _).trans_lt hk
  have hinj : Function.Injective (fun p : J => x p) := by
    intro p q hpq
    by_contra hne
    have h := sep_val hsep J p q hne
    have hpq' : x p = x q := hpq
    rw [hpq', sub_self, norm_zero] at h
    linarith
  have hd := markMatC_submatrix_diag_im s x J (z := z) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  refine norm_border_form_le hk hinj (markMatC_submatrix_off s x J z) hd hcN hkim
    (by positivity) ?_ ?_
  · exact hNeg (fun p : J => x p) (sep_val hsep J) _ hk hk4 hkim.le _
      (markMatC_submatrix_off s x J z) hd
  · intro a ha
    exact hField (fun p : J => x p) (x i) D (Complex.exp z) a hD (fun p => hDJ p p.2) hkre hc₁
      hkD ha

end Schur

end LTSmallExp.Local
