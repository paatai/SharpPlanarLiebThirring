import LTSmallExp.Local.Matrix.Decouple
import LTSmallExp.Local.Matrix.CompareTools
import LTSmallExp.Trace.Semicontinuity

/-!
# The comparison of the drops (paper, lines 601–623)

Along the segment `A_τ = (M − P) + τ (S − M)`, `τ ∈ [0, 1]`, between the point matrix `M(e^z)`
and the Schur complement `S(z)` of the cores, the drop
`f_τ(z) = log det A_τ − log det (A_τ)_{Jᶜ}` is holomorphic on a rectangle
`[log a, log a'] × (0, h)`, with
`∂_τ f_τ = tr(A_τ⁻¹ K) − tr(((A_τ)_{Jᶜ})⁻¹ K_{Jᶜ})`, `K = S − M`.
By block inversion this is at most `2 |J| ‖K‖ / c` when `Im A_τ ≤ −c`. Here `Im (M − P) ≤ −κ Im z`
by (field), and the imaginary part of `K` is at most `(κ/2) Im z` by reflection and Cauchy's
estimate, so `‖f_1 − f_0‖ ≤ 4 |J| ‖K‖ / (κ Im z)`. On the real axis `Im f_τ` tends to `π` times the
drop of the positive index, and the contour estimate bounds the difference of the integrals of the
two drops.

## Main statements

* `CompareCore.abs_integral_dropIdx_sub_le`: the contour estimate for the difference of two drops.
* `CompareCore.compare_of_schur`: (compare), given the output of the Schur reduction.
-/

open MeasureTheory Filter Topology Set Complex Matrix
open scoped ComplexConjugate Real Matrix.Norms.L2Operator
open LTFixedRank.Exps (r)

noncomputable section

namespace LTSmallExp.Local

namespace CompareCore

/-! ### The drop of the index -/

section Drop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The drop `n₊(X) − n₊(X_{Jᶜ})` of the positive index. -/
def dropIdx (X : Matrix ι ι ℝ) (J : Finset ι) : ℝ := posIdx X - subIdx X Jᶜ

/-- By interlacing, `0 ≤ n₊(X) − n₊(X_{Jᶜ}) ≤ |J|`. -/
theorem dropIdx_mem {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (J : Finset ι) :
    0 ≤ dropIdx X J ∧ dropIdx X J ≤ J.card := by
  have hb := posIdx_submatrix_le hX (Subtype.val_injective (p := (· ∈ Jᶜ)))
  have hb' := posIdx_le_submatrix_add hX (Subtype.val_injective (p := (· ∈ Jᶜ)))
  have hS : J.card + Jᶜ.card = Fintype.card ι := Finset.card_add_card_compl J
  have e : ((Fintype.card ι - Fintype.card ↥Jᶜ : ℕ) : ℝ) = J.card := by
    rw [Fintype.card_coe, ← hS, Nat.add_sub_cancel]
  rw [e] at hb'
  unfold dropIdx subIdx
  constructor <;> linarith

/-- A perturbation supported in `J × J` does not change the block on `Jᶜ`. -/
theorem subIdx_sub_compl {X P : Matrix ι ι ℝ} {J : Finset ι}
    (hPJ : ∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) : subIdx (X - P) Jᶜ = subIdx X Jᶜ := by
  unfold subIdx
  congr 1
  ext i j
  have hP : P i j = 0 := by
    by_contra h
    exact Finset.mem_compl.1 i.2 (hPJ _ _ h).1
  simp [hP]

/-- The drop `log det A − log det A_{Jᶜ}` of the trace-log. -/
def dropLog (A : Matrix ι ι ℂ) (J : Finset ι) : ℂ :=
  logDet A - logDet (A.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)

end Drop

/-! ### The segment between the two matrices -/

section Segment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If `Im A₀ ≤ −c₁` and `|Im ⟨u, K u⟩| ≤ c₂ ‖u‖²`, then `Im (A₀ + τK) ≤ −(c₁ − c₂)` for
`τ ∈ [0, 1]`. -/
theorem imNeg_add_smul {A₀ K : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : ImNeg c₁ A₀)
    (hK : ∀ u : ι → ℂ, |(star u ⬝ᵥ (K *ᵥ u)).im| ≤ c₂ * (star u ⬝ᵥ u).re) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ImNeg (c₁ - c₂) (A₀ + (τ : ℂ) • K) := by
  intro u
  have h1 := hA u
  have h2 := hK u
  have h3 : τ * (star u ⬝ᵥ (K *ᵥ u)).im ≤ |(star u ⬝ᵥ (K *ᵥ u)).im| := by
    calc τ * (star u ⬝ᵥ (K *ᵥ u)).im ≤ τ * |(star u ⬝ᵥ (K *ᵥ u)).im| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hτ.1
      _ ≤ |(star u ⬝ᵥ (K *ᵥ u)).im| := mul_le_of_le_one_left (abs_nonneg _) hτ.2
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_im,
    smul_eq_mul, Complex.im_ofReal_mul]
  linarith

/-- **The derivative along the segment** (paper, lines 620–629): if `Im (A₀ + τK) ≤ −c < 0` for
`τ ∈ [0, 1]`, then `‖dropLog(A₀ + K) − dropLog(A₀)‖ ≤ 2 |J| ‖K‖ / c`. -/
theorem norm_dropLog_sub_le {A₀ K : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ImNeg c (A₀ + (τ : ℂ) • K)) (J : Finset ι) :
    ‖dropLog (A₀ + K) J - dropLog A₀ J‖ ≤ 2 * J.card * ‖K‖ / c := by
  have hF : ∀ τ : ℝ, ∀ i j, HasDerivAt (fun t : ℝ => (A₀ + (t : ℂ) • K) i j) (K i j) τ := by
    intro τ i j
    have h := (((hasDerivAt_id τ).ofReal_comp).mul_const (K i j)).const_add (A₀ i j)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id, Complex.ofReal_one,
      one_mul] using h
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => dropLog (A₀ + (t : ℂ) • K) J)
      (((A₀ + (τ : ℂ) • K)⁻¹ * K).trace -
        (((A₀ + (τ : ℂ) • K).submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)⁻¹ *
          K.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val).trace) τ := by
    intro τ hτ
    have h1 := hasDerivAt_logDet_comp_real hc (hF τ) (hseg τ hτ)
    have h2 := hasDerivAt_logDet_comp_real (F := fun t : ℝ =>
        (A₀ + (t : ℂ) • K).submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)
      (F' := K.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val) hc (fun i j => hF τ i.1 j.1)
      ((hseg τ hτ).submatrix Subtype.val_injective)
    exact h1.sub h2
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (f := fun t : ℝ => dropLog (A₀ + (t : ℂ) • K) J) (C := 2 * J.card * ‖K‖ / c)
    (fun τ hτ => (hderiv τ hτ).hasDerivWithinAt)
    (fun τ hτ => CompareTools.norm_trace_inv_sub_le hc (hseg τ (Ico_subset_Icc_self hτ)) J K)
    1 (right_mem_Icc.2 zero_le_one)
  simpa only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero, sub_zero,
    mul_one] using h

end Segment

/-! ### Boundary values -/

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A holomorphic family of matrices on a connected open set, invertible at one point and real on
the real axis, is invertible at almost every real point of the set. -/
theorem ae_det_ne_zero_of_isOpen {F : ℂ → Matrix ι ι ℂ} {Y : ℝ → Matrix ι ι ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hdet : (F z₀).det ≠ 0) (hFY : ∀ t : ℝ, (t : ℂ) ∈ U → F t = (Y t).map Complex.ofReal) :
    ∀ᵐ t : ℝ, (t : ℂ) ∈ U → (Y t).det ≠ 0 := by
  have h0 := volume_det_eq_zero hU hUc hF hz₀ hdet
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) h0
  simp only [not_imp, not_not] at ht
  refine ⟨ht.1, ?_⟩
  rw [hFY t ht.1, TraceLog.det_map_ofReal, ht.2, Complex.ofReal_zero]

/-- Boundary values of the imaginary part of the drop: if `F(t + iy) → Y` as `y ↓ 0`, with
`Im F ≤ 0` and `Y` real symmetric with `Y` and `Y_{Jᶜ}` invertible, then
`Im dropLog(F(t + iy)) → π (n₊(Y) − n₊(Y_{Jᶜ}) − |J|)`. -/
theorem tendsto_im_dropLog {F : ℂ → Matrix ι ι ℂ} {Y : Matrix ι ι ℝ} (hY : Y.IsSymm)
    (J : Finset ι) (t : ℝ)
    (hF : Tendsto (fun y : ℝ => F ((t : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Y.map Complex.ofReal)))
    (hneg : ∀ᶠ y : ℝ in 𝓝[>] 0, ImNeg 0 (F ((t : ℂ) + (y : ℂ) * Complex.I)))
    (hdet : Y.det ≠ 0) (hdetc : (Y.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val).det ≠ 0) :
    Tendsto (fun y : ℝ => (dropLog (F ((t : ℂ) + (y : ℂ) * Complex.I)) J).im) (𝓝[>] 0)
      (𝓝 (π * (dropIdx Y J - J.card))) := by
  have hsub : Tendsto
      (fun y : ℝ => (F ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix (Subtype.val : ↥Jᶜ → ι)
        (Subtype.val : ↥Jᶜ → ι)) (𝓝[>] 0)
      (𝓝 ((Y.submatrix (Subtype.val : ↥Jᶜ → ι) (Subtype.val : ↥Jᶜ → ι)).map
        Complex.ofReal)) := by
    rw [← Matrix.submatrix_map]
    exact ((continuous_id.matrix_submatrix _ _).tendsto _).comp hF
  have h1 := tendsto_im_logDet hY hdet hF hneg
  have h2 := tendsto_im_logDet (hY.submatrix _) hdetc hsub
    (hneg.mono fun y h => h.submatrix Subtype.val_injective)
  have hS : (J.card : ℝ) + Jᶜ.card = Fintype.card ι := by
    exact_mod_cast Finset.card_add_card_compl J
  have hlim : π * (posIdx Y - Fintype.card ι) - π * (subIdx Y Jᶜ - Fintype.card ↥Jᶜ) =
      π * (dropIdx Y J - J.card) := by
    rw [Fintype.card_coe, ← hS, dropIdx]
    ring
  rw [← hlim]
  simp only [dropLog, Complex.sub_im]
  exact h1.sub h2

omit [Fintype ι] [DecidableEq ι] in
/-- Vertical limits of a family continuous at a real point `t` where it is real. -/
theorem tendsto_sub_map_ofReal {F : ℂ → Matrix ι ι ℂ} {Y : Matrix ι ι ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U) (P : Matrix ι ι ℝ)
    {t : ℝ} (htU : (t : ℂ) ∈ U) (hFY : F t = Y.map Complex.ofReal) :
    Tendsto (fun y : ℝ => F ((t : ℂ) + (y : ℂ) * Complex.I) - P.map Complex.ofReal) (𝓝[>] 0)
      (𝓝 ((Y - P).map Complex.ofReal)) := by
  have hpath : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have h : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝 0)
        (𝓝 ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt F (t : ℂ) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ((hF i j _ htU).differentiableAt (hU.mem_nhds htU)).continuousAt
  have h := (hcont.tendsto.comp hpath).sub_const (P.map Complex.ofReal)
  rwa [hFY, ← Matrix.map_sub _ Complex.ofReal_sub] at h

/-- Almost every real point of a connected open set where `F − P` is somewhere invertible with
`Im ≤ −c < 0` is a point of invertibility of `Y − P` and of `(Y − P)_{Jᶜ}`. -/
theorem ae_det_sub_ne_zero {F : ℂ → Matrix ι ι ℂ} {Y : ℝ → Matrix ι ι ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U)
    (hFY : ∀ t : ℝ, (t : ℂ) ∈ U → F t = (Y t).map Complex.ofReal) (P : Matrix ι ι ℝ)
    (J : Finset ι) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {c : ℝ} (hc : 0 < c)
    (hz₀F : ImNeg c (F z₀ - P.map Complex.ofReal)) :
    ∀ᵐ t : ℝ, (t : ℂ) ∈ U → (Y t - P).det ≠ 0 ∧
      ((Y t - P).submatrix (Subtype.val : ↥Jᶜ → ι) (Subtype.val : ↥Jᶜ → ι)).det ≠ 0 := by
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ U →
      F t - P.map Complex.ofReal = (Y t - P).map Complex.ofReal :=
    fun t ht => by rw [hFY t ht, Matrix.map_sub _ Complex.ofReal_sub]
  have h1 := ae_det_ne_zero_of_isOpen (F := fun z => F z - P.map Complex.ofReal)
    (Y := fun t => Y t - P) hU hUc (fun i j => (hF i j).sub_const _) hz₀
    (hz₀F.det_ne_zero hc) hreal
  have h2 := ae_det_ne_zero_of_isOpen
    (F := fun z => (F z - P.map Complex.ofReal).submatrix (Subtype.val : ↥Jᶜ → ι)
      (Subtype.val : ↥Jᶜ → ι))
    (Y := fun t => (Y t - P).submatrix (Subtype.val : ↥Jᶜ → ι) (Subtype.val : ↥Jᶜ → ι))
    hU hUc (fun i j => (hF i.1 j.1).sub_const _) hz₀
    ((hz₀F.submatrix Subtype.val_injective).det_ne_zero hc)
    (fun t ht => by simp only [hreal t ht, Matrix.submatrix_map])
  filter_upwards [h1, h2] with t ht1 ht2 htU
  exact ⟨ht1 htU, ht2 htU⟩

/-- Almost every real point of `(α, β)` is a point where the imaginary part of
`dropLog(S − P) − dropLog(M − P)` has the boundary value `π (drop(Y_S − P) − drop(Y_M − P))`. -/
theorem ae_tendsto_im_dropLog_sub {M S : ℂ → Matrix ι ι ℂ} {YM YS : ℝ → Matrix ι ι ℝ}
    {U : Set ℂ} {P : Matrix ι ι ℝ} (J : Finset ι) {α β h : ℝ} (hh : 0 < h)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hRU : Icc α β ×ℂ Icc 0 h ⊆ U)
    (hMd : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) U)
    (hSd : ∀ i j, DifferentiableOn ℂ (fun z => S z i j) U)
    (hMY : ∀ t : ℝ, (t : ℂ) ∈ U → M t = (YM t).map Complex.ofReal)
    (hSY : ∀ t : ℝ, (t : ℂ) ∈ U → S t = (YS t).map Complex.ofReal)
    (hYM : ∀ t, (YM t).IsSymm) (hYS : ∀ t, (YS t).IsSymm) (hP : P.IsSymm)
    (hneg : ∀ z ∈ Icc α β ×ℂ Ioo 0 h,
      ImNeg 0 (M z - P.map Complex.ofReal) ∧ ImNeg 0 (S z - P.map Complex.ofReal))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {c : ℝ} (hc : 0 < c) (hz₀M : ImNeg c (M z₀ - P.map Complex.ofReal))
    (hz₀S : ImNeg c (S z₀ - P.map Complex.ofReal)) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioo α β)), Tendsto (fun y : ℝ =>
      (dropLog (S ((t : ℂ) + (y : ℂ) * Complex.I) - P.map Complex.ofReal) J -
        dropLog (M ((t : ℂ) + (y : ℂ) * Complex.I) - P.map Complex.ofReal) J).im)
      (𝓝[>] 0) (𝓝 (π * (dropIdx (YS t - P) J - dropIdx (YM t - P) J))) := by
  have hS1 := ae_det_sub_ne_zero hU hUc hSd hSY P J hz₀ hc hz₀S
  have hM1 := ae_det_sub_ne_zero hU hUc hMd hMY P J hz₀ hc hz₀M
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hS1,
    ae_restrict_of_ae hM1] with t ht hs hm
  have htU : (t : ℂ) ∈ U := hRU (by
    rw [mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Ioo_subset_Icc_self ht, le_rfl, hh.le⟩)
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, ((t : ℂ) + (y : ℂ) * Complex.I) ∈ Icc α β ×ℂ Ioo 0 h := by
    filter_upwards [Ioo_mem_nhdsGT hh] with y hy
    rw [mem_reProdIm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨Ioo_subset_Icc_self ht, hy⟩
  have hSl := tendsto_im_dropLog (F := fun z => S z - P.map Complex.ofReal) ((hYS t).sub hP) J t
    (tendsto_sub_map_ofReal hU hSd P htU (hSY t htU))
    (hev.mono fun y hy => (hneg _ hy).2) (hs htU).1 (hs htU).2
  have hMl := tendsto_im_dropLog (F := fun z => M z - P.map Complex.ofReal) ((hYM t).sub hP) J t
    (tendsto_sub_map_ofReal hU hMd P htU (hMY t htU))
    (hev.mono fun y hy => (hneg _ hy).1) (hm htU).1 (hm htU).2
  have heq : π * (dropIdx (YS t - P) J - J.card) - π * (dropIdx (YM t - P) J - J.card) =
      π * (dropIdx (YS t - P) J - dropIdx (YM t - P) J) := by ring
  rw [← heq]
  simp only [Complex.sub_im]
  exact hSl.sub hMl

end Boundary

/-! ### Integrability of the drops -/

section Integrability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a family of real symmetric matrices continuous on `[α, β]`, the weighted drop
`ρ e^{ρt} (n₊(Y(t) − P) − n₊((Y(t) − P)_{Jᶜ}))` is integrable on `[α, β]`. -/
theorem intervalIntegrable_dropIdx {Y : ℝ → Matrix ι ι ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hY : ∀ i j, ContinuousOn (fun t => Y t i j) (Icc α β)) (hYs : ∀ t, (Y t).IsSymm)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (J : Finset ι) (ρ : ℝ) :
    IntervalIntegrable (fun t => ρ * Real.exp (ρ * t) * dropIdx (Y t - P) J) volume α β := by
  set W : ℝ → Matrix ι ι ℝ := fun t => Y (projIcc α β hαβ t) - P with hW
  have hWc : ∀ i j, Continuous fun t => W t i j := by
    intro i j
    have h := (hY i j).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc α β hαβ t).2)
    exact h.sub continuous_const
  have hWh : ∀ t, (W t).IsHermitian := fun t =>
    TraceLog.isHermitian_of_isSymm ((hYs _).sub hP)
  have hm1 : Measurable fun t => posIdx (W t) :=
    (Trace.lowerSemicontinuous_posIndex hWc hWh).measurable
  have hm2 : Measurable fun t => subIdx (W t) Jᶜ :=
    (Trace.lowerSemicontinuous_posIndex
      (M := fun t => (W t).submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)
      (fun i j => hWc i.1 j.1) (fun t => (hWh t).submatrix _)).measurable
  have hm : Measurable fun t => dropIdx (W t) J := hm1.sub hm2
  have hbdd : ∀ t, ‖dropIdx (W t) J‖ ≤ J.card := fun t => by
    obtain ⟨h0, h1⟩ := dropIdx_mem (hWh t) J
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
  have hexp : IntegrableOn (fun t => ρ * Real.exp (ρ * t)) (Ioc α β) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hint : IntegrableOn (fun t => dropIdx (W t) J * (ρ * Real.exp (ρ * t))) (Ioc α β) :=
    Integrable.bdd_mul hexp hm.aestronglyMeasurable (Eventually.of_forall hbdd)
  refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioc
  simp only [hW, projIcc_of_mem hαβ (Ioc_subset_Icc_self ht)]
  ring

end Integrability

/-! ### The contour estimate for the difference of two drops -/

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `Im A₀ ≤ −κy` and `|Im ⟨u, K u⟩| ≤ (κ/2) y ‖u‖²` give `Im (A₀ + K) ≤ −κy/2`. -/
theorem imNeg_add_of_im_le {A₀ K : Matrix ι ι ℂ} {κ y : ℝ} (hA : ImNeg (κ * y) A₀)
    (hK : ∀ u : ι → ℂ, |(star u ⬝ᵥ (K *ᵥ u)).im| ≤ κ / 2 * y * (star u ⬝ᵥ u).re) :
    ImNeg (κ * y / 2) (A₀ + K) := by
  have h := imNeg_add_smul hA hK (τ := 1) ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_smul, show κ * y - κ / 2 * y = κ * y / 2 by ring] at h
  exact h

/-- The bound `‖dropLog(A₀ + K) − dropLog(A₀)‖ ≤ 4 |J| ε / (κ y)` along the segment. -/
theorem norm_dropLog_add_sub_le {A₀ K : Matrix ι ι ℂ} {κ y ε : ℝ} (hκ : 0 < κ) (hy : 0 < y)
    (hA : ImNeg (κ * y) A₀)
    (hK : ∀ u : ι → ℂ, |(star u ⬝ᵥ (K *ᵥ u)).im| ≤ κ / 2 * y * (star u ⬝ᵥ u).re)
    (hKn : ‖K‖ ≤ ε) (J : Finset ι) :
    ‖dropLog (A₀ + K) J - dropLog A₀ J‖ ≤ 4 * J.card * ε / κ / y := by
  have hc : 0 < κ * y / 2 := by positivity
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ImNeg (κ * y / 2) (A₀ + (τ : ℂ) • K) := fun τ hτ => by
    have h := imNeg_add_smul hA hK hτ
    rwa [show κ * y - κ / 2 * y = κ * y / 2 by ring] at h
  calc ‖dropLog (A₀ + K) J - dropLog A₀ J‖ ≤ 2 * J.card * ‖K‖ / (κ * y / 2) :=
        norm_dropLog_sub_le hc hseg J
    _ ≤ 2 * J.card * ε / (κ * y / 2) := by gcongr
    _ = 4 * J.card * ε / κ / y := by
        field_simp
        ring

/-- The imaginary part of the difference of two drops with `Im ≤ −c < 0` is at most
`2π card ι`. -/
theorem abs_im_dropLog_sub_le {A₀ A₁ : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (h₀ : ImNeg c A₀)
    (h₁ : ImNeg c A₁) (J : Finset ι) :
    |(dropLog A₁ J - dropLog A₀ J).im| ≤ 2 * π * Fintype.card ι := by
  have e1 := abs_im_logDet_sub_le hc h₀ h₁
  have e2 := abs_im_logDet_sub_le hc (h₀.submatrix (Subtype.val_injective (p := (· ∈ Jᶜ))))
    (h₁.submatrix (Subtype.val_injective (p := (· ∈ Jᶜ))))
  have hcard : (Fintype.card ↥Jᶜ : ℝ) ≤ Fintype.card ι := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_univ _
  have heq : (dropLog A₁ J - dropLog A₀ J).im = (logDet A₁ - logDet A₀).im -
      (logDet (A₁.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val) -
        logDet (A₀.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)).im := by
    simp only [dropLog, Complex.sub_im]
    ring
  rw [heq]
  calc _ ≤ |(logDet A₁ - logDet A₀).im| +
        |(logDet (A₁.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val) -
          logDet (A₀.submatrix (Subtype.val : ↥Jᶜ → ι) Subtype.val)).im| := abs_sub _ _
    _ ≤ π * Fintype.card ι + π * Fintype.card ↥Jᶜ := add_le_add e1 e2
    _ ≤ 2 * π * Fintype.card ι := by nlinarith [Real.pi_pos]

/-- The drop of a holomorphic family with `Im ≤ −c < 0` is holomorphic. -/
theorem differentiableAt_dropLog {F : ℂ → Matrix ι ι ℂ} {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) z) (hneg : ImNeg c (F z))
    (J : Finset ι) : DifferentiableAt ℂ (fun w => dropLog (F w) J) z :=
  (differentiableAt_logDet_comp hc hF hneg).sub
    (differentiableAt_logDet_comp (F := fun w => (F w).submatrix (Subtype.val : ↥Jᶜ → ι)
      (Subtype.val : ↥Jᶜ → ι)) hc (fun i j => hF i.1 j.1) (hneg.submatrix Subtype.val_injective))

end Core

/-- **The contour estimate for the difference of two drops.** Let `M`, `S` be holomorphic on a
connected open set `U` containing `[α, β] × [0, h]`, real on the real axis with real symmetric
values `Y_M`, `Y_S`, with `Im (M − P) ≤ −κ Im z`, `|Im ⟨u, (S − M) u⟩| ≤ (κ/2) Im z ‖u‖²` and
`‖S − M‖ ≤ ε` on `[α, β] × (0, h)`. Then
`|∫_α^β e^{ρt} π (drop(Y_S − P) − drop(Y_M − P)) dt|
  ≤ C e^{ρβ} (π |J| δ + (4 |J| ε / κ) (1 + (β − α) + |log δ|))`. -/
theorem abs_integral_dropIdx_sub_le {h : ℝ} (hh : 0 < h) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M S : ℂ → Matrix ι ι ℂ) (YM YS : ℝ → Matrix ι ι ℝ)
      (U : Set ℂ) (P : Matrix ι ι ℝ) (J : Finset ι) (α β κ ε ρ δ : ℝ),
      IsOpen U → IsPreconnected U → Icc α β ×ℂ Icc 0 h ⊆ U → α ≤ β → 0 < κ → 0 ≤ ε →
      0 ≤ ρ → 0 < δ → δ ≤ h / 4 →
      (∀ i j, DifferentiableOn ℂ (fun z => M z i j) U) →
      (∀ i j, DifferentiableOn ℂ (fun z => S z i j) U) →
      (∀ t : ℝ, (t : ℂ) ∈ U → M t = (YM t).map Complex.ofReal) →
      (∀ t : ℝ, (t : ℂ) ∈ U → S t = (YS t).map Complex.ofReal) →
      (∀ t, (YM t).IsSymm) → (∀ t, (YS t).IsSymm) → P.IsSymm →
      (∀ z ∈ Icc α β ×ℂ Ioo 0 h, ImNeg (κ * z.im) (M z - P.map Complex.ofReal)) →
      (∀ z ∈ Icc α β ×ℂ Ioo 0 h, ∀ u : ι → ℂ,
        |(star u ⬝ᵥ ((S z - M z) *ᵥ u)).im| ≤ κ / 2 * z.im * (star u ⬝ᵥ u).re) →
      (∀ z ∈ Icc α β ×ℂ Ioo 0 h, ‖S z - M z‖ ≤ ε) →
      |∫ t in α..β, Real.exp (ρ * t) * (π * (dropIdx (YS t - P) J - dropIdx (YM t - P) J))| ≤
        C * Real.exp (ρ * β) *
          (π * J.card * δ + 4 * J.card * ε / κ * (1 + (β - α) + |Real.log δ|)) := by
  obtain ⟨C, hC, hcont⟩ := contour_estimate hh
  refine ⟨C, hC, ?_⟩
  intro ι _ _ M S YM YS U P J α β κ ε ρ δ hU hUc hRU hαβ hκ hε hρ hδ hδh hMd hSd hMY hSY hYM
    hYS hP hMneg hK hKn
  have hRmem : ∀ z ∈ Icc α β ×ℂ Ioo 0 h, 0 < z.im := fun z hz => by
    rw [mem_reProdIm] at hz
    exact hz.2.1
  have hRU' : ∀ z ∈ Icc α β ×ℂ Ioo 0 h, z ∈ U := fun z hz => hRU (by
    rw [mem_reProdIm] at hz ⊢
    exact ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hSeq : ∀ z, M z - P.map Complex.ofReal + (S z - M z) = S z - P.map Complex.ofReal :=
    fun z => by abel
  have hSneg : ∀ z ∈ Icc α β ×ℂ Ioo 0 h,
      ImNeg (κ * z.im / 2) (S z - P.map Complex.ofReal) := fun z hz => by
    rw [← hSeq z]
    exact imNeg_add_of_im_le (hMneg z hz) (hK z hz)
  have hpos : ∀ z ∈ Icc α β ×ℂ Ioo 0 h, 0 < κ * z.im / 2 := fun z hz => by
    have := hRmem z hz
    positivity
  have hMneg' : ∀ z ∈ Icc α β ×ℂ Ioo 0 h,
      ImNeg (κ * z.im / 2) (M z - P.map Complex.ofReal) := fun z hz =>
    (hMneg z hz).mono (by have := hpos z hz; linarith)
  have hd : ∀ (F : ℂ → Matrix ι ι ℂ), (∀ i j, DifferentiableOn ℂ (fun z => F z i j) U) →
      ∀ z ∈ Icc α β ×ℂ Ioo 0 h, ∀ i j,
        DifferentiableAt ℂ (fun w => (F w - P.map Complex.ofReal) i j) z :=
    fun F hF z hz i j =>
      ((hF i j z (hRU' z hz)).differentiableAt (hU.mem_nhds (hRU' z hz))).sub_const _
  refine hcont (fun z => dropLog (S z - P.map Complex.ofReal) J -
      dropLog (M z - P.map Complex.ofReal) J)
    (fun t => π * (dropIdx (YS t - P) J - dropIdx (YM t - P) J)) α β (4 * J.card * ε / κ)
    (π * J.card) δ ρ (2 * π * Fintype.card ι) hαβ (by positivity) (by positivity) hδ hδh hρ
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact (differentiableAt_dropLog (hpos z hz) (hd S hSd z hz) (hSneg z hz) J).sub
      (differentiableAt_dropLog (hpos z hz) (hd M hMd z hz) (hMneg' z hz) J)
  · intro z hz
    have h := norm_dropLog_add_sub_le hκ (hRmem z hz) (hMneg z hz) (hK z hz) (hKn z hz) J
    rwa [hSeq z] at h
  · intro z hz
    exact abs_im_dropLog_sub_le (hpos z hz) (hMneg' z hz) (hSneg z hz) J
  · have hz₀ : (α : ℂ) + ((h / 2 : ℝ) : ℂ) * Complex.I ∈ Icc α β ×ℂ Ioo 0 h := by
      rw [mem_reProdIm]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      exact ⟨⟨le_rfl, hαβ⟩, by linarith, by linarith⟩
    exact ae_tendsto_im_dropLog_sub J hh hU hUc hRU hMd hSd hMY hSY hYM hYS hP
      (fun z hz => ⟨(hMneg' z hz).mono (hpos z hz).le, (hSneg z hz).mono (hpos z hz).le⟩)
      (hRU' _ hz₀) (hpos _ hz₀) (hMneg' _ hz₀) (hSneg _ hz₀)
  · refine Eventually.of_forall fun t => ?_
    have h1 := dropIdx_mem (TraceLog.isHermitian_of_isSymm ((hYS t).sub hP)) J
    have h2 := dropIdx_mem (TraceLog.isHermitian_of_isSymm ((hYM t).sub hP)) J
    show |π * (dropIdx (YS t - P) J - dropIdx (YM t - P) J)| ≤ π * J.card
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) Real.pi_pos.le

/-! ### The scales -/

section Scales

/-- `T(g) ≥ 1` for `0 < g ≤ 1`. -/
theorem one_le_T {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.T g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

/-- `T(g) ≤ 1/g` for `0 < g ≤ 1`. -/
theorem T_le_inv {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.T g ≤ 1 / g := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem tendsto_mul_const_nhdsGT (a : ℝ) : Tendsto (fun g : ℝ => g * a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g : ℝ => g * a) (𝓝 0) (𝓝 (0 * a)) :=
    (continuous_id.mul continuous_const).tendsto 0
  rw [zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `g T(g) → 0` as `g ↓ 0`. -/
theorem tendsto_g_mul_T : Tendsto (fun g => g * Scales.T g) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ Scales.tendsto_g_mul_T_pow_ten
  · filter_upwards [self_mem_nhdsWithin] with g hg
    exact mul_nonneg (le_of_lt hg) (Scales.T_pos hg).le
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with g hg
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_T hg.1 hg.2.le) (by norm_num)) hg.1.le

/-- `g log(1 + 25 T(g) + c/g) → 0` as `g ↓ 0`. -/
theorem tendsto_g_mul_log {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun g => g * Real.log (1 + 25 * Scales.T g + c / g)) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun g : ℝ => g * Real.log g) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ => g * Real.log g) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun g : ℝ => g * Real.log (26 + c) - g * Real.log g) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_const_nhdsGT (Real.log (26 + c))).sub h2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with g hg
    have hg0 : 0 < g := hg
    have hT := Scales.T_pos hg0
    refine mul_nonneg hg0.le (Real.log_nonneg ?_)
    have : 0 ≤ c / g := div_nonneg hc hg0.le
    linarith
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with g hg
    have hg0 := hg.1
    have hT := T_le_inv hg0 hg.2.le
    have hT0 := Scales.T_pos hg0
    have h1g : 1 ≤ 1 / g := by
      rw [le_div_iff₀ hg0]
      linarith [hg.2]
    have hle : 1 + 25 * Scales.T g + c / g ≤ (26 + c) / g := by
      have : (26 + c) / g = 26 * (1 / g) + c / g := by ring
      rw [this]
      linarith
    have hpos : 0 < 1 + 25 * Scales.T g + c / g := by positivity
    calc g * Real.log (1 + 25 * Scales.T g + c / g) ≤ g * Real.log ((26 + c) / g) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hg0.le
      _ = g * Real.log (26 + c) - g * Real.log g := by
          rw [Real.log_div (by positivity) hg0.ne']
          ring

/-- Eventually `L e^{K T(g)} (1 + 25 T(g) + c/g) e^{−c/g} ≤ e^{−c/(2g)}`. -/
theorem eventually_le_exp_neg {K L c : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ g in 𝓝[>] 0, L * Real.exp (K * Scales.T g) * (1 + 25 * Scales.T g + c / g) *
      Real.exp (-(c / g)) ≤ Real.exp (-(c / 2 / g)) := by
  have hsum : Tendsto (fun g => g * Real.log L + K * (g * Scales.T g) +
      g * Real.log (1 + 25 * Scales.T g + c / g)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_mul_const_nhdsGT (Real.log L)).add
      (tendsto_g_mul_T.const_mul K)).add (tendsto_g_mul_log hc.le)
  filter_upwards [hsum.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity)),
    self_mem_nhdsWithin] with g hg hg0
  have hg0' : 0 < g := hg0
  have hpos : 0 < 1 + 25 * Scales.T g + c / g := by
    have := Scales.T_pos hg0'
    positivity
  have hlog : Real.log L + K * Scales.T g + Real.log (1 + 25 * Scales.T g + c / g) ≤
      c / 2 / g := by
    rw [le_div_iff₀ hg0']
    have : (Real.log L + K * Scales.T g + Real.log (1 + 25 * Scales.T g + c / g)) * g =
        g * Real.log L + K * (g * Scales.T g) + g * Real.log (1 + 25 * Scales.T g + c / g) := by
      ring
    rw [this]
    exact hg.le
  have hexp : L * Real.exp (K * Scales.T g) * (1 + 25 * Scales.T g + c / g) =
      Real.exp (Real.log L + K * Scales.T g + Real.log (1 + 25 * Scales.T g + c / g)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hL, Real.exp_log hpos]
  rw [hexp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : c / g = c / 2 / g + c / 2 / g := by ring
  linarith

/-- Eventually `e^{−c/(2g)} ≤ ε`. -/
theorem eventually_exp_neg_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c / 2 / g)) ≤ ε := by
  have h1 : Tendsto (fun g : ℝ => c / 2 / g) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < c / 2 by positivity)
    simpa only [div_eq_mul_inv] using this
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).eventually (gt_mem_nhds hε)
  exact h2.mono fun g hg => hg.le

end Scales

/-! ### Assembling (compare) -/

section Assemble

/-- The open rectangle `a < Re z < b`, `|Im z| < e`. -/
def rectU (a b e : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ |z.im| < e}

theorem isOpen_rectU (a b e : ℝ) : IsOpen (rectU a b e) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))

theorem convex_rectU (a b e : ℝ) : Convex ℝ (rectU a b e) := by
  have h : rectU a b e = Complex.reLm ⁻¹' Ioo a b ∩ Complex.imLm ⁻¹' Ioo (-e) e := by
    ext z
    simp only [rectU, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, Complex.reLm_coe,
      Complex.imLm_coe, mem_Ioo, abs_lt]
    tauto
  rw [h]
  exact ((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-e) e).linear_preimage Complex.imLm)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The real restriction of a holomorphic family is continuous. -/
theorem continuousOn_of_map_ofReal {F : ℂ → Matrix ι ι ℂ} {Y : ℝ → Matrix ι ι ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U)
    (hFY : ∀ t : ℝ, F t = (Y t).map Complex.ofReal) {s : Set ℝ} (hs : ∀ t ∈ s, (t : ℂ) ∈ U)
    (i j : ι) : ContinuousOn (fun t => Y t i j) s := by
  intro t ht
  have htU := hs t ht
  have hcont : ContinuousAt (fun t : ℝ => (F t i j).re) t :=
    Complex.continuous_re.continuousAt.comp
      (((hF i j _ htU).differentiableAt (hU.mem_nhds htU)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  have heq : (fun t : ℝ => (F t i j).re) = fun t => Y t i j := by
    funext t
    rw [hFY t]
    simp
  rw [heq] at hcont
  exact hcont.continuousWithinAt

/-- **Reflection and Cauchy's estimate for `S − M`**: the imaginary part of `S − M` is at most
`(ε/h) Im z` near the real axis. -/
theorem abs_im_form_sub_le {S M : ℂ → Matrix ι ι ℂ} {U : Set ℂ} {h ε κ : ℝ} (hh : 0 < h)
    (hSd : ∀ i j, DifferentiableOn ℂ (fun z => S z i j) U)
    (hMd : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) U)
    (hSs : ∀ z, (S z)ᵀ = S z) (hMs : ∀ z, (M z)ᵀ = M z)
    (hSreal : ∀ t : ℝ, ∀ i j, (S t i j).im = 0) (hMreal : ∀ t : ℝ, ∀ i j, (M t i j).im = 0)
    (hn : ∀ z ∈ U, ‖S z - M z‖ ≤ ε) (hεκ : ε / h ≤ κ / 2) {z : ℂ}
    (hball : Metric.ball (z.re : ℂ) (2 * h) ⊆ U) (hz0 : 0 < z.im) (hzh : z.im < h)
    (u : ι → ℂ) :
    |(star u ⬝ᵥ ((S z - M z) *ᵥ u)).im| ≤ κ / 2 * z.im * (star u ⬝ᵥ u).re := by
  have h1 := CompareTools.abs_im_form_le (F := fun w => S w - M w) (x := z.re) (r := h)
    (ε := ε) hh (fun i j => ((hSd i j).mono hball).sub ((hMd i j).mono hball))
    (fun i j => by rw [Matrix.sub_apply, Complex.sub_im, hSreal, hMreal, sub_zero])
    (fun w hw => hn w (hball hw)) (y := z.im) (by rw [abs_of_pos hz0]; exact hzh)
    (by rw [Matrix.transpose_sub, hSs, hMs]) u
  simp only [Complex.re_add_im] at h1
  rw [abs_of_pos hz0] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (TraceLog.re_dot_self_nonneg u))
  rw [mul_div_assoc, mul_comm (κ / 2)]
  exact mul_le_mul_of_nonneg_left hεκ hz0.le

/-- The difference of the two Stieltjes integrals as one integral in `t = log k`. -/
theorem dkr_sub_eq_integral (D : ℝ → ℝ) (s : ι → ℝ) (x : ι → Plane)
    (SR : ℝ → Matrix ι ι ℝ) {P : Matrix ι ι ℝ} {J : Finset ι} {ρ a a' : ℝ} (ha : 0 < a)
    (haa' : a ≤ a') (hP : P.IsSymm) (hPJ : ∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J)
    (hSRc : ∀ i j, ContinuousOn (fun t => SR t i j) (Icc (Real.log a) (Real.log a')))
    (hSRs : ∀ t, (SR t).IsSymm)
    (hD : ∀ t ∈ Icc (Real.log a) (Real.log a'),
      D (Real.exp t) = posIdx (SR t - P) - subIdx (SR t) Jᶜ) :
    dkr ρ D a a' - dkr ρ (fun k => posIdx (markMat s x k - P) - subIdx (markMat s x k) Jᶜ) a a' =
      ρ / π * ∫ t in Real.log a..Real.log a', Real.exp (ρ * t) *
        (π * (dropIdx (SR t - P) J - dropIdx (markMat s x (Real.exp t) - P) J)) := by
  have hαβ := Real.log_le_log ha haa'
  have hYMc : ∀ i j, ContinuousOn (fun t => markMat s x (Real.exp t) i j)
      (Icc (Real.log a) (Real.log a')) := by
    intro i j
    have hc : Continuous fun t : ℝ => (markMatC s x (t : ℂ) i j).re := by
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      exact (differentiableAt_markMatC s x (by rw [Complex.ofReal_im, abs_zero]; positivity) i
        j).continuousAt.comp Complex.continuous_ofReal.continuousAt
    refine (hc.congr fun t => ?_).continuousOn
    rw [markMatC_ofReal]
    simp
  have hYMs : ∀ t, (markMat s x (Real.exp t)).IsSymm := fun t => by
    have h := Decouple.markMat_sub_isSymm s x (P := 0) (Matrix.isSymm_zero) (Real.exp t)
    rwa [sub_zero] at h
  have hI1 := intervalIntegrable_dropIdx hαβ hSRc hSRs hP J ρ
  have hI2 := intervalIntegrable_dropIdx hαβ hYMc hYMs hP J ρ
  have e1 : dkr ρ D a a' =
      ∫ t in Real.log a..Real.log a', ρ * Real.exp (ρ * t) * dropIdx (SR t - P) J := by
    rw [Decouple.dkr_eq_integral_log ρ D ha haa']
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hαβ] at ht
    simp only [dropIdx, subIdx_sub_compl hPJ, hD t ht]
  have e2 : dkr ρ (fun k => posIdx (markMat s x k - P) - subIdx (markMat s x k) Jᶜ) a a' =
      ∫ t in Real.log a..Real.log a',
        ρ * Real.exp (ρ * t) * dropIdx (markMat s x (Real.exp t) - P) J := by
    rw [Decouple.dkr_eq_integral_log ρ _ ha haa']
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [dropIdx, subIdx_sub_compl hPJ]
  rw [e1, e2, ← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  field_simp

end Assemble

/-- The arithmetic closing (compare). -/
theorem compare_arith {C cf c g T ρ α β J₀ I : ℝ} (hC : 0 < C) (hcf : 0 < cf) (hc : 0 < c)
    (hg : 0 < g) (hT : 0 ≤ T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hβ : β ≤ 0) (hα : -(25 * T) ≤ α)
    (hJ0 : 0 ≤ J₀) (hJ : J₀ ≤ Real.exp (5 * T))
    (hI : |I| ≤ C * Real.exp (ρ * β) * (π * J₀ * Real.exp (-(c / g)) +
      4 * J₀ * Real.exp (-(c / g)) / (cf * (4 / π) * Real.exp (-(50 * T))) *
        (1 + (β - α) + |Real.log (Real.exp (-(c / g)))|)))
    (hsmall : C * (1 + 1 / cf) * Real.exp (55 * T) * (1 + 25 * T + c / g) *
      Real.exp (-(c / g)) ≤ Real.exp (-(c / 2 / g))) :
    ρ / π * |I| ≤ Real.exp (-(c / 2 / g)) := by
  have hπ := Real.pi_pos
  set E := Real.exp (-(c / g)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hcg : 0 < c / g := by positivity
  have hlog : |Real.log E| = c / g := by
    rw [hE, Real.log_exp, abs_neg, abs_of_pos hcg]
  set Q := 1 + 25 * T + c / g with hQdef
  have hF : 1 + (β - α) + |Real.log E| ≤ Q := by
    rw [hlog, hQdef]
    linarith
  have hQ1 : 1 ≤ Q := by
    rw [hQdef]
    linarith
  have he1 : Real.exp (ρ * β) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hρ0 hβ)
  have he5 : Real.exp (5 * T) ≤ Real.exp (55 * T) := Real.exp_le_exp.2 (by linarith)
  have hκ : 4 * J₀ * E / (cf * (4 / π) * Real.exp (-(50 * T))) =
      π / cf * E * (J₀ * Real.exp (50 * T)) := by
    rw [Real.exp_neg]
    field_simp
  have hJ55 : J₀ * Real.exp (50 * T) ≤ Real.exp (55 * T) := by
    calc J₀ * Real.exp (50 * T) ≤ Real.exp (5 * T) * Real.exp (50 * T) :=
          mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
      _ = Real.exp (55 * T) := by
          rw [← Real.exp_add]
          ring_nf
  set X := π * J₀ * E + 4 * J₀ * E / (cf * (4 / π) * Real.exp (-(50 * T))) *
    (1 + (β - α) + |Real.log E|) with hXdef
  have hX : X ≤ π * (1 + 1 / cf) * Real.exp (55 * T) * Q * E := by
    rw [hXdef, hκ]
    have hQ0 : 0 ≤ Q := by linarith
    have hA : π * J₀ * E ≤ π * Real.exp (55 * T) * Q * E := by
      have h1 : J₀ ≤ Real.exp (55 * T) * Q :=
        (hJ.trans he5).trans (le_mul_of_one_le_right (Real.exp_pos _).le hQ1)
      calc π * J₀ * E = π * E * J₀ := by ring
        _ ≤ π * E * (Real.exp (55 * T) * Q) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = π * Real.exp (55 * T) * Q * E := by ring
    have hB : π / cf * E * (J₀ * Real.exp (50 * T)) * (1 + (β - α) + |Real.log E|) ≤
        π / cf * Real.exp (55 * T) * Q * E := by
      have h0 : 0 ≤ π / cf * E * (J₀ * Real.exp (50 * T)) := by positivity
      calc π / cf * E * (J₀ * Real.exp (50 * T)) * (1 + (β - α) + |Real.log E|)
          ≤ π / cf * E * (J₀ * Real.exp (50 * T)) * Q := mul_le_mul_of_nonneg_left hF h0
        _ ≤ π / cf * E * Real.exp (55 * T) * Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ55 (by positivity)) hQ0
        _ = π / cf * Real.exp (55 * T) * Q * E := by ring
    calc _ ≤ π * Real.exp (55 * T) * Q * E + π / cf * Real.exp (55 * T) * Q * E :=
          add_le_add hA hB
      _ = π * (1 + 1 / cf) * Real.exp (55 * T) * Q * E := by ring
  have hX0 : 0 ≤ X := by
    refine le_of_not_gt fun hneg => ?_
    have : C * Real.exp (ρ * β) * X < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith [abs_nonneg I]
  have hCX : C * Real.exp (ρ * β) * X ≤ C * (π * (1 + 1 / cf) * Real.exp (55 * T) * Q * E) := by
    calc C * Real.exp (ρ * β) * X ≤ C * 1 * X := by gcongr
      _ = C * X := by ring
      _ ≤ C * (π * (1 + 1 / cf) * Real.exp (55 * T) * Q * E) :=
          mul_le_mul_of_nonneg_left hX hC.le
  calc ρ / π * |I| ≤ ρ / π * (C * Real.exp (ρ * β) * X) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ 1 / π * (C * (π * (1 + 1 / cf) * Real.exp (55 * T) * Q * E)) :=
        mul_le_mul (div_le_div_of_nonneg_right hρ1 hπ.le) hCX
          (mul_nonneg (by positivity) hX0) (by positivity)
    _ = C * (1 + 1 / cf) * Real.exp (55 * T) * Q * E := by
        field_simp
    _ ≤ Real.exp (-(c / 2 / g)) := hsmall

/-- **(compare), given the output of the Schur reduction** (paper, lines 601–623): with
`h = min(c₀/2, 1/8)`, `κ = c (4/π) e^{−50T}` from (field), `ε = δ = e^{−c/g}` and the contour
estimate on `[log a, log a'] × (0, h)`. -/
theorem compare_of_schur (csep c c₀ : ℝ) (hcsep : 0 < csep) (hc : 0 < c) (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (m : ℕ) (s : Fin m → ℝ) (x : Fin m → Plane)
      (S : ℂ → Matrix (Fin m) (Fin m) ℂ) (SR : ℝ → Matrix (Fin m) (Fin m) ℝ) (D : ℝ → ℝ)
      (J : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ) (a a' : ℝ),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      (∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
        DifferentiableAt ℂ S z) →
      (∀ z : ℂ, (S z).IsSymm) →
      (∀ t : ℝ, S t = (SR t).map (fun a : ℝ => (a : ℂ)) ∧ (SR t).IsSymm) →
      (∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
        ‖S z - markMatC s x z‖ ≤ Real.exp (-(c / g))) →
      (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) → P.IsSymm →
      (∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) →
      Real.exp (-(25 * Scales.T g)) ≤ a → a ≤ a' → a' ≤ 1 →
      (∀ t : ℝ, -(25 * Scales.T g) ≤ t → t ≤ 0 →
        D (Real.exp t) = posIdx (SR t - P) - subIdx (SR t) Jᶜ) →
      |dkr (r g) D a a' - dkr (r g) (fun k => posIdx (markMat s x k - P) -
        subIdx (markMat s x k) Jᶜ) a a'| ≤ Real.exp (-(c / 2 / g)) := by
  obtain ⟨cf, hcf, hfield⟩ := neg_im_form_ge.{0} hcsep
  set h := min (c₀ / 2) (1 / 8) with hh_def
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have hh2 : 2 * h ≤ c₀ := by
    have := min_le_left (c₀ / 2) (1 / 8)
    linarith
  have hh8 : h ≤ 1 / 8 := min_le_right _ _
  obtain ⟨C, hC, hcore⟩ := abs_integral_dropIdx_sub_le hh
  filter_upwards [eventually_le_exp_neg (K := 55) hc (show 0 < C * (1 + 1 / cf) by positivity),
    eventually_le_exp_neg (K := 50) hc one_pos,
    eventually_exp_neg_le hc (show 0 < min (h / 4) (h * cf * (2 / π)) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with g hg55 hg50 hgsmall hg
  intro m s x S SR D J P a a' hx hSd hSs hSR hSM hJ hP hPJ ha haa' ha'1 hD
  have hg0 : 0 < g := hg.1
  set T := Scales.T g with hT_def
  have hT1 : 1 ≤ T := one_le_T hg0 (by linarith [hg.2])
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have hαβ : Real.log a ≤ Real.log a' := Real.log_le_log ha0 haa'
  have hα : -(25 * T) ≤ Real.log a := by
    rw [← Real.log_exp (-(25 * T))]
    exact Real.log_le_log (Real.exp_pos _) ha
  have hβ : Real.log a' ≤ 0 := Real.log_nonpos (ha0.trans_le haa').le ha'1
  have hcg : 0 ≤ c / g := by positivity
  have hQ1 : 1 ≤ 1 + 25 * T + c / g := by linarith
  have hsm1 : Real.exp (-(c / g)) / h ≤ cf * (4 / π) * Real.exp (-(50 * T)) / 2 := by
    have h1 : Real.exp (50 * T) * Real.exp (-(c / g)) ≤ h * cf * (2 / π) := by
      calc Real.exp (50 * T) * Real.exp (-(c / g))
          ≤ 1 * Real.exp (50 * T) * (1 + 25 * T + c / g) * Real.exp (-(c / g)) := by
            have h2 := mul_le_mul_of_nonneg_left hQ1 (Real.exp_pos (50 * T)).le
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(c / g))).le
            linarith
        _ ≤ Real.exp (-(c / 2 / g)) := hg50
        _ ≤ min (h / 4) (h * cf * (2 / π)) := hgsmall
        _ ≤ h * cf * (2 / π) := min_le_right _ _
    rw [div_le_iff₀ hh]
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(50 * T))).le
    have h5 : Real.exp (50 * T) * Real.exp (-(c / g)) * Real.exp (-(50 * T)) =
        Real.exp (-(c / g)) := by
      rw [mul_comm (Real.exp (50 * T)), mul_assoc, ← Real.exp_add]
      simp
    calc Real.exp (-(c / g)) = _ := h5.symm
      _ ≤ h * cf * (2 / π) * Real.exp (-(50 * T)) := h4
      _ = cf * (4 / π) * Real.exp (-(50 * T)) / 2 * h := by ring
  have hsm2 : Real.exp (-(c / g)) ≤ h / 4 := by
    have h1 : c / 2 / g = c / g / 2 := by ring
    calc Real.exp (-(c / g)) ≤ Real.exp (-(c / 2 / g)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ min (h / 4) (h * cf * (2 / π)) := hgsmall
      _ ≤ h / 4 := min_le_left _ _
  set U := rectU (-(27 * T)) (1 / 2) (2 * h) with hU_def
  have hUo : IsOpen U := isOpen_rectU _ _ _
  have hUc : IsPreconnected U := (convex_rectU _ _ _).isPreconnected
  have hRU : Icc (Real.log a) (Real.log a') ×ℂ Icc 0 h ⊆ U := by
    intro z hz
    rw [mem_reProdIm] at hz
    refine ⟨by linarith [hz.1.1], by linarith [hz.1.2], ?_⟩
    rw [abs_of_nonneg hz.2.1]
    linarith [hz.2.2]
  have hSdU : ∀ i j, DifferentiableOn ℂ (fun z => S z i j) U := fun i j z hz =>
    (CompareTools.differentiableAt_apply (hSd z hz.1 hz.2.1 (by linarith [hz.2.2])) i
      j).differentiableWithinAt
  have hMdU : ∀ i j, DifferentiableOn ℂ (fun z => markMatC s x z i j) U := fun i j z hz =>
    (differentiableAt_markMatC s x (by linarith [hz.2.2, Real.pi_gt_three]) i
      j).differentiableWithinAt
  have hMY : ∀ t : ℝ, (t : ℂ) ∈ U →
      markMatC s x t = (markMat s x (Real.exp t)).map Complex.ofReal :=
    fun t _ => markMatC_ofReal s x t
  have hSY : ∀ t : ℝ, (t : ℂ) ∈ U → S t = (SR t).map Complex.ofReal := fun t _ => (hSR t).1
  have hYMs : ∀ t, (markMat s x (Real.exp t)).IsSymm := fun t => by
    have h := Decouple.markMat_sub_isSymm s x (P := 0) Matrix.isSymm_zero (Real.exp t)
    rwa [sub_zero] at h
  have hx' : ∀ i j, i ≠ j → csep ≤ ‖x i - x j‖ := fun i j hij => by
    rw [← dist_eq_norm]
    exact hx i j hij
  have hMneg : ∀ z ∈ Icc (Real.log a) (Real.log a') ×ℂ Ioo 0 h,
      ImNeg (cf * (4 / π) * Real.exp (-(50 * T)) * z.im)
        (markMatC s x z - P.map Complex.ofReal) := by
    intro z hz
    rw [mem_reProdIm] at hz
    have h0 := hz.2.1
    refine (Decouple.imNeg_markMatC_sub hcf (hfield x hx') s hP h0.le
      (by linarith [hz.2.2, Real.pi_gt_three]) (by linarith [hz.1.2])).mono ?_
    have he : Real.exp (-(50 * T)) ≤ Real.exp (2 * z.re) :=
      Real.exp_le_exp.2 (by linarith [hz.1.1])
    have h4 : 0 < cf * (4 / π) := by positivity
    calc cf * (4 / π) * Real.exp (-(50 * T)) * z.im
        ≤ cf * (4 / π) * Real.exp (2 * z.re) * z.im := by gcongr
      _ = cf * (4 / π * Real.exp (2 * z.re) * z.im) := by ring
  have hMs : ∀ z, (markMatC s x z)ᵀ = markMatC s x z := fun z => by
    ext i j
    rw [Matrix.transpose_apply, markMatC_symm]
  have hSreal : ∀ t : ℝ, ∀ i j, (S t i j).im = 0 := fun t i j => by
    rw [(hSR t).1]
    simp
  have hMreal : ∀ t : ℝ, ∀ i j, (markMatC s x t i j).im = 0 := fun t i j => by
    rw [markMatC_ofReal]
    simp
  have hn : ∀ z ∈ U, ‖S z - markMatC s x z‖ ≤ Real.exp (-(c / g)) := fun z hz =>
    hSM z hz.1 hz.2.1 (by linarith [hz.2.2])
  have hKim : ∀ z ∈ Icc (Real.log a) (Real.log a') ×ℂ Ioo 0 h, ∀ u : Fin m → ℂ,
      |(star u ⬝ᵥ ((S z - markMatC s x z) *ᵥ u)).im| ≤
        cf * (4 / π) * Real.exp (-(50 * T)) / 2 * z.im * (star u ⬝ᵥ u).re := by
    intro z hz u
    rw [mem_reProdIm] at hz
    have hball : Metric.ball (z.re : ℂ) (2 * h) ⊆ U := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 := Complex.abs_re_le_norm (w - z.re)
      have h2 := Complex.abs_im_le_norm (w - z.re)
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
      have h3 := abs_lt.1 (h1.trans_lt hw)
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2], h2.trans_lt hw⟩
    exact abs_im_form_sub_le hh hSdU hMdU hSs hMs hSreal hMreal hn hsm1 hball hz.2.1 hz.2.2 u
  have hKn : ∀ z ∈ Icc (Real.log a) (Real.log a') ×ℂ Ioo 0 h,
      ‖S z - markMatC s x z‖ ≤ Real.exp (-(c / g)) := fun z hz => hn z (hRU (by
    rw [mem_reProdIm] at hz ⊢
    exact ⟨hz.1, Ioo_subset_Icc_self hz.2⟩))
  have hρ : r g = 2 * g := rfl
  have hρ0 : 0 ≤ r g := by
    rw [hρ]
    positivity
  have hρ1 : r g ≤ 1 := by
    rw [hρ]
    linarith [hg.2]
  have hI := hcore (markMatC s x) S (fun t => markMat s x (Real.exp t)) SR U P J (Real.log a)
    (Real.log a') (cf * (4 / π) * Real.exp (-(50 * T))) (Real.exp (-(c / g))) (r g)
    (Real.exp (-(c / g))) hUo hUc hRU hαβ (by positivity) (Real.exp_pos _).le hρ0
    (Real.exp_pos _) hsm2 hMdU hSdU hMY hSY hYMs (fun t => (hSR t).2) hP hMneg hKim hKn
  have hSRc : ∀ i j, ContinuousOn (fun t => SR t i j) (Icc (Real.log a) (Real.log a')) :=
    continuousOn_of_map_ofReal hUo hSdU (fun t => (hSR t).1) (fun t ht => hRU (by
      rw [mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨ht, le_rfl, hh.le⟩))
  rw [dkr_sub_eq_integral D s x SR ha0 haa' hP hPJ hSRc (fun t => (hSR t).2)
    (fun t ht => hD t (by linarith [ht.1]) (by linarith [ht.2])), abs_mul,
    abs_of_nonneg (div_nonneg hρ0 Real.pi_pos.le)]
  exact compare_arith hC hcf hc hg0 (by linarith) hρ0 hρ1 hβ hα (Nat.cast_nonneg _) hJ hI hg55

end CompareCore

end LTSmallExp.Local
