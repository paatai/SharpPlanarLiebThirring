import LTFixedRank.Scalar.RankOne
import LTFixedRank.Spectral.BSKernel
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.FreeKernel.Resolvent

/-!
# The drop lemma

Paper, Section 2.1, first paragraph: if `‖B_Z(1)‖ = 1` and `𝒫(Z) ≤ C_*`, then with
`b = γ^{1/5}` and `K_b = e^{b/γ}` one has `‖B_Z(K_b)‖ ≤ 1 - c_* b`.

Proof. `s ↦ 2π G_{e^s}(x)` has derivative `-P(e^s|x|)`, which increases in `s`, so it is convex
and its slopes increase (`DropLemma.freeKernel_slope`): with `β = b/γ`, `δ = D/γ`,
`G_1 - G_{K_b} ≥ (b/D)(G_{K_b} - G_{K'})`, `K' = K_b e^{D/γ}`, pointwise. For `h ≥ 0` in `L²`
this gives `(b/D)(⟨h,B(K_b)h⟩ - ⟨h,B(K')h⟩) ≤ ⟨h,B(1)h⟩ - ⟨h,B(K_b)h⟩`. By `(scalar)`,
`‖B(K')‖ ≤ 1/2` for `D = D(C_*)`, and `⟨h,B(1)h⟩ ≤ ‖h‖²`, so `⟨h,B(K_b)h⟩ ≤ (1 - c_* b)‖h‖²`.
Replacing `g` by `|g|` only increases `⟨g,B g⟩` (positive kernel), and a positive operator has
norm at most any upper bound of its quadratic form. This replaces the paper's localization to a
ball of radius `A/K_b`: no localization or top eigenvector is needed.

The kernel `√Z(x) G_u(x-y) √Z(y)` is a bounded kernel for admissible `Z`
(`isBoundedKernel_bs_of_admissible`).
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The selection parameter `b = γ^{1/5}`. -/
def selB (γ : ℝ) : ℝ := γ ^ (1 / 5 : ℝ)

namespace DropLemma

variable {γ : ℝ} {Y : Plane → ℝ} {u : ℝ}

/-- Increasing slopes of `s ↦ G_{e^s}(x)`: for `β, δ > 0`,
`(β/δ) (G_{e^β}(x) - G_{e^{β+δ}}(x)) ≤ G_1(x) - G_{e^β}(x)`. -/
theorem freeKernel_slope (x : Plane) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    β / δ * (freeKernel (exp β) x - freeKernel (exp (β + δ)) x) ≤
      freeKernel 1 x - freeKernel (exp β) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [freeKernel]
  set φ : ℝ → ℝ := fun s => 2 * π * freeKernel (exp s) x with hφ
  have hd : ∀ s, HasDerivAt φ (-besselP (exp s * ‖x‖)) s := fun s =>
    hasDerivAt_freeKernel_log s hx
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  obtain ⟨c₁, hc₁, h₁⟩ := exists_hasDerivAt_eq_slope φ (fun s => -besselP (exp s * ‖x‖)) hβ
    hc.continuousOn (fun s _ => hd s)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_hasDerivAt_eq_slope φ (fun s => -besselP (exp s * ‖x‖))
    (lt_add_of_pos_right β hδ) hc.continuousOn (fun s _ => hd s)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmono : besselP (exp c₂ * ‖x‖) ≤ besselP (exp c₁ * ‖x‖) :=
    besselP_antitoneOn (mul_pos (exp_pos _) hx') (mul_pos (exp_pos _) hx')
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hc₁.2.trans hc₂.1).le) hx'.le)
  simp only [hφ, exp_zero, sub_zero, add_sub_cancel_left] at h₁ h₂
  rw [eq_div_iff hβ.ne'] at h₁
  rw [eq_div_iff hδ.ne'] at h₂
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
  have hpi : 0 < 2 * π := by positivity
  refine le_of_mul_le_mul_left ?_ hpi
  nlinarith [mul_le_mul_of_nonneg_left hmono (mul_pos hβ hδ).le]

/-- The quadratic form of `B_Y(u)` as an integral over `ℝ² × ℝ²`. -/
theorem inner_bsMul (hk : IsBoundedKernel volume (bsKernel Y u)) (f g : L2) :
    ⟪f, bsMul Y u g⟫_ℝ =
      ∫ z : Plane × Plane, f z.1 * (bsKernel Y u z.1 z.2 * g z.2) ∂(volume.prod volume) := by
  rw [bsMul, inner_kernelOp hk, integral_prod _ (integrable_kernel_prod hk f g)]
  simp_rw [integral_const_mul]

/-- `|g|` as an element of `L²`. -/
def absL2 (g : L2) : L2 := (Lp.memLp g).abs.toLp

theorem absL2_ae (g : L2) : (absL2 g : Plane → ℝ) =ᵐ[volume] fun x => |g x| :=
  MemLp.coeFn_toLp _

theorem norm_absL2 (g : L2) : ‖absL2 g‖ = ‖g‖ := by
  rw [absL2, Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.memLp g).abs.aestronglyMeasurable (Lp.aestronglyMeasurable g)
    (Eventually.of_forall fun x => by simp)

/-- Replacing `g` by `|g|` does not decrease the quadratic form of a positive kernel. -/
theorem inner_le_inner_absL2 (hk : IsBoundedKernel volume (bsKernel Y u)) (g : L2) :
    ⟪g, bsMul Y u g⟫_ℝ ≤ ⟪absL2 g, bsMul Y u (absL2 g)⟫_ℝ := by
  rw [inner_bsMul hk, inner_bsMul hk]
  refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans (le_of_eq ?_))
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), absL2 g z.1 = |g z.1| :=
    Measure.quasiMeasurePreserving_fst.ae (absL2_ae g)
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), absL2 g z.2 = |g z.2| :=
    Measure.quasiMeasurePreserving_snd.ae (absL2_ae g)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  have hk0 : 0 ≤ bsKernel Y u z.1 z.2 :=
    mul_nonneg (mul_nonneg (sqrt_nonneg _) (freeKernel_nonneg _ _)) (sqrt_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg hk0]

theorem integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {F₁ F₂ F₃ : α → ℝ}
    (i₁ : Integrable F₁ μ) (i₂ : Integrable F₂ μ) (i₃ : Integrable F₃ μ) (c : ℝ) :
    ∫ z, (F₁ z - F₂ z - c * (F₂ z - F₃ z)) ∂μ =
      (∫ z, F₁ z ∂μ - ∫ z, F₂ z ∂μ) - c * (∫ z, F₂ z ∂μ - ∫ z, F₃ z ∂μ) := by
  rw [integral_sub, integral_sub i₁ i₂, integral_const_mul, integral_sub i₂ i₃]
  · exact i₁.sub i₂
  · exact (i₂.sub i₃).const_mul c

/-- The slope inequality at the level of quadratic forms, for `h ≥ 0`. -/
theorem slope_inner (hγ : 0 < γ) (hY : Admissible γ Y) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (h : L2) (hh : 0 ≤ᵐ[volume] (h : Plane → ℝ)) :
    β / δ * (⟪h, bsMul Y (exp β) h⟫_ℝ - ⟪h, bsMul Y (exp (β + δ)) h⟫_ℝ) ≤
      ⟪h, bsMul Y 1 h⟫_ℝ - ⟪h, bsMul Y (exp β) h⟫_ℝ := by
  have k1 : IsBoundedKernel volume (bsKernel Y 1) := isBoundedKernel_bs_of_admissible hγ hY one_pos
  have k2 : IsBoundedKernel volume (bsKernel Y (exp β)) :=
    isBoundedKernel_bs_of_admissible hγ hY (exp_pos β)
  have k3 : IsBoundedKernel volume (bsKernel Y (exp (β + δ))) :=
    isBoundedKernel_bs_of_admissible hγ hY (exp_pos (β + δ))
  rw [inner_bsMul k1, inner_bsMul k2, inner_bsMul k3]
  have i1 := integrable_kernel_prod k1 h h
  have i2 := integrable_kernel_prod k2 h h
  have i3 := integrable_kernel_prod k3 h h
  rw [← sub_nonneg, ← integral_comb i1 i2 i3]
  refine integral_nonneg_of_ae ?_
  · have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ h z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hh
    have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ h z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hh
    filter_upwards [h1, h2] with z hz1 hz2
    have key := freeKernel_slope (z.1 - z.2) hβ hδ
    have e : h z.1 * (bsKernel Y 1 z.1 z.2 * h z.2) -
        h z.1 * (bsKernel Y (exp β) z.1 z.2 * h z.2) -
        β / δ * (h z.1 * (bsKernel Y (exp β) z.1 z.2 * h z.2) -
          h z.1 * (bsKernel Y (exp (β + δ)) z.1 z.2 * h z.2)) =
        (h z.1 * Real.sqrt (Y z.1) * Real.sqrt (Y z.2) * h z.2) *
          ((freeKernel 1 (z.1 - z.2) - freeKernel (exp β) (z.1 - z.2)) -
            β / δ * (freeKernel (exp β) (z.1 - z.2) - freeKernel (exp (β + δ)) (z.1 - z.2))) := by
      simp only [bsKernel]; ring
    rw [Pi.zero_apply, e]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz1 (sqrt_nonneg _)) (sqrt_nonneg _))
      hz2) (by linarith)

/-- A positive operator whose quadratic form is bounded by `c ‖x‖²` has norm at most `c`. -/
theorem norm_le_of_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have hcs := hT.inner_sq_le x (T x)
  have e : ⟪x, T (T x)⟫_ℝ = ‖T x‖ ^ 2 := by
    rw [← hT.inner_left_eq_inner_right, real_inner_self_eq_norm_sq]
  rw [e] at hcs
  have h1 := h x
  have h2 := h (T x)
  have hx0 : 0 ≤ ⟪x, T x⟫_ℝ := by
    have := hT.re_inner_nonneg_left x
    rw [real_inner_comm]; simpa using this
  have hTx := norm_nonneg (T x)
  have hxn := norm_nonneg x
  have key : ‖T x‖ ^ 4 ≤ (c * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by
    calc ‖T x‖ ^ 4 = (‖T x‖ ^ 2) ^ 2 := by ring
      _ ≤ ⟪x, T x⟫_ℝ * ⟪T x, T (T x)⟫_ℝ := hcs
      _ ≤ (c * ‖x‖ ^ 2) * (c * ‖T x‖ ^ 2) :=
          mul_le_mul h1 h2 (by
            have := hT.re_inner_nonneg_left (T x)
            rw [real_inner_comm]; simpa using this) (by nlinarith)
      _ = (c * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by ring
  rcases eq_or_lt_of_le hTx with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
      have hp2 : 0 < ‖T x‖ ^ 2 := by positivity
      nlinarith
    exact (sq_le_sq₀ hTx (by positivity)).1 this

end DropLemma

open DropLemma in
theorem drop_lemma (Cstar : ℝ) : ∃ cstar > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    ∀ Z : Plane → ℝ, Admissible γ Z → ‖bsMul Z 1‖ = 1 → price γ Z Set.univ ≤ Cstar →
      ‖bsMul Z (Real.exp (selB γ / γ))‖ ≤ 1 - cstar * selB γ := by
  set M := max Cstar 1
  set D := 2 * M
  have hM1 : 1 ≤ M := le_max_right _ _
  have hD : 0 < D := by positivity
  refine ⟨1 / (2 * (D + 1)), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with γ ⟨hγ0, hγ1⟩
  intro Z hZ hnorm hprice
  set b := selB γ
  have hb0 : 0 < b := rpow_pos_of_pos hγ0 _
  have hb1 : b ≤ 1 := rpow_le_one hγ0.le hγ1.le (by norm_num)
  set β := b / γ
  set δ := D / γ
  have hβ : 0 < β := div_pos hb0 hγ0
  have hδ : 0 < δ := div_pos hD hγ0
  have hcoef : β / δ = b / D := by
    simp only [β, δ]; field_simp
  -- `‖B_Z(K')‖ ≤ 1/2` at `K' = e^{β+δ}` from `(scalar)`
  have hfar : ‖bsMul Z (exp (β + δ))‖ ≤ 1 / 2 := by
    have hs := scalar_bound hγ0 hZ (exp_pos (β + δ))
    have hr : exp (β + δ) ^ Exps.r γ = exp (2 * (b + D)) := by
      rw [← exp_mul]; congr 1; simp only [Exps.r, β, δ]; field_simp
    rw [hr] at hs
    have hexp : 4 * M ≤ exp (2 * (b + D)) := by
      have := add_one_le_exp (2 * (b + D))
      simp only [D] at this ⊢; nlinarith
    have hpow : ‖bsMul Z (exp (β + δ))‖ ^ Exps.p γ ≤ 1 / 4 := by
      have hn := rpow_nonneg (norm_nonneg (bsMul Z (exp (β + δ)))) (Exps.p γ)
      have hCM : Cstar ≤ M := le_max_left _ _
      have : 4 * M * ‖bsMul Z (exp (β + δ))‖ ^ Exps.p γ ≤ M := by nlinarith
      nlinarith
    by_contra hlt
    push Not at hlt
    have hp2 : Exps.p γ < 2 := by simp only [Exps.p]; linarith
    have h1 : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ Exps.p γ :=
      rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp2
    have h2 : (1 / 2 : ℝ) ^ Exps.p γ < ‖bsMul Z (exp (β + δ))‖ ^ Exps.p γ :=
      rpow_lt_rpow (by norm_num) hlt (Exps.p_pos hγ0)
    have h3 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
      rw [rpow_two]; norm_num
    linarith
  have hpos := bsMul_isPositive hγ0 hZ (exp_pos β)
  have hk : IsBoundedKernel volume (bsKernel Z (exp β)) :=
    isBoundedKernel_bs_of_admissible hγ0 hZ (exp_pos β)
  have hc0 : 0 ≤ 1 - 1 / (2 * (D + 1)) * b := by
    have : 1 / (2 * (D + 1)) * b ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    linarith
  refine norm_le_of_inner_le hpos hc0 fun g => ?_
  refine (inner_le_inner_absL2 hk g).trans ?_
  set h := absL2 g
  have hh : 0 ≤ᵐ[volume] (h : Plane → ℝ) :=
    (absL2_ae g).mono fun x hx => by rw [hx]; exact abs_nonneg _
  have hsl := slope_inner hγ0 hZ hβ hδ h hh
  rw [hcoef] at hsl
  rw [← norm_absL2 g]
  set n := ‖h‖ ^ 2
  have hn : 0 ≤ n := by positivity
  have hop : ∀ T : L2 →L[ℝ] L2, ⟪h, T h⟫_ℝ ≤ ‖T‖ * n := fun T => by
    calc ⟪h, T h⟫_ℝ ≤ ‖h‖ * ‖T h‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖T‖ * ‖h‖) := by gcongr; exact T.le_opNorm h
      _ = ‖T‖ * n := by ring
  have hA1 : ⟪h, bsMul Z 1 h⟫_ℝ ≤ n := by simpa [hnorm] using hop (bsMul Z 1)
  have hA3 : ⟪h, bsMul Z (exp (β + δ)) h⟫_ℝ ≤ 1 / 2 * n :=
    (hop _).trans (mul_le_mul_of_nonneg_right hfar hn)
  set a := ⟪h, bsMul Z (exp β) h⟫_ℝ
  set c := b / D
  have hc : 0 < c := div_pos hb0 hD
  have h1 : (1 + c) * a ≤ (1 + c / 2) * n := by nlinarith
  have h2 : 1 + c / 2 ≤ (1 + c) * (1 - 1 / (2 * (D + 1)) * b) := by
    simp only [c]
    rw [← sub_nonneg]
    have e : (1 + b / D) * (1 - 1 / (2 * (D + 1)) * b) - (1 + b / D / 2) =
        b * (1 - b) / (2 * D * (D + 1)) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ 1 - b := by linarith
    positivity
  have h3 : (1 + c) * a ≤ (1 + c) * ((1 - 1 / (2 * (D + 1)) * b) * n) := by
    calc (1 + c) * a ≤ (1 + c / 2) * n := h1
      _ ≤ (1 + c) * (1 - 1 / (2 * (D + 1)) * b) * n := mul_le_mul_of_nonneg_right h2 hn
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by linarith)

end LTFixedRank
