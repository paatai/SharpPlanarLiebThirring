import LTSmallExp.Basic.Defs
import LTFixedRank.Selection.DropLemma

/-!
# The chord bound (paper, lines 1001–1006)

For a potential `X` the function `s ↦ ‖B_X(e^s)‖` is convex (`norm_bsMul_exp_le`). Indeed, for
fixed `x ≠ 0` the function `s ↦ 2π G_{e^s}(x) = K₀(e^s |x|)` has derivative `-P(e^s |x|)`,
`P(t) = t K₁(t)`, which increases with `s` because `P` decreases; this is the statement
`(t∂_t)² K₀(t) = t² K₀(t) ≥ 0` of the paper. Hence for `h ≥ 0` the quadratic form
`⟨h, B_X(e^s) h⟩ = ∫∫ h(x) √X(x) G_{e^s}(x - y) √X(y) h(y)` is convex in `s`; replacing `g` by
`|g|` does not decrease `⟨g, B_X(e^s) g⟩` (the kernel is positive), and a positive operator
has norm at most any bound `c ‖g‖²` of its quadratic form.

If the price is at most `P` and the pole is one, then `‖B_X(1)‖ = 1`, and by `(BS)` the norm is
at most `1/2` at `s = S = (1 + log(4P))/g`. The chord from `0` to `S` gives
`‖B_X(e^s)‖ ≤ 1 - s/(2S)` for `0 ≤ s ≤ S`; the backward extension, i.e. convexity on
`[-s, S] ∋ 0`, gives `‖B_X(e^{-s})‖ ≥ 1 + s/(2S)`. Thus the margin is `c g s` on either side of
zero for `0 ≤ s ≤ 1`, with `c = 1/(2(1 + log(4P)))`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp

open LTFixedRank (bsMul bsKernel freeKernel besselP L2)

variable {γ : ℝ}

/-- `s ↦ G_{e^s}(x)` is convex. -/
theorem freeKernel_exp_le (x : Plane) {l s₁ s₂ : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    freeKernel (Real.exp (l * s₁ + (1 - l) * s₂)) x ≤
      l * freeKernel (Real.exp s₁) x + (1 - l) * freeKernel (Real.exp s₂) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [freeKernel, norm_zero, mul_zero]
    exact le_of_eq (by ring)
  set φ : ℝ → ℝ := fun s => 2 * Real.pi * freeKernel (Real.exp s) x with hφ
  have hd : ∀ s, HasDerivAt φ (-besselP (Real.exp s * ‖x‖)) s := fun s =>
    LTFixedRank.hasDerivAt_freeKernel_log s hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine Monotone.convexOn_univ_of_deriv (fun s => (hd s).differentiableAt) ?_
    intro s t hst
    rw [(hd s).deriv, (hd t).deriv]
    have hmono : besselP (Real.exp t * ‖x‖) ≤ besselP (Real.exp s * ‖x‖) :=
      LTFixedRank.besselP_antitoneOn (Set.mem_Ioi.2 (mul_pos (Real.exp_pos s) hx'))
        (Set.mem_Ioi.2 (mul_pos (Real.exp_pos t) hx'))
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hst) hx'.le)
    linarith
  have h := hconv.2 (Set.mem_univ s₁) (Set.mem_univ s₂) hl0 (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul, hφ] at h
  have hπ : 0 < 2 * Real.pi := by positivity
  refine le_of_mul_le_mul_left ?_ hπ
  calc 2 * Real.pi * freeKernel (Real.exp (l * s₁ + (1 - l) * s₂)) x
      ≤ l * (2 * Real.pi * freeKernel (Real.exp s₁) x) +
          (1 - l) * (2 * Real.pi * freeKernel (Real.exp s₂) x) := h
    _ = 2 * Real.pi * (l * freeKernel (Real.exp s₁) x + (1 - l) * freeKernel (Real.exp s₂) x) := by
        ring

/-- For `h ≥ 0` the quadratic form `⟨h, B_X(e^s) h⟩` is convex in `s`. -/
theorem inner_bsMul_exp_le (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {l s₁ s₂ : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h : L2) (hh : 0 ≤ᵐ[volume] (h : Plane → ℝ)) :
    ⟪h, bsMul X (Real.exp (l * s₁ + (1 - l) * s₂)) h⟫_ℝ ≤
      l * ⟪h, bsMul X (Real.exp s₁) h⟫_ℝ + (1 - l) * ⟪h, bsMul X (Real.exp s₂) h⟫_ℝ := by
  have hk : ∀ s : ℝ, LTFixedRank.IsBoundedKernel volume (bsKernel X (Real.exp s)) := fun s =>
    LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp
      (Real.exp_pos s)
  rw [LTFixedRank.DropLemma.inner_bsMul (hk _), LTFixedRank.DropLemma.inner_bsMul (hk _),
    LTFixedRank.DropLemma.inner_bsMul (hk _)]
  have i₀ := LTFixedRank.integrable_kernel_prod (hk (l * s₁ + (1 - l) * s₂)) h h
  have i₁ := LTFixedRank.integrable_kernel_prod (hk s₁) h h
  have i₂ := LTFixedRank.integrable_kernel_prod (hk s₂) h h
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₁.const_mul l) (i₂.const_mul (1 - l))]
  refine integral_mono_ae i₀ ((i₁.const_mul l).add (i₂.const_mul (1 - l))) ?_
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ h z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hh
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), 0 ≤ h z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hh
  filter_upwards [h1, h2] with z hz1 hz2
  have e : ∀ u, h z.1 * (bsKernel X u z.1 z.2 * h z.2) =
      (h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2) * freeKernel u (z.1 - z.2) :=
    fun u => by simp only [bsKernel]; ring
  simp only [e]
  have hp : 0 ≤ h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hz1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hz2
  have hker := freeKernel_exp_le (z.1 - z.2) (s₁ := s₁) (s₂ := s₂) hl0 hl1
  calc (h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2) *
        freeKernel (Real.exp (l * s₁ + (1 - l) * s₂)) (z.1 - z.2)
      ≤ (h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2) *
        (l * freeKernel (Real.exp s₁) (z.1 - z.2) +
          (1 - l) * freeKernel (Real.exp s₂) (z.1 - z.2)) :=
        mul_le_mul_of_nonneg_left hker hp
    _ = l * ((h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2) *
          freeKernel (Real.exp s₁) (z.1 - z.2)) +
        (1 - l) * ((h z.1 * Real.sqrt (X z.1) * Real.sqrt (X z.2) * h z.2) *
          freeKernel (Real.exp s₂) (z.1 - z.2)) := by ring

/-- Convexity of `s ↦ ‖B_X(e^s)‖`: for `0 ≤ l ≤ 1`,
`‖B_X(e^{l s₁ + (1-l) s₂})‖ ≤ l ‖B_X(e^{s₁})‖ + (1 - l) ‖B_X(e^{s₂})‖`. -/
theorem norm_bsMul_exp_le (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {l s₁ s₂ : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ‖bsMul X (Real.exp (l * s₁ + (1 - l) * s₂))‖ ≤
      l * ‖bsMul X (Real.exp s₁)‖ + (1 - l) * ‖bsMul X (Real.exp s₂)‖ := by
  have hpos := LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp
    (Real.exp_pos (l * s₁ + (1 - l) * s₂))
  have hk := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp
    (Real.exp_pos (l * s₁ + (1 - l) * s₂))
  have hc : 0 ≤ l * ‖bsMul X (Real.exp s₁)‖ + (1 - l) * ‖bsMul X (Real.exp s₂)‖ :=
    add_nonneg (mul_nonneg hl0 (norm_nonneg _)) (mul_nonneg (sub_nonneg.2 hl1) (norm_nonneg _))
  refine LTFixedRank.DropLemma.norm_le_of_inner_le hpos hc fun g => ?_
  refine (LTFixedRank.DropLemma.inner_le_inner_absL2 hk g).trans ?_
  set h := LTFixedRank.DropLemma.absL2 g
  have hh : 0 ≤ᵐ[volume] (h : Plane → ℝ) :=
    (LTFixedRank.DropLemma.absL2_ae g).mono fun x hx => by rw [hx]; exact abs_nonneg _
  rw [← LTFixedRank.DropLemma.norm_absL2 g]
  have hop : ∀ T : L2 →L[ℝ] L2, ⟪h, T h⟫_ℝ ≤ ‖T‖ * ‖h‖ ^ 2 := fun T => by
    calc ⟪h, T h⟫_ℝ ≤ ‖h‖ * ‖T h‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖T‖ * ‖h‖) := by gcongr; exact T.le_opNorm h
      _ = ‖T‖ * ‖h‖ ^ 2 := by ring
  calc ⟪h, bsMul X (Real.exp (l * s₁ + (1 - l) * s₂)) h⟫_ℝ
      ≤ l * ⟪h, bsMul X (Real.exp s₁) h⟫_ℝ + (1 - l) * ⟪h, bsMul X (Real.exp s₂) h⟫_ℝ :=
        inner_bsMul_exp_le hγ hX hl0 hl1 h hh
    _ ≤ l * (‖bsMul X (Real.exp s₁)‖ * ‖h‖ ^ 2) +
          (1 - l) * (‖bsMul X (Real.exp s₂)‖ * ‖h‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hop _) hl0)
          (mul_le_mul_of_nonneg_left (hop _) (sub_nonneg.2 hl1))
    _ = (l * ‖bsMul X (Real.exp s₁)‖ + (1 - l) * ‖bsMul X (Real.exp s₂)‖) * ‖h‖ ^ 2 := by
        ring

/-- At the pole the norm is one: `‖B_X(1)‖ = 1` if `k₁(X) = 1`. -/
theorem norm_bsMul_one_of_pole (hγ : 0 < γ) {X : Plane → ℝ} (hX : Admissible γ X)
    (hX1 : pole X = 1) : ‖bsMul X 1‖ = 1 := by
  have h1 : 1 ≤ ‖bsMul X 1‖ := (le_pole_iff hγ hX one_pos).1 hX1.ge
  have h2 : ‖bsMul X 1‖ ≤ 1 := by
    by_contra h
    have := (lt_pole_iff hγ hX one_pos).2 (lt_of_not_ge h)
    rw [hX1] at this
    exact lt_irrefl _ this
  exact le_antisymm h2 h1

/-- `(BS)` at `s = S = (1 + log(4P))/g`: `‖B_X(e^S)‖ ≤ 1/2` if the price is at most `P`. -/
theorem norm_bsMul_far_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) {P : ℝ} (hP : 1 ≤ P) {X : Plane → ℝ}
    (hX : IsPot γ X) (hXP : price γ X ≤ P) :
    ‖bsMul X (Real.exp ((1 + Real.log (4 * P)) / γ))‖ ≤ 1 / 2 := by
  set L := 1 + Real.log (4 * P) with hL
  have hP0 : 0 < P := by linarith
  have hb := norm_bsMul_le_price hγ hX.measurable hX.nonneg hX.memLp
    (Real.exp_pos (L / γ))
  have hr : Real.exp (L / γ) ^ LTFixedRank.Exps.r γ = Real.exp (2 * L) := by
    rw [← Real.exp_mul]
    congr 1
    simp only [LTFixedRank.Exps.r]
    field_simp
  rw [hr] at hb
  have e : Real.exp (2 * L) = Real.exp 2 * ((4 * P) * (4 * P)) := by
    rw [hL, show 2 * (1 + Real.log (4 * P)) = 2 + (Real.log (4 * P) + Real.log (4 * P)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  have hexp : 16 * P ≤ Real.exp (2 * L) := by
    have h3 := Real.add_one_le_exp 2
    rw [e]
    nlinarith
  have hx0 : 0 ≤ price γ X / Real.exp (2 * L) :=
    div_nonneg (price_nonneg hX.nonneg) (Real.exp_pos _).le
  have hx : price γ X / Real.exp (2 * L) ≤ 1 / 16 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hp : 0 < LTFixedRank.Exps.p γ := LTFixedRank.Exps.p_pos hγ
  have hp1 : (1 : ℝ) / 2 ≤ 1 / LTFixedRank.Exps.p γ := by
    refine one_div_le_one_div_of_le hp ?_
    simp only [LTFixedRank.Exps.p]
    linarith
  have h16 : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2) = 1 / 4 := by
    rw [show ((1 : ℝ) / 16) = (1 / 4) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  calc ‖bsMul X (Real.exp (L / γ))‖
      ≤ (price γ X / Real.exp (2 * L)) ^ (1 / LTFixedRank.Exps.p γ) := hb
    _ ≤ (1 / 16) ^ (1 / LTFixedRank.Exps.p γ) :=
        Real.rpow_le_rpow hx0 hx (div_pos one_pos hp).le
    _ ≤ (1 / 16) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp1
    _ = 1 / 4 := h16
    _ ≤ 1 / 2 := by norm_num

/-- The chord bound: for price at most `P` and pole one, `‖B_X(e^s)‖ ≤ 1 − c g s` and
`‖B_X(e^{−s})‖ ≥ 1 + c g s` for `0 ≤ s ≤ 1`, with `c > 0` depending only on `P`. -/
theorem chord_bound {P : ℝ} (hP : 1 ≤ P) : ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ P → pole X = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖bsMul X (Real.exp s)‖ ≤ 1 - c * γ * s ∧ 1 + c * γ * s ≤ ‖bsMul X (Real.exp (-s))‖ := by
  set L := 1 + Real.log (4 * P) with hL
  have hlog : 0 ≤ Real.log (4 * P) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨1 / (2 * L), by positivity, fun γ hγ hγ1 X hX hXP hX1 s hs0 hs1 => ?_⟩
  set S := L / γ with hS
  have hS1 : 1 ≤ S := by rw [hS, le_div_iff₀ hγ]; linarith
  have hS0 : 0 < S := by linarith
  have hone := norm_bsMul_one_of_pole hγ hX hX1
  have hfar : ‖bsMul X (Real.exp S)‖ ≤ 1 / 2 := norm_bsMul_far_le hγ hγ1 hP hX.isPot hXP
  have hc : 1 / (2 * L) * γ = 1 / (2 * S) := by
    rw [hS]
    field_simp
  constructor
  · have hl0 : 0 ≤ s / S := div_nonneg hs0 hS0.le
    have hl1 : s / S ≤ 1 := by rw [div_le_one hS0]; linarith
    have h := norm_bsMul_exp_le hγ hX.isPot (s₁ := S) (s₂ := 0) hl0 hl1
    have e : s / S * S + (1 - s / S) * 0 = s := by
      rw [mul_zero, add_zero]
      exact div_mul_cancel₀ s hS0.ne'
    rw [e, Real.exp_zero, hone] at h
    have h2 : s / S * ‖bsMul X (Real.exp S)‖ ≤ s / S * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfar hl0
    have h3 : 1 / (2 * L) * γ * s = s / S * (1 / 2) := by
      rw [hc]
      field_simp
    linarith
  · have hSs : 0 < S + s := by linarith
    have hl0 : 0 ≤ S / (S + s) := div_nonneg hS0.le hSs.le
    have hl1 : S / (S + s) ≤ 1 := by rw [div_le_one hSs]; linarith
    have h := norm_bsMul_exp_le hγ hX.isPot (s₁ := -s) (s₂ := S) hl0 hl1
    have e : S / (S + s) * -s + (1 - S / (S + s)) * S = 0 := by
      field_simp
      ring
    rw [e, Real.exp_zero, hone] at h
    have h2 : (1 - S / (S + s)) * ‖bsMul X (Real.exp S)‖ ≤ (1 - S / (S + s)) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfar (sub_nonneg.2 hl1)
    set N := ‖bsMul X (Real.exp (-s))‖
    have h3 : 1 ≤ S / (S + s) * N + (1 - S / (S + s)) * (1 / 2) := by linarith
    have e2 : S / (S + s) * N + (1 - S / (S + s)) * (1 / 2) = (S * N + s / 2) / (S + s) := by
      field_simp
      ring
    rw [e2, le_div_iff₀ hSs] at h3
    rw [show 1 / (2 * L) * γ * s = s / (2 * S) by rw [hc]; field_simp]
    rw [← sub_nonneg]
    have e3 : N - (1 + s / (2 * S)) = (S * N + s / 2 - (S + s)) / S := by
      field_simp
      ring
    rw [e3]
    exact div_nonneg (by linarith) hS0.le

/-- The chord bound for small `g`. -/
theorem chord_bound_eventually {P : ℝ} (hP : 1 ≤ P) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ P → pole X = 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖bsMul X (Real.exp s)‖ ≤ 1 - c * γ * s ∧ 1 + c * γ * s ≤ ‖bsMul X (Real.exp (-s))‖ := by
  obtain ⟨c, hc, h⟩ := chord_bound hP
  refine ⟨c, hc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with γ hγ X hX hXP hX1 s hs
  exact h γ hγ.1 hγ.2.le X hX hXP hX1 s hs.1 hs.2

end LTSmallExp
