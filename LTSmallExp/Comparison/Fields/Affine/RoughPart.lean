import LTSmallExp.Comparison.Fields.Affine.SmoothPart

/-!
# The rough part of the affine remainder

With `s_i = R 2^{-i}` and `T_i = φ_{s_i/2} * f - φ_{s_i} * f`, the remainder is the telescoping sum
`r f = Σ_{i<N} T_i + (f - φ_{s_N} * f) + (φ_R * f - P f)`. On `U = B(x, (L+1/2)R)`:
* `T_i = s_i W_i` with `W_i = (φ'_{s_i/2} + φ'_{s_i}) * Σ_a (Θ_a)_{s_i} * F_a`;
* `∂_b T_i = E_{i,b} = (φ'_{s_i/2} + φ'_{s_i}) * (Δ_{s_i} * F_b)`,
all kernels `Θ_a`, `Δ` having mean zero. Gagliardo–Nirenberg on the disk then bounds the
`L^{2Q}` average of `T_i` by `4^{-i/Q}` times local `L²` norms of `W_i` and `E_{i,b}`; this is
the quantitative form of the step "`f - φ_R * f = R K_R * ∇f` and Gagliardo–Nirenberg" of paper
lines 1295–1300, with the singular kernel `K` replaced by the dyadic sum of smooth pieces.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-- `V_s = Σ_a (Θ_a)_s * F_a`. -/
def roughV (s : ℝ) (F : Fin 2 → Plane → ℝ) (z : Plane) : ℝ :=
  ∑ a, conv (dil s (theta a)) (F a) z

/-- `W_s = (φ'_{s/2} + φ'_s) * V_s`. -/
def roughW (s : ℝ) (F : Fin 2 → Plane → ℝ) (z : Plane) : ℝ :=
  conv (dil (s / 2) bump) (roughV s F) z + conv (dil s bump) (roughV s F) z

/-- `E_{s,b} = (φ'_{s/2} + φ'_s) * (Δ_s * F_b)`. -/
def roughE (s : ℝ) (F : Fin 2 → Plane → ℝ) (b : Fin 2) (z : Plane) : ℝ :=
  conv (dil (s / 2) bump) (conv (dil s bumpDiff) (F b)) z +
    conv (dil s bump) (conv (dil s bumpDiff) (F b)) z

theorem theta_dil_mem {s : ℝ} (hs : 0 < s) (a : Fin 2) : dil s (theta a) ∈ testFunctions :=
  dil_mem hs (theta_mem a)

theorem roughV_mem {s : ℝ} (hs : 0 < s) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ a, F a ∈ testFunctions) : roughV s F ∈ testFunctions := by
  have h : ∀ a, conv (dil s (theta a)) (F a) ∈ testFunctions := fun a =>
    conv_mem (theta_dil_mem hs a) (hF a)
  have e : roughV s F = fun z => conv (dil s (theta 0)) (F 0) z +
      conv (dil s (theta 1)) (F 1) z := by
    funext z; simp [roughV, Fin.sum_univ_two]
  rw [e]
  exact ⟨(h 0).1.add (h 1).1, (h 0).2.add (h 1).2⟩

theorem add_conv_mem {s : ℝ} (hs : 0 < s) {V : Plane → ℝ} (hV : V ∈ testFunctions) :
    (fun z => conv (dil (s / 2) bump) V z + conv (dil s bump) V z) ∈ testFunctions := by
  have h1 := conv_mem (dil_mem (by positivity : 0 < s / 2) bump_mem) hV
  have h2 := conv_mem (dil_mem hs bump_mem) hV
  exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩

theorem roughW_mem {s : ℝ} (hs : 0 < s) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ a, F a ∈ testFunctions) : roughW s F ∈ testFunctions :=
  add_conv_mem hs (roughV_mem hs hF)

theorem roughE_mem {s : ℝ} (hs : 0 < s) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ a, F a ∈ testFunctions) (b : Fin 2) : roughE s F b ∈ testFunctions :=
  add_conv_mem hs (conv_mem (dil_mem hs bumpDiff_mem) (hF b))

theorem dil_bumpDiff_apply (s : ℝ) (t : Plane) :
    dil s bumpDiff t = dil (s / 2) bump t - dil s bump t := by
  rw [← dil_dil_half]; simp only [dil, bumpDiff]; ring

/-- `φ_{s/2} * G - φ_s * G = (φ'_{s/2} + φ'_s) * (Δ_s * G)`. -/
theorem smoothOp_half_sub {s : ℝ} (hs : 0 < s) {G : Plane → ℝ} (hG : G ∈ testFunctions)
    (z : Plane) :
    smoothOp (s / 2) G z - smoothOp s G z =
      conv (dil (s / 2) bump) (conv (dil s bumpDiff) G) z +
        conv (dil s bump) (conv (dil s bumpDiff) G) z := by
  have hb2 : dil (s / 2) bump ∈ testFunctions := dil_mem (by positivity) bump_mem
  have hb1 : dil s bump ∈ testFunctions := dil_mem hs bump_mem
  have hA := conv_mem hb2 hG
  have hB := conv_mem hb1 hG
  have hD : conv (dil s bumpDiff) G =
      fun w => conv (dil (s / 2) bump) G w - conv (dil s bump) G w := by
    funext w
    rw [show dil s bumpDiff = fun t => dil (s / 2) bump t - dil s bump t from
      funext (dil_bumpDiff_apply s)]
    exact conv_sub_left hb2 hb1 hG.1.continuous w
  rw [hD, conv_sub_right hb2 hA.1.continuous hB.1.continuous,
    conv_sub_right hb1 hA.1.continuous hB.1.continuous, conv_conv_comm hb1 hb2 hG.1.continuous z]
  simp only [smoothOp]
  ring

theorem dist_lt_of_three {x y w v : Plane} {a b c : ℝ} (hy : dist y x < c) (hw : dist w y < b)
    (hv : dist v w < a) : dist v x < a + b + c :=
  calc dist v x ≤ dist v w + dist w y + dist y x := dist_triangle4 _ _ _ _
    _ < a + b + c := by linarith

/-- On `B(x, (L+1/2)R)`: `φ_{s/2} * f - φ_s * f = s W_s`. -/
theorem smoothOp_half_sub_eq {s R L : ℝ} (hs : 0 < s) (hsR : s ≤ R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hFf : ∀ a, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F a y = fderiv ℝ f y (ev a))
    {y : Plane} (hy : y ∈ ball x ((L + 1 / 2) * R)) :
    smoothOp (s / 2) f y - smoothOp s f y = s * roughW s F y := by
  rw [smoothOp_half_sub hs hf y, roughW, mul_add, ← conv_const_mul_right, ← conv_const_mul_right]
  have hinner : ∀ w ∈ ball y (s / 32), conv (dil s bumpDiff) f w = s * roughV s F w := by
    intro w hw
    rw [conv_dil_bumpDiff hs hf w, roughV]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    refine conv_congr_ball (support_dil hs (support_theta a)) fun v hv => (hFf a v ?_).symm
    rw [mem_ball] at hy hw hv
    rw [mem_closedBall]
    have := dist_lt_of_three hy hw hv
    nlinarith
  congr 1
  · refine conv_congr_ball (ρ := s / 32) ((support_dil_bump (by positivity)).trans
      (ball_subset_ball (by linarith))) hinner
  · exact conv_congr_ball (support_dil_bump hs) hinner

/-- On `B(x, (L+1/2)R)`: `∂_b (φ_{s/2} * f - φ_s * f) = E_{s,b}`. -/
theorem fderiv_smoothOp_half_sub_eq {s R L : ℝ} (hs : 0 < s) (hsR : s ≤ R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hFf : ∀ a, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F a y = fderiv ℝ f y (ev a))
    (b : Fin 2) {y : Plane} (hy : y ∈ ball x ((L + 1 / 2) * R)) :
    fderiv ℝ (fun z => smoothOp (s / 2) f z - smoothOp s f z) y (ev b) = roughE s F b y := by
  have hd2 := ((smoothOp_mem (by positivity : 0 < s / 2) hf).1.differentiable (by simp)) y
  have hd1 := ((smoothOp_mem hs hf).1.differentiable (by simp)) y
  have hsub : HasFDerivAt (fun z => smoothOp (s / 2) f z - smoothOp s f z)
      (fderiv ℝ (smoothOp (s / 2) f) y - fderiv ℝ (smoothOp s f) y) y :=
    hd2.hasFDerivAt.sub hd1.hasFDerivAt
  rw [hsub.fderiv, sub_apply,
    fderiv_smoothOp_apply (by positivity) hf,
    fderiv_smoothOp_apply hs hf, smoothOp_half_sub hs (fderiv_apply_mem hf (ev b)) y, roughE]
  have hinner : ∀ w ∈ ball y (s / 32), conv (dil s bumpDiff) (fun z => fderiv ℝ f z (ev b)) w =
      conv (dil s bumpDiff) (F b) w := by
    intro w hw
    refine conv_congr_ball (support_dil hs support_bumpDiff) fun v hv => (hFf b v ?_).symm
    rw [mem_ball] at hy hw hv
    rw [mem_closedBall]
    have := dist_lt_of_three hy hw hv
    nlinarith
  congr 1
  · exact conv_congr_ball (ρ := s / 32) ((support_dil_bump (by positivity)).trans
      (ball_subset_ball (by linarith))) hinner
  · exact conv_congr_ball (support_dil_bump hs) hinner

/-! ### One dyadic level -/

/-- The `L^{2Q}` average of `T_i = φ_{s_i/2} * f - φ_{s_i} * f` on `B(x, LR)`, `s_i = R 2^{-i}`. -/
theorem rough_level_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {Q : ℝ}
    (hQ : 1 ≤ Q) {f : Plane → ℝ} (hf : f ∈ testFunctions) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L)
    {x : Plane} {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F b y = fderiv ℝ f y (ev b)) (i : ℕ) :
    (⨍ y in ball x (L * R),
        |smoothOp (R / 2 ^ i / 2) f y - smoothOp (R / 2 ^ i) f y| ^ (2 * Q)) ^ Q⁻¹ ≤
      gnA * Q ^ 2 * ((((2 : ℝ) ^ i) ^ 2)⁻¹) ^ Q⁻¹ *
        ((1 + 72 * M ^ 2) * (∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2) +
          2 * ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2) := by
  set s := R / 2 ^ i with hs_def
  have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have hs : 0 < s := by positivity
  have hsR : s ≤ R := div_le_self hR.le h2i
  set T : Plane → ℝ := fun z => smoothOp (s / 2) f z - smoothOp s f z with hT_def
  have hT : T ∈ testFunctions := by
    have h1 := smoothOp_mem (by positivity : 0 < s / 2) hf
    have h2 := smoothOp_mem hs hf
    exact ⟨h1.1.sub h2.1, h1.2.sub h2.2⟩
  have hgn := setAverage_rpow_le_gn hM hQ hT x hR hL
  set U := ball x ((L + 1 / 2) * R) with hU
  set α := ∫ y in U, roughW s F y ^ 2 with hα
  set I := ∑ b, ∫ y in U, roughE s F b y ^ 2 with hI
  have hT2 : ∫ y in U, T y ^ 2 = s ^ 2 * α := by
    rw [hα, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    simp only [hT_def]
    rw [smoothOp_half_sub_eq hs hsR hf hFf hy]
    ring
  have hdT : ∫ y in U, ‖fderiv ℝ T y‖ ^ 2 = I := by
    have hint : ∀ b ∈ (Finset.univ : Finset (Fin 2)), IntegrableOn (fun y => roughE s F b y ^ 2) U :=
      fun b _ => integrableOn_ball_of_continuous ((roughE_mem hs hF b).1.continuous.pow 2) x _
    rw [hI, ← integral_finsetSum _ hint]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    show ‖fderiv ℝ T y‖ ^ 2 = ∑ b, roughE s F b y ^ 2
    rw [norm_sq_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [fderiv_smoothOp_half_sub_eq hs hsR hf hFf b hy]
  set τ := (((2 : ℝ) ^ i) ^ 2)⁻¹ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h2i)
  have hRT : (R ^ 2)⁻¹ * ∫ y in U, T y ^ 2 = τ * α := by
    rw [hT2, hs_def, hτ]; field_simp
  rw [hRT, hdT] at hgn
  have hα0 : 0 ≤ α := setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun b _ =>
    setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have hY := rpow_mul_rpow_le hQ hτ0 hτ1 hα0 hI0 (by positivity : (0 : ℝ) ≤ 72 * M ^ 2)
  have hgn0 : 0 ≤ gnA * Q ^ 2 := mul_nonneg (zero_le_one.trans one_le_gnA) (sq_nonneg _)
  calc _ ≤ gnA * Q ^ 2 * (τ * α) ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * (τ * α)) ^ (1 - Q⁻¹) := hgn
    _ = gnA * Q ^ 2 * ((τ * α) ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * (τ * α)) ^ (1 - Q⁻¹)) := by ring
    _ ≤ gnA * Q ^ 2 * (τ ^ Q⁻¹ * ((1 + 72 * M ^ 2) * α + 2 * I)) :=
        mul_le_mul_of_nonneg_left hY hgn0
    _ = _ := by ring

/-- The weights of the dyadic levels: `(2^{-i/Q})^{1/Q - 2} (4^{-i})^{1/Q} = (2^{-1/Q²})^i`. -/
theorem level_weight_eq (Q : ℝ) (i : ℕ) :
    (((2 : ℝ) ^ (-Q⁻¹)) ^ i) ^ (Q⁻¹ - 2) * ((((2 : ℝ) ^ i) ^ 2)⁻¹) ^ Q⁻¹ =
      ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have e1 : ((2 : ℝ) ^ (-Q⁻¹)) ^ i = (2 : ℝ) ^ (-Q⁻¹ * i) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
  have e2 : (((2 : ℝ) ^ i) ^ 2)⁻¹ = (2 : ℝ) ^ (-(2 * (i : ℝ))) := by
    rw [Real.rpow_neg h2.le, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
  have e3 : ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i = (2 : ℝ) ^ (-(Q⁻¹ ^ 2) * i) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
  rw [e1, e2, e3, ← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
  congr 1
  ring

/-! ### One site -/

/-- **The remainder at one site.** For every `N`, with `δ` a bound for `f - φ_{R 2^{-N}} * f` on the
disk, the `L^{2Q}` average of `r f` on `B(x, LR)` is controlled by the dyadic levels `i < N`, the
smooth part and `δ`. -/
theorem site_rem_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {Q : ℝ}
    (hQ : 1 ≤ Q) {f : Plane → ℝ} (hf : f ∈ testFunctions) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L)
    {x : Plane} {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((L + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ y ∈ ball x (L * R), |f y - smoothOp (R / 2 ^ N) f y| ≤ δ) :
    (⨍ y in ball x (L * R), |affineRem R x f y| ^ (2 * Q)) ^ Q⁻¹ ≤
      (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i *
          ((1 + 72 * M ^ 2) * (∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2) +
            2 * ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2) +
        2 * δ ^ 2 + 2 * (L ^ 4 * bumpMass⁻¹ * ∑ a, ∑ b, ∫ z in ball x ((L + 1) * R),
          conv (dil R (dbump a)) (F b) z ^ 2)) := by
  have hQ0 : 0 < Q := by linarith
  have hLR : 0 < L * R := by nlinarith
  set σ2 := L ^ 4 * bumpMass⁻¹ * ∑ a, ∑ b, ∫ z in ball x ((L + 1) * R),
    conv (dil R (dbump a)) (F b) z ^ 2 with hσ2
  have hσ20 : 0 ≤ σ2 := by
    have := bumpMass_pos
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _)
  set u : ℕ → Plane → ℝ := fun i y => smoothOp (R / 2 ^ i / 2) f y - smoothOp (R / 2 ^ i) f y
    with hu
  set v : Plane → ℝ := fun y => (f y - smoothOp (R / 2 ^ N) f y) +
    (smoothOp R f y - affineApprox R x f y) with hv
  have hdecomp : ∀ y, affineRem R x f y = ∑ i ∈ Finset.range N, u i y + v y := by
    intro y
    have htel : ∑ i ∈ Finset.range N, u i y = smoothOp (R / 2 ^ N) f y - smoothOp R f y := by
      have := Finset.sum_range_sub (fun i => smoothOp (R / 2 ^ i) f y) N
      simp only [pow_zero, div_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hu, pow_succ, div_div]
    rw [htel, affineRem, hv]
    ring
  have hvb : ∀ y ∈ ball x (L * R), |v y| ≤ δ + Real.sqrt σ2 := by
    intro y hy
    have h1 := hδ y hy
    have h2 : |smoothOp R f y - affineApprox R x f y| ≤ Real.sqrt σ2 :=
      Real.abs_le_sqrt (sq_smoothOp_sub_affineApprox_le hf hR hL hF hFf hy)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  set w : ℕ → ℝ := fun i => ((2 : ℝ) ^ (-Q⁻¹)) ^ i with hw
  have hw0 : ∀ i ∈ Finset.range N, 0 < w i := fun i _ => by positivity
  have hucont : ∀ i ∈ Finset.range N, Continuous (u i) := fun i _ =>
    (smoothOp_mem (by positivity) hf).1.continuous.sub (smoothOp_mem (by positivity) hf).1.continuous
  have hJ := setAverage_rpow_sum_add_le hQ x hLR (Finset.range N) u hucont w hw0 v
    (by positivity : 0 ≤ δ + Real.sqrt σ2) hvb
  have hlhs : (⨍ y in ball x (L * R), |affineRem R x f y| ^ (2 * Q)) =
      ⨍ y in ball x (L * R), |∑ i ∈ Finset.range N, u i y + v y| ^ (2 * Q) := by
    simp only [hdecomp]
  rw [hlhs]
  refine hJ.trans ?_
  have hQi : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  have hW : ∑ i ∈ Finset.range N, w i + 1 ≤ 4 * Q + 1 := by
    have := sum_rpow_two_neg_le (inv_pos.2 hQ0) hQi N
    rw [div_inv_eq_mul] at this
    linarith
  have hW0 : 0 ≤ ∑ i ∈ Finset.range N, w i + 1 := by
    have := Finset.sum_nonneg fun i hi => (hw0 i hi).le; linarith
  set Z : ℕ → ℝ := fun i =>
    (1 + 72 * M ^ 2) * (∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2) +
      2 * ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2 with hZ
  have hterm : ∀ i ∈ Finset.range N, w i ^ (Q⁻¹ - 2) *
      (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹ ≤
      gnA * Q ^ 2 * (((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * Z i) := by
    intro i hi
    have hlev := rough_level_le hM hQ hf hR hL hF hFf i
    have hwi : 0 ≤ w i ^ (Q⁻¹ - 2) := Real.rpow_nonneg (hw0 i hi).le _
    calc w i ^ (Q⁻¹ - 2) * (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹
        ≤ w i ^ (Q⁻¹ - 2) * (gnA * Q ^ 2 * ((((2 : ℝ) ^ i) ^ 2)⁻¹) ^ Q⁻¹ * Z i) :=
          mul_le_mul_of_nonneg_left hlev hwi
      _ = gnA * Q ^ 2 * ((w i ^ (Q⁻¹ - 2) * ((((2 : ℝ) ^ i) ^ 2)⁻¹) ^ Q⁻¹) * Z i) := by ring
      _ = gnA * Q ^ 2 * (((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * Z i) := by
          rw [hw, level_weight_eq]
  have hsum : ∑ i ∈ Finset.range N, w i ^ (Q⁻¹ - 2) *
      (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹ ≤
      gnA * Q ^ 2 * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * Z i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hsq : (δ + Real.sqrt σ2) ^ 2 ≤ 2 * δ ^ 2 + 2 * σ2 := by
    have := Real.sq_sqrt hσ20
    nlinarith [sq_nonneg (δ - Real.sqrt σ2)]
  have hin0 : 0 ≤ ∑ i ∈ Finset.range N, w i ^ (Q⁻¹ - 2) *
      (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹ + (δ + Real.sqrt σ2) ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (Real.rpow_nonneg (hw0 i hi).le _)
      (Real.rpow_nonneg (average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) _))
      (sq_nonneg _)
  calc (∑ i ∈ Finset.range N, w i + 1) ^ 2 * (∑ i ∈ Finset.range N, w i ^ (Q⁻¹ - 2) *
        (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹ + (δ + Real.sqrt σ2) ^ 2)
      ≤ (4 * Q + 1) ^ 2 * (∑ i ∈ Finset.range N, w i ^ (Q⁻¹ - 2) *
        (⨍ y in ball x (L * R), |u i y| ^ (2 * Q)) ^ Q⁻¹ + (δ + Real.sqrt σ2) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW0 hW 2) hin0
    _ ≤ (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * ∑ i ∈ Finset.range N,
          ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * Z i + (2 * δ ^ 2 + 2 * σ2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum hsq) (by positivity)
    _ = _ := by ring

/-! ### Uniform approximation by the mollifications -/

theorem abs_sub_conv_le {k G : Plane → ℝ} (hk : k ∈ testFunctions) (hk0 : ∀ y, 0 ≤ k y)
    (hk1 : ∫ y, k y = 1) {ρ : ℝ} (hks : support k ⊆ ball 0 ρ) (hG : Continuous G) (c : ℝ)
    (y : Plane) {M : ℝ} (hM : 0 ≤ M) (hGM : ∀ w ∈ ball y ρ, |c - G w| ≤ M) :
    |c - conv k G y| ≤ M := by
  have e : conv k (fun w => c - G w) y = c - conv k G y := by
    have hki : Integrable fun t => k t * c :=
      (integrable_of_mem_testFunctions hk).mul_const c
    have h1 : ∫ t, k t * c = c := by rw [integral_mul_const, hk1, one_mul]
    rw [conv, conv]
    calc ∫ t, k t * (c - G (y - t)) = ∫ t, (k t * c - k t * G (y - t)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)
      _ = (∫ t, k t * c) - ∫ t, k t * G (y - t) :=
          integral_sub hki (integrable_conv_integrand hk.1.continuous hk.2 hG y)
      _ = c - ∫ t, k t * G (y - t) := by rw [h1]
  rw [← e]
  exact abs_conv_le hks hk0 hk1 (continuous_const.sub hG).aestronglyMeasurable hM hGM

theorem abs_sub_smoothOp_le {f : Plane → ℝ} (hf : f ∈ testFunctions) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 ≤ η) (hmod : ∀ y y' : Plane, dist y y' < ε / 16 → |f y - f y'| ≤ η) (y : Plane) :
    |f y - smoothOp ε f y| ≤ η := by
  have hb := dil_mem hε bump_mem
  have hH := conv_mem hb hf
  refine abs_sub_conv_le hb (dil_nonneg bump_nonneg) (integral_dil_bump hε) (support_dil_bump hε)
    hH.1.continuous (f y) y hη fun w hw => ?_
  refine abs_sub_conv_le hb (dil_nonneg bump_nonneg) (integral_dil_bump hε) (support_dil_bump hε)
    hf.1.continuous (f y) w hη fun v hv => hmod y v ?_
  rw [mem_ball] at hw hv
  calc dist y v ≤ dist y w + dist w v := dist_triangle _ _ _
    _ < ε / 32 + ε / 32 := by rw [dist_comm y w, dist_comm w v]; exact add_lt_add hw hv
    _ = ε / 16 := by ring

end LTSmallExp.Comparison.AffineApprox
