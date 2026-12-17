import LTSmallExp.Local.Matrix.Ring.Family
import LTSmallExp.Local.Matrix.Decouple

/-!
# Decoupling across an empty annulus (ring) (paper, Section 4, lines 669–702)

* `ring_main`: a subcollection `S` splits into the sites `I ⊆ S` within distance `R₁` of a centre
  `c` and the sites `S ∖ I` beyond `R₂ > R₁`. For `(a, a'] ⊂ [e^{-25T}, 1]`,
  `|∫_a^{a'} (n₊M_S - n₊M_I - n₊M_{S∖I}) d(k^ρ)| ≤ C ρ T³ R₂/(R₂ - R₁)`
  when `e^{-T} ≤ R₂ - R₁` and `R₂ ≤ e^{2T}`. With `R₁ = (t - η')R`, `R₂ = tR` this is the
  paper's bound `C g T³/η'`.

Proof (lines 683–702). Let `f(z) = log det M_S(e^z) − log det M_d(e^z)` (`ringLog`), `M_d` the
diagonal blocks of the split. On the rectangle `log a ≤ x ≤ log a'`, `0 < y < 1/2`
(`k = e^{x+iy}`), `−Im M_S, −Im M_d ≥ c y e^{-50T}` by (field) (`imNeg_markMatC`), and the cross
block `K = M_S − M_d` has `s_j(K) ≤ C e^{78T} e^{−jη/8}`, `η = (R₂ − R₁)/R₂`
(`singularValue_cross_le`, from (sv)). Hence `s_j(M_d⁻¹K), s_j(M_S⁻¹K) ≤ 𝔞 e^{−jη/8}` with
`𝔞 = C e^{128T}/y`, and the determinant ratio bound (`norm_logDet_sub_le`) gives
`|f| ≤ C (1 + log 𝔞)²/η ≤ C T² y^{-1/2}/η` (`norm_ringLog_le`). Moreover `|Im f| ≤ π|S|`, and
for almost every `x` the boundary values of `Im f` are `π (n₊M_S − n₊M_I − n₊M_{S∖I})` at
`k = e^x` (`ae_tendsto_im_ringLog`). In `z = log k`, `∫ g d(k^ρ) = ∫ ρ e^{ρz} g(e^z) dz`, and the
contour estimate `contour_rect` (moving to height `1/4` and integrating the bound on the vertical
sides) concludes.
-/

open MeasureTheory Metric Filter Topology Matrix Set
open scoped Real

noncomputable section

namespace LTSmallExp.Local

section RingLog

variable {ι : Type} [DecidableEq ι]

/-- `f(z) = log det M_S(e^z) − log det M_d(e^z)` for the split `S = (S ∩ I) ∪ (S ∖ I)`. -/
def ringLog (s : ι → ℝ) (x : ι → Plane) (S I : Finset ι) (z : ℂ) : ℂ :=
  logDet ((markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val) -
    logDet (decoupleMat (markMatC s x z) S I)

theorem differentiableAt_ringLog (s : ι → ℝ) (x : ι → Plane) (S I : Finset ι) {z : ℂ} {c : ℝ}
    (hc : 0 < c) (hz : |z.im| < π / 2)
    (hB : ImNeg c ((markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val)) :
    DifferentiableAt ℂ (ringLog s x S I) z := by
  have hA : ImNeg c (decoupleMat (markMatC s x z) S I) := ImNeg.decoupleMat hB
  unfold ringLog
  refine DifferentiableAt.sub ?_ ?_
  · exact differentiableAt_logDet_comp hc (fun i j => differentiableAt_markMatC s x hz i j) hB
  · refine differentiableAt_logDet_comp hc (fun i j => ?_) hA
    by_cases hP : ((i : ι) ∈ I ↔ (j : ι) ∈ I)
    · simp only [decoupleMat, Matrix.of_apply, eq_true hP, ↓reduceIte]
      exact differentiableAt_markMatC s x hz i j
    · simp only [decoupleMat, Matrix.of_apply, eq_false hP, ↓reduceIte]
      exact differentiableAt_const _

end RingLog

/-- **The size of `f`** (paper, lines 696–701): `|f(z)| ≤ C T² (R₂/(R₂ − R₁)) y^{-1/2}` on the
rectangle `−25T ≤ Re z ≤ 0`, `0 < y = Im z < π/4`. -/
theorem norm_ringLog_le {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (S I : Finset ι) (c : Plane) (T R₁ R₂ : ℝ),
        (∀ i ∈ I, dist (x i) c ≤ R₁) → (∀ i ∈ S, i ∉ I → R₂ ≤ dist (x i) c) →
        1 ≤ T → 0 < R₁ → R₁ < R₂ → Real.exp (-T) ≤ R₂ - R₁ → R₂ ≤ Real.exp (2 * T) →
        ∀ z : ℂ, -(25 * T) ≤ z.re → z.re ≤ 0 → 0 < z.im → z.im < π / 4 →
          ‖ringLog s x S I z‖ ≤ C * T ^ 2 * R₂ / (R₂ - R₁) * z.im ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨cf, hcf, hneg⟩ := imNeg_markMatC hcsep
  obtain ⟨Cx, hCx, hcross⟩ := singularValue_cross_le hcsep
  obtain ⟨Cl, hCl, hlog⟩ := norm_logDet_sub_le.{0}
  set K' := max 1 (16 * Cx / cf) with hK'
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hlogK' : 0 ≤ Real.log K' := Real.log_nonneg hK'1
  set L := 133 + Real.log K' with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  refine ⟨8 * Cl * L ^ 2, by positivity, ?_⟩
  intro ι _ _ s x hx S I c T R₁ R₂ hI hout hT hR₁ hR₁₂ hδT hR₂T z hzre0 hzre1 hy0 hy1
  rw [ringLog]
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  set δ := R₂ - R₁ with hδ
  have hδ0 : 0 < δ := by linarith
  set y := z.im with hy
  have hy1' : y < 1 := by linarith [Real.pi_lt_four]
  -- the constant in `Im ≤ −c`
  set cc := cf * ((Complex.exp z) ^ 2).im with hcc
  have hcc_ge : cf * Real.exp (-(50 * T)) * y ≤ cc := by
    have h1 := exp_sq_im_ge hy0.le hy1.le
    have h3 : 1 ≤ 4 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    have h4 : Real.exp (-(50 * T)) ≤ 4 / π * Real.exp (2 * z.re) :=
      calc Real.exp (-(50 * T)) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.2 (by linarith)
        _ = 1 * Real.exp (2 * z.re) := (one_mul _).symm
        _ ≤ 4 / π * Real.exp (2 * z.re) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    calc cf * Real.exp (-(50 * T)) * y = cf * (Real.exp (-(50 * T)) * y) := by ring
      _ ≤ cf * ((Complex.exp z) ^ 2).im :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h4 hy0.le).trans h1) hcf.le
  have hcc0 : 0 < cc := lt_of_lt_of_le (by positivity) hcc_ge
  set B := (markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val with hB
  set A := decoupleMat (markMatC s x z) S I with hA
  have hBneg : ImNeg cc B := hneg s x hx S z hy0.le hy1 (by linarith)
  have hAneg : ImNeg cc A := ImNeg.decoupleMat hBneg
  -- the cross blocks
  set b := δ / (8 * R₂) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  set kr := (Complex.exp z).re with hkr
  have hkr_ge : Real.exp (-(25 * T)) / 2 ≤ kr := by
    rw [hkr, Complex.exp_re]
    have hcos : 1 / 2 ≤ Real.cos y := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    calc Real.exp (-(25 * T)) / 2 = Real.exp (-(25 * T)) * (1 / 2) := by ring
      _ ≤ Real.exp z.re * Real.cos y :=
        mul_le_mul (Real.exp_le_exp.2 hzre0) hcos (by norm_num) (Real.exp_pos _).le
  have hkr0 : 0 < kr := lt_of_lt_of_le (by positivity) hkr_ge
  have hΛ : (1 + R₂) / (kr ^ 3 * δ) ≤ 16 * Real.exp (78 * T) := by
    have h1 : 1 + R₂ ≤ 2 * Real.exp (2 * T) := by
      have := Real.one_le_exp (show 0 ≤ 2 * T by linarith)
      linarith
    have h3 : (Real.exp (-(25 * T)) / 2) ^ 3 ≤ kr ^ 3 :=
      pow_le_pow_left₀ (by positivity) hkr_ge 3
    have h4 : (Real.exp (-(25 * T)) / 2) ^ 3 = Real.exp (-(75 * T)) / 8 := by
      have : Real.exp (-(75 * T)) = Real.exp (-(25 * T)) ^ 3 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    have h5 : Real.exp (-(76 * T)) = Real.exp (-(75 * T)) * Real.exp (-T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(76 * T)) / 8 ≤ kr ^ 3 * δ := by
      calc Real.exp (-(76 * T)) / 8 = Real.exp (-(75 * T)) / 8 * Real.exp (-T) := by
            rw [h5]
            ring
        _ ≤ kr ^ 3 * δ :=
          mul_le_mul (by rw [← h4]; exact h3) hδT (Real.exp_pos _).le (pow_pos hkr0 3).le
    have h6 : Real.exp (78 * T) * Real.exp (-(76 * T)) = Real.exp (2 * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (1 + R₂) / (kr ^ 3 * δ) ≤ 2 * Real.exp (2 * T) / (Real.exp (-(76 * T)) / 8) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = 16 * Real.exp (78 * T) := by
          rw [← h6]
          field_simp
          ring
  have hsv0 : ∀ j : ℕ, singularValue (B - A) j ≤
      Cx * (1 + R₂) / (kr ^ 3 * δ) * Real.exp (-(b * j)) := by
    intro j
    have h := hcross s x hx S I c R₁ R₂ hI hout hR₁ hR₁₂ z hy0.le hy1 (by linarith) j
    have e : Real.exp (-((j : ℝ) * (R₂ - R₁) / (8 * R₂))) = Real.exp (-(b * j)) := by
      rw [hb]
      congr 1
      ring
    rw [e] at h
    exact h
  have hcinv : cc⁻¹ ≤ (cf * Real.exp (-(50 * T)) * y)⁻¹ := inv_anti₀ (by positivity) hcc_ge
  set 𝔞 := K' * Real.exp (128 * T) / y with h𝔞
  have hkey : cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ)) ≤ 𝔞 := by
    have h7 : Real.exp (128 * T) * Real.exp (-(50 * T)) = Real.exp (78 * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ))
        = cc⁻¹ * (Cx * ((1 + R₂) / (kr ^ 3 * δ))) := by ring
      _ ≤ (cf * Real.exp (-(50 * T)) * y)⁻¹ * (Cx * (16 * Real.exp (78 * T))) :=
          mul_le_mul hcinv (mul_le_mul_of_nonneg_left hΛ hCx.le) (by positivity) (by positivity)
      _ = 16 * Cx / cf * Real.exp (128 * T) / y := by
          rw [← h7]
          field_simp
      _ ≤ 𝔞 := by
          rw [h𝔞]
          gcongr
          exact le_max_right _ _
  have hsvA : ∀ j : ℕ, singularValue (A⁻¹ * (B - A)) j ≤ 𝔞 * Real.exp (-(b * j)) := fun j =>
    calc singularValue (A⁻¹ * (B - A)) j ≤ cc⁻¹ * singularValue (B - A) j :=
          hAneg.singularValue_inv_mul_le hcc0 _ j
      _ ≤ cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ) * Real.exp (-(b * j))) :=
          mul_le_mul_of_nonneg_left (hsv0 j) (inv_nonneg.2 hcc0.le)
      _ = cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ)) * Real.exp (-(b * j)) := by ring
      _ ≤ 𝔞 * Real.exp (-(b * j)) := mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
  have hsvB : ∀ j : ℕ, singularValue (B⁻¹ * (B - A)) j ≤ 𝔞 * Real.exp (-(b * j)) := fun j =>
    calc singularValue (B⁻¹ * (B - A)) j ≤ cc⁻¹ * singularValue (B - A) j :=
          hBneg.singularValue_inv_mul_le hcc0 _ j
      _ ≤ cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ) * Real.exp (-(b * j))) :=
          mul_le_mul_of_nonneg_left (hsv0 j) (inv_nonneg.2 hcc0.le)
      _ = cc⁻¹ * (Cx * (1 + R₂) / (kr ^ 3 * δ)) * Real.exp (-(b * j)) := by ring
      _ ≤ 𝔞 * Real.exp (-(b * j)) := mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
  have h𝔞1 : 1 ≤ 𝔞 := by
    rw [h𝔞, le_div_iff₀ hy0, one_mul]
    calc y ≤ 1 := hy1'.le
      _ ≤ K' * Real.exp (128 * T) :=
        one_le_mul_of_one_le_of_one_le hK'1 (Real.one_le_exp (by linarith))
  have hF := hlog A B cc 𝔞 b hcc0 hAneg hBneg h𝔞1 hb0 hb1 hsvA hsvB
  -- `1 + log 𝔞 ≤ L T y^{-1/4}`
  set u := y ^ (-(1 / 4 : ℝ)) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1'.le (by norm_num)
  have hu2 : u ^ 2 = y ^ (-(1 / 2 : ℝ)) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have hlogy : Real.log y⁻¹ ≤ 4 * u := by
    have h := Real.log_le_rpow_div (inv_nonneg.2 hy0.le) (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le] at h
    calc Real.log y⁻¹ ≤ y ^ (-(1 / 4 : ℝ)) / (1 / 4) := h
      _ = 4 * u := by rw [hu]; ring
  have hlog𝔞 : Real.log 𝔞 = Real.log K' + 128 * T + Real.log y⁻¹ := by
    rw [h𝔞, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h1log : 1 + Real.log 𝔞 ≤ L * T * u := by
    have hTu : 1 ≤ T * u := one_le_mul_of_one_le_of_one_le hT hu1
    have hTu' : T ≤ T * u := le_mul_of_one_le_right (by linarith) hu1
    have hu' : u ≤ T * u := le_mul_of_one_le_left (by linarith) hT
    have hK : Real.log K' ≤ Real.log K' * (T * u) := le_mul_of_one_le_right hlogK' hTu
    have e : L * T * u = 133 * (T * u) + Real.log K' * (T * u) := by rw [hL]; ring
    rw [hlog𝔞, e]
    linarith
  have hsq : (1 + Real.log 𝔞) ^ 2 ≤ L ^ 2 * T ^ 2 * y ^ (-(1 / 2 : ℝ)) := by
    have h0 : 0 ≤ 1 + Real.log 𝔞 := by
      have := Real.log_nonneg h𝔞1
      linarith
    calc (1 + Real.log 𝔞) ^ 2 ≤ (L * T * u) ^ 2 := pow_le_pow_left₀ h0 h1log 2
      _ = L ^ 2 * T ^ 2 * u ^ 2 := by ring
      _ = L ^ 2 * T ^ 2 * y ^ (-(1 / 2 : ℝ)) := by rw [hu2]
  calc ‖logDet B - logDet A‖ ≤ Cl * (1 + Real.log 𝔞) ^ 2 / b := hF
    _ ≤ Cl * (L ^ 2 * T ^ 2 * y ^ (-(1 / 2 : ℝ))) / b := by gcongr
    _ = 8 * Cl * L ^ 2 * T ^ 2 * R₂ / δ * y ^ (-(1 / 2 : ℝ)) := by
        rw [hb]
        field_simp

/-- **Boundary values of `Im f`** (paper, line 702): for almost every `t ≤ 0`,
`Im f(t + iy) → π (n₊M_S − n₊M_I − n₊M_{S∖I})(e^t)` as `y ↓ 0`. -/
theorem ae_tendsto_im_ringLog {csep : ℝ} (hcsep : 0 < csep) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) → ∀ (S I : Finset ι), I ⊆ S →
      ∀ᵐ t : ℝ, t ≤ 0 →
        Tendsto (fun y : ℝ => (ringLog s x S I ((t : ℂ) + (y : ℂ) * Complex.I)).im) (𝓝[>] 0)
          (𝓝 (π * (subIdx (markMat s x (Real.exp t)) S - subIdx (markMat s x (Real.exp t)) I -
            subIdx (markMat s x (Real.exp t)) (S \ I)))) := by
  intro ι _ _ s x hx S I hIS
  obtain ⟨cf, hcf, hneg⟩ := imNeg_markMatC hcsep
  have hnegJ : ∀ (J : Finset ι) (t y : ℝ), t ≤ 0 → 0 < y → y < π / 4 →
      0 < cf * ((Complex.exp ((t : ℂ) + (y : ℂ) * Complex.I)) ^ 2).im ∧
      ImNeg (cf * ((Complex.exp ((t : ℂ) + (y : ℂ) * Complex.I)) ^ 2).im)
        ((markMatC s x ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix (Subtype.val : J → ι)
          Subtype.val) := by
    intro J t y ht hy0 hy1
    have hre : ((t : ℂ) + (y : ℂ) * Complex.I).re = t := by simp
    have him : ((t : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    refine ⟨mul_pos hcf (exp_sq_im_pos (by rw [him]; exact hy0) (by rw [him]; linarith)),
      hneg s x hx J _ (by rw [him]; exact hy0.le) (by rw [him]; exact hy1)
        (by rw [hre]; linarith)⟩
  -- invertibility at almost every real point
  have hae : ∀ J : Finset ι, ∀ᵐ t : ℝ,
      ((markMat s x (Real.exp t)).submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0 := by
    intro J
    have hz₀ : (0 : ℝ) < (⟨0, π / 8⟩ : ℂ).im := by show (0 : ℝ) < π / 8; positivity
    have hz₁ : (⟨0, π / 8⟩ : ℂ).im < π / 4 := by
      show π / 8 < π / 4
      linarith [Real.pi_pos]
    refine Decouple.ae_det_ne_zero (c₀ := π / 4)
      (F := fun z => (markMatC s x z).submatrix (Subtype.val : J → ι) Subtype.val)
      (fun i j z hz => (differentiableAt_markMatC s x
        (by have : |z.im| < π / 4 := hz; linarith [Real.pi_pos]) i j).differentiableWithinAt)
      (z₀ := ⟨0, π / 8⟩) ?_ ?_ (fun t => ?_)
    · rw [abs_of_pos hz₀]
      exact hz₁
    · exact (hneg s x hx J _ hz₀.le hz₁ (by show (0 : ℝ) ≤ 1; norm_num)).det_ne_zero
        (mul_pos hcf (exp_sq_im_pos hz₀ (by linarith)))
    · rw [← Matrix.submatrix_map]
      exact congrArg (fun M => Matrix.submatrix M (Subtype.val : J → ι) Subtype.val)
        (markMatC_ofReal s x t)
  filter_upwards [hae S, hae I, hae (S \ I)] with t hS hI' hSI ht
  have hlim : ∀ J : Finset ι,
      ((markMat s x (Real.exp t)).submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0 →
      Tendsto (fun y : ℝ => (logDet ((markMatC s x ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix
          (Subtype.val : J → ι) Subtype.val)).im) (𝓝[>] 0)
        (𝓝 (π * (subIdx (markMat s x (Real.exp t)) J - J.card))) := by
    intro J hdet
    have hM : Tendsto (fun y : ℝ => markMatC s x ((t : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 ((markMat s x (Real.exp t)).map Complex.ofReal)) := by
      have hc : ContinuousAt (fun z => markMatC s x z) (t : ℂ) :=
        continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
          (differentiableAt_markMatC s x
            (by rw [Complex.ofReal_im, abs_zero]; positivity) i j).continuousAt
      have hl : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝 0) (𝓝 (t : ℂ)) := by
        have : Continuous (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        simpa using this.tendsto 0
      have e : markMatC s x (t : ℂ) = (markMat s x (Real.exp t)).map Complex.ofReal :=
        markMatC_ofReal s x t
      rw [← e]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto.comp hl)
    have hMJ : Tendsto (fun y : ℝ => (markMatC s x ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix
        (Subtype.val : J → ι) (Subtype.val : J → ι)) (𝓝[>] 0)
        (𝓝 (((markMat s x (Real.exp t)).submatrix (Subtype.val : J → ι)
          (Subtype.val : J → ι)).map Complex.ofReal)) := by
      rw [← Matrix.submatrix_map]
      exact ((continuous_id.matrix_submatrix _ _).tendsto _).comp hM
    have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, ImNeg 0 ((markMatC s x ((t : ℂ) + (y : ℂ) *
        Complex.I)).submatrix (Subtype.val : J → ι) Subtype.val) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with y hy
      obtain ⟨h1, h2⟩ := hnegJ J t y ht hy.1 hy.2
      exact h2.mono h1.le
    have h := tendsto_im_logDet ((isSymm_markMat s x _).submatrix _) hdet hMJ hev
    rw [Fintype.card_coe] at h
    exact h
  have hcard : ((S \ I).card : ℝ) + I.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hIS
  have hval : π * (subIdx (markMat s x (Real.exp t)) S - S.card) -
      π * (subIdx (markMat s x (Real.exp t)) I - I.card) -
      π * (subIdx (markMat s x (Real.exp t)) (S \ I) - (S \ I).card) =
      π * (subIdx (markMat s x (Real.exp t)) S - subIdx (markMat s x (Real.exp t)) I -
        subIdx (markMat s x (Real.exp t)) (S \ I)) := by
    rw [← hcard]
    ring
  rw [← hval]
  refine (((hlim S hS).sub (hlim I hI')).sub (hlim (S \ I) hSI)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with y hy
  obtain ⟨h1, h2⟩ := hnegJ S t y ht hy.1 hy.2
  simp only [ringLog]
  rw [logDet_decoupleMat _ hIS h1 h2]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- **(ring)** (paper, lines 669–702): decoupling of the sites inside `R₁` from those beyond `R₂`
in `d(k^ρ)`-measure on `(a, a'] ⊂ [e^{-25T}, 1]`. -/
theorem ring_main : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (S I : Finset ι) (c : Plane) (T R₁ R₂ ρ a a' : ℝ), I ⊆ S →
        (∀ i ∈ I, dist (x i) c ≤ R₁) → (∀ i ∈ S, i ∉ I → R₂ ≤ dist (x i) c) →
        1 ≤ T → 0 < R₁ → R₁ < R₂ → Real.exp (-T) ≤ R₂ - R₁ → R₂ ≤ Real.exp (2 * T) →
        0 < ρ → ρ ≤ 1 → Real.exp (-(25 * T)) ≤ a → a ≤ a' → a' ≤ 1 →
        |dkr ρ (fun k => subIdx (markMat s x k) S - subIdx (markMat s x k) I -
            subIdx (markMat s x k) (S \ I)) a a'| ≤
          C * ρ * T ^ 3 * R₂ / (R₂ - R₁) := by
  intro csep hcsep
  obtain ⟨C₃, hC₃, hF⟩ := norm_ringLog_le hcsep
  obtain ⟨cf, hcf, hneg⟩ := imNeg_markMatC hcsep
  refine ⟨18 * C₃, by positivity, ?_⟩
  intro ι _ _ s x hx S I c T R₁ R₂ ρ a a' hIS hI hout hT hR₁ hR₁₂ hδT hR₂T hρ0 hρ1 ha haa' ha'1
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hδ0 : 0 < R₂ - R₁ := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have hαα : Real.log a ≤ Real.log a' := Real.log_le_log ha0 haa'
  have hα : -(25 * T) ≤ Real.log a := by
    rw [← Real.log_exp (-(25 * T))]
    exact Real.log_le_log (Real.exp_pos _) ha
  have hα' : Real.log a' ≤ 0 := Real.log_nonpos (ha0.trans_le haa').le ha'1
  set g : ℝ → ℝ := fun k => subIdx (markMat s x k) S - subIdx (markMat s x k) I -
    subIdx (markMat s x k) (S \ I) with hg
  rw [Decouple.dkr_eq_integral_log ρ _ ha0 haa']
  set Cψ := C₃ * T ^ 2 * R₂ / (R₂ - R₁) with hCψ
  have hCψ0 : 0 < Cψ := by positivity
  set ψ : ℝ → ℝ := fun y => Cψ * y ^ (-(1 / 2 : ℝ)) with hψ
  set φ : ℝ → ℝ := fun t => π * g (Real.exp t) with hφ
  have hz : ∀ z ∈ Icc (Real.log a) (Real.log a') ×ℂ Ioo 0 (1 / 2),
      -(25 * T) ≤ z.re ∧ z.re ≤ 0 ∧ 0 < z.im ∧ z.im < π / 4 := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    exact ⟨hα.trans hz.1.1, hz.1.2.trans hα', hz.2.1,
      hz.2.2.trans (by linarith [Real.pi_gt_three])⟩
  have hcc : ∀ z : ℂ, 0 < z.im → z.im < π / 4 → z.re ≤ 0 →
      0 < cf * ((Complex.exp z) ^ 2).im ∧
      ImNeg (cf * ((Complex.exp z) ^ 2).im)
        ((markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val) := fun z h0 h1 hre =>
    ⟨mul_pos hcf (exp_sq_im_pos h0 (by linarith [Real.pi_pos])),
      hneg s x hx S z h0.le h1 (by linarith)⟩
  have hcontour := contour_rect (c₀ := 1 / 2) (by norm_num) (ringLog s x S I) φ ψ (r := ρ)
    (B := π * Fintype.card S) hαα hρ0.le
    (fun z hz' => by
      obtain ⟨-, h2, h3, h4⟩ := hz z hz'
      obtain ⟨hc0, hB⟩ := hcc z h3 h4 h2
      exact differentiableAt_ringLog s x S I hc0 (by rw [abs_of_pos h3]; linarith) hB)
    (fun z hz' => by
      obtain ⟨h1, h2, h3, h4⟩ := hz z hz'
      exact hF s x hx S I c T R₁ R₂ hI hout hT hR₁ hR₁₂ hδT hR₂T z h1 h2 h3 h4)
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul Cψ)
    (fun z hz' => by
      obtain ⟨-, h2, h3, h4⟩ := hz z hz'
      obtain ⟨hc0, hB⟩ := hcc z h3 h4 h2
      exact abs_im_logDet_sub_le hc0 (ImNeg.decoupleMat hB) hB)
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_tendsto_im_ringLog hcsep s x hx S I hIS] with t ht hmem
      exact ht (hmem.2.le.trans hα'))
  -- `∫₀^{1/4} ψ = Cψ` and `ψ(1/4) = 2 Cψ`
  have h12 : (1 / 2 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hint : ∫ y in (0 : ℝ)..(1 / 2 / 2), ψ y = Cψ := by
    simp only [hψ]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, h12]
    ring
  have hend : ψ (1 / 2 / 2) = 2 * Cψ := by
    simp only [hψ]
    rw [Real.rpow_neg (by norm_num), h12]
    ring
  rw [hint, hend] at hcontour
  have hrw : ∫ z in Real.log a..Real.log a', ρ * Real.exp (ρ * z) * g (Real.exp z) =
      ρ / π * ∫ z in Real.log a..Real.log a', Real.exp (ρ * z) * φ z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hφ]
    rw [show ρ / π * (Real.exp (ρ * z) * (π * g (Real.exp z))) =
        ρ * Real.exp (ρ * z) * g (Real.exp z) * (π / π) by ring, div_self Real.pi_ne_zero,
      mul_one]
  show |∫ z in Real.log a..Real.log a', ρ * Real.exp (ρ * z) * g (Real.exp z)| ≤ _
  rw [hrw, abs_mul, abs_of_pos (by positivity : 0 < ρ / π)]
  have hexp : Real.exp (ρ * Real.log a') ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hρ0.le hα')
  have hlen : 0 ≤ Real.log a' - Real.log a := by linarith
  have hπ : ρ / π ≤ ρ / 3 := div_le_div_of_nonneg_left hρ0.le (by norm_num) Real.pi_gt_three.le
  calc ρ / π * |∫ z in Real.log a..Real.log a', Real.exp (ρ * z) * φ z|
      ≤ ρ / π * (Real.exp (ρ * Real.log a') *
          (2 * Cψ + (Real.log a' - Real.log a) * (2 * Cψ))) :=
        mul_le_mul_of_nonneg_left hcontour (by positivity)
    _ ≤ ρ / 3 * (1 * (2 * Cψ + 25 * T * (2 * Cψ))) := by
        refine mul_le_mul hπ (mul_le_mul hexp ?_ (by positivity) zero_le_one) (by positivity)
          (by positivity)
        have : (Real.log a' - Real.log a) * (2 * Cψ) ≤ 25 * T * (2 * Cψ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
    _ = ρ * Cψ * (2 + 50 * T) / 3 := by ring
    _ ≤ ρ * Cψ * (54 * T) / 3 := by gcongr; linarith
    _ = 18 * C₃ * ρ * T ^ 3 * R₂ / (R₂ - R₁) := by
        rw [hCψ]
        field_simp
        ring

end LTSmallExp.Local
