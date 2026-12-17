import LTSmallExp.Trace.CircleMean
import LTSmallExp.Variation.Far

/-!
# Potentials are `C²` off the source

Let `k > 0` and `g(w) = K₀(k|w|)`. For `w ≠ 0`, with `P(z) = z K₁(z)`:

* `besselP_le_two_mul_besselK0_half`: `P(z) ≤ 2 K₀(z/2)` for `z > 0`, from
  `cosh t e^{-z cosh t} ≤ (2/z) e^{-(z/2) cosh t}`;
* `norm_fderiv_besselK0_norm_le`: `Dg(w)[v] = -P(k|w|) ⟨w, v⟩ / |w|²`, so
  `‖Dg(w)‖ ≤ P(k|w|) / |w|`;
* `abs_fderiv_fderiv_besselK0_norm_le`: by polarization of the symmetric form `D²g(w)`,
  `D²g(w)[v, v'] = (k² K₀ ⟨w, v⟩ ⟨w, v'⟩ |w|² - P ⟨v, v'⟩ |w|² + 2 P ⟨w, v⟩ ⟨w, v'⟩) / |w|⁴`,
  so `|D²g(w)[v, v']| ≤ (k² K₀(k|w|) + 3 P(k|w|) / |w|²) |v| |v'|`;
* `laplacian_besselK0_norm`: `Δg(w) = k² g(w)`.

Let `s ∈ L^r`, `r > 1`, vanish on `B(p, 2δ)`, and `Ψ(q) = ∫ g(q - z) s(z) dz`. For `q ∈ B(p, δ)`
and `s(z) ≠ 0` we have `|q - z| ≥ δ` and `|q - z| ≥ |p - z| / 2`, so the derivatives of order
`≤ 2` of `q ↦ g(q - z) s(z)` are dominated on `B(p, δ)` by `C K₀(k|p - z|/4) |s(z)|`, which is
integrable. Differentiating under the integral sign, `DΨ(q) = ∫ s(z) Dg(q - z) dz` on `B(p, δ)`,
and for each `v` the function `q ↦ DΨ(q)[v]` has the continuous derivative
`∫ s(z) D(Dg(·)[v])(q - z) dz`. Hence `Ψ` is `C²` on `B(p, δ)`,
`D²Ψ(p)[v, v] = ∫ s(z) D²g(p - z)[v, v] dz` and `ΔΨ(p) = k² Ψ(p)`
(`contDiffOn_ball_and_laplacian`).
-/

open Real MeasureTheory Set Metric Filter
open scoped Laplacian RealInnerProductSpace Topology

noncomputable section

namespace LTSmallExp.Disks.Modes

open LTFixedRank (besselK0 besselK1 besselP freeKernel besselK0_nonneg besselP_pos
  besselK0_antitoneOn measurable_freeKernel)

/-- `P(z) = z K₁(z) ≤ 2 K₀(z/2)` for `z > 0`. -/
theorem besselP_le_two_mul_besselK0_half {z : ℝ} (hz : 0 < z) :
    besselP z ≤ 2 * besselK0 (z / 2) := by
  have h : besselK1 z ≤ 2 / z * besselK0 (z / 2) := by
    rw [LTFixedRank.besselK1, LTFixedRank.besselK0, ← integral_const_mul]
    exact setIntegral_mono (LTFixedRank.integrableOn_cosh_mul_exp_neg_mul_cosh hz)
      ((LTFixedRank.integrableOn_exp_neg_mul_cosh (half_pos hz)).const_mul _)
      fun t => LTFixedRank.Bessel.cosh_mul_exp_le hz t
  rw [LTFixedRank.besselP]
  calc z * besselK1 z ≤ z * (2 / z * besselK0 (z / 2)) := mul_le_mul_of_nonneg_left h hz.le
    _ = 2 * besselK0 (z / 2) := by field_simp

theorem contDiffAt_besselK0_norm {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (fun q : Plane => besselK0 (k * ‖q‖)) w := by
  have h := (Trace.contDiffOn_besselK0_dist hk 0).contDiffAt (isOpen_compl_singleton.mem_nhds hw)
  simpa only [sub_zero] using h

theorem fderiv_besselK0_norm_apply {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0) (v : Plane) :
    fderiv ℝ (fun q : Plane => besselK0 (k * ‖q‖)) w v =
      -besselP (k * ‖w‖) * ⟪w, v⟫ / ‖w‖ ^ 2 := by
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
  have h1 := ((contDiffAt_besselK0_norm hk hw).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 := Trace.CircleMean.hasDerivAt_besselK0_mul_norm hk (p := w) (w := v) (a := 0)
    (t := 0) (by simpa using hw)
  simp only [zero_smul, add_zero, sub_zero] at h2
  exact h1.unique h2

/-- `‖Dg(w)‖ ≤ P(k|w|) / |w|` for `g(q) = K₀(k|q|)`. -/
theorem norm_fderiv_besselK0_norm_le {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0) :
    ‖fderiv ℝ (fun q : Plane => besselK0 (k * ‖q‖)) w‖ ≤ besselP (k * ‖w‖) / ‖w‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hP : 0 ≤ besselP (k * ‖w‖) := (besselP_pos (mul_pos hk hr)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hP hr.le) fun v => ?_
  rw [fderiv_besselK0_norm_apply hk hw, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_nonneg hP, abs_of_pos (by positivity : (0 : ℝ) < ‖w‖ ^ 2)]
  calc besselP (k * ‖w‖) * |⟪w, v⟫| / ‖w‖ ^ 2
      ≤ besselP (k * ‖w‖) * (‖w‖ * ‖v‖) / ‖w‖ ^ 2 := by
        gcongr
        exact abs_real_inner_le_norm w v
    _ = besselP (k * ‖w‖) / ‖w‖ * ‖v‖ := by field_simp

theorem fderiv_fderiv_besselK0_norm_apply {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0)
    (v v' : Plane) :
    fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w v v' =
      (k ^ 2 * besselK0 (k * ‖w‖) * ⟪w, v⟫ * ⟪w, v'⟫ * ‖w‖ ^ 2 -
          besselP (k * ‖w‖) * ⟪v, v'⟫ * ‖w‖ ^ 2 +
          2 * besselP (k * ‖w‖) * ⟪w, v⟫ * ⟪w, v'⟫) / ‖w‖ ^ 4 := by
  have hsymm := (contDiffAt_besselK0_norm hk hw).isSymmSndFDerivAt (by simp)
  have hdiag : ∀ u : Plane, fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w u u =
      (k ^ 2 * besselK0 (k * ‖w‖) * ⟪w, u⟫ ^ 2 * ‖w‖ ^ 2 -
          besselP (k * ‖w‖) * ⟪u, u⟫ * ‖w‖ ^ 2 +
          2 * besselP (k * ‖w‖) * ⟪w, u⟫ ^ 2) / ‖w‖ ^ 4 := fun u => by
    have h := Trace.CircleMean.fderiv_fderiv_besselK0_dist_apply hk 0 hw u
    simpa only [sub_zero] using h
  have hpol : fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w v v' =
      (fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w (v + v') (v + v') -
        fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w (v - v') (v - v')) / 4 := by
    simp only [map_add, map_sub, add_apply, sub_apply,
      hsymm v' v]
    ring
  rw [hpol, hdiag, hdiag]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm v v']
  ring

/-- `|D²g(w)[v, v']| ≤ (k² K₀(k|w|) + 3 P(k|w|) / |w|²) |v| |v'|` for `g(q) = K₀(k|q|)`. -/
theorem abs_fderiv_fderiv_besselK0_norm_le {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0)
    (v v' : Plane) :
    |fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w v v'| ≤
      (k ^ 2 * besselK0 (k * ‖w‖) + 3 * besselP (k * ‖w‖) / ‖w‖ ^ 2) * ‖v‖ * ‖v'‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hK : 0 ≤ besselK0 (k * ‖w‖) := besselK0_nonneg _
  have hP : 0 ≤ besselP (k * ‖w‖) := (besselP_pos (mul_pos hk hr)).le
  rw [fderiv_fderiv_besselK0_norm_apply hk hw]
  set K := besselK0 (k * ‖w‖)
  set P := besselP (k * ‖w‖)
  have hab : |⟪w, v⟫ * ⟪w, v'⟫| ≤ ‖w‖ ^ 2 * (‖v‖ * ‖v'‖) := by
    rw [abs_mul]
    calc |⟪w, v⟫| * |⟪w, v'⟫| ≤ (‖w‖ * ‖v‖) * (‖w‖ * ‖v'‖) :=
          mul_le_mul (abs_real_inner_le_norm w v) (abs_real_inner_le_norm w v') (abs_nonneg _)
            (by positivity)
      _ = ‖w‖ ^ 2 * (‖v‖ * ‖v'‖) := by ring
  have hc : |⟪v, v'⟫| ≤ ‖v‖ * ‖v'‖ := abs_real_inner_le_norm v v'
  have e : k ^ 2 * K * ⟪w, v⟫ * ⟪w, v'⟫ * ‖w‖ ^ 2 - P * ⟪v, v'⟫ * ‖w‖ ^ 2 +
      2 * P * ⟪w, v⟫ * ⟪w, v'⟫ =
      (k ^ 2 * K * ‖w‖ ^ 2 + 2 * P) * (⟪w, v⟫ * ⟪w, v'⟫) - P * ‖w‖ ^ 2 * ⟪v, v'⟫ := by
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖w‖ ^ 4), div_le_iff₀ (by positivity)]
  calc |(k ^ 2 * K * ‖w‖ ^ 2 + 2 * P) * (⟪w, v⟫ * ⟪w, v'⟫) - P * ‖w‖ ^ 2 * ⟪v, v'⟫|
      ≤ |(k ^ 2 * K * ‖w‖ ^ 2 + 2 * P) * (⟪w, v⟫ * ⟪w, v'⟫)| +
          |P * ‖w‖ ^ 2 * ⟪v, v'⟫| := abs_sub _ _
    _ = (k ^ 2 * K * ‖w‖ ^ 2 + 2 * P) * |⟪w, v⟫ * ⟪w, v'⟫| +
          P * ‖w‖ ^ 2 * |⟪v, v'⟫| := by
        have h1 : 0 ≤ k ^ 2 * K * ‖w‖ ^ 2 + 2 * P := by positivity
        have h2 : 0 ≤ P * ‖w‖ ^ 2 := by positivity
        rw [abs_mul (k ^ 2 * K * ‖w‖ ^ 2 + 2 * P), abs_mul (P * ‖w‖ ^ 2), abs_of_nonneg h1,
          abs_of_nonneg h2]
    _ ≤ (k ^ 2 * K * ‖w‖ ^ 2 + 2 * P) * (‖w‖ ^ 2 * (‖v‖ * ‖v'‖)) +
          P * ‖w‖ ^ 2 * (‖v‖ * ‖v'‖) := by gcongr
    _ = (k ^ 2 * K + 3 * P / ‖w‖ ^ 2) * ‖v‖ * ‖v'‖ * ‖w‖ ^ 4 := by
        field_simp
        ring

theorem contDiffAt_fderiv_besselK0_norm_apply {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0)
    (v : Plane) :
    ContDiffAt ℝ 1 (fun q => fderiv ℝ (fun q : Plane => besselK0 (k * ‖q‖)) q v) w :=
  ((contDiffAt_besselK0_norm hk hw).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const

/-- The derivative of `q ↦ Dg(q)[v]` is `v' ↦ D²g(q)[v', v]`. -/
theorem fderiv_fderiv_besselK0_norm_apply' {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0)
    (v v' : Plane) :
    fderiv ℝ (fun q => fderiv ℝ (fun q : Plane => besselK0 (k * ‖q‖)) q v) w v' =
      fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w v' v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q‖)) w :=
    ((contDiffAt_besselK0_norm hk hw).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem norm_fderiv_fderiv_besselK0_norm_apply_le {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0)
    (v : Plane) :
    ‖fderiv ℝ (fun q => fderiv ℝ (fun q : Plane => besselK0 (k * ‖q‖)) q v) w‖ ≤
      (k ^ 2 * besselK0 (k * ‖w‖) + 3 * besselP (k * ‖w‖) / ‖w‖ ^ 2) * ‖v‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hK : 0 ≤ besselK0 (k * ‖w‖) := besselK0_nonneg _
  have hP : 0 ≤ besselP (k * ‖w‖) := (besselP_pos (mul_pos hk hr)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' => ?_
  rw [fderiv_fderiv_besselK0_norm_apply' hk hw, Real.norm_eq_abs]
  calc _ ≤ _ := abs_fderiv_fderiv_besselK0_norm_le hk hw v' v
    _ = _ := by ring

theorem laplacian_besselK0_norm {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0) :
    Δ (fun q : Plane => besselK0 (k * ‖q‖)) w = k ^ 2 * besselK0 (k * ‖w‖) := by
  have h := Trace.laplacian_besselK0_dist hk 0 hw
  simpa only [sub_zero] using h

/-- The Laplacian in the standard basis of `ℝ²`. -/
theorem laplacian_eq_basisFun (f : Plane → ℝ) (x : Plane) :
    Δ f x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-! ### Domination near a point off the support of the source -/

section Local

variable {k r δ : ℝ} {s : Plane → ℝ} {p : Plane}

theorem norm_sub_ge_of_mem_ball (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0) {q z : Plane}
    (hq : q ∈ ball p δ) (hz : s z ≠ 0) :
    δ ≤ ‖q - z‖ ∧ ‖p - z‖ / 2 ≤ ‖q - z‖ ∧ 2 * δ ≤ ‖p - z‖ := by
  have hz2 : 2 * δ ≤ ‖p - z‖ := by
    by_contra h
    push Not at h
    exact hz (hs0 z (by rw [mem_ball, dist_comm, dist_eq_norm]; exact h))
  have hq' : ‖q - p‖ < δ := by rwa [mem_ball, dist_eq_norm] at hq
  have htri : ‖p - z‖ ≤ ‖q - z‖ + ‖q - p‖ := by
    calc ‖p - z‖ = ‖(q - z) - (q - p)‖ := by congr 1; abel
      _ ≤ ‖q - z‖ + ‖q - p‖ := norm_sub_le _ _
  exact ⟨by linarith, by linarith, hz2⟩

theorem sub_ne_zero_of_mem_ball (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    {q z : Plane} (hq : q ∈ ball p δ) (hz : s z ≠ 0) : q - z ≠ 0 :=
  norm_pos_iff.1 (hδ.trans_le (norm_sub_ge_of_mem_ball hs0 hq hz).1)

theorem besselK0_le_of_mem_ball (hk : 0 < k) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    {q z : Plane} (hq : q ∈ ball p δ) (hz : s z ≠ 0) :
    besselK0 (k * ‖q - z‖) ≤ besselK0 (k / 4 * ‖p - z‖) ∧
      besselP (k * ‖q - z‖) ≤ 2 * besselK0 (k / 4 * ‖p - z‖) := by
  obtain ⟨h1, h2, h3⟩ := norm_sub_ge_of_mem_ball hs0 hq hz
  have ha : k / 4 * ‖p - z‖ ∈ Ioi 0 := mem_Ioi.2 (mul_pos (by positivity) (by linarith))
  refine ⟨besselK0_antitoneOn ha (mem_Ioi.2 (mul_pos hk (by linarith))) ?_, ?_⟩
  · calc k / 4 * ‖p - z‖ ≤ k * (‖p - z‖ / 2) := by nlinarith [norm_nonneg (p - z)]
      _ ≤ k * ‖q - z‖ := mul_le_mul_of_nonneg_left h2 hk.le
  refine (besselP_le_two_mul_besselK0_half (mul_pos hk (by linarith))).trans ?_
  refine mul_le_mul_of_nonneg_left (besselK0_antitoneOn ha
    (mem_Ioi.2 (div_pos (mul_pos hk (by linarith)) two_pos)) ?_) (by norm_num)
  calc k / 4 * ‖p - z‖ = k / 2 * (‖p - z‖ / 2) := by ring
    _ ≤ k / 2 * ‖q - z‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = k * ‖q - z‖ / 2 := by ring

theorem norm_smul_fderiv_besselK0_le (hk : 0 < k) (hδ : 0 < δ)
    (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0) {q : Plane} (hq : q ∈ ball p δ) (z : Plane) :
    ‖s z • fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z)‖ ≤
      2 / δ * (besselK0 (k / 4 * ‖p - z‖) * |s z|) := by
  by_cases hz : s z = 0
  · simp [hz]
  obtain ⟨h1, -, -⟩ := norm_sub_ge_of_mem_ball hs0 hq hz
  rw [norm_smul, Real.norm_eq_abs]
  calc |s z| * ‖fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z)‖
      ≤ |s z| * (besselP (k * ‖q - z‖) / ‖q - z‖) :=
        mul_le_mul_of_nonneg_left
          (norm_fderiv_besselK0_norm_le hk (sub_ne_zero_of_mem_ball hδ hs0 hq hz)) (abs_nonneg _)
    _ ≤ |s z| * (2 * besselK0 (k / 4 * ‖p - z‖) / δ) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (mul_nonneg zero_le_two (besselK0_nonneg _))
            (besselK0_le_of_mem_ball hk hδ hs0 hq hz).2 hδ h1) (abs_nonneg _)
    _ = 2 / δ * (besselK0 (k / 4 * ‖p - z‖) * |s z|) := by ring

theorem norm_smul_fderiv_fderiv_besselK0_le (hk : 0 < k) (hδ : 0 < δ)
    (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0) (v : Plane) {q : Plane} (hq : q ∈ ball p δ)
    (z : Plane) :
    ‖s z • fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v) (q - z)‖ ≤
      (k ^ 2 + 6 / δ ^ 2) * ‖v‖ * (besselK0 (k / 4 * ‖p - z‖) * |s z|) := by
  by_cases hz : s z = 0
  · simp [hz]
  obtain ⟨h1, -, -⟩ := norm_sub_ge_of_mem_ball hs0 hq hz
  obtain ⟨hK, hP⟩ := besselK0_le_of_mem_ball hk hδ hs0 hq hz
  rw [norm_smul, Real.norm_eq_abs]
  calc |s z| * ‖fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v) (q - z)‖
      ≤ |s z| * ((k ^ 2 * besselK0 (k * ‖q - z‖) +
          3 * besselP (k * ‖q - z‖) / ‖q - z‖ ^ 2) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_besselK0_norm_apply_le hk
          (sub_ne_zero_of_mem_ball hδ hs0 hq hz) v) (abs_nonneg _)
    _ ≤ |s z| * ((k ^ 2 * besselK0 (k / 4 * ‖p - z‖) +
          3 * (2 * besselK0 (k / 4 * ‖p - z‖)) / δ ^ 2) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
          (norm_nonneg v)) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hK (sq_nonneg k)
        · exact div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg zero_le_two
              (besselK0_nonneg _)))
            (mul_le_mul_of_nonneg_left hP (by norm_num)) (by positivity)
            (pow_le_pow_left₀ hδ.le h1 2)
    _ = (k ^ 2 + 6 / δ ^ 2) * ‖v‖ * (besselK0 (k / 4 * ‖p - z‖) * |s z|) := by ring

theorem integrable_besselK0_quarter_mul (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (p : Plane) :
    Integrable fun z => besselK0 (k / 4 * ‖p - z‖) * |s z| := by
  have h := ((integrable_freeKernel_mul_of_abs_le (k := k / 4) (by positivity) hr hs
    hs.aestronglyMeasurable (fun _ => le_rfl) p).abs).const_mul (2 * π)
  refine h.congr (Eventually.of_forall fun z => ?_)
  have e : freeKernel (k / 4) (p - z) = (2 * π)⁻¹ * besselK0 (k / 4 * ‖p - z‖) := rfl
  simp only
  rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
    abs_of_nonneg (besselK0_nonneg _)]
  field_simp

theorem integrable_besselK0_mul (hk : 0 < k) (hr : 1 < r) (hs : MemLp s (ENNReal.ofReal r))
    (q : Plane) : Integrable fun z => besselK0 (k * ‖q - z‖) * s z := by
  refine ((integrable_freeKernel_mul_of_abs_le hk hr hs hs.aestronglyMeasurable
    (fun _ => le_rfl) q).const_mul (2 * π)).congr (Eventually.of_forall fun z => ?_)
  have e : freeKernel k (q - z) = (2 * π)⁻¹ * besselK0 (k * ‖q - z‖) := rfl
  simp only
  rw [e]
  field_simp

theorem aestronglyMeasurable_smul_fderiv {f : Plane → ℝ} (hs : AEStronglyMeasurable s volume)
    (q : Plane) : AEStronglyMeasurable (fun z => s z • fderiv ℝ f (q - z)) volume :=
  hs.smul ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- First derivative of `Ψ(q) = ∫ K₀(k|q - z|) s(z) dz` under the integral sign. -/
theorem hasFDerivAt_integral_besselK0_mul (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    {q : Plane} (hq : q ∈ ball p δ) :
    HasFDerivAt (fun q : Plane => ∫ z, besselK0 (k * ‖q - z‖) * s z)
      (∫ z, s z • fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z)) q := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q z => s z • fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z))
    (bound := fun z => 2 / δ * (besselK0 (k / 4 * ‖p - z‖) * |s z|))
    (isOpen_ball.mem_nhds hq)
    (Eventually.of_forall fun x => (integrable_besselK0_mul hk hr hs x).aestronglyMeasurable)
    (integrable_besselK0_mul hk hr hs q) (aestronglyMeasurable_smul_fderiv hs.aestronglyMeasurable q)
    (Eventually.of_forall fun z x hx => norm_smul_fderiv_besselK0_le hk hδ hs0 hx z)
    ((integrable_besselK0_quarter_mul hk hr hs p).const_mul _)
    (Eventually.of_forall fun z x hx => ?_)
  by_cases hz : s z = 0
  · simp only [hz, mul_zero, zero_smul]
    exact hasFDerivAt_const 0 x
  have hxz := sub_ne_zero_of_mem_ball hδ hs0 hx hz
  exact ((hasFDerivAt_comp_sub z).2 (((contDiffAt_besselK0_norm hk hxz).differentiableAt
    (by norm_num)).hasFDerivAt)).mul_const (s z)

theorem integrable_smul_fderiv_besselK0 (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    {q : Plane} (hq : q ∈ ball p δ) :
    Integrable fun z => s z • fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z) :=
  ((integrable_besselK0_quarter_mul hk hr hs p).const_mul _).mono'
    (aestronglyMeasurable_smul_fderiv hs.aestronglyMeasurable q)
    (Eventually.of_forall (norm_smul_fderiv_besselK0_le hk hδ hs0 hq))

theorem integrable_smul_fderiv_fderiv_besselK0 (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    (v : Plane) {q : Plane} (hq : q ∈ ball p δ) :
    Integrable fun z =>
      s z • fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v) (q - z) :=
  ((integrable_besselK0_quarter_mul hk hr hs p).const_mul _).mono'
    (aestronglyMeasurable_smul_fderiv hs.aestronglyMeasurable q)
    (Eventually.of_forall (norm_smul_fderiv_fderiv_besselK0_le hk hδ hs0 v hq))

/-- Directional second derivatives of `Ψ` under the integral sign: the derivative of
`q ↦ ∫ s(z) Dg(q - z)[v] dz`. -/
theorem hasFDerivAt_integral_fderiv_besselK0_apply (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    (v : Plane) {q : Plane} (hq : q ∈ ball p δ) :
    HasFDerivAt (fun q : Plane => ∫ z, s z * fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (q - z) v)
      (∫ z, s z • fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v)
        (q - z)) q := by
  have hint : ∀ x ∈ ball p δ, Integrable fun z =>
      s z * fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) (x - z) v := fun x hx =>
    ((integrable_smul_fderiv_besselK0 hk hr hs hδ hs0 hx).apply_continuousLinearMap v).congr
      (Eventually.of_forall fun z => by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q z =>
      s z • fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v) (q - z))
    (bound := fun z => (k ^ 2 + 6 / δ ^ 2) * ‖v‖ * (besselK0 (k / 4 * ‖p - z‖) * |s z|))
    (isOpen_ball.mem_nhds hq)
    (eventually_of_mem (isOpen_ball.mem_nhds hq) fun x hx => (hint x hx).aestronglyMeasurable)
    (hint q hq) (aestronglyMeasurable_smul_fderiv hs.aestronglyMeasurable q)
    (Eventually.of_forall fun z x hx => norm_smul_fderiv_fderiv_besselK0_le hk hδ hs0 v hx z)
    ((integrable_besselK0_quarter_mul hk hr hs p).const_mul _)
    (Eventually.of_forall fun z x hx => ?_)
  by_cases hz : s z = 0
  · simp only [hz, zero_mul, zero_smul]
    exact hasFDerivAt_const 0 x
  have hxz := sub_ne_zero_of_mem_ball hδ hs0 hx hz
  exact ((hasFDerivAt_comp_sub z).2 (((contDiffAt_fderiv_besselK0_norm_apply hk hxz
    v).differentiableAt one_ne_zero).hasFDerivAt)).const_mul (s z)

theorem continuousOn_integral_fderiv_fderiv_besselK0 (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0)
    (v : Plane) :
    ContinuousOn (fun q : Plane => ∫ z,
      s z • fderiv ℝ (fun w => fderiv ℝ (fun w : Plane => besselK0 (k * ‖w‖)) w v) (q - z))
      (ball p δ) := by
  refine continuousOn_of_dominated
    (fun q _ => aestronglyMeasurable_smul_fderiv hs.aestronglyMeasurable q)
    (fun q hq => Eventually.of_forall (norm_smul_fderiv_fderiv_besselK0_le hk hδ hs0 v hq))
    ((integrable_besselK0_quarter_mul hk hr hs p).const_mul _)
    (Eventually.of_forall fun z => ?_)
  by_cases hz : s z = 0
  · simp only [hz, zero_smul]
    exact continuousOn_const
  intro q hq
  have hc := ((contDiffAt_fderiv_besselK0_norm_apply hk (sub_ne_zero_of_mem_ball hδ hs0 hq hz)
    v).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((hc.comp (f := fun q : Plane => q - z) (by fun_prop)).const_smul (s z)).continuousWithinAt

/-- **Local smoothness of potentials off the source**: if `s ∈ L^r`, `r > 1`, vanishes on
`B(p, 2δ)`, then `Ψ(q) = ∫ K₀(k|q - z|) s(z) dz` is `C²` on `B(p, δ)` and `ΔΨ(p) = k² Ψ(p)`. -/
theorem contDiffOn_ball_and_laplacian (hk : 0 < k) (hr : 1 < r)
    (hs : MemLp s (ENNReal.ofReal r)) (hδ : 0 < δ) (hs0 : ∀ z ∈ ball p (2 * δ), s z = 0) :
    ContDiffOn ℝ 2 (fun q : Plane => ∫ z, besselK0 (k * ‖q - z‖) * s z) (ball p δ) ∧
      Δ (fun q : Plane => ∫ z, besselK0 (k * ‖q - z‖) * s z) p =
        k ^ 2 * ∫ z, besselK0 (k * ‖p - z‖) * s z := by
  set g : Plane → ℝ := fun w => besselK0 (k * ‖w‖) with hg
  set Ψ : Plane → ℝ := fun q => ∫ z, besselK0 (k * ‖q - z‖) * s z with hΨ
  have hD : ∀ q ∈ ball p δ, HasFDerivAt Ψ (∫ z, s z • fderiv ℝ g (q - z)) q := fun q hq =>
    hasFDerivAt_integral_besselK0_mul hk hr hs hδ hs0 hq
  have hDΦ : ∀ v, ∀ q ∈ ball p δ, HasFDerivAt (fun q => ∫ z, s z * fderiv ℝ g (q - z) v)
      (∫ z, s z • fderiv ℝ (fun w => fderiv ℝ g w v) (q - z)) q := fun v q hq =>
    hasFDerivAt_integral_fderiv_besselK0_apply hk hr hs hδ hs0 v hq
  have happ : ∀ q ∈ ball p δ, ∀ v, (∫ z, s z • fderiv ℝ g (q - z)) v =
      ∫ z, s z * fderiv ℝ g (q - z) v := fun q hq v => by
    rw [ContinuousLinearMap.integral_apply (integrable_smul_fderiv_besselK0 hk hr hs hδ hs0 hq)]
    simp only [smul_apply, smul_eq_mul]
    rfl
  -- `Ψ` is `C²` on the ball
  have hΦC : ∀ v, ContDiffOn ℝ 1 (fun q => ∫ z, s z * fderiv ℝ g (q - z) v) (ball p δ) :=
    fun v => by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun q hq => (hDΦ v q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (continuousOn_integral_fderiv_fderiv_besselK0 hk hr hs hδ hs0 v).congr
      fun q hq => (hDΦ v q hq).fderiv
  have hΨ₁C : ContDiffOn ℝ 1 (fun q => ∫ z, s z • fderiv ℝ g (q - z)) (ball p δ) := by
    rw [contDiffOn_clm_apply]
    exact fun v => (hΦC v).congr fun q hq => happ q hq v
  have hC2 : ContDiffOn ℝ 2 Ψ (ball p δ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun q hq => (hD q hq).differentiableAt.differentiableWithinAt, by simp,
      hΨ₁C.congr fun q hq => (hD q hq).fderiv⟩
  refine ⟨hC2, ?_⟩
  -- the second derivatives at `p` along the coordinate directions
  have hpU : p ∈ ball p δ := mem_ball_self hδ
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Ψ q :=
    eventually_of_mem (isOpen_ball.mem_nhds hpU) fun q hq => (hD q hq).differentiableAt
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ Ψ) p :=
    ((hC2.contDiffAt (isOpen_ball.mem_nhds hpU)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hpt : ∀ v z, (s z • fderiv ℝ (fun w => fderiv ℝ g w v) (p - z)) v =
      s z * fderiv ℝ (fderiv ℝ g) (p - z) v v := by
    intro v z
    by_cases hz : s z = 0
    · simp [hz]
    · rw [smul_apply, smul_eq_mul,
        fderiv_fderiv_besselK0_norm_apply' hk (sub_ne_zero_of_mem_ball hδ hs0 hpU hz) v v]
  have hsec : ∀ v : Plane, fderiv ℝ (fderiv ℝ Ψ) p v v =
      ∫ z, s z * fderiv ℝ (fderiv ℝ g) (p - z) v v := by
    intro v
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add p
    have hcont : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      simpa using (hline 0).continuousAt.tendsto
    rw [Trace.CircleMean.fderiv_fderiv_apply_eq_of_hasDerivAt hdiff hdiff'
      (ψ := fun t => ∫ z, s z * fderiv ℝ g (p + t • v - z) v) ?_
      ((hDΦ v p hpU).comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)),
      ContinuousLinearMap.integral_apply
        (integrable_smul_fderiv_fderiv_besselK0 hk hr hs hδ hs0 v hpU)]
    · exact integral_congr_ae (Eventually.of_forall (hpt v))
    · filter_upwards [hcont.eventually (isOpen_ball.mem_nhds hpU)] with t ht
      have h := (hD _ ht).comp_hasDerivAt t (hline t)
      rwa [happ _ ht v] at h
  have hi : ∀ v, Integrable fun z => s z * fderiv ℝ (fderiv ℝ g) (p - z) v v := fun v =>
    ((integrable_smul_fderiv_fderiv_besselK0 hk hr hs hδ hs0 v hpU).apply_continuousLinearMap
      v).congr (Eventually.of_forall (hpt v))
  rw [laplacian_eq_basisFun, hsec, hsec, ← integral_add (hi _) (hi _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : s z = 0
  · simp [hz]
  · have h := laplacian_besselK0_norm hk (sub_ne_zero_of_mem_ball hδ hs0 hpU hz)
    rw [laplacian_eq_basisFun] at h
    simp only
    rw [← mul_add, h]
    ring

end Local

end LTSmallExp.Disks.Modes
