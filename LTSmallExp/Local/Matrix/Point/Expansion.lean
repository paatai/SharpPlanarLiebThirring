import LTSmallExp.Local.Matrix.Point.PoleVec

/-!
# (point)(i) at real momenta: the block estimates (`local-matrix.md` §2)

For `u` supported on the cores of `I` write `u = ∑_{i ∈ I} u_i`, `u_i = 1_{B(x_i, d)} u`, with
sources `s_i = √C_i u` (so `∫ s_i = √(4πg) a_i`). Then
`⟪B_Z(k) u, u⟫ = ∑_{i, j ∈ I} ⟪B_Z(k) u_i, u_j⟫`, and

* on the diagonal (`abs_inner_bsMul_restr_sub_le`), the kernel `G_k(y - z)` of a block differs
  from that of `B_{C_i}(p_i)` by `(2π)⁻¹ log(p_i / k)` up to `(2π)⁻¹ |k - p_i| |y - z|`, since
  `t ↦ K₀(t) + log t` is `1`-Lipschitz on `(0, ∞)` (`abs_besselK0_sub_sub_log_le`);
* off the diagonal (`abs_inner_bsMul_restr_restr_sub_le`), the kernel is
  `G_k(x_j - x_i)` up to `(2π)⁻¹ · 8d / c_sep` on `B(x_j, d) × B(x_i, d)`.

Both reduce to `abs_integral_mul_integral_sub_le`: if `|K(y, z) - c| ≤ δ` on the supports then
`∫ s' (y) ∫ K(y, z) s(z)` is `c ∫ s ∫ s'` up to `δ ∫|s| ∫|s'|`. With
`⟪B_{C_i} u_i, u_i⟫ - ‖u_i‖² = ⟪B_{C_i} v_i, v_i⟫ - ‖v_i‖²` (`form_restr_eq`) this gives
`form_expansion_le`: the expansion (point)(i) with error `256 g d (1 + |I| / c_sep)` times
`a ⬝ a + ∑ ‖v_i‖²`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul freeKernel besselK0)

namespace Point

section KernelLog

/-- `t ↦ K₀(t) + log t` has derivative `(1 - P(t)) / t` on `(0, ∞)`. -/
theorem hasDerivAt_besselK0_add_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => besselK0 s + Real.log s) ((1 - LTFixedRank.besselPInt t) / t) t := by
  have h := (LTFixedRank.hasDerivAt_besselK0' ht).add (Real.hasDerivAt_log ht.ne')
  convert h using 1
  field_simp
  ring

theorem abs_besselK0_add_log_sub_le {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    |(besselK0 a + Real.log a) - (besselK0 a' + Real.log a')| ≤ |a - a'| := by
  have hbd : ∀ t ∈ Ioi (0 : ℝ), ‖(1 - LTFixedRank.besselPInt t) / t‖ ≤ 1 := by
    intro t (ht : 0 < t)
    have h1 := LTFixedRank.one_sub_besselPInt_le ht.le
    have h2 := LTFixedRank.besselPInt_le_one t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_nonneg (by linarith), div_le_one ht]
    exact h1
  have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : 0 < t) => (hasDerivAt_besselK0_add_log ht).hasDerivWithinAt) hbd
    (show a' ∈ Ioi (0 : ℝ) from ha') (show a ∈ Ioi (0 : ℝ) from ha)
  simpa [Real.norm_eq_abs] using h

/-- `|K₀(kr) - K₀(pr) - log(p/k)| ≤ |k - p| r`. -/
theorem abs_besselK0_sub_sub_log_le {k p r : ℝ} (hk : 0 < k) (hp : 0 < p) (hr : 0 < r) :
    |besselK0 (k * r) - besselK0 (p * r) - Real.log (p / k)| ≤ |k - p| * r := by
  have h := abs_besselK0_add_log_sub_le (mul_pos hk hr) (mul_pos hp hr)
  have e : besselK0 (k * r) - besselK0 (p * r) - Real.log (p / k) =
      (besselK0 (k * r) + Real.log (k * r)) - (besselK0 (p * r) + Real.log (p * r)) := by
    rw [Real.log_mul hk.ne' hr.ne', Real.log_mul hp.ne' hr.ne', Real.log_div hp.ne' hk.ne']
    ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [← sub_mul, abs_mul, abs_of_pos hr]

theorem abs_freeKernel_sub_sub_log_le {k p : ℝ} (hk : 0 < k) (hp : 0 < p) {w : Plane}
    (hw : w ≠ 0) :
    |freeKernel k w - freeKernel p w - (2 * π)⁻¹ * Real.log (p / k)| ≤
      (2 * π)⁻¹ * (|k - p| * ‖w‖) := by
  simp only [freeKernel]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (abs_besselK0_sub_sub_log_le hk hp (norm_pos_iff.2 hw)) (by positivity)

theorem freeKernel_sub_comm (k : ℝ) (y z : Plane) : freeKernel k (y - z) = freeKernel k (z - y) := by
  simp only [freeKernel, norm_sub_rev]

end KernelLog

section Double

/-- If `|K(y, z) - c| ≤ δ` for `y ∈ D'`, `z ∈ D`, `z ≠ y`, and `s`, `s'` vanish off `D`, `D'`,
then `∫ s'(y) ∫ K(y, z) s(z)` is `c ∫ s ∫ s'` up to `δ ∫ |s| ∫ |s'|`. -/
theorem abs_integral_mul_integral_sub_le {K : Plane → Plane → ℝ} {s s' : Plane → ℝ}
    {D D' : Set Plane} (hs : Integrable s) (hs' : Integrable s')
    (hsD : ∀ z, z ∉ D → s z = 0) (hs'D : ∀ y, y ∉ D' → s' y = 0)
    (hKm : ∀ y, AEStronglyMeasurable (K y) volume)
    (hint : Integrable fun y => s' y * ∫ z, K y z * s z)
    {c δ : ℝ} (hK : ∀ y ∈ D', ∀ z ∈ D, z ≠ y → |K y z - c| ≤ δ) :
    |(∫ y, s' y * ∫ z, K y z * s z) - c * (∫ z, s z) * ∫ y, s' y| ≤
      δ * (∫ z, |s z|) * ∫ y, |s' y| := by
  have hin : ∀ y ∈ D', |(∫ z, K y z * s z) - c * ∫ z, s z| ≤ δ * ∫ z, |s z| := by
    intro y hy
    have hne : ∀ᵐ z ∂(volume : Measure Plane), z ≠ y := by
      have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure Plane)) y)
      simpa using this
    have hbd : ∀ᵐ z ∂(volume : Measure Plane), ‖(K y z - c) * s z‖ ≤ δ * |s z| := by
      filter_upwards [hne] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hzD : z ∈ D
      · exact mul_le_mul_of_nonneg_right (hK y hy z hzD hz) (abs_nonneg _)
      · rw [hsD z hzD, abs_zero, mul_zero, mul_zero]
    have hi1 : Integrable fun z => (K y z - c) * s z :=
      (hs.abs.const_mul δ).mono' (((hKm y).sub aestronglyMeasurable_const).mul hs.1) hbd
    have hi2 : Integrable fun z => K y z * s z := by
      refine (hi1.add (hs.const_mul c)).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply]
      ring
    have e : (∫ z, K y z * s z) - c * ∫ z, s z = ∫ z, (K y z - c) * s z := by
      rw [← integral_const_mul, ← integral_sub hi2 (hs.const_mul c)]
      congr 1
      funext z
      ring
    rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hs.abs.const_mul δ) hbd
  have e : (∫ y, s' y * ∫ z, K y z * s z) - c * (∫ z, s z) * ∫ y, s' y =
      ∫ y, s' y * ((∫ z, K y z * s z) - c * ∫ z, s z) := by
    rw [mul_comm (c * ∫ z, s z), ← integral_mul_const, ← integral_sub hint (hs'.mul_const _)]
    congr 1
    funext y
    ring
  rw [e, ← Real.norm_eq_abs]
  have hbd : ∀ y, ‖s' y * ((∫ z, K y z * s z) - c * ∫ z, s z)‖ ≤
      (δ * ∫ z, |s z|) * |s' y| := by
    intro y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : y ∈ D'
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hin y hy) (abs_nonneg _)
    · rw [hs'D y hy, abs_zero, zero_mul, mul_zero]
  calc ‖∫ y, s' y * ((∫ z, K y z * s z) - c * ∫ z, s z)‖
      ≤ ∫ y, (δ * ∫ z, |s z|) * |s' y| :=
        norm_integral_le_of_norm_le (hs'.abs.const_mul _) (Eventually.of_forall hbd)
    _ = δ * (∫ z, |s z|) * ∫ y, |s' y| := by rw [integral_const_mul]

/-- **Diagonal comparison**: for sources on `B(c₀, d)`, `∫ s' (G_k - G_p) * s` is
`(2π)⁻¹ log(p/k) ∫ s ∫ s'` up to `(2π)⁻¹ |k - p| 2d ∫ |s| ∫ |s'|`. -/
theorem abs_integral_mul_srcPot_sub_le {k p r d : ℝ} (hk : 0 < k) (hp : 0 < p) (hr : 1 < r)
    {s s' : Plane → ℝ} {c₀ : Plane} (hs : Integrable s) (hsr : MemLp s (ENNReal.ofReal r))
    (hs' : Integrable s') (hsD : ∀ z, z ∉ ball c₀ d → s z = 0)
    (hs'D : ∀ y, y ∉ ball c₀ d → s' y = 0)
    (hik : Integrable fun y => s' y * srcPot k s y)
    (hip : Integrable fun y => s' y * srcPot p s y) :
    |(∫ y, s' y * srcPot k s y) - (∫ y, s' y * srcPot p s y) -
        (2 * π)⁻¹ * Real.log (p / k) * ((∫ z, s z) * ∫ y, s' y)| ≤
      (2 * π)⁻¹ * (|k - p| * (2 * d)) * ((∫ z, |s z|) * ∫ y, |s' y|) := by
  have hdiff : ∀ y, srcPot k s y - srcPot p s y =
      ∫ z, (freeKernel k (y - z) - freeKernel p (y - z)) * s z := by
    intro y
    rw [srcPot, srcPot, ← integral_sub
      (integrable_freeKernel_mul_of_abs_le hk hr hsr hs.1 (fun _ => le_rfl) y)
      (integrable_freeKernel_mul_of_abs_le hp hr hsr hs.1 (fun _ => le_rfl) y)]
    congr 1
    funext z
    ring
  have e1 : (∫ y, s' y * srcPot k s y) - (∫ y, s' y * srcPot p s y) =
      ∫ y, s' y * ∫ z, (freeKernel k (y - z) - freeKernel p (y - z)) * s z := by
    rw [← integral_sub hik hip]
    congr 1
    funext y
    rw [← hdiff y]
    ring
  have hint : Integrable fun y =>
      s' y * ∫ z, (freeKernel k (y - z) - freeKernel p (y - z)) * s z := by
    refine (hik.sub hip).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    rw [← hdiff y]
    ring
  have hKm : ∀ y, AEStronglyMeasurable
      (fun z => freeKernel k (y - z) - freeKernel p (y - z)) volume := fun y =>
    (((LTFixedRank.measurable_freeKernel k).comp (measurable_const.sub measurable_id)).sub
      ((LTFixedRank.measurable_freeKernel p).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
  have key := abs_integral_mul_integral_sub_le
    (K := fun y z => freeKernel k (y - z) - freeKernel p (y - z)) hs hs' hsD hs'D hKm hint
    (c := (2 * π)⁻¹ * Real.log (p / k)) (δ := (2 * π)⁻¹ * (|k - p| * (2 * d)))
    (fun y hy z hz hzy => by
      have hw : y - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzy)
      refine (abs_freeKernel_sub_sub_log_le hk hp hw).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        (by positivity)
      rw [← dist_eq_norm]
      rw [mem_ball] at hy hz
      calc dist y z ≤ dist y c₀ + dist z c₀ := dist_triangle_right _ _ _
        _ ≤ 2 * d := by linarith)
  rw [e1]
  simp only [mul_assoc] at key ⊢
  exact key

/-- **Off-diagonal comparison**: for sources on `B(x_i, d)` and `B(x_j, d)` with
`4d ≤ csep ≤ |x_i - x_j|`, `∫ s' G_k * s` is `G_k(x_j - x_i) ∫ s ∫ s'` up to
`(2π)⁻¹ (8d / csep) ∫ |s| ∫ |s'|`. -/
theorem abs_integral_mul_srcPot_sub_const_le {k d csep : ℝ} (hk : 0 < k) (hd : 4 * d ≤ csep)
    {s s' : Plane → ℝ} {xi xj : Plane} (hsep : csep ≤ dist xi xj) (hs : Integrable s)
    (hs' : Integrable s') (hsD : ∀ z, z ∉ ball xi d → s z = 0)
    (hs'D : ∀ y, y ∉ ball xj d → s' y = 0)
    (hik : Integrable fun y => s' y * srcPot k s y) :
    |(∫ y, s' y * srcPot k s y) - freeKernel k (xj - xi) * ((∫ z, s z) * ∫ y, s' y)| ≤
      (2 * π)⁻¹ * (8 * d / csep) * ((∫ z, |s z|) * ∫ y, |s' y|) := by
  have hKm : ∀ y, AEStronglyMeasurable (fun z => freeKernel k (y - z)) volume := fun y =>
    ((LTFixedRank.measurable_freeKernel k).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have key := abs_integral_mul_integral_sub_le (K := fun y z => freeKernel k (y - z)) hs hs'
    hsD hs'D hKm hik (c := freeKernel k (xj - xi)) (δ := (2 * π)⁻¹ * (8 * d / csep))
    (fun y hy z hz _ => by
      have hd0 : 0 < d := dist_nonneg.trans_lt (mem_ball.1 hz)
      have h1 := abs_freeKernel_sub_le_ball hk hd hsep hy hz
      have h2 := abs_freeKernel_sub_le_ball hk hd (dist_comm xi xj ▸ hsep)
        (mem_ball_self hd0 : xi ∈ ball xi d) hy
      rw [freeKernel_sub_comm k xi y, freeKernel_sub_comm k xi xj] at h2
      calc |freeKernel k (y - z) - freeKernel k (xj - xi)|
          ≤ |freeKernel k (y - z) - freeKernel k (y - xi)| +
              |freeKernel k (y - xi) - freeKernel k (xj - xi)| := abs_sub_le _ _ _
        _ ≤ (2 * π)⁻¹ * (4 * d / csep) + (2 * π)⁻¹ * (4 * d / csep) := add_le_add h1 h2
        _ = (2 * π)⁻¹ * (8 * d / csep) := by ring)
  simp only [mul_assoc] at key ⊢
  exact key

end Double

section Blocks

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- Hölder: `√Y w ∈ L^r` with `r = 2(1+γ)/(2+γ) > 1` for a potential `Y` and `w ∈ L²`. -/
theorem memLp_sqrt_mul_exponent {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) (w : L2) :
    MemLp (fun y => √(Y y) * w y) (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) := by
  have h1 : MemLp (fun y => √(Y y)) (ENNReal.ofReal (2 * (1 + γ))) := by
    have h := hY.memLp.norm_rpow_div (ENNReal.ofReal (1 / 2))
    have e1 : (fun y => ‖Y y‖ ^ (ENNReal.ofReal (1 / 2)).toReal) = fun y => √(Y y) := by
      funext y
      rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_eq_abs, abs_of_nonneg (hY.nonneg y),
        Real.sqrt_eq_rpow]
    have e2 : ENNReal.ofReal (1 + γ) / ENNReal.ofReal (1 / 2) =
        ENNReal.ofReal (2 * (1 + γ)) := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
      congr 1
      ring
    rwa [e1, e2] at h
  have hT : Real.HolderTriple (2 * (1 + γ)) 2 (2 * (1 + γ) / (2 + γ)) := by
    refine ⟨?_, by positivity, by norm_num⟩
    field_simp
    ring
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * (1 + γ))) 2
      (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) := by
    simpa using hT.ennrealOfReal
  exact h1.mul (Lp.memLp w)

theorem one_lt_exponent_of_pos {γ : ℝ} (hγ : 0 < γ) : 1 < 2 * (1 + γ) / (2 + γ) := by
  rw [one_lt_div (by linarith)]
  linarith

theorem integrable_form {γ k : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) (hk : 0 < k)
    (u u' : L2) :
    Integrable fun y => √(X y) * u' y * srcPot k (fun z => √(X z) * u z) y := by
  have h : Integrable ((bsMul X k u : Plane → ℝ) * (u' : Plane → ℝ)) :=
    (Lp.memLp (bsMul X k u)).integrable_mul (Lp.memLp u')
  refine h.congr ?_
  filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hX.memLp hX.measurable hX.nonneg hk u]
    with y hy
  rw [Pi.mul_apply, hy, srcPot]
  ring

theorem integrable_sqrt_coreAt_mul (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (f : L2) :
    Integrable fun y => √(coreAt g b Z x i y) * f y := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  exact (memLp_sqrt_of_integrable hC.measurable.aestronglyMeasurable hC.nonneg
    (integrable_coreAt hg hZ i)).integrable_mul (Lp.memLp f)

theorem sqrt_coreAt_mul_eq_zero (i : Fin m) (f : L2) {y : Plane}
    (hy : y ∉ ball (x i) (Disks.coreRad b g)) : √(coreAt g b Z x i y) * f y = 0 := by
  rw [coreAt_of_notMem hy, Real.sqrt_zero, zero_mul]

theorem integral_abs_sqrt_coreAt_mul (i : Fin m) (f : L2) :
    ∫ y, |√(coreAt g b Z x i y) * f y| = ∫ y, √(coreAt g b Z x i y) * |f y| := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The block `⟪B_Z(k) u_i, u'_j⟫` only sees the core sources `√C_i f` and `√C_j f'`. -/
theorem inner_bsMul_restr_eq (hg : 0 < g) (hZ : IsPot g Z) {k : ℝ} (hk : 0 < k) (i j : Fin m)
    (f f' : L2) :
    ⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
        restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball f'⟫ =
      ∫ y, √(coreAt g b Z x j y) * f' y *
        srcPot k (fun z => √(coreAt g b Z x i z) * f z) y := by
  rw [inner_bsMul_eq_integral hg hZ hk]
  refine integral_congr_ae ?_
  filter_upwards [sqrt_mul_restr_ae (g := g) (b := b) (Z := Z) (x := x) j f'] with y hy
  rw [srcPot_congr_ae (sqrt_mul_restr_ae i f) y, hy]

theorem inner_bsMul_coreAt_restr_eq (hg : 0 < g) (hZ : IsPot g Z) {k : ℝ} (hk : 0 < k)
    (i : Fin m) (f f' : L2) :
    ⟪bsMul (coreAt g b Z x i) k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f'⟫ =
      ∫ y, √(coreAt g b Z x i y) * f' y *
        srcPot k (fun z => √(coreAt g b Z x i z) * f z) y := by
  rw [inner_bsMul_eq_integral hg (isPot_coreAt hZ i) hk]
  refine integral_congr_ae ?_
  filter_upwards [sqrt_coreAt_mul_restr_ae (g := g) (b := b) (Z := Z) (x := x) i f'] with y hy
  rw [srcPot_congr_ae (sqrt_coreAt_mul_restr_ae i f) y, hy]

/-- **The diagonal block**: `⟪B_Z(k) u_i, u'_i⟫` is `⟪B_{C_i}(p) u_i, u'_i⟫ +
(2π)⁻¹ log(p/k) ∫ √C_i f ∫ √C_i f'` up to `(2π)⁻¹ |k - p| 2d ∫ √C_i |f| ∫ √C_i |f'|`. -/
theorem abs_inner_bsMul_restr_sub_le (hg : 0 < g) (hZ : IsPot g Z) {k p : ℝ} (hk : 0 < k)
    (hp : 0 < p) (i : Fin m) (f f' : L2) :
    |⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
          restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f'⟫ -
        ⟪bsMul (coreAt g b Z x i) p
            (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
          restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f'⟫ -
        (2 * π)⁻¹ * Real.log (p / k) *
          ((∫ y, √(coreAt g b Z x i y) * f y) * ∫ y, √(coreAt g b Z x i y) * f' y)| ≤
      (2 * π)⁻¹ * (|k - p| * (2 * Disks.coreRad b g)) *
        ((∫ y, √(coreAt g b Z x i y) * |f y|) * ∫ y, √(coreAt g b Z x i y) * |f' y|) := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  rw [inner_bsMul_restr_eq hg hZ hk i i f f', inner_bsMul_coreAt_restr_eq hg hZ hp i f f',
    ← integral_abs_sqrt_coreAt_mul i f, ← integral_abs_sqrt_coreAt_mul i f']
  exact abs_integral_mul_srcPot_sub_le hk hp (one_lt_exponent_of_pos hg)
    (integrable_sqrt_coreAt_mul hg hZ i f) (memLp_sqrt_mul_exponent hg hC f)
    (integrable_sqrt_coreAt_mul hg hZ i f') (fun z hz => sqrt_coreAt_mul_eq_zero i f hz)
    (fun y hy => sqrt_coreAt_mul_eq_zero i f' hy) (integrable_form hg hC hk f f')
    (integrable_form hg hC hp f f')

/-- **The off-diagonal block**: for `i ≠ j` and `4d ≤ csep`, `⟪B_Z(k) u_i, u'_j⟫` is
`G_k(x_j - x_i) ∫ √C_i f ∫ √C_j f'` up to `(2π)⁻¹ (8d / csep) ∫ √C_i |f| ∫ √C_j |f'|`. -/
theorem abs_inner_bsMul_restr_restr_sub_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hd : 4 * Disks.coreRad b g ≤ csep) {k : ℝ}
    (hk : 0 < k) {i j : Fin m} (hij : i ≠ j) (f f' : L2) :
    |⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
          restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball f'⟫ -
        freeKernel k (x j - x i) *
          ((∫ y, √(coreAt g b Z x i y) * f y) * ∫ y, √(coreAt g b Z x j y) * f' y)| ≤
      (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) *
        ((∫ y, √(coreAt g b Z x i y) * |f y|) * ∫ y, √(coreAt g b Z x j y) * |f' y|) := by
  rw [inner_bsMul_restr_eq hg hZ hk i j f f', ← integral_abs_sqrt_coreAt_mul i f,
    ← integral_abs_sqrt_coreAt_mul j f']
  have hik : Integrable fun y => √(coreAt g b Z x j y) * f' y *
      srcPot k (fun z => √(coreAt g b Z x i z) * f z) y := by
    have h := integrable_form hg hZ hk
      (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f)
      (restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball f')
    refine h.congr ?_
    filter_upwards [sqrt_mul_restr_ae (g := g) (b := b) (Z := Z) (x := x) j f'] with y hy
    rw [srcPot_congr_ae (sqrt_mul_restr_ae i f) y, hy]
  exact abs_integral_mul_srcPot_sub_const_le hk hd (H.sep i j hij)
    (integrable_sqrt_coreAt_mul hg hZ i f) (integrable_sqrt_coreAt_mul hg hZ j f')
    (fun z hz => sqrt_coreAt_mul_eq_zero i f hz) (fun y hy => sqrt_coreAt_mul_eq_zero j f' hy)
    hik

end Blocks

section Assembly

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

open Matrix

theorem restr_restr_of_disjoint {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : L2) : restr B hB (restr A hA f) = 0 := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restr hB (restr A hA f), coeFn_restr hA f, Lp.coeFn_zero ℝ 2 volume]
    with y h1 h2 h3
  rw [h1, h3]
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, h2, indicator_of_notMem (disjoint_right.1 hAB hy)]
    rfl
  · rw [indicator_of_notMem hy]
    rfl

theorem disjoint_coreSet_ball (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) :
    Disjoint (coreSet g b x I) (ball (x i) (Disks.coreRad b g)) :=
  disjoint_iUnion₂_left.2 fun _ hj => disjoint_ball_core H hd fun h => hi (h ▸ hj)

theorem restr_ball_eq_zero (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {I : Finset (Fin m)} {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) {i : Fin m}
    (hi : i ∉ I) : restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u = 0 := by
  rw [← hu]
  exact restr_restr_of_disjoint _ _ (disjoint_coreSet_ball H hd hi) u

theorem chargeCoord_eq_zero_of_notMem (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hd : 4 * Disks.coreRad b g ≤ csep)
    {I : Finset (Fin m)} {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) {i : Fin m}
    (hi : i ∉ I) : chargeCoord g b Z x u i = 0 := by
  rw [← chargeCoord_restr hg hZ i u, restr_ball_eq_zero H hd hu hi]
  simp [chargeCoord]

/-- `u = Σ_{i ∈ I} u_i` for `u` supported on the core disks of `I`. -/
theorem eq_sum_restr (H : Disks.LocalCores g ν b csep Z m x) (hd : 4 * Disks.coreRad b g ≤ csep)
    (I : Finset (Fin m)) {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) :
    u = ∑ i ∈ I, restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u := by
  conv_lhs => rw [← hu]
  exact restr_biUnion I (fun _ => measurableSet_ball)
    (fun i _ j _ hij => disjoint_ball_core H hd hij) u

theorem norm_sq_eq_sum_restr (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (I : Finset (Fin m)) {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) :
    ‖u‖ ^ 2 = ∑ i ∈ I, ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [eq_sum_restr H hd I hu]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i
    (fun j _ hji => inner_restr_restr_of_disjoint _ _ (disjoint_ball_core H hd (Ne.symm hji)) u u)
    (fun hi' => absurd hi hi'), real_inner_self_eq_norm_sq]

/-- The charge of `u` on the `i`-th core: `∫ √C_i u = √(4πg) a_i`. -/
theorem integral_sqrt_coreAt_mul_eq (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (u : L2) :
    ∫ y, √(coreAt g b Z x i y) * u y = √(4 * π * g) * chargeCoord g b Z x u i := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  have h1 : ⟪sqrtL2 (coreAt g b Z x i), u⟫ = ∫ y, √(coreAt g b Z x i y) * u y := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg
      (integrable_coreAt hg hZ i)] with y hy
    rw [hy]
  rw [← h1, chargeCoord, inner_chargeVec]
  have hs : 0 < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- On one core: `⟪B_{C_i}(p_i) u_i, u_i⟫ - ‖u_i‖² = ⟪B_{C_i}(p_i) v_i, v_i⟫ - ‖v_i‖²`, since
`u_i = a_i ζ_i + v_i` with `B_{C_i}(p_i) ζ_i = ζ_i`. -/
theorem form_restr_eq (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (u : L2) (i : Fin m) :
    ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i)
          (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u),
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u⟫ -
      ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 =
    ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i) (neutralPart g b Z x u i),
        neutralPart g b Z x u i⟫ - ‖neutralPart g b Z x u i‖ ^ 2 := by
  set B := bsMul (coreAt g b Z x i) (poleAt g b Z x i)
  set ζ := poleVec g b Z x i
  set c := chargeCoord g b Z x u i
  set w := restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u
  have hBζ : B ζ = ζ := (poleVec_spec hg hZ H hν i).1
  have hsymm : ∀ f f' : L2, ⟪B f, f'⟫ = ⟪f, B f'⟫ := fun f f' =>
    (isPositive_bsMul_coreAt (b := b) (x := x) hg hZ (poleAt_pos H i) i).isSymmetric f f'
  have hv : neutralPart g b Z x u i = w - c • ζ := rfl
  rw [hv]
  set v := w - c • ζ with hvdef
  have hw : w = c • ζ + v := by rw [hvdef]; abel
  rw [hw, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [map_add, map_smul, hBζ, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  have e1 : ⟪B v, ζ⟫ = ⟪ζ, v⟫ := by rw [hsymm, hBζ]; exact real_inner_comm ζ v
  have e2 : ⟪v, ζ⟫ = ⟪ζ, v⟫ := real_inner_comm ζ v
  rw [e1, e2]
  ring

theorem markMat_apply_self (s : Fin m → ℝ) (x : Fin m → Plane) (k : ℝ) (i : Fin m) :
    markMat s x k i i = s i - Real.log k := by
  simp [markMat, Trace.markMatrix, Trace.yukawaMatrix]

theorem markMat_apply_of_ne (s : Fin m → ℝ) (x : Fin m → Plane) {k : ℝ} (hk : 0 < k)
    {i j : Fin m} (hij : i ≠ j) : markMat s x k i j = besselK0 (k * ‖x i - x j‖) := by
  simp [markMat, Trace.markMatrix, Trace.yukawaMatrix, hij, Real.exp_log hk]

/-- **A diagonal pair** of (point)(i). -/
theorem abs_diag_pair_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) {k : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (u : L2) (i : Fin m) :
    |⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u),
          restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u⟫ -
        ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 -
        (2 * g * (markMat (markAt g b Z x) x k i i * chargeCoord g b Z x u i *
            chargeCoord g b Z x u i) -
          (‖neutralPart g b Z x u i‖ ^ 2 -
            ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i) (neutralPart g b Z x u i),
              neutralPart g b Z x u i⟫))| ≤
      (2 * π)⁻¹ * (8 * Disks.coreRad b g) *
        ((∫ y, √(coreAt g b Z x i y) * |u y|) * ∫ y, √(coreAt g b Z x i y) * |u y|) := by
  have hp := poleAt_pos H i
  have hp1 : poleAt g b Z x i ≤ 1 := H.pole_le_one i
  have hblock := abs_inner_bsMul_restr_sub_le (b := b) (x := x) hg hZ hk hp i u u
  have hform := form_restr_eq hg hZ H hν u i
  have hM : markMat (markAt g b Z x) x k i i = Real.log (poleAt g b Z x i / k) := by
    rw [markMat_apply_self, markAt, Real.log_div hp.ne' hk.ne']
  have h4 : (2 * π)⁻¹ * Real.log (poleAt g b Z x i / k) *
      ((√(4 * π * g) * chargeCoord g b Z x u i) * (√(4 * π * g) * chargeCoord g b Z x u i)) =
      2 * g * (Real.log (poleAt g b Z x i / k) * chargeCoord g b Z x u i *
        chargeCoord g b Z x u i) := by
    have hsq : √(4 * π * g) * √(4 * π * g) = 4 * π * g := Real.mul_self_sqrt (by positivity)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    calc _ = (2 * π)⁻¹ * (√(4 * π * g) * √(4 * π * g)) * Real.log (poleAt g b Z x i / k) *
          (chargeCoord g b Z x u i * chargeCoord g b Z x u i) := by ring
      _ = _ := by rw [hsq]; field_simp; ring
  refine le_trans (le_of_eq (congrArg abs ?_)) (hblock.trans ?_)
  · rw [integral_sqrt_coreAt_mul_eq hg hZ i u, hM]
    linarith
  · have hS0 : 0 ≤ ∫ y, √(coreAt g b Z x i y) * |u y| :=
      integral_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hkp : |k - poleAt g b Z x i| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hd0 := Disks.coreRad_pos b g
    have : |k - poleAt g b Z x i| * (2 * Disks.coreRad b g) ≤ 8 * Disks.coreRad b g := by
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
      (mul_nonneg hS0 hS0)

/-- **An off-diagonal pair** of (point)(i). -/
theorem abs_offdiag_pair_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {k : ℝ} (hk : 0 < k) {i j : Fin m} (hij : i ≠ j)
    (u : L2) :
    |⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u),
          restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball u⟫ -
        2 * g * (markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u i *
          chargeCoord g b Z x u j)| ≤
      (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) *
        ((∫ y, √(coreAt g b Z x i y) * |u y|) * ∫ y, √(coreAt g b Z x j y) * |u y|) := by
  have hblock := abs_inner_bsMul_restr_restr_sub_le hg hZ H hd hk hij u u
  refine le_trans (le_of_eq (congrArg abs ?_)) hblock
  rw [integral_sqrt_coreAt_mul_eq hg hZ i u, integral_sqrt_coreAt_mul_eq hg hZ j u,
    markMat_apply_of_ne _ _ hk hij]
  simp only [freeKernel]
  rw [norm_sub_rev (x j) (x i)]
  have h4 : (2 * π)⁻¹ * besselK0 (k * ‖x i - x j‖) *
      ((√(4 * π * g) * chargeCoord g b Z x u i) * (√(4 * π * g) * chargeCoord g b Z x u j)) =
      2 * g * (besselK0 (k * ‖x i - x j‖) * chargeCoord g b Z x u i *
        chargeCoord g b Z x u j) := by
    have hsq : √(4 * π * g) * √(4 * π * g) = 4 * π * g := Real.mul_self_sqrt (by positivity)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    calc _ = (2 * π)⁻¹ * (√(4 * π * g) * √(4 * π * g)) * besselK0 (k * ‖x i - x j‖) *
          (chargeCoord g b Z x u i * chargeCoord g b Z x u j) := by ring
      _ = _ := by rw [hsq]; field_simp; ring
  linarith

theorem abs_sum_sum_sub_le {ι : Type*} (I : Finset ι) (Y T e : ι → ι → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, |Y i j - T i j| ≤ e i j) :
    |∑ i ∈ I, ∑ j ∈ I, Y i j - ∑ i ∈ I, ∑ j ∈ I, T i j| ≤ ∑ i ∈ I, ∑ j ∈ I, e i j := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => h i hi j hj)

theorem sum_sum_err_eq {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → ℝ) (E₁ E₂ : ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, (E₁ * (if i = j then S i * S j else 0) + E₂ * (S i * S j)) =
      E₁ * ∑ i ∈ I, S i ^ 2 + E₂ * (∑ i ∈ I, S i) ^ 2 := by
  have h1 : ∀ i ∈ I, ∑ j ∈ I, (E₁ * (if i = j then S i * S j else 0) + E₂ * (S i * S j)) =
      E₁ * S i ^ 2 + E₂ * (S i * ∑ j ∈ I, S j) := by
    intro i hi
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq I i (fun j => S i * S j), ite_eq_left hi, sq]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]

/-- `Σ_{i ∈ I} ‖u_i‖² ≤ 8 (|a|² + Σ_{i ∈ I} ‖v_i‖²)` for `ν ≤ 1/4`. -/
theorem sum_norm_sq_restr_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 4) (I : Finset (Fin m)) (u : L2) :
    ∑ i ∈ I, ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 ≤
      8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  have h1 : ∀ i ∈ I, ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 ≤
      8 * chargeCoord g b Z x u i ^ 2 + 2 * ‖neutralPart g b Z x u i‖ ^ 2 := by
    intro i _
    have hw : restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u =
        chargeCoord g b Z x u i • poleVec g b Z x i + neutralPart g b Z x u i := by
      rw [neutralPart]
      abel
    have hζ := norm_sq_poleVec_le hg hZ H hν0 hν i
    rw [hw]
    have htri := norm_add_le (chargeCoord g b Z x u i • poleVec g b Z x i)
      (neutralPart g b Z x u i)
    have hsm : ‖chargeCoord g b Z x u i • poleVec g b Z x i‖ ^ 2 =
        chargeCoord g b Z x u i ^ 2 * ‖poleVec g b Z x i‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ‖chargeCoord g b Z x u i • poleVec g b Z x i + neutralPart g b Z x u i‖ ^ 2 ≤
        2 * ‖chargeCoord g b Z x u i • poleVec g b Z x i‖ ^ 2 +
          2 * ‖neutralPart g b Z x u i‖ ^ 2 := by
      nlinarith [norm_nonneg (chargeCoord g b Z x u i • poleVec g b Z x i +
        neutralPart g b Z x u i), norm_nonneg (chargeCoord g b Z x u i • poleVec g b Z x i),
        norm_nonneg (neutralPart g b Z x u i),
        sq_nonneg (‖chargeCoord g b Z x u i • poleVec g b Z x i‖ - ‖neutralPart g b Z x u i‖)]
    rw [hsm] at h2
    nlinarith [sq_nonneg (chargeCoord g b Z x u i)]
  have h3 : ∑ i ∈ I, chargeCoord g b Z x u i ^ 2 ≤
      chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u := by
    calc ∑ i ∈ I, chargeCoord g b Z x u i ^ 2 ≤ ∑ i, chargeCoord g b Z x u i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun i _ _ => sq_nonneg _)
      _ = _ := by
          rw [dotProduct]
          exact Finset.sum_congr rfl fun i _ => sq _
  have h4 : 0 ≤ neutralSq g b Z x I u := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc ∑ i ∈ I, ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2
      ≤ ∑ i ∈ I, (8 * chargeCoord g b Z x u i ^ 2 + 2 * ‖neutralPart g b Z x u i‖ ^ 2) :=
        Finset.sum_le_sum h1
    _ = 8 * ∑ i ∈ I, chargeCoord g b Z x u i ^ 2 + 2 * neutralSq g b Z x I u := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, neutralSq]
    _ ≤ _ := by linarith

/-- **(point)(i) at real momenta**, with an explicit error: for `ν ≤ 1/4`, `4d ≤ csep`,
`0 < k ≤ 4` and `u` supported on the core disks of `I`,
`|q_k(u) - 2g aᵀ M(k) a + Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫| ≤
256 g d (1 + |I| / csep) (|a|² + Σ_i ‖v_i‖²)`. -/
theorem form_expansion_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 4) (hcsep : 0 < csep) (hd : 4 * Disks.coreRad b g ≤ csep)
    (I : Finset (Fin m)) {k : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) :
    |⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 -
        (2 * g * (chargeCoord g b Z x u ⬝ᵥ
            (markMat (markAt g b Z x) x k *ᵥ chargeCoord g b Z x u)) -
          neutralGap g b Z x I u)| ≤
      256 * g * Disks.coreRad b g * (1 + I.card / csep) *
        (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  classical
  have hν1 : ν < 1 := by linarith
  have hd0 := Disks.coreRad_pos b g
  have ha0 : ∀ i, i ∉ I → chargeCoord g b Z x u i = 0 := fun i hi =>
    chargeCoord_eq_zero_of_notMem hg hZ H hd hu hi
  have hY : ⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 = ∑ i ∈ I, ∑ j ∈ I,
      (⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u),
          restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball u⟫ -
        if i = j then ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2
        else 0) := by
    have h1 : ⟪bsMul Z k u, u⟫ = ∑ i ∈ I, ∑ j ∈ I,
        ⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u),
          restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball u⟫ := by
      conv_lhs => rw [eq_sum_restr H hd I hu]
      rw [map_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    have h2 : ‖u‖ ^ 2 = ∑ i ∈ I, ∑ j ∈ I,
        (if i = j then ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2
        else 0) := by
      rw [norm_sq_eq_sum_restr H hd I hu]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq I i, ite_eq_left hi]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
  have hT : 2 * g * (chargeCoord g b Z x u ⬝ᵥ
        (markMat (markAt g b Z x) x k *ᵥ chargeCoord g b Z x u)) - neutralGap g b Z x I u =
      ∑ i ∈ I, ∑ j ∈ I,
        (2 * g * (markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u i *
            chargeCoord g b Z x u j) -
          if i = j then (‖neutralPart g b Z x u i‖ ^ 2 -
            ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i) (neutralPart g b Z x u i),
              neutralPart g b Z x u i⟫) else 0) := by
    have hquad : chargeCoord g b Z x u ⬝ᵥ
        (markMat (markAt g b Z x) x k *ᵥ chargeCoord g b Z x u) =
        ∑ i ∈ I, ∑ j ∈ I, markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u i *
          chargeCoord g b Z x u j := by
      simp only [dotProduct, mulVec]
      have h1 : ∑ i, chargeCoord g b Z x u i *
          ∑ j, markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u j =
          ∑ i ∈ I, chargeCoord g b Z x u i *
            ∑ j, markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u j :=
        (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
          rw [ha0 i hi, zero_mul]).symm
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∑ j, markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u j =
          ∑ j ∈ I, markMat (markAt g b Z x) x k i j * chargeCoord g b Z x u j :=
        (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => by
          rw [ha0 j hj, mul_zero]).symm
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hgap : neutralGap g b Z x I u = ∑ i ∈ I, ∑ j ∈ I,
        (if i = j then (‖neutralPart g b Z x u i‖ ^ 2 -
          ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i) (neutralPart g b Z x u i),
            neutralPart g b Z x u i⟫) else 0) := by
      rw [neutralGap]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq I i, ite_eq_left hi]
    rw [hquad, hgap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hY, hT]
  refine (abs_sum_sum_sub_le I _ _ (fun i j =>
    (2 * π)⁻¹ * (8 * Disks.coreRad b g) *
        (if i = j then (∫ y, √(coreAt g b Z x i y) * |u y|) *
          ∫ y, √(coreAt g b Z x j y) * |u y| else 0) +
      (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) *
        ((∫ y, √(coreAt g b Z x i y) * |u y|) * ∫ y, √(coreAt g b Z x j y) * |u y|))
    fun i _ j _ => ?_).trans ?_
  · have hS0 : ∀ l : Fin m, 0 ≤ ∫ y, √(coreAt g b Z x l y) * |u y| := fun l =>
      integral_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hE₂ : 0 ≤ (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) := by positivity
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      refine (abs_diag_pair_le hg hZ H hν1 hk hk4 u i).trans ?_
      have := mul_nonneg hE₂ (mul_nonneg (hS0 i) (hS0 i))
      linarith
    · simp only [hij, ite_false, sub_zero, mul_zero, zero_add]
      exact abs_offdiag_pair_le hg hZ H hd hk hij u
  · rw [sum_sum_err_eq]
    have hS2 : ∀ i, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2 ≤
        8 * π * g * ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 := by
      intro i
      have h1 := integral_sqrt_coreAt_mul_abs_le (b := b) (x := x) hg hZ i u
      have h0 : 0 ≤ ∫ y, √(coreAt g b Z x i y) * |u y| :=
        integral_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      have hm := mass_coreAt_le H hg hν1.le i
      have hmpos := mass_coreAt_pos hg H hν1 i
      calc (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2
          ≤ (√(mass (coreAt g b Z x i)) *
              ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖) ^ 2 :=
            pow_le_pow_left₀ h0 h1 2
        _ = mass (coreAt g b Z x i) *
              ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hmpos.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    have hSS : ∑ i ∈ I, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2 ≤
        8 * π * g * (8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u +
          neutralSq g b Z x I u)) := by
      calc ∑ i ∈ I, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2
          ≤ ∑ i ∈ I, 8 * π * g *
              ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hS2 i
        _ = 8 * π * g * ∑ i ∈ I,
              ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_sq_restr_le hg hZ H hν0 hν I u)
            (by positivity)
    have hCS := sq_sum_le_card_mul_sum_sq (s := I)
      (f := fun i => ∫ y, √(coreAt g b Z x i y) * |u y|)
    have hE₁ : 0 ≤ (2 * π)⁻¹ * (8 * Disks.coreRad b g) := by positivity
    have hE₂ : 0 ≤ (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) := by positivity
    have hsum0 : 0 ≤ ∑ i ∈ I, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    calc (2 * π)⁻¹ * (8 * Disks.coreRad b g) *
            ∑ i ∈ I, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2 +
          (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) *
            (∑ i ∈ I, ∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2
        ≤ ((2 * π)⁻¹ * (8 * Disks.coreRad b g) +
            (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) * I.card) *
            ∑ i ∈ I, (∫ y, √(coreAt g b Z x i y) * |u y|) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hCS hE₂
          nlinarith
      _ ≤ ((2 * π)⁻¹ * (8 * Disks.coreRad b g) +
            (2 * π)⁻¹ * (8 * Disks.coreRad b g / csep) * I.card) *
            (8 * π * g * (8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u +
              neutralSq g b Z x I u))) :=
          mul_le_mul_of_nonneg_left hSS (by positivity)
      _ = _ := by
          have hπ : π ≠ 0 := Real.pi_ne_zero
          field_simp
          ring

/-- `‖u‖² ≤ 8 (|a|² + Σ_{i ∈ I} ‖v_i‖²)` for `u` supported on the core disks of `I`. -/
theorem norm_sq_le_coords_of (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 4) (hd : 4 * Disks.coreRad b g ≤ csep) (I : Finset (Fin m))
    {u : L2} (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u) :
    ‖u‖ ^ 2 ≤ 8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  rw [norm_sq_eq_sum_restr H hd I hu]
  exact sum_norm_sq_restr_le hg hZ H hν0 hν I u

end Assembly

end Point

end LTSmallExp.Local
