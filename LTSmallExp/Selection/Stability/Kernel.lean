import LTSmallExp.Basic.Defs
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Variation.Chord
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Spectral.CompactMinMax

/-!
# Quadratic forms of the free kernel

For a source `φ` the `G_k` energy is `Q_k(φ) = ∬ φ(x) G_k(x - y) φ(y)`. If `φ = √X u` with
`u ∈ L²`, then `Q_k(φ) = ⟨u, B_X(k) u⟩` (`gform_eq_inner`); hence `Q_k` is monotone under
`|φ| ≤ ψ` and its square root is subadditive on `√X L²`.

The neutrality estimate (`gform_le_of_neutral`): if `χ = √X w` has mean zero and lives in a disk
of radius `ρ`, then `Q_k(χ) ≤ P(1)⁻¹ Q_{1/(2ρ)}(|χ|)` for every `k > 0`. Indeed, subtracting the
constant `c₀ = (2π)⁻¹ K₀(2kρ)` from the kernel does not change `Q_k(χ)`, and for `0 < |z| ≤ 2ρ`
we have `|K₀(k|z|) - K₀(2kρ)| ≤ log(2ρ/|z|) ≤ P(1)⁻¹ K₀(|z|/(2ρ))`: the first inequality since
`|K₀'(z)| = P(z)/z ≤ 1/z`, the second since `K₀(a) ≥ P(1) log(1/a)` for `0 < a ≤ 1`, which
follows from `(K₀ ∘ exp)' = -P ∘ exp ≥ -P(1)` on `(-∞, 0]`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Selection.Stability

open LTFixedRank (bsMul bsKernel freeKernel besselK0 besselP L2)

variable {γ : ℝ}

/-! ### Pointwise bounds for the kernel -/

theorem besselK0_zero : besselK0 0 = 0 := by
  simp [besselK0, Measure.real, Real.volume_Ioi]

theorem besselK0_nonneg' (z : ℝ) : 0 ≤ besselK0 z :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le

theorem freeKernel_zero (k : ℝ) : freeKernel k 0 = 0 := by
  simp [freeKernel, besselK0_zero]

theorem freeKernel_nonneg' (k : ℝ) (z : Plane) : 0 ≤ freeKernel k z :=
  mul_nonneg (by positivity) (besselK0_nonneg' _)

/-- `0 ≤ G_k(z) - G_{k'}(z) ≤ (2π)⁻¹ log(k'/k)` for `0 < k ≤ k'`. -/
theorem freeKernel_sub_le {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (z : Plane) :
    0 ≤ freeKernel k z - freeKernel k' z ∧
      freeKernel k z - freeKernel k' z ≤ (2 * Real.pi)⁻¹ * Real.log (k' / k) := by
  have hlog0 : 0 ≤ Real.log (k' / k) := Real.log_nonneg ((one_le_div hk).2 hkk)
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [freeKernel_zero, sub_self, le_refl, true_and]
    exact mul_nonneg (by positivity) hlog0
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hk' : 0 < k' := hk.trans_le hkk
  have h1 : 0 < k * ‖z‖ := mul_pos hk hz'
  have h2 : 0 < k' * ‖z‖ := mul_pos hk' hz'
  have hmono : besselK0 (k' * ‖z‖) ≤ besselK0 (k * ‖z‖) :=
    LTFixedRank.besselK0_antitoneOn (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2)
      (mul_le_mul_of_nonneg_right hkk hz'.le)
  have hlip := LTFixedRank.abs_besselK0_sub_le h1 h2
  have hlog : Real.log (k * ‖z‖) - Real.log (k' * ‖z‖) = -Real.log (k' / k) := by
    rw [Real.log_mul hk.ne' hz'.ne', Real.log_mul hk'.ne' hz'.ne', Real.log_div hk'.ne' hk.ne']
    ring
  rw [hlog, abs_neg, abs_of_nonneg hlog0] at hlip
  simp only [freeKernel]
  rw [← mul_sub]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.2 hmono),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) (by positivity)⟩

/-- `P(1) log(1/a) ≤ K₀(a)` for `0 < a ≤ 1`. -/
theorem besselP_one_mul_log_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    besselP 1 * Real.log (1 / a) ≤ besselK0 a := by
  set φ : ℝ → ℝ := fun x => besselK0 (Real.exp x) + besselP 1 * x with hφ
  have hd : ∀ x, HasDerivAt φ (-besselP (Real.exp x) + besselP 1) x := fun x => by
    have h := (LTFixedRank.hasDerivAt_besselK0_exp x).add ((hasDerivAt_id x).const_mul (besselP 1))
    rw [mul_one] at h
    exact h
  have hanti : AntitoneOn φ (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hd x).deriv]
    have hx' : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx.le
    have := LTFixedRank.besselP_antitoneOn (Set.mem_Ioi.2 (Real.exp_pos x))
      (Set.mem_Ioi.2 one_pos) hx'
    linarith
  have hla : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
  have h := hanti (Set.mem_Iic.2 hla) (Set.mem_Iic.2 le_rfl) hla
  simp only [hφ, Real.exp_log ha, Real.exp_zero, mul_zero, add_zero] at h
  have h1 : 0 ≤ besselK0 1 := besselK0_nonneg' 1
  rw [one_div, Real.log_inv]
  linarith

/-- For `0 < |z| ≤ 2ρ`: `|G_k(z) - (2π)⁻¹ K₀(2kρ)| ≤ P(1)⁻¹ G_{1/(2ρ)}(z)`. -/
theorem abs_freeKernel_sub_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) {z : Plane} (hz : z ≠ 0)
    (hzρ : ‖z‖ ≤ 2 * ρ) :
    |freeKernel k z - (2 * Real.pi)⁻¹ * besselK0 (k * (2 * ρ))| ≤
      (besselP 1)⁻¹ * freeKernel (1 / (2 * ρ)) z := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : 0 < k * ‖z‖ := mul_pos hk hz'
  have h2 : 0 < k * (2 * ρ) := by positivity
  have hlip := LTFixedRank.abs_besselK0_sub_le h1 h2
  set a := 1 / (2 * ρ) * ‖z‖ with ha_def
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha_def, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hzρ
  have hlog : Real.log (k * ‖z‖) - Real.log (k * (2 * ρ)) = Real.log a := by
    rw [ha_def, Real.log_mul hk.ne' hz'.ne', Real.log_mul hk.ne' (by positivity),
      Real.log_mul (by positivity) hz'.ne', one_div, Real.log_inv]
    ring
  have hla : |Real.log a| = Real.log (1 / a) := by
    rw [abs_of_nonpos (Real.log_nonpos ha.le ha1), one_div, Real.log_inv]
  rw [hlog, hla] at hlip
  have hP1 : 0 < besselP 1 := LTFixedRank.besselP_pos one_pos
  have hP := besselP_one_mul_log_le ha ha1
  have hK : |besselK0 (k * ‖z‖) - besselK0 (k * (2 * ρ))| ≤ (besselP 1)⁻¹ * besselK0 a := by
    refine hlip.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hP1]
    linarith
  simp only [freeKernel]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |besselK0 (k * ‖z‖) - besselK0 (k * (2 * ρ))|
      ≤ (2 * Real.pi)⁻¹ * ((besselP 1)⁻¹ * besselK0 a) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (besselP 1)⁻¹ * ((2 * Real.pi)⁻¹ * besselK0 a) := by ring

/-- The diagonal of the plane is a null set. -/
theorem ae_ne_diag : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), z.1 ≠ z.2 := by
  have hm : MeasurableSet {z : Plane × Plane | z.1 = z.2} := measurableSet_diagonal
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.prod_apply hm]
  have e : ∀ x : Plane, Prod.mk x ⁻¹' {z : Plane × Plane | z.1 = z.2} = {x} := by
    intro x; ext y; simp [eq_comm]
  simp only [e, measure_singleton, lintegral_zero]

/-! ### The energy form -/

/-- The `G_k` energy `Q_k(φ) = ∬ φ(x) G_k(x - y) φ(y)` of a source `φ`. -/
def gform (k : ℝ) (φ : Plane → ℝ) : ℝ :=
  ∫ z : Plane × Plane, φ z.1 * (freeKernel k (z.1 - z.2) * φ z.2) ∂(volume.prod volume)

theorem ae_prod_of_src {X φ : Plane → ℝ} {u : L2}
    (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) (k : ℝ) :
    (fun z : Plane × Plane => φ z.1 * (freeKernel k (z.1 - z.2) * φ z.2)) =ᵐ[volume.prod volume]
      fun z => u z.1 * (bsKernel X k z.1 z.2 * u z.2) := by
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
      φ z.1 = Real.sqrt (X z.1) * u z.1 := Measure.quasiMeasurePreserving_fst.ae hφ
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
      φ z.2 = Real.sqrt (X z.2) * u z.2 := Measure.quasiMeasurePreserving_snd.ae hφ
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  simp only [bsKernel]
  ring

theorem integrable_gform (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u : L2} {φ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) :
    Integrable (fun z : Plane × Plane => φ z.1 * (freeKernel k (z.1 - z.2) * φ z.2))
      (volume.prod volume) :=
  (LTFixedRank.integrable_kernel_prod
    (LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk) u u).congr
    (ae_prod_of_src hφ k).symm

/-- `Q_k(√X u) = ⟨u, B_X(k) u⟩`. -/
theorem gform_eq_inner (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u : L2} {φ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) :
    gform k φ = ⟪u, bsMul X k u⟫_ℝ := by
  rw [LTFixedRank.DropLemma.inner_bsMul
    (LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk), gform]
  exact integral_congr_ae (ae_prod_of_src hφ k)

theorem gform_nonneg (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u : L2} {φ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) :
    0 ≤ gform k φ := by
  rw [gform_eq_inner hγ hX hk hφ]
  exact (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp hk).inner_nonneg_right u

theorem gform_le_norm (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u : L2} {φ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) :
    gform k φ ≤ ‖bsMul X k‖ * ‖u‖ ^ 2 := by
  rw [gform_eq_inner hγ hX hk hφ]
  calc ⟪u, bsMul X k u⟫_ℝ ≤ ‖u‖ * ‖bsMul X k u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖bsMul X k‖ * ‖u‖) := by gcongr; exact (bsMul X k).le_opNorm u
    _ = ‖bsMul X k‖ * ‖u‖ ^ 2 := by ring

/-- Minkowski's inequality for a positive operator. -/
theorem inner_add_le_sq {T : L2 →L[ℝ] L2} (hT : T.IsPositive) (u v : L2) :
    ⟪u + v, T (u + v)⟫_ℝ ≤ (Real.sqrt ⟪u, T u⟫_ℝ + Real.sqrt ⟪v, T v⟫_ℝ) ^ 2 := by
  have hu : 0 ≤ ⟪u, T u⟫_ℝ := hT.inner_nonneg_right u
  have hv : 0 ≤ ⟪v, T v⟫_ℝ := hT.inner_nonneg_right v
  have hsym : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by
    rw [← hT.inner_left_eq_inner_right, real_inner_comm]
  have hcs : ⟪u, T v⟫_ℝ ≤ Real.sqrt ⟪u, T u⟫_ℝ * Real.sqrt ⟪v, T v⟫_ℝ := by
    have h := LTFixedRank.inner_sq_le_of_isPositive hT u v
    rw [hT.inner_left_eq_inner_right, hT.inner_left_eq_inner_right,
      hT.inner_left_eq_inner_right] at h
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le h
  have e : ⟪u + v, T (u + v)⟫_ℝ = ⟪u, T u⟫_ℝ + 2 * ⟪u, T v⟫_ℝ + ⟪v, T v⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  rw [e, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  nlinarith

/-- The square root of `Q_k` is subadditive on `√X L²`. -/
theorem gform_add_le (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u v : L2} {φ ψ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x)
    (hψ : ψ =ᵐ[volume] fun x => Real.sqrt (X x) * v x) :
    gform k (φ + ψ) ≤ (Real.sqrt (gform k φ) + Real.sqrt (gform k ψ)) ^ 2 := by
  have hφψ : φ + ψ =ᵐ[volume] fun x => Real.sqrt (X x) * (u + v : L2) x := by
    filter_upwards [hφ, hψ, Lp.coeFn_add u v] with x h1 h2 h3
    rw [Pi.add_apply, h1, h2, h3, Pi.add_apply]
    ring
  rw [gform_eq_inner hγ hX hk hφψ, gform_eq_inner hγ hX hk hφ, gform_eq_inner hγ hX hk hψ]
  exact inner_add_le_sq (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg
    hX.memLp hk) u v

/-- `Q_k` is monotone: `Q_k(φ) ≤ Q_k(ψ)` if `|φ| ≤ ψ`. -/
theorem gform_mono (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ} (hk : 0 < k)
    {u v : L2} {φ ψ : Plane → ℝ} (hφ : φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x)
    (hψ : ψ =ᵐ[volume] fun x => Real.sqrt (X x) * v x) (hle : ∀ᵐ x ∂volume, |φ x| ≤ ψ x) :
    gform k φ ≤ gform k ψ := by
  refine integral_mono_ae (integrable_gform hγ hX hk hφ) (integrable_gform hγ hX hk hψ) ?_
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), |φ z.1| ≤ ψ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hle
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)), |φ z.2| ≤ ψ z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hle
  filter_upwards [h1, h2] with z hz1 hz2
  have hG := freeKernel_nonneg' k (z.1 - z.2)
  calc φ z.1 * (freeKernel k (z.1 - z.2) * φ z.2)
      ≤ |φ z.1 * (freeKernel k (z.1 - z.2) * φ z.2)| := le_abs_self _
    _ = |φ z.1| * (freeKernel k (z.1 - z.2) * |φ z.2|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hG]
    _ ≤ ψ z.1 * (freeKernel k (z.1 - z.2) * ψ z.2) :=
        mul_le_mul hz1 (mul_le_mul_of_nonneg_left hz2 hG) (mul_nonneg hG (abs_nonneg _))
          ((abs_nonneg _).trans hz1)

/-! ### Sources in `√X L²` -/

/-- If `|φ| ≤ c √X |w|` with `w ∈ L²`, then `φ = √X u` for some `u ∈ L²` with `‖u‖ ≤ c ‖w‖`. -/
theorem exists_src {X φ : Plane → ℝ} (hX : Measurable X) (hφ : AEStronglyMeasurable φ volume)
    (w : L2) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ᵐ x ∂volume, |φ x| ≤ c * (Real.sqrt (X x) * |w x|)) :
    ∃ u : L2, (φ =ᵐ[volume] fun x => Real.sqrt (X x) * u x) ∧ ‖u‖ ≤ c * ‖w‖ := by
  set v : Plane → ℝ := fun x => φ x * (Real.sqrt (X x))⁻¹ with hv_def
  have hvm : AEStronglyMeasurable v volume :=
    hφ.mul hX.sqrt.inv.aestronglyMeasurable
  have hvle : ∀ᵐ x ∂volume, ‖v x‖ ≤ ‖c • (w : Plane → ℝ) x‖ := by
    filter_upwards [hle] with x hx
    have hrhs : ‖c • (w : Plane → ℝ) x‖ = c * |w x| := by
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    rw [hrhs, Real.norm_eq_abs]
    show |φ x * (Real.sqrt (X x))⁻¹| ≤ c * |w x|
    rcases (Real.sqrt_nonneg (X x)).eq_or_lt with h0 | hpos
    · simp only [← h0, inv_zero, mul_zero, abs_zero]
      positivity
    · rw [← div_eq_mul_inv, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |φ x| ≤ c * (Real.sqrt (X x) * |w x|) := hx
        _ = c * |w x| * Real.sqrt (X x) := by ring
  have hw : MemLp (c • (w : Plane → ℝ)) 2 volume := (Lp.memLp w).const_smul c
  have hvL : MemLp v 2 volume := hw.mono hvm hvle
  refine ⟨hvL.toLp v, ?_, ?_⟩
  · filter_upwards [hvL.coeFn_toLp, hle] with x hx hlex
    rw [hx]
    rcases (Real.sqrt_nonneg (X x)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, mul_zero] at hlex
      rw [← h0, zero_mul]
      exact abs_nonpos_iff.1 hlex
    · rw [hv_def]
      field_simp
  · rw [Lp.norm_toLp]
    calc (eLpNorm v 2 volume).toReal ≤ (eLpNorm (c • (w : Plane → ℝ)) 2 volume).toReal :=
          ENNReal.toReal_mono hw.eLpNorm_ne_top (eLpNorm_mono_ae hvm hvle)
      _ = c * ‖w‖ := by
          rw [eLpNorm_const_smul, ENNReal.toReal_mul, Lp.norm_def, Real.eNorm_eq_ofReal hc,
            ENNReal.toReal_ofReal hc]

end LTSmallExp.Selection.Stability
