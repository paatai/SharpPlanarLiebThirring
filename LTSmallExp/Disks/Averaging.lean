import LTSmallExp.Disks.Defs
import LTSmallExp.Variation.Far

/-!
# Averaging over small disks (paper, lines 323–332)

For `ρ > 0` let `w_ρ(x, z) = |B(x,ρ) ∩ B(z,ρ)| / |B(0,ρ)|` be the relative overlap of two disks
of radius `ρ` (`overlap`). Then `0 ≤ w_ρ ≤ 1` and `1 - w_ρ(x, z) ≤ |x - z|/ρ`.

* **Averaging lemma** (`norm_bsMul_le_sup_add`): for a potential `X` and `k > 0`,

    ‖B_X(k)‖ ≤ sup_y ‖B_{X 1_{B(y,ρ)}}(k)‖ + sup_x ∫ G_k(x - z) (1 - w_ρ(x, z)) X(z) dz.

  Since `w_ρ(x, z) = |B(0,ρ)|⁻¹ ∫ 1_{B(y,ρ)}(x) 1_{B(y,ρ)}(z) dy`, the quadratic form of the part
  of the kernel `√X(x) G_k(x - z) √X(z)` weighted by `w_ρ` is the average over the centers `y` of
  the quadratic forms of `B_{X 1_{B(y,ρ)}}(k)` on the inputs `φ 1_{B(y,ρ)}`, whose squared norms
  average to `‖φ‖²`. The remainder is bounded by Schur's test with the weight `√X`:
  `|φ(x)| √X(x) √X(z) |φ(z)| ≤ (φ(x)² X(z) + φ(z)² X(x))/2`.
* **Disks of two radii** (`lintegral_mul_le_of_ball`, `integral_ball_le_of_cover`): if every disk
  of radius `s` carries mass at most `M`, then `|B(0,s)| ∫ f h ≤ M ∫ F` whenever `f(z) ≤ F(y)` for
  `|y - z| < s`; in particular `∫_{B(x,R)} h ≤ (R/s + 1)² M`.
* **The remainder at momentum one** (`integral_freeKernel_one_sub_overlap_le`): if every unit
  disk carries `X`-mass at most `M`, then for `0 < ρ ≤ 1/2`

    ∫ G₁(x - z) (1 - w_ρ(x, z)) X(z) dz ≤ C M (1 + log(1/ρ)),

  since `G₁(t) min(1, t/ρ) ≤ C (1 + log(1/ρ)) e^{-t/4}`.

Plan: `docs/blueprint/disks.md`, Section 3.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul bsKernel freeKernel)

/-- The relative overlap `|B(x,ρ) ∩ B(z,ρ)| / |B(0,ρ)|` of two disks of radius `ρ`. -/
def overlap (ρ : ℝ) (x z : Plane) : ℝ :=
  (volume (Metric.ball x ρ ∩ Metric.ball z ρ)).toReal / (volume (Metric.ball (0 : Plane) ρ)).toReal

/-! ### Areas of disks and the overlap -/

theorem volume_ball_eq (x : Plane) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi :=
  EuclideanSpace.volume_ball_fin_two x r

theorem volume_ball_eq_zero (x : Plane) (r : ℝ) :
    volume (ball x r) = volume (ball (0 : Plane) r) := by
  rw [volume_ball_eq, volume_ball_eq]

theorem toReal_volume_ball (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball x r)).toReal = r ^ 2 * Real.pi := by
  rw [volume_ball_eq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]

theorem overlap_nonneg (ρ : ℝ) (x z : Plane) : 0 ≤ overlap ρ x z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem overlap_comm (ρ : ℝ) (x z : Plane) : overlap ρ x z = overlap ρ z x := by
  rw [overlap, overlap, Set.inter_comm]

theorem overlap_le_one {ρ : ℝ} (hρ : 0 < ρ) (x z : Plane) : overlap ρ x z ≤ 1 := by
  have hpos : 0 < (volume (ball (0 : Plane) ρ)).toReal := by
    rw [toReal_volume_ball 0 hρ.le]; positivity
  rw [overlap, div_le_one hpos]
  refine ENNReal.toReal_mono measure_ball_lt_top.ne ?_
  calc volume (ball x ρ ∩ ball z ρ) ≤ volume (ball x ρ) := measure_mono Set.inter_subset_left
    _ = volume (ball (0 : Plane) ρ) := volume_ball_eq_zero x ρ

theorem one_sub_overlap_le {ρ : ℝ} (hρ : 0 < ρ) (x z : Plane) :
    1 - overlap ρ x z ≤ dist x z / ρ := by
  set t := dist x z with ht
  rcases le_or_gt ρ t with h | h
  · have h1 := overlap_nonneg ρ x z
    have h2 : 1 ≤ t / ρ := (one_le_div hρ).2 h
    linarith
  · set m : Plane := x + (1 / 2 : ℝ) • (z - x)
    have hmx : dist m x = t / 2 := by
      rw [dist_eq_norm, show m - x = (1 / 2 : ℝ) • (z - x) by simp [m], norm_smul,
        ← dist_eq_norm, dist_comm]
      simp [ht]; ring
    have hmz : dist m z = t / 2 := by
      rw [dist_eq_norm, show m - z = (1 / 2 : ℝ) • (x - z) by simp only [m]; module, norm_smul,
        ← dist_eq_norm]
      simp [ht]; ring
    have hsub : ball m (ρ - t / 2) ⊆ ball x ρ ∩ ball z ρ := by
      intro y hy
      rw [mem_ball] at hy
      refine ⟨?_, ?_⟩
      · rw [mem_ball]; linarith [dist_triangle y m x]
      · rw [mem_ball]; linarith [dist_triangle y m z]
    have hle : (volume (ball m (ρ - t / 2))).toReal ≤ (volume (ball x ρ ∩ ball z ρ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_left measure_ball_lt_top.ne)
        (measure_mono hsub)
    have ht0 : 0 ≤ t := dist_nonneg
    rw [toReal_volume_ball m (by linarith)] at hle
    have hw : (ρ - t / 2) ^ 2 / ρ ^ 2 ≤ overlap ρ x z := by
      rw [overlap, toReal_volume_ball 0 hρ.le, le_div_iff₀ (by positivity)]
      calc (ρ - t / 2) ^ 2 / ρ ^ 2 * (ρ ^ 2 * Real.pi) = (ρ - t / 2) ^ 2 * Real.pi := by
            field_simp
        _ ≤ _ := hle
    have hfin : 1 - (ρ - t / 2) ^ 2 / ρ ^ 2 ≤ t / ρ := by
      have e : 1 - (ρ - t / 2) ^ 2 / ρ ^ 2 = t / ρ - (t / ρ) ^ 2 / 4 := by field_simp; ring
      rw [e]; nlinarith [sq_nonneg (t / ρ)]
    linarith

/-! ### The overlap as an average over centers -/

theorem indicator_ball_comm (ρ : ℝ) (x y : Plane) :
    (ball x ρ).indicator (1 : Plane → ℝ≥0∞) y = (ball y ρ).indicator 1 x := by
  by_cases h : y ∈ ball x ρ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_ball_comm.1 h), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (mem_ball_comm.1 h'))]

theorem measurable_indicator_ball (ρ : ℝ) :
    Measurable fun q : Plane × Plane => (ball q.1 ρ).indicator (1 : Plane → ℝ≥0∞) q.2 := by
  have hs : MeasurableSet {q : Plane × Plane | dist q.2 q.1 < ρ} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_one.indicator hs :
    Measurable ({q : Plane × Plane | dist q.2 q.1 < ρ}.indicator (1 : Plane × Plane → ℝ≥0∞)))

/-- `|B(x,ρ) ∩ B(z,ρ)| = ∫ 1_{B(y,ρ)}(x) 1_{B(y,ρ)}(z) dy`. -/
theorem volume_inter_ball_eq_lintegral (ρ : ℝ) (x z : Plane) :
    volume (ball x ρ ∩ ball z ρ) =
      ∫⁻ y, (ball y ρ).indicator 1 x * (ball y ρ).indicator 1 z := by
  rw [← lintegral_indicator_one (measurableSet_ball.inter measurableSet_ball)]
  refine lintegral_congr fun y => ?_
  rw [Set.inter_indicator_one, Pi.mul_apply, indicator_ball_comm ρ x y, indicator_ball_comm ρ z y]

theorem measurable_volume_inter_ball (ρ : ℝ) :
    Measurable fun p : Plane × Plane => volume (ball p.1 ρ ∩ ball p.2 ρ) := by
  have h := measurable_indicator_ball ρ
  have g1 : Measurable fun q : (Plane × Plane) × Plane => (q.2, q.1.1) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have g2 : Measurable fun q : (Plane × Plane) × Plane => (q.2, q.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have h1 : Measurable fun q : (Plane × Plane) × Plane =>
      (ball q.2 ρ).indicator (1 : Plane → ℝ≥0∞) q.1.1 := by
    have := h.comp g1
    exact this
  have h2 : Measurable fun q : (Plane × Plane) × Plane =>
      (ball q.2 ρ).indicator (1 : Plane → ℝ≥0∞) q.1.2 := by
    have := h.comp g2
    exact this
  have hF := (h1.mul h2).lintegral_prod_right' (ν := (volume : Measure Plane))
  have e : (fun p : Plane × Plane => volume (ball p.1 ρ ∩ ball p.2 ρ)) =
      fun p => ∫⁻ y, (ball (p, y).2 ρ).indicator 1 (p, y).1.1 *
        (ball (p, y).2 ρ).indicator 1 (p, y).1.2 := by
    funext p
    exact volume_inter_ball_eq_lintegral ρ p.1 p.2
  rw [e]
  exact hF

theorem measurable_overlap (ρ : ℝ) : Measurable fun p : Plane × Plane => overlap ρ p.1 p.2 := by
  unfold overlap
  exact (measurable_volume_inter_ball ρ).ennreal_toReal.div_const _

theorem measurable_overlap_left (ρ : ℝ) (x : Plane) : Measurable fun z => overlap ρ x z := by
  have := (measurable_overlap ρ).comp (measurable_prodMk_left (x := x) (β := Plane))
  exact this

/-- `w_ρ(x, z) = |B(0,ρ)|⁻¹ |B(x,ρ) ∩ B(z,ρ)|`. -/
theorem ofReal_overlap {ρ : ℝ} (hρ : 0 < ρ) (x z : Plane) :
    ENNReal.ofReal (overlap ρ x z) =
      (volume (ball (0 : Plane) ρ))⁻¹ * volume (ball x ρ ∩ ball z ρ) := by
  have hpos : 0 < (volume (ball (0 : Plane) ρ)).toReal := by
    rw [toReal_volume_ball 0 hρ.le]; positivity
  rw [overlap, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left measure_ball_lt_top.ne),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.div_eq_inv_mul]

/-! ### Disks of two radii -/

/-- **Disks of two radii.** If every disk of radius `s` carries `h`-mass at most `M`, then
`|B(0,s)| ∫ f h ≤ M ∫ F` whenever `f(z) ≤ F(y)` for `|y - z| < s`. -/
theorem lintegral_mul_le_of_ball {h f F : Plane → ℝ≥0∞} (hh : AEMeasurable h) (hf : Measurable f)
    (hF : Measurable F) {s : ℝ} {M : ℝ≥0∞} (hM : ∀ y, ∫⁻ z in ball y s, h z ≤ M)
    (hfF : ∀ y z, dist y z < s → f z ≤ F y) :
    volume (ball (0 : Plane) s) * ∫⁻ z, f z * h z ≤ M * ∫⁻ y, F y := by
  have hind := measurable_indicator_ball s
  have hind1 : ∀ z : Plane, Measurable ((ball z s).indicator (1 : Plane → ℝ≥0∞)) := fun z =>
    measurable_one.indicator measurableSet_ball
  calc volume (ball (0 : Plane) s) * ∫⁻ z, f z * h z
      = ∫⁻ z, (∫⁻ y, (ball z s).indicator 1 y * f z) * h z := by
        rw [← lintegral_const_mul'' (f := fun z => f z * h z) _ (hf.aemeasurable.mul hh)]
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const _ (hind1 z), lintegral_indicator_one measurableSet_ball,
          volume_ball_eq_zero z s, mul_assoc]
    _ ≤ ∫⁻ z, (∫⁻ y, (ball z s).indicator 1 y * F y) * h z := by
        refine lintegral_mono fun z => mul_le_mul_left (lintegral_mono fun y => ?_) _
        by_cases hy : y ∈ ball z s
        · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, one_mul]
          exact hfF y z (mem_ball.1 hy)
        · rw [Set.indicator_of_notMem hy, zero_mul, zero_mul]
    _ = ∫⁻ z, ∫⁻ y, (ball z s).indicator 1 y * F y * h z := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const (f := fun y => (ball z s).indicator 1 y * F y) _
          ((hind1 z).mul hF)]
    _ = ∫⁻ y, ∫⁻ z, (ball z s).indicator 1 y * F y * h z := by
        refine lintegral_lintegral_swap ?_
        exact ((hind.aemeasurable.mul (hF.comp measurable_snd).aemeasurable)).mul hh.comp_fst
    _ = ∫⁻ y, F y * ∫⁻ z in ball y s, h z := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul'' _
          (hh.indicator measurableSet_ball)]
        refine lintegral_congr fun z => ?_
        rw [indicator_ball_comm s z y]
        by_cases hz : z ∈ ball y s
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul, zero_mul,
            mul_zero]
    _ ≤ ∫⁻ y, F y * M := lintegral_mono fun y => mul_le_mul_right (hM y) _
    _ = M * ∫⁻ y, F y := by rw [lintegral_mul_const _ hF, mul_comm]

/-- Covering by disks of a smaller radius, in `ℝ≥0∞`: `∫_{B(x,R)} h ≤ (R/s + 1)² M`. -/
theorem lintegral_ball_le_of_cover {h : Plane → ℝ≥0∞} (hh : AEMeasurable h) {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) {M : ℝ≥0∞} (hM : ∀ y, ∫⁻ z in ball y s, h z ≤ M) (x : Plane) :
    ∫⁻ z in ball x R, h z ≤ ENNReal.ofReal ((R / s + 1) ^ 2) * M := by
  have key := lintegral_mul_le_of_ball hh (measurable_one.indicator measurableSet_ball)
    (measurable_one.indicator measurableSet_ball) hM (f := (ball x R).indicator 1)
    (F := (ball x (R + s)).indicator 1) fun y z hyz => by
      by_cases hz : z ∈ ball x R
      · have hy : y ∈ ball x (R + s) := by
          rw [mem_ball] at hz ⊢
          linarith [dist_triangle y z x]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy]
        exact le_rfl
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
  have e : ∫⁻ z, (ball x R).indicator 1 z * h z = ∫⁻ z in ball x R, h z := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball x R
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]
  rw [e, lintegral_indicator_one measurableSet_ball, volume_ball_eq, volume_ball_eq,
    ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at key
  have hc : ENNReal.ofReal (s ^ 2 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have e2 : M * ENNReal.ofReal ((R + s) ^ 2 * Real.pi) =
      ENNReal.ofReal (s ^ 2 * Real.pi) * (ENNReal.ofReal ((R / s + 1) ^ 2) * M) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    congr 2
    field_simp
  rw [e2] at key
  exact (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 key

/-- **Covering by disks of a smaller radius**: if every disk of radius `s` carries `h`-mass at
most `M`, then every disk of radius `R` carries `h`-mass at most `C (R/s + 1)² M` (with `C = 1`). -/
theorem integral_ball_le_of_cover : ∃ C : ℝ, 0 < C ∧ ∀ {h : Plane → ℝ} {M R s : ℝ},
    (∀ z, 0 ≤ h z) → LocallyIntegrable h → 0 < s → 0 ≤ R →
    (∀ y, ∫ z in Metric.ball y s, h z ≤ M) → ∀ x,
      ∫ z in Metric.ball x R, h z ≤ C * (R / s + 1) ^ 2 * M := by
  refine ⟨1, one_pos, fun {h M R s} h0 hloc hs hR hM x => ?_⟩
  have hint : ∀ y r, IntegrableOn h (ball y r) := fun y r =>
    (hloc.integrableOn_isCompact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_ball fun z _ => h0 z).trans (hM 0)
  have hMl : ∀ y, ∫⁻ z in ball y s, ENNReal.ofReal (h z) ≤ ENNReal.ofReal M := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint y s) (Eventually.of_forall fun z => h0 z)]
    exact ENNReal.ofReal_le_ofReal (hM y)
  have key := lintegral_ball_le_of_cover hloc.aestronglyMeasurable.aemeasurable.ennreal_ofReal hs
    hR hMl x
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => h0 z)
    (hint x R).aestronglyMeasurable, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity)] at key
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

/-! ### The averaging lemma -/

section Averaging

open LTFixedRank (L2)

/-- A positive operator `T` with `⟨T φ, φ⟩ ≤ c ‖φ‖²` for all `φ` has `‖T‖ ≤ c`. -/
theorem norm_le_of_inner_le {T : L2 →L[ℝ] L2} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ φ : L2, ⟪T φ, φ⟫_ℝ ≤ c * ‖φ‖ ^ 2) : ‖T‖ ≤ c := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hT.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  have hnn : 0 ≤ T.reApplyInnerSelf x := hT.2 x
  rw [abs_of_nonneg (div_nonneg hnn (sq_nonneg _))]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hc]
  rw [div_le_iff₀ (by positivity)]
  simpa [ContinuousLinearMap.reApplyInnerSelf] using h x

theorem bsKernel_nonneg (Y : Plane → ℝ) (k : ℝ) (x y : Plane) : 0 ≤ bsKernel Y k x y :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (LTFixedRank.freeKernel_nonneg _ _))
    (Real.sqrt_nonneg _)

theorem measurable_mul_bsKernel_mul {Y ψ : Plane → ℝ} (hY : Measurable Y) (hψ : Measurable ψ)
    (k : ℝ) : Measurable fun z : Plane × Plane => ψ z.1 * bsKernel Y k z.1 z.2 * ψ z.2 := by
  have := ((hψ.comp measurable_fst).mul (LTFixedRank.Cells.measurable_bsKernel hY k)).mul
    (hψ.comp measurable_snd)
  exact this

/-- `‖φ‖² = ∫ φ²` for `φ ∈ L²` given as a function. -/
theorem norm_toLp_sq {ψ : Plane → ℝ} (hψ : MemLp ψ 2) :
    ‖(hψ.toLp ψ : L2)‖ ^ 2 = ∫ x, ψ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The quadratic form of `B_Y(k)` on a nonnegative `ψ ∈ L²`:
`∫∫ ψ(x) √Y(x) G_k(x - y) √Y(y) ψ(y) ≤ ‖B_Y(k)‖ ∫ ψ²`. -/
theorem lintegral_bsKernel_le {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) {k : ℝ}
    (hk : 0 < k) {ψ : Plane → ℝ} (hψm : Measurable ψ) (hψ : MemLp ψ 2) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel Y k x y * ψ y) ≤
      ENNReal.ofReal (‖bsMul Y k‖ * ∫ x, ψ x ^ 2) := by
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hY.measurable hY.nonneg hY.memLp hk
  set Ψ : L2 := hψ.toLp ψ with hΨdef
  have hΨ : (Ψ : Plane → ℝ) =ᵐ[volume] ψ := hψ.coeFn_toLp
  have h1 : (fun z : Plane × Plane => Ψ z.1) =ᵐ[volume.prod volume] fun z => ψ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hΨ
  have h2 : (fun z : Plane × Plane => Ψ z.2) =ᵐ[volume.prod volume] fun z => ψ z.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hΨ
  have hae : (fun z : Plane × Plane => Ψ z.1 * (bsKernel Y k z.1 z.2 * Ψ z.2))
      =ᵐ[volume.prod volume] fun z => ψ z.1 * bsKernel Y k z.1 z.2 * ψ z.2 := by
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, mul_assoc]
  have hint0 := LTFixedRank.integrable_kernel_prod hK Ψ Ψ
  have hm := measurable_mul_bsKernel_mul hY.measurable hψm k
  rw [← lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal (hint0.congr hae)
      (ae_of_all _ fun z => mul_nonneg (mul_nonneg (hψ0 _) (bsKernel_nonneg _ _ _ _)) (hψ0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ z, ψ z.1 * bsKernel Y k z.1 z.2 * ψ z.2 ∂(volume.prod volume)
      = ∫ z, Ψ z.1 * (bsKernel Y k z.1 z.2 * Ψ z.2) ∂(volume.prod volume) :=
        integral_congr_ae hae.symm
    _ = ∫ x, ∫ y, Ψ x * (bsKernel Y k x y * Ψ y) := integral_prod _ hint0
    _ = ⟪Ψ, bsMul Y k Ψ⟫_ℝ := by
        rw [LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hK]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact integral_const_mul _ _
    _ ≤ ‖Ψ‖ * ‖bsMul Y k Ψ‖ := real_inner_le_norm _ _
    _ ≤ ‖Ψ‖ * (‖bsMul Y k‖ * ‖Ψ‖) := by
        gcongr
        exact (bsMul Y k).le_opNorm Ψ
    _ = ‖bsMul Y k‖ * ∫ x, ψ x ^ 2 := by rw [← norm_toLp_sq hψ]; ring

/-- Tonelli for three variables. -/
theorem lintegral_lintegral_lintegral_swap {f : Plane → Plane → Plane → ℝ≥0∞}
    (hf : Measurable fun q : (Plane × Plane) × Plane => f q.1.1 q.1.2 q.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ c, f x y c = ∫⁻ c, ∫⁻ x, ∫⁻ y, f x y c := by
  have h1 : ∀ x, ∫⁻ y, ∫⁻ c, f x y c = ∫⁻ c, ∫⁻ y, f x y c := fun x => by
    have g : Measurable fun p : Plane × Plane => ((x, p.1), p.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have h := hf.comp g
    exact lintegral_lintegral_swap h.aemeasurable
  have g : Measurable fun q : (Plane × Plane) × Plane => ((q.1.1, q.2), q.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have h2 := (hf.comp g).lintegral_prod_right' (ν := (volume : Measure Plane))
  rw [lintegral_congr h1]
  exact lintegral_lintegral_swap h2.aemeasurable

/-- The part of the quadratic form weighted by the overlap: averaging over the centers of the
disks, `∫∫ ψ(x) K(x,y) ψ(y) w_ρ(x,y) ≤ sup_c ‖B_{X 1_{B(c,ρ)}}(k)‖ ∫ ψ²`. -/
theorem lintegral_mul_overlap_le {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    {k ρ S : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hS : ∀ y, ‖bsMul ((ball y ρ).indicator X) k‖ ≤ S)
    {ψ : Plane → ℝ} (hψm : Measurable ψ) (hψ : MemLp ψ 2) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * overlap ρ x y) ≤
      ENNReal.ofReal S * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
  set V := volume (ball (0 : Plane) ρ) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hρ).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hVi : V⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hV0
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hP0 : ∀ x y, 0 ≤ ψ x * bsKernel X k x y * ψ y := fun x y =>
    mul_nonneg (mul_nonneg (hψ0 x) (bsKernel_nonneg _ _ _ _)) (hψ0 y)
  have hind := measurable_indicator_ball ρ
  have hPm := measurable_mul_bsKernel_mul hX.measurable hψm k
  have h1 : ∀ x y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * overlap ρ x y) =
      V⁻¹ * ∫⁻ c, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
        ((ball c ρ).indicator 1 x * (ball c ρ).indicator 1 y) := fun x y => by
    rw [ENNReal.ofReal_mul (hP0 x y), ofReal_overlap hρ, volume_inter_ball_eq_lintegral,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  have hHm : Measurable fun q : (Plane × Plane) × Plane =>
      ENNReal.ofReal (ψ q.1.1 * bsKernel X k q.1.1 q.1.2 * ψ q.1.2) *
        ((ball q.2 ρ).indicator (1 : Plane → ℝ≥0∞) q.1.1 *
          (ball q.2 ρ).indicator (1 : Plane → ℝ≥0∞) q.1.2) := by
    have g1 : Measurable fun q : (Plane × Plane) × Plane => (q.2, q.1.1) :=
      measurable_snd.prodMk (measurable_fst.comp measurable_fst)
    have g2 : Measurable fun q : (Plane × Plane) × Plane => (q.2, q.1.2) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have g0 : Measurable fun q : (Plane × Plane) × Plane => q.1 := measurable_fst
    have a1 := hind.comp g1
    have a2 := hind.comp g2
    have a0 := (hPm.comp g0).ennreal_ofReal
    exact a0.mul (a1.mul a2)
  have hswap := lintegral_lintegral_lintegral_swap
    (f := fun x y c => ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
      ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y)) hHm
  have h3 : ∀ c, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
      ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y) ≤
      ENNReal.ofReal S * ∫⁻ x, (ball c ρ).indicator 1 x * ENNReal.ofReal (ψ x ^ 2) := by
    intro c
    have hXc : IsPot γ ((ball c ρ).indicator X) := hX.indicator measurableSet_ball
    have hψc : MemLp ((ball c ρ).indicator ψ) 2 :=
      hψ.indicator measurableSet_ball.nullMeasurableSet
    have e : ∀ x y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
        ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y) =
        ENNReal.ofReal ((ball c ρ).indicator ψ x * bsKernel ((ball c ρ).indicator X) k x y *
          (ball c ρ).indicator ψ y) := by
      intro x y
      by_cases hx : x ∈ ball c ρ
      · by_cases hy : y ∈ ball c ρ
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply, mul_one,
            bsKernel]
        · simp only [Set.indicator_of_notMem hy, mul_zero, ENNReal.ofReal_zero]
      · simp only [Set.indicator_of_notMem hx, zero_mul, mul_zero, ENNReal.ofReal_zero]
    have hint : Integrable fun x => (ball c ρ).indicator ψ x ^ 2 := hψc.integrable_sq
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
          ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y)
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((ball c ρ).indicator ψ x *
            bsKernel ((ball c ρ).indicator X) k x y * (ball c ρ).indicator ψ y) :=
          lintegral_congr fun x => lintegral_congr fun y => e x y
      _ ≤ ENNReal.ofReal (‖bsMul ((ball c ρ).indicator X) k‖ *
            ∫ x, (ball c ρ).indicator ψ x ^ 2) :=
          lintegral_bsKernel_le hγ hXc hk (hψm.indicator measurableSet_ball) hψc
            (fun x => Set.indicator_nonneg (fun y _ => hψ0 y) x)
      _ ≤ ENNReal.ofReal (S * ∫ x, (ball c ρ).indicator ψ x ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hS c)
            (integral_nonneg fun x => sq_nonneg _))
      _ = ENNReal.ofReal S * ∫⁻ x, ENNReal.ofReal ((ball c ρ).indicator ψ x ^ 2) := by
          rw [ENNReal.ofReal_mul hS0,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
      _ = ENNReal.ofReal S * ∫⁻ x, (ball c ρ).indicator 1 x * ENNReal.ofReal (ψ x ^ 2) := by
          congr 1
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ ball c ρ
          · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
          · simp [Set.indicator_of_notMem hx]
  have hm4 : Measurable fun q : Plane × Plane =>
      (ball q.1 ρ).indicator (1 : Plane → ℝ≥0∞) q.2 * ENNReal.ofReal (ψ q.2 ^ 2) := by
    have := hind.mul ((hψm.pow_const 2).ennreal_ofReal.comp measurable_snd)
    exact this
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * overlap ρ x y)
      = V⁻¹ * ∫⁻ x, ∫⁻ y, ∫⁻ c, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
          ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y) := by
        simp_rw [h1, lintegral_const_mul' _ _ hVi]
    _ = V⁻¹ * ∫⁻ c, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) *
          ((ball c ρ).indicator (1 : Plane → ℝ≥0∞) x * (ball c ρ).indicator 1 y) := by
        rw [hswap]
    _ ≤ V⁻¹ * ∫⁻ c, ENNReal.ofReal S *
          ∫⁻ x, (ball c ρ).indicator 1 x * ENNReal.ofReal (ψ x ^ 2) := by
        gcongr with c
        exact h3 c
    _ = V⁻¹ * (ENNReal.ofReal S *
          ∫⁻ x, ∫⁻ c, (ball c ρ).indicator 1 x * ENNReal.ofReal (ψ x ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hm4.aemeasurable]
    _ = V⁻¹ * (ENNReal.ofReal S * ∫⁻ x, V * ENNReal.ofReal (ψ x ^ 2)) := by
        congr 2
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [lintegral_congr fun c => indicator_ball_comm ρ c x,
          lintegral_indicator_one measurableSet_ball, volume_ball_eq_zero]
    _ = ENNReal.ofReal S * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
        rw [lintegral_const_mul' _ _ hVt, ← mul_assoc, mul_comm V⁻¹, mul_assoc, ← mul_assoc V⁻¹,
          ENNReal.inv_mul_cancel hV0 hVt, one_mul]

theorem two_mul_le_aux {a b sx sy g u : ℝ} (hg : 0 ≤ g) (hu : 0 ≤ u) :
    a * (sx * g * sy) * b * u ≤
      1 / 2 * (a ^ 2 * (g * u * sy ^ 2)) + 1 / 2 * (b ^ 2 * (g * u * sx ^ 2)) := by
  nlinarith [mul_nonneg (mul_nonneg hg hu) (sq_nonneg (a * sy - b * sx))]

/-- The part of the quadratic form weighted by `1 - w_ρ`, by Schur's test with the weight `√X`:
`∫∫ ψ(x) K(x,y) ψ(y) (1 - w_ρ(x,y)) ≤ sup_x ∫ G_k(x - z) (1 - w_ρ(x,z)) X(z) dz ∫ ψ²`. -/
theorem lintegral_mul_one_sub_overlap_le {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    {k ρ E : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hE : ∀ x, ∫ z, freeKernel k (x - z) * (1 - overlap ρ x z) * X z ≤ E)
    {ψ : Plane → ℝ} (hψm : Measurable ψ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * (1 - overlap ρ x y)) ≤
      ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
  have hu0 : ∀ x y, 0 ≤ 1 - overlap ρ x y := fun x y => sub_nonneg.2 (overlap_le_one hρ x y)
  have hm0 : ∀ x y, 0 ≤ freeKernel k (x - y) * (1 - overlap ρ x y) := fun x y =>
    mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (hu0 x y)
  have hmsymm : ∀ x y, freeKernel k (y - x) * (1 - overlap ρ y x) =
      freeKernel k (x - y) * (1 - overlap ρ x y) := fun x y => by
    rw [← neg_sub x y, LTFixedRank.freeKernel_neg, overlap_comm]
  have hmm : Measurable fun z : Plane × Plane =>
      freeKernel k (z.1 - z.2) * (1 - overlap ρ z.1 z.2) := by
    have h1 : Measurable fun z : Plane × Plane => freeKernel k (z.1 - z.2) :=
      (LTFixedRank.measurable_freeKernel k).comp measurable_sub
    exact h1.mul (measurable_const.sub (measurable_overlap ρ))
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * (1 - overlap ρ x y) * X y) ≤
      ENNReal.ofReal E := by
    intro x
    have hint : Integrable fun y => freeKernel k (x - y) * (1 - overlap ρ x y) * X y := by
      have := integrable_freeKernel_mul_of_abs_le hk (r := 1 + γ) (by linarith) hX.memLp
        (t := fun y => (1 - overlap ρ x y) * X y)
        ((measurable_const.sub (measurable_overlap_left ρ x)).mul
          hX.measurable).aestronglyMeasurable
        (fun y => by
          rw [abs_mul, abs_of_nonneg (hX.nonneg y), abs_of_nonneg (hu0 x y)]
          exact mul_le_of_le_one_left (hX.nonneg y) (by linarith [overlap_nonneg ρ x y])) x
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => mul_nonneg (hm0 x y) (hX.nonneg y))]
    exact ENNReal.ofReal_le_ofReal (hE x)
  set A : Plane → Plane → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (ψ x ^ 2 * (freeKernel k (x - y) * (1 - overlap ρ x y) * X y)) with hA
  have hpt : ∀ x y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * (1 - overlap ρ x y)) ≤
      ENNReal.ofReal (1 / 2) * A x y + ENNReal.ofReal (1 / 2) * A y x := by
    intro x y
    simp only [hA]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by have := hm0 x y; have := hX.nonneg y; positivity)
        (by have := hm0 y x; have := hX.nonneg x; positivity), hmsymm x y]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := two_mul_le_aux (a := ψ x) (b := ψ y) (sx := √(X x)) (sy := √(X y))
      (LTFixedRank.freeKernel_nonneg k (x - y)) (hu0 x y)
    rw [Real.sq_sqrt (hX.nonneg x), Real.sq_sqrt (hX.nonneg y)] at key
    simp only [bsKernel]
    linarith
  have hAm : Measurable fun z : Plane × Plane => A z.1 z.2 := by
    have := (((hψm.comp measurable_fst).pow_const 2).mul
      (hmm.mul (hX.measurable.comp measurable_snd))).ennreal_ofReal
    exact this
  have hA' : Measurable fun z : Plane × Plane => A z.2 z.1 := by
    have := hAm.comp measurable_swap
    exact this
  have hrowA : ∫⁻ x, ∫⁻ y, A x y ≤ ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
    calc ∫⁻ x, ∫⁻ y, A x y = ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) *
          ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * (1 - overlap ρ x y) * X y) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          simp only [hA]
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) * ENNReal.ofReal E := by
          gcongr with x
          exact hrow x
      _ = ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have hswapA : ∫⁻ x, ∫⁻ y, A y x = ∫⁻ x, ∫⁻ y, A x y :=
    lintegral_lintegral_swap hA'.aemeasurable
  have hc : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hAx : ∀ x, Measurable fun y => ENNReal.ofReal (1 / 2) * A x y := fun x => by
    have := hAm.comp (measurable_prodMk_left (x := x) (β := Plane))
    exact this.const_mul _
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y * (1 - overlap ρ x y))
      ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (1 / 2) * A x y + ENNReal.ofReal (1 / 2) * A y x) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, (ENNReal.ofReal (1 / 2) * (∫⁻ y, A x y) +
          ENNReal.ofReal (1 / 2) * ∫⁻ y, A y x) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left (hAx x), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ x, ∫⁻ y, A x y) +
          ENNReal.ofReal (1 / 2) * ∫⁻ x, ∫⁻ y, A y x := by
        rw [lintegral_add_left (hAm.lintegral_prod_right'.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x, ∫⁻ y, A x y := by rw [hswapA, ← add_mul, hc, one_mul]
    _ ≤ _ := hrowA

/-- **Averaging lemma** (paper, lines 323–330): for a potential `X`, `k > 0` and `ρ > 0`,
`‖B_X(k)‖ ≤ sup_y ‖B_{X 1_{B(y,ρ)}}(k)‖ + sup_x ∫ G_k(x - z) (1 - w_ρ(x, z)) X(z) dz`. -/
theorem norm_bsMul_le_sup_add {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k ρ S E : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) (hS : ∀ y, ‖bsMul ((Metric.ball y ρ).indicator X) k‖ ≤ S)
    (hE : ∀ x, ∫ z, freeKernel k (x - z) * (1 - overlap ρ x z) * X z ≤ E) :
    ‖bsMul X k‖ ≤ S + E := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hE0 : 0 ≤ E := by
    refine le_trans ?_ (hE 0)
    exact integral_nonneg fun z => mul_nonneg (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _)
      (sub_nonneg.2 (overlap_le_one hρ 0 z))) (hX.nonneg z)
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk
  refine norm_le_of_inner_le
    (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp hk)
    (add_nonneg hS0 hE0) fun φ => ?_
  have hφm : Measurable (φ : Plane → ℝ) := (Lp.stronglyMeasurable φ).measurable
  have hψm : Measurable fun x => ‖φ x‖ := hφm.norm
  have hψ2 : MemLp (fun x => ‖φ x‖) 2 := (Lp.memLp φ).norm
  have hN : ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) = ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψ2.integrable_sq (ae_of_all _ fun x => sq_nonneg _)]
    congr 1
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => (real_inner_self_eq_norm_sq _).symm)
  have hB : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖) ≤
      ENNReal.ofReal ((S + E) * ‖φ‖ ^ 2) := by
    have hsplit : ∀ x y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖) =
        ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖ * overlap ρ x y) +
        ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖ * (1 - overlap ρ x y)) := fun x y => by
      have hP0 : 0 ≤ ‖φ x‖ * bsKernel X k x y * ‖φ y‖ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (bsKernel_nonneg _ _ _ _)) (norm_nonneg _)
      rw [← ENNReal.ofReal_add (mul_nonneg hP0 (overlap_nonneg ρ x y))
        (mul_nonneg hP0 (sub_nonneg.2 (overlap_le_one hρ x y)))]
      congr 1
      ring
    have hm1 : Measurable fun z : Plane × Plane =>
        ENNReal.ofReal (‖φ z.1‖ * bsKernel X k z.1 z.2 * ‖φ z.2‖ * overlap ρ z.1 z.2) := by
      have := ((measurable_mul_bsKernel_mul hX.measurable hψm k).mul
        (measurable_overlap ρ)).ennreal_ofReal
      exact this
    have hm1x : ∀ x, Measurable fun y =>
        ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖ * overlap ρ x y) := fun x => by
      have := hm1.comp (measurable_prodMk_left (x := x) (β := Plane))
      exact this
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖)
        = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖ * overlap ρ x y)) +
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖ *
            (1 - overlap ρ x y)) := by
          rw [← lintegral_add_left hm1.lintegral_prod_right']
          refine lintegral_congr fun x => ?_
          rw [← lintegral_add_left (hm1x x)]
          exact lintegral_congr fun y => hsplit x y
      _ ≤ ENNReal.ofReal S * (∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2)) +
          ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) :=
          add_le_add (lintegral_mul_overlap_le hγ hX hk hρ hS hψm hψ2 fun x => norm_nonneg _)
            (lintegral_mul_one_sub_overlap_le hγ hX hk hρ hE hψm)
      _ = ENNReal.ofReal ((S + E) * ‖φ‖ ^ 2) := by
          rw [← add_mul, ← ENNReal.ofReal_add hS0 hE0, hN,
            ← ENNReal.ofReal_mul (add_nonneg hS0 hE0)]
  rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hK]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg hS0 hE0) (sq_nonneg _)) ?_)
  refine le_trans (lintegral_mono fun x => ?_) hB
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  calc ENNReal.ofReal ‖φ x‖ * ENNReal.ofReal ‖∫ y, bsKernel X k x y * φ y‖
      ≤ ENNReal.ofReal ‖φ x‖ * ∫⁻ y, ENNReal.ofReal ‖bsKernel X k x y * φ y‖ := by
        gcongr
        exact ENNReal.ofReal_le_of_le_toReal (norm_integral_le_lintegral_norm _)
    _ = ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_mul,
          Real.norm_of_nonneg (bsKernel_nonneg _ _ _ _), mul_assoc]

end Averaging

/-! ### The remainder at momentum one -/

section Remainder

open LTFixedRank (besselK0 ell)

/-- `G₁(v) min(1, |v|/ρ) ≤ 4 (1 + log(1/ρ)) e^{-|v|/4}` for `0 < ρ ≤ 1`. -/
theorem freeKernel_one_mul_min_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : Plane) :
    freeKernel 1 v * min 1 (‖v‖ / ρ) ≤ 4 * (1 + Real.log (1 / ρ)) * Real.exp (-‖v‖ / 4) := by
  have hL : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  rcases (norm_nonneg v).eq_or_lt with h0 | ht
  · rw [← h0, zero_div, min_eq_right zero_le_one, mul_zero]
    positivity
  set t := ‖v‖ with htdef
  have hK : besselK0 t ≤ 12 * ell t * Real.exp (-t / 4) := by
    have h := LTFixedRank.exp_quarter_mul_besselK0_le ht
    have he : Real.exp (-t / 4) * Real.exp (t / 4) = 1 := by
      rw [← Real.exp_add, show -t / 4 + t / 4 = 0 by ring, Real.exp_zero]
    calc besselK0 t = Real.exp (-t / 4) * (Real.exp (t / 4) * besselK0 t) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (-t / 4) * (12 * ell t) := by gcongr
      _ = 12 * ell t * Real.exp (-t / 4) := by ring
  have hclaim : ell t * min 1 (t / ρ) ≤ 2 + Real.log (1 / ρ) := by
    rcases le_or_gt ρ t with h | h
    · have h1 : ell t ≤ ell ρ := LTFixedRank.ell_antitoneOn hρ ht h
      rw [LTFixedRank.ell_of_le_one hρ hρ1, ← one_div] at h1
      have := mul_le_of_le_one_right (LTFixedRank.ell_pos t).le (min_le_left 1 (t / ρ))
      linarith
    · have ht1 : t ≤ 1 := by linarith
      rw [LTFixedRank.ell_of_le_one ht ht1]
      have hs : 0 < t / ρ := div_pos ht hρ
      have hs1 : t / ρ ≤ 1 := (div_le_one hρ).2 h.le
      rw [min_eq_right hs1]
      have hlog : Real.log t⁻¹ = Real.log (1 / ρ) + Real.log ((t / ρ)⁻¹) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have hl2 : Real.log ((t / ρ)⁻¹) ≤ (t / ρ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hl3 : t / ρ * Real.log ((t / ρ)⁻¹) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hl2 hs.le
        rw [mul_sub, mul_inv_cancel₀ hs.ne', mul_one] at this
        linarith
      rw [hlog]
      nlinarith [mul_nonneg hL (sub_nonneg.2 hs1)]
  have hfk : freeKernel 1 v = (2 * Real.pi)⁻¹ * besselK0 t := by
    simp only [LTFixedRank.freeKernel, one_mul, htdef]
  rw [hfk]
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hmin0 : 0 ≤ min 1 (t / ρ) := le_min zero_le_one (div_nonneg ht.le hρ.le)
  have he0 : 0 ≤ Real.exp (-t / 4) := (Real.exp_pos _).le
  calc (2 * Real.pi)⁻¹ * besselK0 t * min 1 (t / ρ)
      ≤ (2 * Real.pi)⁻¹ * (12 * ell t * Real.exp (-t / 4)) * min 1 (t / ρ) := by gcongr
    _ = (2 * Real.pi)⁻¹ * 12 * Real.exp (-t / 4) * (ell t * min 1 (t / ρ)) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * 12 * Real.exp (-t / 4) * (2 + Real.log (1 / ρ)) := by gcongr
    _ ≤ 1 / 6 * 12 * Real.exp (-t / 4) * (2 * (1 + Real.log (1 / ρ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (by norm_num)) he0)
          (by linarith) (by positivity) (by positivity)
    _ = 4 * (1 + Real.log (1 / ρ)) * Real.exp (-t / 4) := by ring

/-- `e^{-|v|/4}` is integrable on `ℝ²`, by comparison with `G_{1/8}`. -/
theorem integrable_exp_neg_norm_div_four : Integrable fun v : Plane => Real.exp (-‖v‖ / 4) := by
  have hG := (LTFixedRank.integrable_freeKernel (u := 1 / 8) (by norm_num)).const_mul
    (3 * Real.exp 2 * (2 * Real.pi))
  have hm : AEStronglyMeasurable (fun v : Plane => Real.exp (-‖v‖ / 4)) volume :=
    (Real.continuous_exp.measurable.comp (measurable_norm.neg.div_const 4)).aestronglyMeasurable
  refine hG.mono' hm ?_
  have hae : ∀ᵐ v : Plane, v ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with v hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hz : 0 < 1 / 8 * ‖v‖ := by have := norm_pos_iff.2 hv; positivity
  have h := LTFixedRank.exp_neg_two_mul_le_besselK0 hz
  rw [show -(2 * (1 / 8 * ‖v‖)) = -‖v‖ / 4 by ring] at h
  have e : 3 * Real.exp 2 * (2 * Real.pi) * freeKernel (1 / 8) v =
      3 * Real.exp 2 * besselK0 (1 / 8 * ‖v‖) := by
    simp only [LTFixedRank.freeKernel]
    field_simp
  rw [e]
  have he : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add, show (2 : ℝ) + -2 = 0 by norm_num, Real.exp_zero]
  calc Real.exp (-‖v‖ / 4) = 3 * Real.exp 2 * (Real.exp (-2) / 3 * Real.exp (-‖v‖ / 4)) := by
        rw [show 3 * Real.exp 2 * (Real.exp (-2) / 3 * Real.exp (-‖v‖ / 4)) =
          Real.exp 2 * Real.exp (-2) * Real.exp (-‖v‖ / 4) by ring, he, one_mul]
    _ ≤ 3 * Real.exp 2 * besselK0 (1 / 8 * ‖v‖) := by gcongr

/-- Smoothing `e^{-|x - z|/4}` over unit disks: if every unit disk carries `h`-mass at most `M`,
then `|B(0,1)| ∫ e^{-|x - z|/4} h(z) dz ≤ M e^{1/4} ∫ e^{-|v|/4} dv`. -/
theorem lintegral_exp_mul_le {h : Plane → ℝ≥0∞} (hh : AEMeasurable h) {M : ℝ≥0∞}
    (hM : ∀ y, ∫⁻ z in ball y 1, h z ≤ M) (x : Plane) :
    volume (ball (0 : Plane) 1) * ∫⁻ z, ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) * h z ≤
      M * (ENNReal.ofReal (Real.exp (1 / 4)) *
        ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-‖v‖ / 4))) := by
  have hf : Measurable fun z : Plane => ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.sub measurable_id).norm.neg.div_const 4)).ennreal_ofReal
  have hF : Measurable fun y : Plane =>
      ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal (Real.exp (-‖x - y‖ / 4)) :=
    hf.const_mul _
  have key := lintegral_mul_le_of_ball hh hf hF hM fun y z hyz => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [← dist_eq_norm z y, dist_comm] at h1
    linarith
  have htr : ∫⁻ y : Plane, ENNReal.ofReal (Real.exp (-‖x - y‖ / 4)) =
      ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-‖v‖ / 4)) :=
    lintegral_sub_left_eq_self (fun v : Plane => ENNReal.ofReal (Real.exp (-‖v‖ / 4))) x
  refine key.trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htr]

/-- **The remainder at momentum one** (paper, lines 326–330): if every unit disk carries
`X`-mass at most `M`, then for `0 < ρ ≤ 1/2`
`∫ G₁(x - z) (1 - w_ρ(x, z)) X(z) dz ≤ C M (1 + log(1/ρ))`. -/
theorem integral_freeKernel_one_sub_overlap_le : ∃ C : ℝ, 0 < C ∧ ∀ {γ ρ M : ℝ} {X : Plane → ℝ},
    0 < γ → IsPot γ X → 0 < ρ → ρ ≤ 1 / 2 → (∀ y, ∫ z in Metric.ball y 1, X z ≤ M) → ∀ x,
      ∫ z, freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z ≤ C * M * (1 + Real.log (1 / ρ)) := by
  set I := ∫ v : Plane, Real.exp (-‖v‖ / 4) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  have hIl : ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-‖v‖ / 4)) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_norm_div_four
      (ae_of_all _ fun v => (Real.exp_pos _).le)).symm
  have hV : volume (ball (0 : Plane) 1) = ENNReal.ofReal Real.pi := by
    rw [volume_ball_eq, ENNReal.ofReal_one, one_pow, one_mul]
  refine ⟨4 * Real.exp (1 / 4) * I / Real.pi + 1, by positivity, ?_⟩
  intro γ ρ M X hγ hX hρ hρ2 hM x
  have hρ1 : ρ ≤ 1 := by linarith
  have hL : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have hint : ∀ y r, IntegrableOn X (ball y r) := fun y r =>
    integrableOn_ball_of_memLp (by linarith) hX.memLp y r
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_ball fun z _ => hX.nonneg z).trans (hM 0)
  have hMl : ∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (X z) ≤ ENNReal.ofReal M := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint y 1)
      (Eventually.of_forall fun z => hX.nonneg z)]
    exact ENNReal.ofReal_le_ofReal (hM y)
  have hpt : ∀ z, freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z ≤
      4 * (1 + Real.log (1 / ρ)) * Real.exp (-‖x - z‖ / 4) * X z := by
    intro z
    refine mul_le_mul_of_nonneg_right ?_ (hX.nonneg z)
    refine le_trans ?_ (freeKernel_one_mul_min_le hρ hρ1 (x - z))
    refine mul_le_mul_of_nonneg_left ?_ (LTFixedRank.freeKernel_nonneg _ _)
    refine le_min (by linarith [overlap_nonneg ρ x z]) ?_
    rw [← dist_eq_norm]
    exact one_sub_overlap_le hρ x z
  have hnn : ∀ z, 0 ≤ freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z := fun z =>
    mul_nonneg (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _)
      (sub_nonneg.2 (overlap_le_one hρ x z))) (hX.nonneg z)
  have hmeas : AEStronglyMeasurable (fun z => freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z)
      volume :=
    ((((LTFixedRank.measurable_freeKernel 1).comp (measurable_const.sub measurable_id)).mul
      (measurable_const.sub (measurable_overlap_left ρ x))).mul hX.measurable).aestronglyMeasurable
  have hexp := lintegral_exp_mul_le hX.measurable.ennreal_ofReal.aemeasurable hMl x
  rw [hIl, hV] at hexp
  have hpi : ENNReal.ofReal Real.pi ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.pi_pos
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by positivity) hM0) (by linarith)) ?_
  calc ∫⁻ z, ENNReal.ofReal (freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z)
      ≤ ∫⁻ z, ENNReal.ofReal (4 * (1 + Real.log (1 / ρ))) *
          (ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) * ENNReal.ofReal (X z)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (4 * (1 + Real.log (1 / ρ))) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) * ENNReal.ofReal (X z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 * (1 + Real.log (1 / ρ))) * ((ENNReal.ofReal Real.pi)⁻¹ *
          (ENNReal.ofReal M * (ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal I))) := by
        gcongr
        calc ∫⁻ z, ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) * ENNReal.ofReal (X z)
            = (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi *
                ∫⁻ z, ENNReal.ofReal (Real.exp (-‖x - z‖ / 4)) * ENNReal.ofReal (X z)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpi ENNReal.ofReal_ne_top, one_mul]
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (4 * (1 + Real.log (1 / ρ)) *
          (Real.pi⁻¹ * (M * (Real.exp (1 / 4) * I)))) := by
        rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((4 * Real.exp (1 / 4) * I / Real.pi + 1) * M *
          (1 + Real.log (1 / ρ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 4 * (1 + Real.log (1 / ρ)) * (Real.pi⁻¹ * (M * (Real.exp (1 / 4) * I))) =
            4 * Real.exp (1 / 4) * I / Real.pi * M * (1 + Real.log (1 / ρ)) := by
          field_simp
        rw [e]
        have hML : 0 ≤ M * (1 + Real.log (1 / ρ)) := mul_nonneg hM0 (by linarith)
        nlinarith

end Remainder

end LTSmallExp.Disks
