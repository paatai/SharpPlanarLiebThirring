import LTSmallExp.Comparison.Cubes.Lattice
import LTSmallExp.Comparison.Maximal
import LTSmallExp.Comparison.Analytic.Sobolev

/-!
# The local estimate for the regions of fast cores

(paper, lines 1387–1398.) Let `u ≥ c₁ L(a|y − x|)` be the pole field of an active site in band
units and `v ∈ H¹`. Let `Ω = ⋃_j B(x_j, Λ/a_j)` be a union of disks about fast cores with
probability densities `μ_j` of `L^{1+g}` norm `≤ M a_j^{2/Q}` supported in `B(x_j, 1/a_j)`,
`a_j ≥ 1`, `Λ/a_j ≤ R₀`. On a unit square `Q` at distance `D` from `x`,
`|Q ∩ Ω|^{1/(4Q)} L(aD)² ≤ K (Σ ‖v‖²_{H¹(Q_e^*)} + g Σ_{j ∼ Q} ∫ |u − v|² dμ_j)`
with `K = A c₁^{−2} e^{2a(R₀+3)} (1 + a(R₀+3)) (1 + (Λ+1)² M²)/g`, the first sum over the
enlarged squares of the `(2R+1)²` lattice squares within `R = ⌈2R₀⌉ + 2` of `Q`, the second over
the disks meeting `Q` (`local_estimate`). Indeed `A_j u ≥ λ = c₁ L(a(D + R₀ + 3))` on every such
disk; either `A_j|u − v| ≥ λ/2` for one of them, or `A_j|v| > λ/2` for all, and then by Hölder
the maximal function of `1_{Q⁺}|v|^Q` exceeds `τ ≍ λ^Q` on `Q ∩ Ω`; Chebyshev at `L⁸`, the
maximal theorem and the local Sobolev bound at `s = 8Q` finish.
-/

open MeasureTheory Set Finset Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (H1 toL2 grad)
open OneSiteKernel

/-! ### Elementary bounds -/

theorem Lfun_le_mul_add {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Lfun v ≤ Real.exp w * Real.sqrt (1 + w) * Lfun (v + w) := by
  rw [Lfun, Lfun]
  have h1 : 0 < √(1 + (v + w)) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  have h3 : √(1 + (v + w)) ≤ √(1 + w) * √(1 + v) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [show Real.exp (-(v + w)) = Real.exp (-w) * Real.exp (-v) by rw [← Real.exp_add]; ring_nf]
  rw [div_le_iff₀ h2]
  have hew : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-v) = Real.exp w * Real.exp (-w) * Real.exp (-v) := by rw [hew, one_mul]
    _ = Real.exp w * (Real.exp (-w) * Real.exp (-v)) / √(1 + (v + w)) * √(1 + (v + w)) := by
        field_simp
    _ ≤ Real.exp w * (Real.exp (-w) * Real.exp (-v)) / √(1 + (v + w)) * (√(1 + w) * √(1 + v)) :=
        by gcongr
    _ = _ := by ring

theorem Lfun_sq_le_add {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Lfun v ^ 2 ≤ Real.exp (2 * w) * (1 + w) * Lfun (v + w) ^ 2 := by
  have h := pow_le_pow_left₀ (Lfun_nonneg v) (Lfun_le_mul_add hv hw) 2
  calc Lfun v ^ 2 ≤ (Real.exp w * Real.sqrt (1 + w) * Lfun (v + w)) ^ 2 := h
    _ = Real.exp (2 * w) * (1 + w) * Lfun (v + w) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
        push_cast
        ring

/-- `Σ x_i^r ≤ (Σ x_i)^r` for `r ≥ 1`. -/
theorem sum_rpow_le_rpow_sum {κ : Type*} (t : Finset κ) (x : κ → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ t, x i ^ r ≤ (∑ i ∈ t, x i) ^ r := by
  induction t using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < r)]
  | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (add_le_add_right ih _).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- Cauchy–Schwarz for a probability density: `(∫ |f| dμ)² ≤ ∫ |f|² dμ`. -/
theorem lintegral_mul_enorm_sq_le {μ : Plane → ℝ} (hμm : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∫⁻ y, ENNReal.ofReal (μ y) = 1) {f : Plane → ℝ} (hf : AEMeasurable f) :
    (∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ) ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ ^ 2 := by
  have hs : ∀ y, ENNReal.ofReal (Real.sqrt (μ y)) * ENNReal.ofReal (Real.sqrt (μ y)) =
      ENNReal.ofReal (μ y) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hμ0 y)]
  have hXm : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (μ y))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hμm)).aemeasurable
  have hYm : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (μ y)) * ‖f y‖ₑ) :=
    hXm.mul hf.eNorm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hXm hYm
  have e1 : ∫⁻ y, ((fun y => ENNReal.ofReal (Real.sqrt (μ y))) *
      fun y => ENNReal.ofReal (Real.sqrt (μ y)) * ‖f y‖ₑ) y =
      ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, hs]
  have e2 : ∫⁻ y, ENNReal.ofReal (Real.sqrt (μ y)) ^ (2 : ℝ) = 1 := by
    rw [← hμ1]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.rpow_two, sq, hs]
  have e3 : ∫⁻ y, (ENNReal.ofReal (Real.sqrt (μ y)) * ‖f y‖ₑ) ^ (2 : ℝ) =
      ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ ^ 2 := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.rpow_two, mul_pow, sq (ENNReal.ofReal _), hs]
  rw [e1, e2, e3, ENNReal.one_rpow, one_mul] at hCS
  calc (∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ) ^ 2
      ≤ ((∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ ^ 2) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ ^ 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- **Hölder** for a density supported in `s`:
`∫ |f| dμ ≤ ‖μ‖_{1+g} (∫_s |f|^{(1+g)/g})^{g/(1+g)}`. -/
theorem lintegral_mul_enorm_le_holder {g : ℝ} (hg : 0 < g) {μ : Plane → ℝ} (hμm : Measurable μ)
    (hμ0 : ∀ y, 0 ≤ μ y) {s : Set Plane} (hs : MeasurableSet s) (hsupp : ∀ y, μ y ≠ 0 → y ∈ s)
    {f : Plane → ℝ} (hf : AEMeasurable f) :
    ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ ≤
      eLpNorm μ (ENNReal.ofReal (1 + g)) volume *
        (∫⁻ y in s, ‖f y‖ₑ ^ ((1 + g) / g)) ^ (g / (1 + g)) := by
  have hconj : (1 + g).HolderConjugate ((1 + g) / g) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp
  have hXm : AEMeasurable (fun y => ENNReal.ofReal (μ y)) :=
    (ENNReal.measurable_ofReal.comp hμm).aemeasurable
  have hYm : AEMeasurable (s.indicator fun y => ‖f y‖ₑ) := hf.eNorm.indicator hs
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hXm hYm
  have e1 : ∫⁻ y, ((fun y => ENNReal.ofReal (μ y)) * s.indicator fun y => ‖f y‖ₑ) y =
      ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
    · have h0 : μ y = 0 := by_contra fun h => hy (hsupp y h)
      rw [indicator_of_notMem hy, h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
  have e2 : (∫⁻ y, ENNReal.ofReal (μ y) ^ (1 + g)) ^ (1 / (1 + g)) =
      eLpNorm μ (ENNReal.ofReal (1 + g)) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top hμm.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_of_nonneg (hμ0 y)]
  have e3 : ∫⁻ y, (s.indicator (fun y => ‖f y‖ₑ) y) ^ ((1 + g) / g) =
      ∫⁻ y in s, ‖f y‖ₑ ^ ((1 + g) / g) := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy,
        ENNReal.zero_rpow_of_pos (by positivity)]
  rw [e1, e2, e3] at hH
  refine hH.trans (le_of_eq ?_)
  congr 1
  congr 1
  field_simp

/-- An integral over a disk is at most its area times four times the maximal function at any
point of the disk. -/
theorem setLIntegral_ball_le_maxFun (F : Plane → ℝ) {x y : Plane} {ρ : ℝ} (hy : y ∈ ball x ρ) :
    ∫⁻ z in ball x ρ, ‖F z‖ₑ ≤ volume (ball x ρ) * (4 * maxFun F y) := by
  rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne]
  gcongr
  exact laverage_le_maxFun F hy

/-- **Chebyshev and the maximal theorem**: if `T ≤ c Mf` on `A`, then
`T⁸ |A| ≤ c⁸ C⁸ ∫ |f|⁸`. -/
theorem rpow_mul_volume_le_maxFun {CM : ℝ}
    (hCM : ∀ q : ℝ, 2 ≤ q → ∀ f : Plane → ℝ, MemLp f (ENNReal.ofReal q) →
      eLpNorm (fun y => (maxFun f y).toReal) (ENNReal.ofReal q) ≤
        ENNReal.ofReal CM * eLpNorm f (ENNReal.ofReal q) ∧ ∀ᵐ y, maxFun f y ≠ ∞)
    {G : Plane → ℝ} (hG : MemLp G (ENNReal.ofReal 8)) {T c : ℝ≥0∞} {A : Set Plane}
    (hA : ∀ y ∈ A, T ≤ c * maxFun G y) :
    T ^ (8 : ℝ) * volume A ≤
      c ^ (8 : ℝ) * (ENNReal.ofReal CM ^ (8 : ℝ) * ∫⁻ y, ‖G y‖ₑ ^ (8 : ℝ)) := by
  obtain ⟨h1, h2⟩ := hCM 8 (by norm_num) G hG
  have h8 : (ENNReal.ofReal 8).toReal = 8 := ENNReal.toReal_ofReal (by norm_num)
  have h8' : ENNReal.ofReal 8 ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hsub : A ⊆ {y | T ^ (8 : ℝ) ≤ (c * maxFun G y) ^ (8 : ℝ)} := fun y hy =>
    ENNReal.rpow_le_rpow (hA y hy) (by norm_num)
  have hmeas : AEMeasurable fun y => (c * maxFun G y) ^ (8 : ℝ) :=
    ((measurable_const.mul (measurable_maxFun G)).pow_const _).aemeasurable
  have hcheb := mul_meas_ge_le_lintegral₀ hmeas (T ^ (8 : ℝ))
  have hmax : ∫⁻ y, maxFun G y ^ (8 : ℝ) ≤
      ENNReal.ofReal CM ^ (8 : ℝ) * ∫⁻ y, ‖G y‖ₑ ^ (8 : ℝ) := by
    have e1 : ∫⁻ y, maxFun G y ^ (8 : ℝ) =
        eLpNorm (fun y => (maxFun G y).toReal) (ENNReal.ofReal 8) ^ (8 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h8' ENNReal.ofReal_ne_top
        ((measurable_maxFun G).ennreal_toReal.aestronglyMeasurable), h8, ← ENNReal.rpow_mul]
      norm_num
      refine lintegral_congr_ae ?_
      filter_upwards [h2] with y hy
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]
    have e2 : eLpNorm G (ENNReal.ofReal 8) ^ (8 : ℝ) = ∫⁻ y, ‖G y‖ₑ ^ (8 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h8' ENNReal.ofReal_ne_top
        hG.aestronglyMeasurable, h8, ← ENNReal.rpow_mul]
      norm_num
    rw [e1, ← e2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  calc T ^ (8 : ℝ) * volume A
      ≤ T ^ (8 : ℝ) * volume {y | T ^ (8 : ℝ) ≤ (c * maxFun G y) ^ (8 : ℝ)} := by
        gcongr
    _ ≤ ∫⁻ y, (c * maxFun G y) ^ (8 : ℝ) := hcheb
    _ = c ^ (8 : ℝ) * ∫⁻ y, maxFun G y ^ (8 : ℝ) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
        exact lintegral_const_mul _ ((measurable_maxFun G).pow_const _)
    _ ≤ c ^ (8 : ℝ) * (ENNReal.ofReal CM ^ (8 : ℝ) * ∫⁻ y, ‖G y‖ₑ ^ (8 : ℝ)) := by gcongr

/-- **Local Sobolev on enlarged squares**:
`∫_{Q⁺} |v|^s ≤ (Σ_e C s ‖v‖²_{H¹(Q_e^*)})^{s/2}`. -/
theorem lintegral_squareNbhd_rpow_le {CS : ℝ} (hCS : LocalSobolevBound CS) {s : ℝ} (hs : 2 ≤ s)
    (v : H1) (R : ℕ) (n : Fin 2 → ℤ) :
    ∫⁻ y in squareNbhd R n, ‖toL2 v y‖ₑ ^ s ≤
      (∑ e ∈ boxOffsets R, ENNReal.ofReal (CS * s * ((∫ y in bigSquare (n + e), toL2 v y ^ 2) +
        ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2))) ^ (s / 2) := by
  have hs0 : 0 < s := by linarith
  rw [lintegral_squareNbhd]
  refine (Finset.sum_le_sum fun e _ => ?_).trans (sum_rpow_le_rpow_sum _ _ (by linarith))
  have h := hCS s hs v (n + e)
  rw [eLpNorm_sq_eq_lintegral (Lp.aestronglyMeasurable _).restrict hs0] at h
  calc ∫⁻ y in unitSquare (n + e), ‖toL2 v y‖ₑ ^ s
      = ((∫⁻ y in unitSquare (n + e), ‖toL2 v y‖ₑ ^ s) ^ (2 / s)) ^ (s / 2) := by
        rw [← ENNReal.rpow_mul]
        field_simp
        rw [ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h (by positivity)

/-! ### The two cases of the local estimate -/

/-- A lower bound on the support of a probability density bounds the average from below. -/
theorem ofReal_le_lintegral_mul {μ : Plane → ℝ} (hμ1 : ∫⁻ y, ENNReal.ofReal (μ y) = 1)
    {u : Plane → ℝ} {lam : ℝ} (h : ∀ y, μ y ≠ 0 → lam ≤ u y) :
    ENNReal.ofReal lam ≤ ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y‖ₑ := by
  have hpt : ∀ y, ENNReal.ofReal (μ y) * ENNReal.ofReal lam ≤ ENNReal.ofReal (μ y) * ‖u y‖ₑ := by
    intro y
    by_cases hy : μ y = 0
    · rw [hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
    · gcongr
      calc ENNReal.ofReal lam ≤ ENNReal.ofReal (u y) := ENNReal.ofReal_le_ofReal (h y hy)
        _ ≤ ‖u y‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc ENNReal.ofReal lam = ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal lam := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hμ1, one_mul]
    _ ≤ _ := lintegral_mono hpt

/-- **Second case.** If the average of `|f|` against a density of `L^{1+g}` norm
`≤ M a^{2g/(1+g)}` supported in `B(X, 1/a)` exceeds `λ`, then on `B(X, Λ/a)` the maximal
function of `1_s |f|^Q` (`Q = (1+g)/g`, `s ⊇ B(X, (Λ+1)/a)`) is `≥ λ^Q/(4π(Λ+1)² M^Q)`. -/
theorem rpow_le_maxFun_of_lt {g : ℝ} (hg : 0 < g) {μ : Plane → ℝ} (hμm : Measurable μ)
    (hμ0 : ∀ y, 0 ≤ μ y) {X : Plane} {a M Λ : ℝ} (ha : 1 ≤ a) (hM : 0 < M) (hΛ : 0 ≤ Λ)
    (hμs : ∀ y, μ y ≠ 0 → dist y X < 1 / a)
    (hμp : eLpNorm μ (ENNReal.ofReal (1 + g)) volume ≤ ENNReal.ofReal (M * a ^ (2 * g / (1 + g))))
    {f : Plane → ℝ} (hf : AEMeasurable f) {s : Set Plane} (hsub : ball X ((Λ + 1) / a) ⊆ s)
    {lam : ℝ} (hlt : ENNReal.ofReal lam < ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ)
    {y : Plane} (hy : y ∈ ball X (Λ / a)) :
    ENNReal.ofReal lam ^ ((1 + g) / g) ≤
      ENNReal.ofReal (4 * Real.pi * (Λ + 1) ^ 2 * M ^ ((1 + g) / g)) *
        maxFun (s.indicator fun z => ‖f z‖ ^ ((1 + g) / g)) y := by
  set Qe : ℝ := (1 + g) / g with hQe
  have hQe0 : 0 < Qe := by positivity
  set G : Plane → ℝ := s.indicator fun z => ‖f z‖ ^ Qe with hG
  have ha0 : 0 < a := by linarith
  set ρ' : ℝ := (Λ + 1) / a with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hBsub : ball X (1 / a) ⊆ ball X ρ' := ball_subset_ball (by rw [hρ']; gcongr; linarith)
  have hyρ : y ∈ ball X ρ' := ball_subset_ball (by rw [hρ']; gcongr; linarith) hy
  have hH := lintegral_mul_enorm_le_holder hg hμm hμ0 (measurableSet_ball (x := X) (ε := 1 / a))
    (fun z hz => mem_ball.2 (hμs z hz)) hf
  have hGz : ∀ z ∈ s, ‖G z‖ₑ = ‖f z‖ₑ ^ Qe := by
    intro z hz
    simp only [hG, indicator_of_mem hz]
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQe0.le, ofReal_norm]
  have hball : ∫⁻ z in ball X (1 / a), ‖f z‖ₑ ^ Qe ≤ ∫⁻ z in ball X ρ', ‖G z‖ₑ := by
    calc ∫⁻ z in ball X (1 / a), ‖f z‖ₑ ^ Qe ≤ ∫⁻ z in ball X ρ', ‖f z‖ₑ ^ Qe :=
          lintegral_mono_set hBsub
      _ = ∫⁻ z in ball X ρ', ‖G z‖ₑ :=
          setLIntegral_congr_fun measurableSet_ball fun z hz => (hGz z (hsub hz)).symm
  have hmax := setLIntegral_ball_le_maxFun G hyρ
  have hvol : volume (ball X ρ') = ENNReal.ofReal (Real.pi * ρ' ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hρ'0.le,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hint : ∫⁻ z in ball X (1 / a), ‖f z‖ₑ ^ Qe ≤
      ENNReal.ofReal (Real.pi * ρ' ^ 2) * (4 * maxFun G y) := by
    rw [← hvol]; exact hball.trans hmax
  have hchain : ENNReal.ofReal lam ≤ ENNReal.ofReal (M * a ^ (2 * g / (1 + g))) *
      (ENNReal.ofReal (Real.pi * ρ' ^ 2) * (4 * maxFun G y)) ^ (g / (1 + g)) :=
    hlt.le.trans (hH.trans (mul_le_mul' hμp (ENNReal.rpow_le_rpow hint (by positivity))))
  have hpow := ENNReal.rpow_le_rpow hchain hQe0.le
  have hex : g / (1 + g) * Qe = 1 := by rw [hQe]; field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hQe0.le, ← ENNReal.rpow_mul, hex,
    ENNReal.rpow_one] at hpow
  refine hpow.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hQe0.le, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hex2 : 2 * g / (1 + g) * Qe = 2 := by rw [hQe]; field_simp
  rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul ha0.le, hex2, Real.rpow_two, hρ']
  field_simp

/-- **Chebyshev, the maximal theorem and local Sobolev**: if `T^Q ≤ c M(1_{Q⁺}|v|^Q)` on `A`,
then `T² |A|^r ≤ c^{8r} C^{8r} Σ_e C' s ‖v‖²_{H¹(Q_e^*)}` with `s = 8Q`, `r = g/(4(1+g))`. -/
theorem sq_mul_rpow_volume_le {CM CS : ℝ}
    (hCM : ∀ q : ℝ, 2 ≤ q → ∀ f : Plane → ℝ, MemLp f (ENNReal.ofReal q) →
      eLpNorm (fun y => (maxFun f y).toReal) (ENNReal.ofReal q) ≤
        ENNReal.ofReal CM * eLpNorm f (ENNReal.ofReal q) ∧ ∀ᵐ y, maxFun f y ≠ ∞)
    (hCS : LocalSobolevBound CS) {g : ℝ} (hg : 0 < g) (v : H1) (R : ℕ)
    (n : Fin 2 → ℤ) {A : Set Plane} {T c : ℝ≥0∞}
    (hA : ∀ y ∈ A, T ^ ((1 + g) / g) ≤
      c * maxFun ((squareNbhd R n).indicator fun z => ‖toL2 v z‖ ^ ((1 + g) / g)) y) :
    T ^ 2 * volume A ^ (g / (4 * (1 + g))) ≤
      c ^ (8 * (g / (4 * (1 + g)))) * (ENNReal.ofReal CM ^ (8 * (g / (4 * (1 + g)))) *
        ∑ e ∈ boxOffsets R, ENNReal.ofReal (CS * (8 * ((1 + g) / g)) *
          ((∫ y in bigSquare (n + e), toL2 v y ^ 2) +
            ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2))) := by
  set Qe : ℝ := (1 + g) / g with hQe
  have hQe0 : 0 < Qe := by positivity
  have hQe1 : 1 ≤ Qe := by rw [hQe, le_div_iff₀ hg]; linarith
  set r : ℝ := g / (4 * (1 + g)) with hr
  have hr0 : 0 < r := by positivity
  set G : Plane → ℝ := (squareNbhd R n).indicator fun z => ‖toL2 v z‖ ^ Qe with hG
  have hs8 : 2 ≤ 8 * Qe := by linarith
  have hsob := lintegral_squareNbhd_rpow_le hCS hs8 v R n
  set Xs := ∑ e ∈ boxOffsets R, ENNReal.ofReal (CS * (8 * Qe) *
    ((∫ y in bigSquare (n + e), toL2 v y ^ 2) + ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2))
    with hXs
  have hXs_fin : Xs ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  have hG8 : ∫⁻ y, ‖G y‖ₑ ^ (8 : ℝ) = ∫⁻ y in squareNbhd R n, ‖toL2 v y‖ₑ ^ (8 * Qe) := by
    rw [← lintegral_indicator (measurableSet_squareNbhd R n)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ squareNbhd R n
    · simp only [hG, indicator_of_mem hy]
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQe0.le, ofReal_norm,
        ← ENNReal.rpow_mul, mul_comm Qe]
    · simp only [hG, indicator_of_notMem hy, eNorm_zero]
      exact ENNReal.zero_rpow_of_pos (by positivity)
  have hGm : AEStronglyMeasurable G :=
    ((Real.continuous_rpow_const hQe0.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (toL2 v)).norm).indicator (measurableSet_squareNbhd R n)
  have hGmem : MemLp G (ENNReal.ofReal 8) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      ENNReal.ofReal_ne_top hGm, ENNReal.toReal_ofReal (by norm_num), hG8]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ?_ hsob)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hXs_fin
  have hcheb := rpow_mul_volume_le_maxFun hCM hGmem hA
  rw [hG8] at hcheb
  have hcheb2 := ENNReal.rpow_le_rpow (hcheb.trans (mul_le_mul_right (mul_le_mul_right hsob _) _))
    hr0.le
  have e1 : ((T ^ Qe) ^ (8 : ℝ) * volume A) ^ r = T ^ 2 * volume A ^ r := by
    have : Qe * (8 * r) = 2 := by rw [hQe, hr]; field_simp; ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, this,
      ENNReal.rpow_two]
  have e2 : (c ^ (8 : ℝ) * (ENNReal.ofReal CM ^ (8 : ℝ) * Xs ^ (8 * Qe / 2))) ^ r =
      c ^ (8 * r) * (ENNReal.ofReal CM ^ (8 * r) * Xs) := by
    have : 8 * Qe / 2 * r = 1 := by rw [hQe, hr]; field_simp; ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, this, ENNReal.rpow_one]
  rw [e1, e2] at hcheb2
  exact hcheb2

/-- If the average of `|u|` is at least `λ` and that of `|u − f|` is below `λ/2`, the average
of `|f|` exceeds `λ/2`. -/
theorem half_lt_lintegral_of_sub {μ : Plane → ℝ} (hμm : Measurable μ) {u f : Plane → ℝ}
    (hf : AEMeasurable f) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : ENNReal.ofReal lam ≤ ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y‖ₑ)
    (h3 : ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y - f y‖ₑ < ENNReal.ofReal (lam / 2)) :
    ENNReal.ofReal (lam / 2) < ∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ := by
  have hfm : AEMeasurable fun y => ENNReal.ofReal (μ y) * ‖f y‖ₑ :=
    (ENNReal.measurable_ofReal.comp hμm).aemeasurable.mul hf.eNorm
  have h2 : ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y‖ₑ ≤
      (∫⁻ y, ENNReal.ofReal (μ y) * ‖f y‖ₑ) + ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y - f y‖ₑ := by
    refine le_trans (lintegral_mono fun y => ?_)
      (lintegral_add_left' hfm fun y => ENNReal.ofReal (μ y) * ‖u y - f y‖ₑ).le
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    calc ‖u y‖ₑ = ‖f y + (u y - f y)‖ₑ := by ring_nf
      _ ≤ ‖f y‖ₑ + ‖u y - f y‖ₑ := eNorm_add_le _ _
  by_contra hcon
  push Not at hcon
  have h4 : ENNReal.ofReal lam < ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) :=
    calc ENNReal.ofReal lam ≤ _ := h1.trans h2
      _ ≤ ENNReal.ofReal (lam / 2) + ∫⁻ y, ENNReal.ofReal (μ y) * ‖u y - f y‖ₑ :=
          add_le_add hcon le_rfl
      _ < ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h3
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h4
  exact lt_irrefl _ h4

/-- Points of `B(x_j, 1/a)` for a disk `B(x_j, Λ/a)` meeting `Q` are within `D + R₀ + 3` of any
`x` at distance `D` from `Q`. -/
theorem dist_le_of_meet {n : Fin 2 → ℤ} {x xj w₀ y : Plane} {a Λ R₀ : ℝ} (ha : 1 ≤ a)
    (haR : Λ / a ≤ R₀) (hw₀Q : w₀ ∈ unitSquare n) (hw₀B : w₀ ∈ ball xj (Λ / a))
    (hy : dist y xj < 1 / a) :
    dist y x ≤ infDist x (unitSquare n) + R₀ + 3 := by
  have hd := Oneside.infDist_unitSquare_ge hw₀Q x
  have hd2 : dist xj w₀ < Λ / a := by rw [dist_comm]; exact hw₀B
  have h1a : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
  have h4 := dist_triangle4 y xj w₀ x
  rw [dist_comm w₀ x] at h4
  linarith

/-- The enlarged disk `B(x_j, (Λ+1)/a)` about a disk `B(x_j, Λ/a)` meeting `Q` lies in `Q⁺`. -/
theorem ball_subset_squareNbhd {n : Fin 2 → ℤ} {xj y : Plane} {a Λ R₀ : ℝ} (ha : 1 ≤ a)
    (haR : Λ / a ≤ R₀) (hyQ : y ∈ unitSquare n) (hyB : y ∈ ball xj (Λ / a)) :
    ball xj ((Λ + 1) / a) ⊆ squareNbhd (⌈2 * R₀⌉₊ + 2) n := by
  intro z hz
  refine mem_squareNbhd_of_dist hyQ ?_
  have ha0 : 0 < a := by linarith
  have h1 : dist y z ≤ dist y xj + dist xj z := dist_triangle _ _ _
  have h2 : dist y xj < Λ / a := hyB
  have h3 : dist xj z < (Λ + 1) / a := by rw [dist_comm]; exact hz
  have h1a : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have h4 : (Λ + 1) / a = Λ / a + 1 / a := add_div _ _ _
  have h5 : (2 * R₀ : ℝ) ≤ ⌈2 * R₀⌉₊ := Nat.le_ceil _
  push_cast
  linarith

theorem ofReal_mul_eq_div_mul {x g : ℝ} (hx : 0 ≤ x) (hg : 0 < g) (I : ℝ≥0∞) :
    ENNReal.ofReal x * I = ENNReal.ofReal (x / g) * (ENNReal.ofReal g * I) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hx hg.le), div_mul_cancel₀ x hg.ne']

/-! ### The local estimate -/

open Classical in
/-- **The local estimate** (paper, lines 1387–1398), with the explicit constant
`K = A c₁^{−2} e^{2a(R₀+3)} (1 + a(R₀+3)) (1 + (Λ+1)² M²)/g`. -/
theorem local_estimate : ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type*} (g : ℝ), 0 < g → g ≤ 1 →
    ∀ (F' : Finset ι) (X : ι → Plane) (a : ι → ℝ) (μ : ι → Plane → ℝ) (M Λ R₀ : ℝ),
    0 < M → 0 ≤ Λ → 0 ≤ R₀ → (∀ j ∈ F', 1 ≤ a j) → (∀ j ∈ F', Λ / a j ≤ R₀) →
    (∀ j ∈ F', Measurable (μ j)) → (∀ j ∈ F', ∀ y, 0 ≤ μ j y) →
    (∀ j ∈ F', ∫⁻ y, ENNReal.ofReal (μ j y) = 1) →
    (∀ j ∈ F', ∀ y, μ j y ≠ 0 → dist y (X j) < 1 / a j) →
    (∀ j ∈ F', eLpNorm (μ j) (ENNReal.ofReal (1 + g)) volume ≤
      ENNReal.ofReal (M * a j ^ (2 * g / (1 + g)))) →
    ∀ (Xi : Plane) (ai c₁ : ℝ), 0 < ai → 0 < c₁ →
    ∀ u : Plane → ℝ, AEMeasurable u → (∀ y, c₁ * Lfun (ai * dist y Xi) ≤ u y) →
    ∀ (v : H1) (n : Fin 2 → ℤ),
      volume (unitSquare n ∩ ⋃ j ∈ F', ball (X j) (Λ / a j)) ^ (g / (4 * (1 + g))) *
          ENNReal.ofReal (Lfun (ai * infDist Xi (unitSquare n)) ^ 2) ≤
        ENNReal.ofReal (A * (c₁⁻¹ ^ 2 * Real.exp (2 * (ai * (R₀ + 3))) * (1 + ai * (R₀ + 3))) *
            (1 + (Λ + 1) ^ 2 * M ^ 2) / g) *
          (∑ e ∈ boxOffsets (⌈2 * R₀⌉₊ + 2), ENNReal.ofReal ((∫ y in bigSquare (n + e),
              toL2 v y ^ 2) + ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2) +
            ∑ j ∈ F', if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
              ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0) := by
  obtain ⟨CM, hCM0, hCM⟩ := eLpNorm_maxFun_le
  obtain ⟨CS, hCS0, hCS⟩ := local_sobolev
  refine ⟨4 * (1 + 256 * Real.pi * (max 1 CM * CS)), by positivity, ?_⟩
  intro ι g hg hg1 F' X a μ M Λ R₀ hM hΛ hR₀ ha1 haR hμm hμ0 hμ1 hμs hμp Xi ai c₁ hai hc₁ u hu
    hulow v n
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = g / (4 * (1 + g)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ai * (R₀ + 3) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c₁⁻¹ ^ 2 * Real.exp (2 * W) * (1 + W) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = max 1 CM * CS := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Λ + 1) ^ 2 * M ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = infDist Xi (unitSquare n) := ⟨_, rfl⟩
  rw [← hr, ← hW, ← hκ, ← hP, ← hY, ← hD]
  have hr0 : 0 < r := by rw [hr]; positivity
  have h8r : 8 * r ≤ 1 := by
    rw [hr, mul_div_assoc', div_le_one (by positivity)]; linarith only [hg1]
  have hD0 : 0 ≤ D := by rw [hD]; exact infDist_nonneg
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = c₁ * Lfun (ai * D + W) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact mul_pos hc₁ (Lfun_pos (by positivity))
  have hLκ : Lfun (ai * D) ^ 2 ≤ κ * lam ^ 2 := by
    have h := Lfun_sq_le_add (mul_nonneg hai.le hD0) hW0
    calc Lfun (ai * D) ^ 2 ≤ Real.exp (2 * W) * (1 + W) * Lfun (ai * D + W) ^ 2 := h
      _ = κ * lam ^ 2 := by rw [hκ, hlam]; field_simp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (1 + 256 * Real.pi * P) * κ * (1 + Y) / g := ⟨_, rfl⟩
  rw [← hK]
  have hK1 : 4 * κ / g ≤ K := by
    rw [hK]
    refine div_le_div_of_nonneg_right ?_ hg.le
    have h1 : 1 ≤ 1 + 256 * Real.pi * P := le_add_of_nonneg_right (by positivity)
    have h2 : 1 ≤ 1 + Y := le_add_of_nonneg_right hY0
    calc 4 * κ = 4 * 1 * κ * 1 := by ring
      _ ≤ 4 * (1 + 256 * Real.pi * P) * κ * (1 + Y) := by gcongr
  have hK2 : 4 * κ * (4 * Real.pi * Y) * max 1 CM * (CS * 16 / g) ≤ K := by
    rw [hK]
    have e : 4 * κ * (4 * Real.pi * Y) * max 1 CM * (CS * 16 / g) =
        1 * (256 * Real.pi * P) * κ * Y / g := by
      rw [hP]; field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hg.le
    have h0 : (1 : ℝ) ≤ 4 := by norm_num
    have h1 : 256 * Real.pi * P ≤ 1 + 256 * Real.pi * P := le_add_of_nonneg_left zero_le_one
    have h2 : Y ≤ 1 + Y := le_add_of_nonneg_left zero_le_one
    gcongr
  set V := volume (unitSquare n ∩ ⋃ j ∈ F', ball (X j) (Λ / a j)) with hV
  set Bsob := ∑ e ∈ boxOffsets (⌈2 * R₀⌉₊ + 2), ENNReal.ofReal ((∫ y in bigSquare (n + e),
    toL2 v y ^ 2) + ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2) with hBsob
  set Bq := ∑ j ∈ F', if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
    ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0 with hBq
  have hstart : V ^ r * ENNReal.ofReal (Lfun (ai * D) ^ 2) ≤
      ENNReal.ofReal (4 * κ) * (ENNReal.ofReal (lam / 2) ^ 2 * V ^ r) := by
    calc V ^ r * ENNReal.ofReal (Lfun (ai * D) ^ 2) ≤ V ^ r * ENNReal.ofReal (κ * lam ^ 2) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hLκ) _
      _ = ENNReal.ofReal (4 * κ) * (ENNReal.ofReal (lam / 2) ^ 2 * V ^ r) := by
          rw [← ENNReal.ofReal_pow (by positivity), mul_comm (V ^ r), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  -- the averages of `u` over the disks meeting `Q` are at least `λ`
  have hAu : ∀ j ∈ F', (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty →
      ENNReal.ofReal lam ≤ ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y‖ₑ := by
    rintro j hj ⟨w₀, hw₀Q, hw₀B⟩
    refine ofReal_le_lintegral_mul (hμ1 j hj) fun y hy => ?_
    have hdist := dist_le_of_meet (x := Xi) (ha1 j hj) (haR j hj) hw₀Q hw₀B (hμs j hj y hy)
    rw [← hD] at hdist
    refine le_trans ?_ (hulow y)
    rw [hlam]
    refine mul_le_mul_of_nonneg_left (Lfun_anti (by positivity) ?_) hc₁.le
    calc ai * dist y Xi ≤ ai * (D + R₀ + 3) := mul_le_mul_of_nonneg_left hdist hai.le
      _ = ai * D + W := by rw [hW]; ring
  by_cases hcase : ∃ j ∈ F', (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty ∧
      ENNReal.ofReal (lam / 2) ≤ ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ
  · -- one disk carries a large average of `|u − v|`
    obtain ⟨j, hj, hmeet, hge⟩ := hcase
    have hCSj := lintegral_mul_enorm_sq_le (hμm j hj) (hμ0 j hj) (hμ1 j hj)
      (hu.sub (Lp.aestronglyMeasurable (toL2 v)).aemeasurable)
    have hBqj : ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 ≤ Bq := by
      rw [hBq]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
        if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
          ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0)
        (fun _ _ => zero_le) hj)
      simp only [hmeet, ↓reduceIte]
    have hVr : V ^ r ≤ 1 := by
      refine ENNReal.rpow_le_one ?_ hr0.le
      calc V ≤ volume (unitSquare n) := measure_mono inter_subset_left
        _ = 1 := Oneside.volume_unitSquare n
    have hsq : ENNReal.ofReal (lam / 2) ^ 2 * V ^ r ≤
        (∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2) * 1 :=
      mul_le_mul' ((pow_le_pow_left₀ zero_le hge 2).trans hCSj) hVr
    calc V ^ r * ENNReal.ofReal (Lfun (ai * D) ^ 2)
        ≤ ENNReal.ofReal (4 * κ) * (ENNReal.ofReal (lam / 2) ^ 2 * V ^ r) := hstart
      _ ≤ ENNReal.ofReal (4 * κ) * ((∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2) * 1) :=
          mul_le_mul_right hsq _
      _ = ENNReal.ofReal (4 * κ / g) *
            (ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2) := by
          rw [mul_one]; exact ofReal_mul_eq_div_mul (by positivity) hg _
      _ ≤ ENNReal.ofReal K * (Bsob + Bq) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hK1) (hBqj.trans le_add_self)
  · -- every disk meeting `Q` carries a large average of `|v|`
    push Not at hcase
    obtain ⟨cT, hcT⟩ : ∃ cT : ℝ, cT = 4 * Real.pi * (Λ + 1) ^ 2 * M ^ ((1 + g) / g) := ⟨_, rfl⟩
    have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
    have hkey : ∀ y ∈ unitSquare n ∩ ⋃ j ∈ F', ball (X j) (Λ / a j),
        ENNReal.ofReal (lam / 2) ^ ((1 + g) / g) ≤ ENNReal.ofReal cT *
          maxFun ((squareNbhd (⌈2 * R₀⌉₊ + 2) n).indicator
            fun z => ‖toL2 v z‖ ^ ((1 + g) / g)) y := by
      rintro y ⟨hyQ, hyΩ⟩
      rw [mem_iUnion₂] at hyΩ
      obtain ⟨j, hj, hyB⟩ := hyΩ
      have hmeet : (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty := ⟨y, hyQ, hyB⟩
      have hv2 := half_lt_lintegral_of_sub (hμm j hj)
        (Lp.aestronglyMeasurable (toL2 v)).aemeasurable hlam0.le (hAu j hj hmeet)
        (hcase j hj hmeet)
      rw [hcT]
      exact rpow_le_maxFun_of_lt hg (hμm j hj) (hμ0 j hj) (ha1 j hj) hM hΛ (hμs j hj) (hμp j hj)
        (Lp.aestronglyMeasurable (toL2 v)).aemeasurable
        (ball_subset_squareNbhd (ha1 j hj) (haR j hj) hyQ hyB) hv2 hyB
    have hmain := sq_mul_rpow_volume_le hCM hCS hg v (⌈2 * R₀⌉₊ + 2) n hkey
    rw [← hr] at hmain
    have hcT8 : ENNReal.ofReal cT ^ (8 * r) ≤ ENNReal.ofReal (4 * Real.pi * Y) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hcT0 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : 1 ≤ 4 * Real.pi * (Λ + 1) ^ 2 := by
        have h1 : 1 ≤ (Λ + 1) ^ 2 := one_le_pow₀ (by linarith only [hΛ])
        have h2 : 1 ≤ 4 * Real.pi := by linarith only [Real.pi_gt_three]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ 4 * Real.pi * (Λ + 1) ^ 2 := by gcongr
      have hM8 : (M ^ ((1 + g) / g)) ^ (8 * r) = M ^ 2 := by
        rw [← Real.rpow_mul hM.le, show (1 + g) / g * (8 * r) = 2 by rw [hr]; field_simp; ring,
          Real.rpow_two]
      rw [hcT, Real.mul_rpow (by positivity) (by positivity), hM8, hY]
      calc (4 * Real.pi * (Λ + 1) ^ 2) ^ (8 * r) * M ^ 2
          ≤ (4 * Real.pi * (Λ + 1) ^ 2) ^ (1 : ℝ) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb h8r) (by positivity)
        _ = 4 * Real.pi * ((Λ + 1) ^ 2 * M ^ 2) := by rw [Real.rpow_one]; ring
    have hCM8 : ENNReal.ofReal CM ^ (8 * r) ≤ ENNReal.ofReal (max 1 CM) := by
      calc ENNReal.ofReal CM ^ (8 * r) ≤ ENNReal.ofReal (max 1 CM) ^ (8 * r) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity)
        _ ≤ ENNReal.ofReal (max 1 CM) ^ (1 : ℝ) := by
            refine ENNReal.rpow_le_rpow_of_exponent_le ?_ h8r
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        _ = ENNReal.ofReal (max 1 CM) := ENNReal.rpow_one _
    have hXs_eq : ∑ e ∈ boxOffsets (⌈2 * R₀⌉₊ + 2), ENNReal.ofReal (CS * (8 * ((1 + g) / g)) *
        ((∫ y in bigSquare (n + e), toL2 v y ^ 2) + ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2)) =
        ENNReal.ofReal (CS * (8 * ((1 + g) / g))) * Bsob := by
      rw [hBsob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [hXs_eq] at hmain
    have hQe16 : CS * (8 * ((1 + g) / g)) ≤ CS * 16 / g := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCS0.le
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hg]
      linarith only [hg1]
    have hfin : ENNReal.ofReal (lam / 2) ^ 2 * V ^ r ≤ ENNReal.ofReal (4 * Real.pi * Y) *
        (ENNReal.ofReal (max 1 CM) * (ENNReal.ofReal (CS * 16 / g) * Bsob)) :=
      hmain.trans (mul_le_mul' hcT8 (mul_le_mul' hCM8
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hQe16) _)))
    calc V ^ r * ENNReal.ofReal (Lfun (ai * D) ^ 2)
        ≤ ENNReal.ofReal (4 * κ) * (ENNReal.ofReal (lam / 2) ^ 2 * V ^ r) := hstart
      _ ≤ ENNReal.ofReal (4 * κ) * (ENNReal.ofReal (4 * Real.pi * Y) *
            (ENNReal.ofReal (max 1 CM) * (ENNReal.ofReal (CS * 16 / g) * Bsob))) :=
          mul_le_mul_right hfin _
      _ = ENNReal.ofReal (4 * κ * (4 * Real.pi * Y) * max 1 CM * (CS * 16 / g)) * Bsob := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * κ * (4 * Real.pi * Y) * max 1 CM),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * κ * (4 * Real.pi * Y)),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * κ)]
          ring
      _ ≤ ENNReal.ofReal K * (Bsob + Bq) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hK2) le_self_add

end LTSmallExp.Comparison.Cubes
