import LTSmallExp.Disks.WellPoleForms
import LTSmallExp.Variation.Sources

/-!
# A core of norm almost one, and lowering its momentum

Let `Z` be a potential, `x_1, …, x_m` points with `|x_i - x_j| ≥ c_sep` for `i ≠ j`,
`C_i = Z 1_{B(x_i,d)}` and `R = Z - Σ_i C_i`.

* **A core of norm almost one** (`exists_norm_core_ge`). Let `ρ > 0`, `2ρ + 2d ≤ c_sep`,
  `‖B_Z(1)‖ ≥ 1`, `R ≤ δ` a.e. on each `B(x_i, 2ρ + d)`, `‖B_R(1)‖ ≤ 1 - θ` and
  `∫ G₁(y - z) (1 - w_ρ(y, z)) Z(z) dz ≤ E < θ` for all `y`. Then for every `η > 0` there is `i`
  with

    ‖B_{C_i}(1)‖ ≥ 1 - (E + δ + η).

  Indeed, a disk `B(y, ρ)` meets at most one core disk `B(x_i, d)`; so either
  `Z 1_{B(y,ρ)} ≤ R`, or `Z 1_{B(y,ρ)} ≤ C_i + R 1_{B(y,ρ)}` with `R 1_{B(y,ρ)} ≤ δ` a.e., and
  `‖B_{R 1_{B(y,ρ)}}(1)‖ ≤ δ`. The averaging lemma gives
  `1 ≤ ‖B_Z(1)‖ ≤ sup_y ‖B_{Z 1_{B(y,ρ)}}(1)‖ + E`.

* **Lowering the momentum** (`inner_bsMul_core_ge`, `lt_pole_core`). Let `C = Z 1_{B(y,d)}`,
  `0 < c ≤ 1`, `2d ≤ log(1/c)` and `κ = (2π)⁻¹ (log(1/c) - 2d) ≥ 0`. Since `G_c - G₁ ≥ κ` on
  differences of points of `B(y, d)`, for `0 ≤ v ∈ L²`

    ⟪B_C(c) v, v⟫ ≥ ⟪B_C(1) v, v⟫ + κ ⟪√C, v⟫².

  If `‖B_C(1)‖ ≤ 1`, `‖P B_C(1) P‖ ≤ ν` (`P` the projection onto `√C^⊥`) and `0 ≤ a < ‖B_C(1)‖`,
  pick `0 ≤ v` with `⟪B_C(1) v, v⟫ > a ‖v‖²` and split `v = u + w` with `u ∥ √C`, `w ⊥ √C`:
  with `M = ∫ C = ‖√C‖²`, positivity gives `a ‖v‖² < 2 ⟪√C, v⟫² / M + 2ν ‖v‖²`. Hence, if
  `a + κ (a/2 - ν) M ≥ 1`, then `⟪B_C(c) v, v⟫ > ‖v‖²`, so `‖B_C(c)‖ > 1` and
  `c < k₁(C)`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul bsKernel freeKernel L2)

/-- **A core of norm almost one**: if `‖B_Z(1)‖ ≥ 1`, the remainder is at most `δ` near the
centers and has `‖B_R(1)‖ ≤ 1 - θ`, and the far part of the averaged kernel is at most `E < θ`,
then `‖B_{C_i}(1)‖ ≥ 1 - (E + δ + η)` for some `i`. -/
theorem exists_norm_core_ge {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z)
    (hZ1 : 1 ≤ ‖bsMul Z 1‖) {m : ℕ} {x : Fin m → Plane} {d ρ csep δ θ E η : ℝ}
    (hρ : 0 < ρ) (hcsep : 2 * ρ + 2 * d ≤ csep)
    (hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) (hδ : 0 ≤ δ)
    (hsmall : ∀ i, ∀ᵐ z, dist z (x i) < 2 * ρ + d → diffuse Z x d z ≤ δ)
    (hdiff : ‖bsMul (diffuse Z x d) 1‖ ≤ 1 - θ)
    (hE : ∀ y, ∫ z, freeKernel 1 (y - z) * (1 - overlap ρ y z) * Z z ≤ E)
    (hEθ : E < θ) (hη : 0 < η) :
    ∃ i, 1 - (E + δ + η) ≤ ‖bsMul (core Z (x i) d) 1‖ := by
  have hdisj : ∀ i j, i ≠ j → 2 * d ≤ dist (x i) (x j) := fun i j hij =>
    le_trans (by linarith) (hsep i j hij)
  have hR : IsPot γ (diffuse Z x d) := isPot_diffuse hZ hdisj
  by_contra hcon
  push Not at hcon
  have hS : ∀ y, ‖bsMul ((ball y ρ).indicator Z) 1‖ ≤ max (1 - θ) (1 - E - η) := by
    intro y
    by_cases hy : ∃ i, dist y (x i) < ρ + d
    · obtain ⟨i, hi⟩ := hy
      have hfar : ∀ j, j ≠ i → ∀ z ∈ ball y ρ, core Z (x j) d z = 0 := by
        intro j hj z hz
        refine Set.indicator_of_notMem (fun hzj => ?_) Z
        have h1 := hsep i j (Ne.symm hj)
        have h2 := mem_ball.1 hz
        have h3 := mem_ball.1 hzj
        have h4 := dist_triangle (x i) y (x j)
        have h5 := dist_triangle y z (x j)
        rw [dist_comm] at hi
        rw [dist_comm y z] at h5
        linarith
      have hle : ∀ z, (ball y ρ).indicator Z z ≤
          (core Z (x i) d + (ball y ρ).indicator (diffuse Z x d)) z := by
        intro z
        by_cases hz : z ∈ ball y ρ
        · have hs : ∑ j, core Z (x j) d z = core Z (x i) d z :=
            Finset.sum_eq_single i (fun j _ hj => hfar j hj z hz) (by simp)
          rw [Set.indicator_of_mem hz, Pi.add_apply, Set.indicator_of_mem hz, diffuse_apply, hs]
          linarith
        · rw [Set.indicator_of_notMem hz, Pi.add_apply, Set.indicator_of_notMem hz, add_zero]
          exact core_nonneg hZ.nonneg _ _ z
      have hCi : IsPot γ (core Z (x i) d) := isPot_core hZ (x i) d
      have hR' : IsPot γ ((ball y ρ).indicator (diffuse Z x d)) :=
        hR.indicator measurableSet_ball
      have hae : ∀ᵐ z, (ball y ρ).indicator (diffuse Z x d) z ≤ δ := by
        filter_upwards [hsmall i] with z hz
        by_cases hzb : z ∈ ball y ρ
        · rw [Set.indicator_of_mem hzb]
          refine hz ?_
          have h2 := mem_ball.1 hzb
          have h5 := dist_triangle z y (x i)
          linarith
        · rw [Set.indicator_of_notMem hzb]
          exact hδ
      calc ‖bsMul ((ball y ρ).indicator Z) 1‖
          ≤ ‖bsMul (core Z (x i) d + (ball y ρ).indicator (diffuse Z x d)) 1‖ :=
            norm_bsMul_mono hγ (hZ.indicator measurableSet_ball) (hCi.add hR') hle one_pos
        _ ≤ ‖bsMul (core Z (x i) d) 1‖ + ‖bsMul ((ball y ρ).indicator (diffuse Z x d)) 1‖ :=
            norm_bsMul_add_le hγ hCi hR' one_pos
        _ ≤ (1 - (E + δ + η)) + δ / 1 ^ 2 :=
            add_le_add (hcon i).le (norm_bsMul_le_of_ae_le hγ hR' one_pos hδ hae)
        _ ≤ max (1 - θ) (1 - E - η) := by
            rw [one_pow, div_one]
            exact le_trans (by linarith) (le_max_right _ _)
    · push Not at hy
      have hle : ∀ z, (ball y ρ).indicator Z z ≤ diffuse Z x d z := by
        intro z
        by_cases hz : z ∈ ball y ρ
        · have hs : ∑ j, core Z (x j) d z = 0 := by
            refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hzj => ?_) Z
            have h1 := hy j
            have h2 := mem_ball.1 hz
            have h3 := mem_ball.1 hzj
            have h5 := dist_triangle y z (x j)
            rw [dist_comm y z] at h5
            linarith
          rw [Set.indicator_of_mem hz, diffuse_apply, hs, sub_zero]
        · rw [Set.indicator_of_notMem hz]
          exact diffuse_nonneg hZ.nonneg hdisj z
      exact (norm_bsMul_mono hγ (hZ.indicator measurableSet_ball) hR hle one_pos).trans
        (hdiff.trans (le_max_left _ _))
  have h := norm_bsMul_le_sup_add hγ hZ one_pos hρ hS hE
  rcases le_total (1 - θ) (1 - E - η) with h' | h'
  · rw [max_eq_right h'] at h
    linarith
  · rw [max_eq_left h'] at h
    linarith

/-- A core `Z 1_{B(y,d)}` of a potential is integrable. -/
theorem integrable_core_of_isPot {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane)
    (d : ℝ) : Integrable (core Z y d) :=
  (integrableOn_ball_of_memLp (by linarith) hZ.memLp y d).integrable_indicator measurableSet_ball

/-- **Lowering the momentum on a core**: for `C = Z 1_{B(y,d)}`, `0 < c ≤ 1`, `2d ≤ log(1/c)` and
`v ∈ L²` the class of a measurable `ψ ≥ 0`,
`⟪B_C(c) v, v⟫ ≥ ⟪B_C(1) v, v⟫ + (2π)⁻¹ (log(1/c) - 2d) ⟪√C, v⟫²`. -/
theorem inner_bsMul_core_ge {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane)
    {d c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hL : 2 * d ≤ Real.log (1 / c))
    {ψ : Plane → ℝ} (hψm : Measurable ψ) (hψ : MemLp ψ 2) (hψ0 : ∀ x, 0 ≤ ψ x) {v : L2}
    (hv : hψ.toLp ψ = v) :
    ⟪bsMul (core Z y d) 1 v, v⟫_ℝ +
        (2 * Real.pi)⁻¹ * (Real.log (1 / c) - 2 * d) * ⟪sqrtL2 (core Z y d), v⟫_ℝ ^ 2 ≤
      ⟪bsMul (core Z y d) c v, v⟫_ℝ := by
  set X := core Z y d with hXdef
  have hX : IsPot γ X := isPot_core hZ y d
  have hXint : Integrable X := integrable_core_of_isPot hγ hZ y d
  set κ := (2 * Real.pi)⁻¹ * (Real.log (1 / c) - 2 * d) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg (by positivity) (by linarith)
  set f : Plane → ℝ := fun z => Real.sqrt (X z) * ψ z with hfdef
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (Real.sqrt_nonneg _) (hψ0 z)
  have hfm : Measurable f := hX.measurable.sqrt.mul hψm
  have hfint : Integrable f := by
    refine Integrable.mono' ((hXint.add hψ.integrable_sq).div_const 2) hfm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hf0 z)]
    have h1 := Real.sq_sqrt (hX.nonneg z)
    have h2 := two_mul_le_add_sq (Real.sqrt (X z)) (ψ z)
    rw [h1] at h2
    simp only [Pi.add_apply, hfdef]
    linarith
  have hvψ : (v : Plane → ℝ) =ᵐ[volume] ψ := hv ▸ hψ.coeFn_toLp
  have hq : ⟪sqrtL2 X, v⟫_ℝ = ∫ z, f z := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hX.measurable.aestronglyMeasurable hX.nonneg hXint,
      hvψ] with z h1 h2
    rw [h1, h2]
  have hl : ∫⁻ z, ENNReal.ofReal (f z) = ENNReal.ofReal (∫ z, f z) :=
    (ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hf0)).symm
  have hrank : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (κ * f x * f z) =
      ENNReal.ofReal (κ * (∫ z, f z) ^ 2) := by
    calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal (κ * f x * f z)
        = ∫⁻ x, ENNReal.ofReal (κ * f x) * ∫⁻ z, ENNReal.ofReal (f z) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg hκ (hf0 x))]
      _ = ENNReal.ofReal κ * (∫⁻ z, ENNReal.ofReal (f z)) * ∫⁻ z, ENNReal.ofReal (f z) := by
          have hκf : Measurable fun x => ENNReal.ofReal (κ * f x) :=
            (measurable_const.mul hfm).ennreal_ofReal
          rw [lintegral_mul_const _ hκf]
          congr 1
          rw [← lintegral_const_mul _ hfm.ennreal_ofReal]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul hκ]
      _ = ENNReal.ofReal (κ * (∫ z, f z) ^ 2) := by
          rw [hl, ← ENNReal.ofReal_mul hκ,
            ← ENNReal.ofReal_mul (mul_nonneg hκ (integral_nonneg hf0)), sq, mul_assoc]
  have hpt : ∀ x, ∀ᵐ z, ENNReal.ofReal (ψ x * bsKernel X 1 x z * ψ z) +
      ENNReal.ofReal (κ * f x * f z) ≤ ENNReal.ofReal (ψ x * bsKernel X c x z * ψ z) := by
    intro x
    have hne : ∀ᵐ z : Plane, z ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton x
    filter_upwards [hne] with z hz
    have hnn1 : 0 ≤ ψ x * bsKernel X 1 x z * ψ z :=
      mul_nonneg (mul_nonneg (hψ0 _) (bsKernel_nonneg _ _ _ _)) (hψ0 _)
    rw [← ENNReal.ofReal_add hnn1 (mul_nonneg (mul_nonneg hκ (hf0 x)) (hf0 z))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ u, ψ x * bsKernel X u x z * ψ z = f x * f z * freeKernel u (x - z) := by
      intro u
      simp only [bsKernel, hfdef]
      ring
    rw [e 1, e c]
    by_cases hx : x ∈ ball y d
    · by_cases hz' : z ∈ ball y d
      · have hxz : ‖x - z‖ < 2 * d := by
          rw [← dist_eq_norm]
          have h1 := dist_triangle x y z
          rw [mem_ball] at hx hz'
          rw [dist_comm y z] at h1
          linarith
        have hk := freeKernel_sub_ge hc hc1 (sub_ne_zero.2 hz.symm)
        have hκle : κ ≤ freeKernel c (x - z) - freeKernel 1 (x - z) := by
          refine le_trans ?_ hk
          rw [hκdef]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hκle (mul_nonneg (hf0 x) (hf0 z))]
      · have h0 : f z = 0 := by
          simp only [hfdef, hXdef, core_apply, Set.indicator_of_notMem hz', Real.sqrt_zero,
            zero_mul]
        rw [h0]
        simp
    · have h0 : f x = 0 := by
        simp only [hfdef, hXdef, core_apply, Set.indicator_of_notMem hx, Real.sqrt_zero,
          zero_mul]
      rw [h0]
      simp
  have hm1 : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (ψ p.1 * bsKernel X 1 p.1 p.2 * ψ p.2) :=
    (measurable_mul_bsKernel_mul hX.measurable hψm 1).ennreal_ofReal
  have hmx : Measurable fun x => ∫⁻ z, ENNReal.ofReal (ψ x * bsKernel X 1 x z * ψ z) :=
    hm1.lintegral_prod_right'
  have hint : (∫⁻ x, ∫⁻ z, ENNReal.ofReal (ψ x * bsKernel X 1 x z * ψ z)) +
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (κ * f x * f z) ≤
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (ψ x * bsKernel X c x z * ψ z) := by
    rw [← lintegral_add_left hmx]
    refine lintegral_mono fun x => ?_
    have hmz : Measurable fun z => ENNReal.ofReal (ψ x * bsKernel X 1 x z * ψ z) := by
      have := hm1.comp (measurable_prodMk_left (x := x) (β := Plane))
      exact this
    rw [← lintegral_add_left hmz]
    exact lintegral_mono_ae (hpt x)
  have hpos1 := (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp
    one_pos).inner_nonneg_left v
  have hposc := (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp
    hc).inner_nonneg_left v
  rw [lintegral_bsKernel_eq hγ hX one_pos hψm hψ hψ0, lintegral_bsKernel_eq hγ hX hc hψm hψ hψ0,
    hv, hrank, ← ENNReal.ofReal_add hpos1 (mul_nonneg hκ (sq_nonneg _))] at hint
  rw [hq]
  exact (ENNReal.ofReal_le_ofReal_iff hposc).1 hint

/-- **The pole of a core exceeds `c`**: for `C = Z 1_{B(y,d)}` with `‖B_C(1)‖ ≤ 1`,
`‖P B_C(1) P‖ ≤ ν`, `0 ≤ a < ‖B_C(1)‖`, `2d ≤ log(1/c)` and
`a + (2π)⁻¹ (log(1/c) - 2d) (a/2 - ν) ∫ C ≥ 1`, one has `c < k₁(C)`. -/
theorem lt_pole_core {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) (y : Plane)
    {d ν a c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hL : 2 * d ≤ Real.log (1 / c))
    (hB1 : ‖bsMul (core Z y d) 1‖ ≤ 1) (hneu : neutralNorm (core Z y d) 1 ≤ ν)
    (ha0 : 0 ≤ a) (ha : a < ‖bsMul (core Z y d) 1‖)
    (hkey : 1 ≤ a + (2 * Real.pi)⁻¹ * (Real.log (1 / c) - 2 * d) * (a / 2 - ν) *
      mass (core Z y d)) :
    c < pole (core Z y d) := by
  set X := core Z y d with hXdef
  have hX : IsPot γ X := isPot_core hZ y d
  have hXint : Integrable X := integrable_core_of_isPot hγ hZ y d
  have hBpos := LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp one_pos
  have h0 : ¬ X =ᵐ[volume] 0 := fun h0 => by
    rw [LTFixedRank.Cells.bsMul_eq_zero_of_ae h0, norm_zero] at ha
    linarith
  have hXa : Admissible γ X := hX.admissible h0
  obtain ⟨φ, hφ⟩ : ∃ φ : L2, a * ‖φ‖ ^ 2 < ⟪bsMul X 1 φ, φ⟫_ℝ := by
    by_contra hcon
    push Not at hcon
    have := norm_le_of_inner_le hBpos ha0 hcon
    linarith
  set v : L2 := (Lp.memLp φ).norm.toLp fun z => ‖φ z‖ with hvdef
  have hv : a * ‖v‖ ^ 2 < ⟪bsMul X 1 v, v⟫_ℝ := by
    rw [hvdef, norm_toLp_norm]
    exact hφ.trans_le (inner_bsMul_le_inner_norm hγ hX one_pos φ)
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0, map_zero, inner_zero_left, norm_zero] at hv
    simp at hv
  have hvpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
  set s := sqrtL2 X with hsdef
  set M := mass X with hMdef
  have hsM : ‖s‖ ^ 2 = M := norm_sqrtL2_sq hX.measurable.aestronglyMeasurable hX.nonneg hXint
  set κ := (2 * Real.pi)⁻¹ * (Real.log (1 / c) - 2 * d) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg (by positivity) (by linarith)
  have hM : 0 < M := by
    refine lt_of_le_of_ne (mass_nonneg hX.nonneg) fun hM0 => ?_
    have hM0' : M = 0 := hM0.symm
    rw [hM0', mul_zero, add_zero] at hkey
    linarith
  set q := ⟪s, v⟫_ℝ with hqdef
  set u : L2 := (q / M) • s with hudef
  set w : L2 := v - u with hwdef
  have hw : w ∈ neutral X := by
    rw [mem_neutral_iff, hwdef, hudef, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hsM, ← hqdef, div_mul_cancel₀ _ hM.ne', sub_self]
  have huw : ⟪u, w⟫_ℝ = 0 := by
    rw [hudef, real_inner_smul_left, mem_neutral_iff.1 hw, mul_zero]
  have hvuw : v = u + w := by
    rw [hwdef]
    abel
  have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hvuw, norm_add_sq_real, huw, mul_zero, add_zero]
  have hu : ⟪bsMul X 1 u, u⟫_ℝ ≤ q ^ 2 / M := by
    calc ⟪bsMul X 1 u, u⟫_ℝ ≤ ‖bsMul X 1‖ * ‖u‖ ^ 2 :=
          LTFixedRank.inner_le_norm_mul_sq _ _
      _ ≤ 1 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hB1 (sq_nonneg _)
      _ = q ^ 2 / M := by
        rw [one_mul, hudef, norm_smul, mul_pow, hsM, Real.norm_eq_abs, sq_abs, div_pow]
        field_simp
  have hwB : ⟪bsMul X 1 w, w⟫_ℝ ≤ ν * ‖v‖ ^ 2 := by
    have hν0 : 0 ≤ ν := (neutralNorm_nonneg _ _).trans hneu
    calc ⟪bsMul X 1 w, w⟫_ℝ ≤ neutralNorm X 1 * ‖w‖ ^ 2 := inner_le_neutralNorm_mul_sq hw
      _ ≤ ν * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hneu (sq_nonneg _)
      _ ≤ ν * ‖v‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hν0
        rw [hnorm]
        linarith [sq_nonneg ‖u‖]
  have hsplit : ⟪bsMul X 1 v, v⟫_ℝ ≤ 2 * ⟪bsMul X 1 u, u⟫_ℝ + 2 * ⟪bsMul X 1 w, w⟫_ℝ := by
    rw [hvuw]
    exact inner_add_le_two_mul hBpos u w
  have hqM : (a / 2 - ν) * M * ‖v‖ ^ 2 ≤ q ^ 2 := by
    have h1 : (a / 2 - ν) * ‖v‖ ^ 2 ≤ q ^ 2 / M := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hM.le
    rw [div_mul_cancel₀ _ hM.ne'] at h2
    linarith
  have hlow : ⟪bsMul X 1 v, v⟫_ℝ + κ * q ^ 2 ≤ ⟪bsMul X c v, v⟫_ℝ :=
    inner_bsMul_core_ge hγ hZ y hc hc1 hL (Lp.stronglyMeasurable φ).measurable.norm
      (Lp.memLp φ).norm (fun z => norm_nonneg _) hvdef.symm
  have hfin : ‖v‖ ^ 2 < ⟪bsMul X c v, v⟫_ℝ := by
    calc ‖v‖ ^ 2 ≤ (a + κ * (a / 2 - ν) * M) * ‖v‖ ^ 2 := le_mul_of_one_le_left hvpos.le hkey
      _ = a * ‖v‖ ^ 2 + κ * ((a / 2 - ν) * M * ‖v‖ ^ 2) := by ring
      _ < ⟪bsMul X 1 v, v⟫_ℝ + κ * q ^ 2 :=
          add_lt_add_of_lt_of_le hv (mul_le_mul_of_nonneg_left hqM hκ)
      _ ≤ ⟪bsMul X c v, v⟫_ℝ := hlow
  have hBc : 1 < ‖bsMul X c‖ := by
    have h1 := LTFixedRank.inner_le_norm_mul_sq (bsMul X c) v
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hvpos.le
    linarith
  exact (lt_pole_iff hγ hXa hc).2 hBc

end LTSmallExp.Disks
