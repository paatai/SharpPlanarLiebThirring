import LTSmallExp.Local.Matrix.Schur.CoresAuxOp

/-!
# The cores at complex momentum: the block estimates (`local-matrix.md` §6)

For `Re k > 0`, `|Im k| ≤ Re k` and `|k| ≤ 2`, with `G = 1_{B(x_j, d)} F` and
`I_j(F) = ∫ √Z G` (`coreInt`):

* `norm_diskC_bsC_diskC_off_le` (between cores, `i ≠ j`): on `B(x_i, d)` the field of `G` is
  `(√(4πg)/(2π)) K₀(k D_ij) I_j(F) w_i` up to `4 g δ_ij ‖G‖`, `δ_ij = 80 e^{-(Re k) D_ij/4} d/csep`;
* `norm_diskC_bsC_diskC_diag_le` (on a core): `1_{B_i} B_Z(k) G = B_{C_i}(p_i) G +
  (√(4πg)/(2π)) (log p_i - log k) I_i(F) w_i` up to `8 C g d ‖G‖`;
* `exists_norm_bsC_coreAt_sub_le`: on inputs neutral on the core `i`, `B_{C_i}(p_i)` is a multiple
  of `w_i` up to `ν ‖G‖` (real and imaginary parts, neutral norm `≤ ν`);
* `norm_gram_off_le`, `norm_gram_diag_le`: the entries of the charge block,
  `(2g)⁻¹ ⟪ζ_i, A ζ_j⟫ = K₀(k D_ij) + O(4 δ_ij)` and `= σ_i - log k + O(8 C d)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local.Schur.CoresAux

open LTFixedRank (L2 L2C bsMul besselK0 besselK0C complexL2 coeFn_complexL2)

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem coeFn_diskC (i : Fin m) (F : L2C) :
    (diskC g b x i F : Plane → ℂ) =ᵐ[volume] (ball (x i) (Disks.coreRad b g)).indicator F :=
  coeFn_restrC _ F

/-- The charge integral `I_j(F) = ∫ √Z 1_{B(x_j, d)} F`. -/
def coreInt (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (j : Fin m) (F : L2C) : ℂ :=
  ∫ y', (√(Z y') : ℂ) * diskC g b x j F y'

theorem sqrt_mul_diskC_ae (j : Fin m) (F : L2C) :
    (fun y => (√(Z y) : ℂ) * diskC g b x j F y) =ᵐ[volume]
      fun y => (√(coreAt g b Z x j y) : ℂ) * diskC g b x j F y := by
  filter_upwards [coeFn_diskC (g := g) (b := b) (x := x) j F] with y hy
  by_cases h : y ∈ ball (x j) (Disks.coreRad b g)
  · rw [Point.coreAt_of_mem h]
  · rw [hy, indicator_of_notMem h, mul_zero, mul_zero]

theorem integrable_sqrt_mul_diskC (hg : 0 < g) (hZ : IsPot g Z) (j : Fin m) (F : L2C) :
    Integrable fun y => (√(Z y) : ℂ) * diskC g b x j F y := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ j
  have h := L2.integrable_inner (𝕜 := ℂ) (complexL2 (sqrtL2 (coreAt g b Z x j)))
    (diskC g b x j F)
  refine (h.congr ?_).congr (sqrt_mul_diskC_ae j F).symm
  filter_upwards [coeFn_complexL2 (sqrtL2 (coreAt g b Z x j)),
    sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg (Point.integrable_coreAt hg hZ j)]
    with y h1 h2
  rw [RCLike.inner_apply', h1, h2, Complex.conj_ofReal]

/-- `|∫ E √Z 1_{B(x_j,d)} F| ≤ ε √(∫ C_j) ‖1_{B(x_j,d)} F‖` when `|E| ≤ ε` on `B(x_j, d)`. -/
theorem norm_integral_mul_diskC_le (hg : 0 < g) (hZ : IsPot g Z) (j : Fin m) (F : L2C)
    {E : Plane → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ᵐ y', y' ∈ ball (x j) (Disks.coreRad b g) → ‖E y'‖ ≤ ε) :
    ‖∫ y', E y' * ((√(Z y') : ℂ) * diskC g b x j F y')‖ ≤
      ε * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖) := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ j
  have hu : MemLp (fun y => ‖diskC g b x j F y‖) 2 volume := (Lp.memLp _).norm
  have hCS := Point.integral_sqrt_mul_abs_le hC.measurable hC.nonneg
    (Point.integrable_coreAt hg hZ j) (hu.toLp _)
  have hnorm : ‖hu.toLp (fun y => ‖diskC g b x j F y‖)‖ = ‖diskC g b x j F‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have heq : (fun y => √(coreAt g b Z x j y) * |(hu.toLp fun y => ‖diskC g b x j F y‖) y|)
      =ᵐ[volume] fun y => √(coreAt g b Z x j y) * ‖diskC g b x j F y‖ := by
    filter_upwards [hu.coeFn_toLp] with y hy
    rw [hy, abs_norm]
  rw [integral_congr_ae heq, hnorm] at hCS
  have hint : Integrable fun y => √(coreAt g b Z x j y) * ‖diskC g b x j F y‖ := by
    refine (integrable_sqrt_mul_diskC (b := b) (x := x) hg hZ j F).norm.congr ?_
    filter_upwards [sqrt_mul_diskC_ae (g := g) (b := b) (Z := Z) (x := x) j F] with y hy
    rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖∫ y', E y' * ((√(Z y') : ℂ) * diskC g b x j F y')‖ ≤
      ∫ y', ε * (√(coreAt g b Z x j y') * ‖diskC g b x j F y'‖) := by
        refine norm_integral_le_of_norm_le (hint.const_mul ε) ?_
        filter_upwards [hE, coeFn_diskC (g := g) (b := b) (x := x) j F] with y hy1 hy2
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        by_cases h : y ∈ ball (x j) (Disks.coreRad b g)
        · rw [Point.coreAt_of_mem h]
          exact mul_le_mul_of_nonneg_right (hy1 h) (by positivity)
        · rw [hy2, indicator_of_notMem h, norm_zero, mul_zero, mul_zero]
          positivity
    _ = ε * ∫ y', √(coreAt g b Z x j y') * ‖diskC g b x j F y'‖ := integral_const_mul _ _
    _ ≤ ε * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖) :=
        mul_le_mul_of_nonneg_left hCS hε

/-- `δ_ij = 80 e^{-(Re k) D_ij/4} d/csep`. -/
def offErr (g b csep : ℝ) (x : Fin m → Plane) (k : ℂ) (i j : Fin m) : ℝ :=
  80 * Real.exp (-(k.re * ‖x i - x j‖ / 4)) * (Disks.coreRad b g / csep)

theorem offErr_nonneg (hcsep : 0 < csep) (x : Fin m → Plane) (k : ℂ) (i j : Fin m) :
    0 ≤ offErr g b csep x k i j := by
  unfold offErr
  have := Disks.coreRad_pos b g
  positivity

/-- Between two cores the kernel is constant up to `δ_ij`. -/
theorem norm_besselK0C_between_le (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {k : ℂ} (hk : 0 < k.re) (hki : |k.im| ≤ k.re)
    {i j : Fin m} (hij : i ≠ j) {y y' : Plane} (hy : y ∈ ball (x i) (Disks.coreRad b g))
    (hy' : y' ∈ ball (x j) (Disks.coreRad b g)) :
    ‖besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C (k * (‖x i - x j‖ : ℂ))‖ ≤
      offErr g b csep x k i j := by
  have hsep : csep ≤ ‖x i - x j‖ := by rw [← dist_eq_norm]; exact H.sep i j hij
  have hd0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  have hcsep : 0 < csep := by linarith
  have hD : 0 < ‖x i - x j‖ := by linarith
  rw [mem_ball, dist_eq_norm] at hy hy'
  have hdiff : |‖y - y'‖ - ‖x i - x j‖| ≤ 2 * Disks.coreRad b g := by
    calc |‖y - y'‖ - ‖x i - x j‖| ≤ ‖(y - y') - (x i - x j)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(y - x i) - (y' - x j)‖ := by congr 1; abel
      _ ≤ ‖y - x i‖ + ‖y' - x j‖ := norm_sub_le _ _
      _ ≤ 2 * Disks.coreRad b g := by linarith
  have h1 := (abs_le.1 hdiff).1
  have h := norm_besselK0C_sub_le_of_ge hk hki hD (a := ‖y - y'‖) (b := ‖x i - x j‖)
    (by linarith) (by linarith) (by linarith)
  calc _ ≤ 40 * Real.exp (-(k.re * ‖x i - x j‖ / 4)) *
        (|‖y - y'‖ - ‖x i - x j‖| / ‖x i - x j‖) := h
    _ ≤ 40 * Real.exp (-(k.re * ‖x i - x j‖ / 4)) * (2 * Disks.coreRad b g / csep) := by
        gcongr
    _ = offErr g b csep x k i j := by unfold offErr; ring

/-- The mass factors: `(2π)⁻¹ √(∫ C_i) √(∫ C_j) ≤ 4g` for `ν ≤ 1`. -/
theorem mass_factor_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν ≤ 1) (i j : Fin m) :
    (2 * π)⁻¹ * (√(mass (coreAt g b Z x i)) * √(mass (coreAt g b Z x j))) ≤ 4 * g := by
  have hi := Point.mass_coreAt_le H hg hν i
  have hj := Point.mass_coreAt_le H hg hν j
  have h0 : 0 ≤ mass (coreAt g b Z x i) :=
    integral_nonneg (Point.isPot_coreAt (b := b) (x := x) hZ i).nonneg
  have h0' : 0 ≤ mass (coreAt g b Z x j) :=
    integral_nonneg (Point.isPot_coreAt (b := b) (x := x) hZ j).nonneg
  rw [← Real.sqrt_mul h0]
  have h8 : √(mass (coreAt g b Z x i) * mass (coreAt g b Z x j)) ≤ 8 * π * g := by
    rw [show 8 * π * g = √((8 * π * g) * (8 * π * g)) by
      rw [Real.sqrt_mul_self (by positivity)]]
    exact Real.sqrt_le_sqrt (mul_le_mul hi hj h0' (by positivity))
  calc (2 * π)⁻¹ * √(mass (coreAt g b Z x i) * mass (coreAt g b Z x j)) ≤
      (2 * π)⁻¹ * (8 * π * g) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 4 * g := by field_simp; ring

/-- **Between cores**: `‖1_{B_i} B_Z(k) G - (√(4πg)/(2π)) K₀(k D_ij) I_j(F) w_i‖ ≤ 4 g δ_ij ‖G‖`
for `G = 1_{B_j} F`, `i ≠ j`. -/
theorem norm_diskC_bsC_diskC_off_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1) (hd : 4 * Disks.coreRad b g ≤ csep)
    {k : ℂ} (hk : 0 < k.re) (hki : |k.im| ≤ k.re) {i j : Fin m} (hij : i ≠ j) (F : L2C) :
    ‖diskC g b x i (bsC Z k (diskC g b x j F)) -
        ((((√(4 * π * g) / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖x i - x j‖ : ℂ)) *
          coreInt g b Z x j F) • chargeVecC g b Z x i)‖ ≤
      4 * g * offErr g b csep x k i j * ‖diskC g b x j F‖ := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  have hcsep : 0 < csep := lt_of_lt_of_le (by have := Disks.coreRad_pos b g; linarith) hd
  have hδ0 := offErr_nonneg (g := g) (b := b) hcsep x k i j
  set δ := offErr g b csep x k i j
  set c : ℂ := ((√(4 * π * g) / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖x i - x j‖ : ℂ)) *
    coreInt g b Z x j F
  have h4πg : (0 : ℝ) < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
  have hmain := norm_le_of_ae_le_sqrt hC.nonneg (Point.integrable_coreAt hg hZ i)
    (M := (2 * π)⁻¹ * δ * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖)) (by positivity)
    (diskC g b x i (bsC Z k (diskC g b x j F)) - c • chargeVecC g b Z x i) ?_
  · calc _ ≤ (2 * π)⁻¹ * δ * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖) *
          √(mass (coreAt g b Z x i)) := hmain
      _ = δ * ‖diskC g b x j F‖ *
          ((2 * π)⁻¹ * (√(mass (coreAt g b Z x i)) * √(mass (coreAt g b Z x j)))) := by ring
      _ ≤ δ * ‖diskC g b x j F‖ * (4 * g) :=
          mul_le_mul_of_nonneg_left (mass_factor_le hg hZ H hν i j) (by positivity)
      _ = 4 * g * δ * ‖diskC g b x j F‖ := by ring
  filter_upwards [Lp.coeFn_sub (diskC g b x i (bsC Z k (diskC g b x j F)))
      (c • chargeVecC g b Z x i),
    coeFn_diskC (g := g) (b := b) (x := x) i (bsC Z k (diskC g b x j F)),
    bsC_ae hg hZ hk (diskC g b x j F), ae_integrable_bsC hg hZ hk (diskC g b x j F),
    Lp.coeFn_smul c (chargeVecC g b Z x i), chargeVecC_ae (b := b) (x := x) hg hZ i]
    with y h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h5, Pi.smul_apply, h6, smul_eq_mul]
  by_cases hy : y ∈ ball (x i) (Disks.coreRad b g)
  · rw [indicator_of_mem hy, h3, Point.coreAt_of_mem hy]
    by_cases hZy : Z y = 0
    · simp [hZy]
    · have hint := h4 hZy
      have hconst := integrable_sqrt_mul_diskC (b := b) (x := x) hg hZ j F
      have hsplit : (∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C (k * (‖x i - x j‖ : ℂ))) *
            ((√(Z y') : ℂ) * diskC g b x j F y')) =
          (∫ y', besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x j F y')) -
            besselK0C (k * (‖x i - x j‖ : ℂ)) * coreInt g b Z x j F := by
        rw [coreInt, ← integral_const_mul, ← integral_sub hint (hconst.const_mul _)]
        congr 1
        ext y'
        ring
      have e : ((√(Z y) / (2 * π) : ℝ) : ℂ) *
            (∫ y', besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x j F y')) -
            c * (((√(4 * π * g))⁻¹ * √(Z y) : ℝ) : ℂ) =
          ((√(Z y) / (2 * π) : ℝ) : ℂ) *
            ∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C (k * (‖x i - x j‖ : ℂ))) *
              ((√(Z y') : ℂ) * diskC g b x j F y') := by
        rw [hsplit]
        have hne : ((√(4 * π * g) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4πg.ne'
        have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp only [c]
        push_cast
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb := norm_integral_mul_diskC_le (b := b) (x := x) hg hZ j F
        (E := fun y' => besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C (k * (‖x i - x j‖ : ℂ)))
        hδ0 (Eventually.of_forall fun y' hy' => norm_besselK0C_between_le H hd hk hki hij hy hy')
      calc √(Z y) / (2 * π) * ‖∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) -
            besselK0C (k * (‖x i - x j‖ : ℂ))) * ((√(Z y') : ℂ) * diskC g b x j F y')‖ ≤
          √(Z y) / (2 * π) * (δ * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = √(Z y) * ((2 * π)⁻¹ * δ * (√(mass (coreAt g b Z x j)) * ‖diskC g b x j F‖)) := by
            ring
  · rw [indicator_of_notMem hy, Point.coreAt_of_notMem hy]
    simp

/-- **On a core**: `‖1_{B_i} B_Z(k) G - B_{C_i}(p_i) G - (√(4πg)/(2π)) (log p_i - log k) I_i(F) w_i‖
≤ 8 C g d ‖G‖` for `G = 1_{B_i} F`, `d ≤ 1/4`. -/
theorem norm_diskC_bsC_diskC_diag_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1) (hd1 : Disks.coreRad b g ≤ 1 / 4)
    {CB : ℝ} (hCB : 0 < CB)
    (hCBk : ∀ (k : ℂ) (p r : ℝ), 0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r →
      r ≤ 1 / 2 →
        ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
          CB * r)
    {k : ℂ} (hk : 0 < k.re) (hki : |k.im| ≤ k.re) (hk2 : ‖k‖ ≤ 2) (i : Fin m) (F : L2C) :
    ‖diskC g b x i (bsC Z k (diskC g b x i F)) -
        bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (diskC g b x i F) -
        ((((√(4 * π * g) / (2 * π) : ℝ) : ℂ) *
          ((Real.log (poleAt g b Z x i) : ℂ) - Complex.log k) * coreInt g b Z x i F) •
          chargeVecC g b Z x i)‖ ≤
      8 * CB * g * Disks.coreRad b g * ‖diskC g b x i F‖ := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  have hp := Point.poleAt_pos H i
  have hp1 : poleAt g b Z x i ≤ 1 := H.pole_le_one i
  have hpre : 0 < ((poleAt g b Z x i : ℝ) : ℂ).re := by simpa using hp
  have hd0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  set d := Disks.coreRad b g
  set p := poleAt g b Z x i
  set ε := CB * (2 * d)
  have hε0 : 0 ≤ ε := by positivity
  set c : ℂ := ((√(4 * π * g) / (2 * π) : ℝ) : ℂ) * ((Real.log p : ℂ) - Complex.log k) *
    coreInt g b Z x i F
  have h4πg : (0 : ℝ) < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
  have hmain := norm_le_of_ae_le_sqrt hC.nonneg (Point.integrable_coreAt hg hZ i)
    (M := (2 * π)⁻¹ * ε * (√(mass (coreAt g b Z x i)) * ‖diskC g b x i F‖)) (by positivity)
    (diskC g b x i (bsC Z k (diskC g b x i F)) - bsC (coreAt g b Z x i) (p : ℂ) (diskC g b x i F)
      - c • chargeVecC g b Z x i) ?_
  · calc _ ≤ (2 * π)⁻¹ * ε * (√(mass (coreAt g b Z x i)) * ‖diskC g b x i F‖) *
          √(mass (coreAt g b Z x i)) := hmain
      _ = ε * ‖diskC g b x i F‖ *
          ((2 * π)⁻¹ * (√(mass (coreAt g b Z x i)) * √(mass (coreAt g b Z x i)))) := by ring
      _ ≤ ε * ‖diskC g b x i F‖ * (4 * g) :=
          mul_le_mul_of_nonneg_left (mass_factor_le hg hZ H hν i i) (by positivity)
      _ = 8 * CB * g * d * ‖diskC g b x i F‖ := by ring
  filter_upwards [Lp.coeFn_sub (diskC g b x i (bsC Z k (diskC g b x i F)) -
      bsC (coreAt g b Z x i) (p : ℂ) (diskC g b x i F)) (c • chargeVecC g b Z x i),
    Lp.coeFn_sub (diskC g b x i (bsC Z k (diskC g b x i F)))
      (bsC (coreAt g b Z x i) (p : ℂ) (diskC g b x i F)),
    coeFn_diskC (g := g) (b := b) (x := x) i (bsC Z k (diskC g b x i F)),
    bsC_ae hg hZ hk (diskC g b x i F), ae_integrable_bsC hg hZ hk (diskC g b x i F),
    bsC_ae hg hC hpre (diskC g b x i F), ae_integrable_bsC hg hC hpre (diskC g b x i F),
    Lp.coeFn_smul c (chargeVecC g b Z x i), chargeVecC_ae (b := b) (x := x) hg hZ i]
    with y h1 h1' h2 h3 h4 h3' h4' h5 h6
  rw [h1, Pi.sub_apply, h1', Pi.sub_apply, h2, h5, Pi.smul_apply, h6, smul_eq_mul, h3']
  by_cases hy : y ∈ ball (x i) d
  · rw [indicator_of_mem hy, h3, Point.coreAt_of_mem hy]
    by_cases hZy : Z y = 0
    · simp [hZy]
    · have hCy : coreAt g b Z x i y ≠ 0 := by rwa [Point.coreAt_of_mem hy]
      have hint := h4 hZy
      have hint' := h4' hCy
      have hconst := integrable_sqrt_mul_diskC (b := b) (x := x) hg hZ i F
      have hcore : (fun y' => besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) *
            ((√(coreAt g b Z x i y') : ℂ) * diskC g b x i F y')) =ᵐ[volume]
          fun y' => besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) *
            ((√(Z y') : ℂ) * diskC g b x i F y') := by
        filter_upwards [sqrt_mul_diskC_ae (g := g) (b := b) (Z := Z) (x := x) i F] with y' hy'
        rw [hy']
      rw [integral_congr_ae hcore]
      have hint'' := hint'.congr hcore
      have hsplit : (∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) -
              besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) - ((Real.log p : ℂ) - Complex.log k)) *
            ((√(Z y') : ℂ) * diskC g b x i F y')) =
          (∫ y', besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y')) -
            (∫ y', besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y')) -
            ((Real.log p : ℂ) - Complex.log k) * coreInt g b Z x i F := by
        have hfg : Integrable fun y' =>
            besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y') -
              besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y') :=
          hint.sub hint''
        have hA : (∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) -
              besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) - ((Real.log p : ℂ) - Complex.log k)) *
            ((√(Z y') : ℂ) * diskC g b x i F y')) =
            ∫ y', ((besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y') -
              besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y')) -
              ((Real.log p : ℂ) - Complex.log k) * ((√(Z y') : ℂ) * diskC g b x i F y')) := by
          congr 1
          ext y'
          ring
        rw [hA, integral_sub hfg (hconst.const_mul _), integral_sub hint hint'',
          integral_const_mul, coreInt]
      have e : ((√(Z y) / (2 * π) : ℝ) : ℂ) *
            (∫ y', besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y')) -
            ((√(Z y) / (2 * π) : ℝ) : ℂ) *
            (∫ y', besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) * ((√(Z y') : ℂ) * diskC g b x i F y')) -
            c * (((√(4 * π * g))⁻¹ * √(Z y) : ℝ) : ℂ) =
          ((√(Z y) / (2 * π) : ℝ) : ℂ) *
            ∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) -
              ((Real.log p : ℂ) - Complex.log k)) * ((√(Z y') : ℂ) * diskC g b x i F y') := by
        rw [hsplit]
        have hne : ((√(4 * π * g) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4πg.ne'
        have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp only [c]
        push_cast
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hne : ∀ᵐ y' ∂(volume : Measure Plane), y' ≠ y := by
        rw [ae_iff]
        simp
      have hb := norm_integral_mul_diskC_le (b := b) (x := x) hg hZ i F
        (E := fun y' => besselK0C (k * (‖y - y'‖ : ℂ)) - besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) -
          ((Real.log p : ℂ) - Complex.log k)) hε0 (by
          filter_upwards [hne] with y' hyy' hy'
          rw [mem_ball, dist_eq_norm] at hy hy'
          have hr0 : 0 < ‖y - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyy'))
          have hr : ‖y - y'‖ ≤ 2 * d := by
            calc ‖y - y'‖ = ‖(y - x i) - (y' - x i)‖ := by congr 1; abel
              _ ≤ ‖y - x i‖ + ‖y' - x i‖ := norm_sub_le _ _
              _ ≤ 2 * d := by linarith
          calc _ ≤ CB * ‖y - y'‖ := hCBk k p ‖y - y'‖ hk hki hk2 hp (by linarith) hr0
                (by linarith)
            _ ≤ ε := mul_le_mul_of_nonneg_left hr hCB.le)
      calc √(Z y) / (2 * π) * ‖∫ y', (besselK0C (k * (‖y - y'‖ : ℂ)) -
            besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) - ((Real.log p : ℂ) - Complex.log k)) *
            ((√(Z y') : ℂ) * diskC g b x i F y')‖ ≤
          √(Z y) / (2 * π) * (ε * (√(mass (coreAt g b Z x i)) * ‖diskC g b x i F‖)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = √(Z y) * ((2 * π)⁻¹ * ε * (√(mass (coreAt g b Z x i)) * ‖diskC g b x i F‖)) := by
            ring
  · rw [indicator_of_notMem hy, Point.coreAt_of_notMem hy]
    simp

/-! ### Neutral inputs on a core -/

/-- The real neutral bound: `B_X(p) u = α √X + r` with `‖r‖ ≤ ν ‖u‖` for `u ⊥ √X`. -/
theorem exists_bsMul_sub_le {X : Plane → ℝ} {p ν : ℝ} (hX : neutralNorm X p ≤ ν) {u : L2}
    (hu : ⟪sqrtL2 X, u⟫_ℝ = 0) :
    ∃ α : ℝ, ‖bsMul X p u - α • sqrtL2 X‖ ≤ ν * ‖u‖ := by
  have hun : u ∈ neutral X := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
  have hQu : neutralProj X u = u := Submodule.starProjection_eq_self_iff.2 hun
  have hperp : bsMul X p u - neutralProj X (bsMul X p u) ∈ (neutral X)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have e : (neutral X)ᗮ = ℝ ∙ sqrtL2 X := Submodule.orthogonal_orthogonal _
  rw [e] at hperp
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hperp
  refine ⟨α, ?_⟩
  rw [hα, sub_sub_cancel]
  calc ‖neutralProj X (bsMul X p u)‖ =
      ‖(neutralProj X ∘L bsMul X p ∘L neutralProj X) u‖ := by
        simp only [ContinuousLinearMap.comp_apply, hQu]
    _ ≤ neutralNorm X p * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ν * ‖u‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)

/-- On complex inputs neutral on the core `i`, `B_{C_i}(p_i)` is a multiple of `w_i` up to
`ν ‖G‖`. -/
theorem exists_norm_bsC_coreAt_sub_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (i : Fin m) {G : L2C}
    (hG : ⟪chargeVecC g b Z x i, G⟫_ℂ = 0) :
    ∃ β : ℂ, ‖bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) G - β • chargeVecC g b Z x i‖ ≤
      ν * ‖G‖ := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  have hp := Point.poleAt_pos H i
  have hν0 : 0 ≤ ν := le_trans (by positivity) (H.log_pole i)
  obtain ⟨u, v, rfl⟩ := exists_eq_complexL2_add G
  have h4πg : (0 : ℝ) < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
  have hw : chargeVecC g b Z x i =
      (√(4 * π * g))⁻¹ • complexL2 (sqrtL2 (coreAt g b Z x i)) := by
    rw [chargeVecC, chargeVec, map_smul]
  have hinner : ⟪chargeVecC g b Z x i, complexL2 u + Complex.I • complexL2 v⟫_ℂ =
      ((⟪chargeVec g b Z x i, u⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪chargeVec g b Z x i, v⟫_ℝ : ℝ) : ℂ) := by
    rw [inner_add_right, inner_smul_right, chargeVecC, inner_complexL2, inner_complexL2]
  rw [hinner] at hG
  have hre : ⟪chargeVec g b Z x i, u⟫_ℝ = 0 := by
    have := congrArg Complex.re hG
    simpa using this
  have him : ⟪chargeVec g b Z x i, v⟫_ℝ = 0 := by
    have := congrArg Complex.im hG
    simpa using this
  have hsu : ⟪sqrtL2 (coreAt g b Z x i), u⟫_ℝ = 0 := by
    rw [chargeVec, real_inner_smul_left] at hre
    exact (mul_eq_zero.1 hre).resolve_left (inv_ne_zero h4πg.ne')
  have hsv : ⟪sqrtL2 (coreAt g b Z x i), v⟫_ℝ = 0 := by
    rw [chargeVec, real_inner_smul_left] at him
    exact (mul_eq_zero.1 him).resolve_left (inv_ne_zero h4πg.ne')
  have hN : neutralNorm (coreAt g b Z x i) (poleAt g b Z x i) ≤ ν := H.neutral i _ hp
  obtain ⟨αu, hαu⟩ := exists_bsMul_sub_le hN hsu
  obtain ⟨αv, hαv⟩ := exists_bsMul_sub_le hN hsv
  refine ⟨((αu : ℂ) + Complex.I * αv) * √(4 * π * g), ?_⟩
  have hβ : (((αu : ℂ) + Complex.I * αv) * √(4 * π * g)) • chargeVecC g b Z x i =
      (αu : ℂ) • complexL2 (sqrtL2 (coreAt g b Z x i)) +
        Complex.I • ((αv : ℂ) • complexL2 (sqrtL2 (coreAt g b Z x i))) := by
    have hne : ((√(4 * π * g) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4πg.ne'
    rw [hw, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul, ← add_smul]
    congr 1
    have h1 : ((√(4 * π * g) : ℝ) : ℂ) * (((√(4 * π * g))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ h4πg.ne', Complex.ofReal_one]
    rw [mul_assoc]
    exact (congrArg (fun t => ((αu : ℂ) + Complex.I * αv) * t) h1).trans (mul_one _)
  have hsplit : bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ)
        (complexL2 u + Complex.I • complexL2 v) -
        (((αu : ℂ) + Complex.I * αv) * √(4 * π * g)) • chargeVecC g b Z x i =
      complexL2 (bsMul (coreAt g b Z x i) (poleAt g b Z x i) u -
          αu • sqrtL2 (coreAt g b Z x i)) +
        Complex.I • complexL2 (bsMul (coreAt g b Z x i) (poleAt g b Z x i) v -
          αv • sqrtL2 (coreAt g b Z x i)) := by
    rw [hβ, map_add, map_smul, bsC_ofReal_complexL2 hg hC hp, bsC_ofReal_complexL2 hg hC hp,
      map_sub, map_sub, map_smul, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ) αu,
      RCLike.real_smul_eq_coe_smul (K := ℂ) αv, smul_sub]
    abel
  rw [hsplit]
  have h2 := norm_sq_complexL2_add_I_smul
    (bsMul (coreAt g b Z x i) (poleAt g b Z x i) u - αu • sqrtL2 (coreAt g b Z x i))
    (bsMul (coreAt g b Z x i) (poleAt g b Z x i) v - αv • sqrtL2 (coreAt g b Z x i))
  have h3 := norm_sq_complexL2_add_I_smul u v
  have e1 := pow_le_pow_left₀ (norm_nonneg _) hαu 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) hαv 2
  rw [mul_pow] at e1 e2
  have hsq : ‖complexL2 (bsMul (coreAt g b Z x i) (poleAt g b Z x i) u -
        αu • sqrtL2 (coreAt g b Z x i)) +
      Complex.I • complexL2 (bsMul (coreAt g b Z x i) (poleAt g b Z x i) v -
        αv • sqrtL2 (coreAt g b Z x i))‖ ^ 2 ≤
      (ν * ‖complexL2 u + Complex.I • complexL2 v‖) ^ 2 := by
    rw [h2, mul_pow, h3]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end LTSmallExp.Local.Schur.CoresAux
