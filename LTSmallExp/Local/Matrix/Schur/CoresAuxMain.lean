import LTSmallExp.Local.Matrix.Schur.CoresAuxBlock
import LTSmallExp.Local.Matrix.Point

/-!
# The cores at complex momentum: assembly (`local-matrix.md` §6)

The error matrix `e_ij` is `8 C d` on the diagonal and `4 δ_ij` off it (`errMat`); for
`Re k ≥ (7/8) e^{-27T}` the packing bound gives row sums `≤ K e^{81T} d` with
`K = errConst C csep` (`sum_errMat_le`). For `k = e^z`, `-27T < Re z < 1/2`, `|Im z| < 1/2`:

* `charge_block_bound`: `‖(2g)⁻¹ G(z) - M(e^z)‖ ≤ K e^{81T} d`, from the Gram entries
  (`norm_gram_off_le`, `norm_gram_diag_le`) and the Schur test;
* `core_coupling_bound`: `‖1_D P A Σ a_j ζ_j‖ ≤ 2 K e^{81T} d |a|`: on each disk `P` removes the
  multiples of `w_i`, and what is left of `A ζ_j` there is an error entry;
* `neutral_core_bound`: `‖1_D P B_Z(e^z) P 1_D‖ ≤ 1/2` once `K e^{81T} d ≤ 1/4` and `ν ≤ 1/16`:
  on the disk of the core `i` the neutral input `1_{B_i} P 1_D f` meets `B_{C_i}(p_i)` (neutral norm
  `≤ ν`) and the error entries.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real Matrix.Norms.L2Operator

noncomputable section

namespace LTSmallExp.Local.Schur.CoresAux

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-! ### Pole vectors -/

theorem diskC_poleVecC_self (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (hd : 4 * Disks.coreRad b g ≤ csep) (i : Fin m) :
    diskC g b x i (poleVecC g b Z x i) = poleVecC g b Z x i := by
  simp only [diskC_poleVecC hg hZ H hν hd i i, ite_true]

theorem inner_poleVecC_eq_diskC (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (hd : 4 * Disks.coreRad b g ≤ csep)
    (i : Fin m) (X : L2C) :
    ⟪poleVecC g b Z x i, X⟫_ℂ = ⟪poleVecC g b Z x i, diskC g b x i X⟫_ℂ := by
  conv_lhs => rw [← diskC_poleVecC_self hg hZ H hν hd i]
  exact inner_restrC_left _ _ _

theorem inner_poleVecC_of_ne (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (hd : 4 * Disks.coreRad b g ≤ csep)
    {i j : Fin m} (hij : i ≠ j) : ⟪poleVecC g b Z x i, poleVecC g b Z x j⟫_ℂ = 0 := by
  rw [inner_poleVecC_eq_diskC hg hZ H hν hd i, diskC_poleVecC hg hZ H hν hd i j, ite_eq_right hij,
    inner_zero_right]

theorem coreInt_poleVecC (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (hd : 4 * Disks.coreRad b g ≤ csep) (j : Fin m) :
    coreInt g b Z x j (poleVecC g b Z x j) = ((√(4 * π * g) : ℝ) : ℂ) := by
  have h := sqrt_mul_diskC_ae (g := g) (b := b) (Z := Z) (x := x) j (poleVecC g b Z x j)
  rw [diskC_poleVecC_self hg hZ H hν hd j] at h
  rw [coreInt, diskC_poleVecC_self hg hZ H hν hd j, integral_congr_ae h,
    integral_sqrt_mul_poleVecC hg hZ H hν j]

theorem norm_poleVecC_le_two (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (i : Fin m) :
    ‖poleVecC g b Z x i‖ ≤ 2 := by
  rw [norm_poleVecC]
  have h := Point.norm_sq_poleVec_le_two_of hg hZ H hν0 hν i
  nlinarith [norm_nonneg (Point.poleVec g b Z x i)]

theorem norm_poleVecC_mul_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (i j : Fin m) :
    ‖poleVecC g b Z x i‖ * ‖poleVecC g b Z x j‖ ≤ 2 := by
  rw [norm_poleVecC, norm_poleVecC]
  have hi := Point.norm_sq_poleVec_le_two_of hg hZ H hν0 hν i
  have hj := Point.norm_sq_poleVec_le_two_of hg hZ H hν0 hν j
  have h0 := mul_nonneg (norm_nonneg (Point.poleVec g b Z x i))
    (norm_nonneg (Point.poleVec g b Z x j))
  have h4 : (‖Point.poleVec g b Z x i‖ * ‖Point.poleVec g b Z x j‖) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow]
    calc _ ≤ 2 * 2 := mul_le_mul hi hj (sq_nonneg _) (by norm_num)
      _ = 2 ^ 2 := by norm_num
  exact (pow_le_pow_iff_left₀ h0 (by norm_num) two_ne_zero).1 h4

/-! ### The entries of the charge block -/

theorem two_g_inv_mul_coef (hg : 0 < g) (w : ℂ) :
    ((2 * g : ℝ) : ℂ)⁻¹ * (((√(4 * π * g) / (2 * π) : ℝ) : ℂ) * w * ((√(4 * π * g) : ℝ) : ℂ)) =
      w := by
  have hsq : ((√(4 * π * g) : ℝ) : ℂ) * ((√(4 * π * g) : ℝ) : ℂ) = ((4 * π * g : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc _ = ((2 * g : ℝ) : ℂ)⁻¹ * ((2 * π : ℝ) : ℂ)⁻¹ *
        (((√(4 * π * g) : ℝ) : ℂ) * ((√(4 * π * g) : ℝ) : ℂ)) * w := by
        push_cast
        ring
    _ = w := by
        rw [hsq]
        push_cast
        field_simp
        ring

/-- Off the diagonal: `(2g)⁻¹ ⟪ζ_i, A ζ_j⟫ = K₀(e^z D_ij) + O(4 δ_ij)`. -/
theorem norm_gram_off_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (hd : 4 * Disks.coreRad b g ≤ csep) {z : ℂ}
    (hk : 0 < (Complex.exp z).re) (hki : |(Complex.exp z).im| ≤ (Complex.exp z).re)
    {i j : Fin m} (hij : i ≠ j) :
    ‖((2 * g : ℝ) : ℂ)⁻¹ * gramC g b Z x z i j -
        besselK0C (Complex.exp z * (‖x i - x j‖ : ℂ))‖ ≤
      4 * offErr g b csep x (Complex.exp z) i j := by
  have hν1 : ν < 1 := by linarith
  have hcsep : 0 < csep := lt_of_lt_of_le (by have := Disks.coreRad_pos b g; linarith) hd
  have hR := norm_diskC_bsC_diskC_off_le hg hZ H hν1.le hd hk hki hij (poleVecC g b Z x j)
  rw [diskC_poleVecC_self hg hZ H hν1 hd j, coreInt_poleVecC hg hZ H hν1 hd j] at hR
  set c : ℂ := ((√(4 * π * g) / (2 * π) : ℝ) : ℂ) *
    besselK0C (Complex.exp z * (‖x i - x j‖ : ℂ)) * ((√(4 * π * g) : ℝ) : ℂ) with hc
  set R := diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x j)) -
    c • chargeVecC g b Z x i with hRdef
  have hgram : gramC g b Z x z i j = c + ⟪poleVecC g b Z x i, R⟫_ℂ := by
    have e1 : diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x j)) =
        c • chargeVecC g b Z x i + R := by
      rw [hRdef]
      abel
    simp only [gramC, Matrix.of_apply, formOpC, sub_apply,
      one_apply_eq_self, inner_sub_right]
    rw [inner_poleVecC_of_ne hg hZ H hν1 hd hij, sub_zero,
      inner_poleVecC_eq_diskC hg hZ H hν1 hd i, e1, inner_add_right, inner_smul_right,
      inner_poleVecC_chargeVecC hg hZ H hν1 i, mul_one]
  have hδ := offErr_nonneg (g := g) (b := b) hcsep x (Complex.exp z) i j
  have hpp := norm_poleVecC_mul_le hg hZ H hν0 hν i j
  rw [hgram, mul_add, hc, two_g_inv_mul_coef hg, add_sub_cancel_left, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * g)]
  have hg0 : g ≠ 0 := hg.ne'
  calc (2 * g)⁻¹ * ‖⟪poleVecC g b Z x i, R⟫_ℂ‖ ≤
      (2 * g)⁻¹ * (‖poleVecC g b Z x i‖ *
        (4 * g * offErr g b csep x (Complex.exp z) i j * ‖poleVecC g b Z x j‖)) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    _ = 2 * offErr g b csep x (Complex.exp z) i j *
        (‖poleVecC g b Z x i‖ * ‖poleVecC g b Z x j‖) := by
        field_simp
        ring
    _ ≤ 2 * offErr g b csep x (Complex.exp z) i j * 2 :=
        mul_le_mul_of_nonneg_left hpp (by positivity)
    _ = 4 * offErr g b csep x (Complex.exp z) i j := by ring

/-- On the diagonal: `(2g)⁻¹ ⟪ζ_i, A ζ_i⟫ = σ_i - z + O(8 C d)`. -/
theorem norm_gram_diag_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (hd : 4 * Disks.coreRad b g ≤ csep)
    (hd1 : Disks.coreRad b g ≤ 1 / 4) {CB : ℝ} (hCB : 0 < CB)
    (hCBk : ∀ (k : ℂ) (p r : ℝ), 0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r →
      r ≤ 1 / 2 →
        ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
          CB * r)
    {z : ℂ} (hk : 0 < (Complex.exp z).re) (hki : |(Complex.exp z).im| ≤ (Complex.exp z).re)
    (hk2 : ‖Complex.exp z‖ ≤ 2) (hz : |z.im| < 1 / 2) (i : Fin m) :
    ‖((2 * g : ℝ) : ℂ)⁻¹ * gramC g b Z x z i i - ((markAt g b Z x i : ℂ) - z)‖ ≤
      8 * CB * Disks.coreRad b g := by
  have hν1 : ν < 1 := by linarith
  have hR := norm_diskC_bsC_diskC_diag_le hg hZ H hν1.le hd1 hCB hCBk hk hki hk2 i
    (poleVecC g b Z x i)
  have hlog : Complex.log (Complex.exp z) = z := by
    have := abs_lt.1 hz
    exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  rw [diskC_poleVecC_self hg hZ H hν1 hd i, coreInt_poleVecC hg hZ H hν1 hd i,
    bsC_poleVecC hg hZ H hν1 i, hlog] at hR
  set c : ℂ := ((√(4 * π * g) / (2 * π) : ℝ) : ℂ) *
    ((Real.log (poleAt g b Z x i) : ℂ) - z) * ((√(4 * π * g) : ℝ) : ℂ) with hc
  set R := diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x i)) - poleVecC g b Z x i -
    c • chargeVecC g b Z x i with hRdef
  have hgram : gramC g b Z x z i i = c + ⟪poleVecC g b Z x i, R⟫_ℂ := by
    have e1 : diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x i)) =
        poleVecC g b Z x i + c • chargeVecC g b Z x i + R := by
      rw [hRdef]
      abel
    simp only [gramC, Matrix.of_apply, formOpC, sub_apply,
      one_apply_eq_self, inner_sub_right]
    rw [inner_poleVecC_eq_diskC hg hZ H hν1 hd i (bsC Z (Complex.exp z) (poleVecC g b Z x i)),
      e1, inner_add_right, inner_add_right, inner_smul_right,
      inner_poleVecC_chargeVecC hg hZ H hν1 i, mul_one]
    ring
  have hpp := norm_poleVecC_mul_le hg hZ H hν0 hν i i
  have hd0 := Disks.coreRad_pos b g
  have hmark : ((markAt g b Z x i : ℝ) : ℂ) = (Real.log (poleAt g b Z x i) : ℂ) := rfl
  rw [hgram, mul_add, hc, two_g_inv_mul_coef hg, hmark, add_sub_cancel_left, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * g)]
  have hg0 : g ≠ 0 := hg.ne'
  calc (2 * g)⁻¹ * ‖⟪poleVecC g b Z x i, R⟫_ℂ‖ ≤
      (2 * g)⁻¹ * (‖poleVecC g b Z x i‖ *
        (8 * CB * g * Disks.coreRad b g * ‖poleVecC g b Z x i‖)) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    _ = 4 * CB * Disks.coreRad b g * (‖poleVecC g b Z x i‖ * ‖poleVecC g b Z x i‖) := by
        field_simp
        ring
    _ ≤ 4 * CB * Disks.coreRad b g * 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
    _ = 8 * CB * Disks.coreRad b g := by ring

/-! ### The error matrix -/

/-- The error matrix: `8 C d` on the diagonal and `4 δ_ij` off it. -/
def errMat (g b csep CB : ℝ) (x : Fin m → Plane) (k : ℂ) (i j : Fin m) : ℝ :=
  if i = j then 8 * CB * Disks.coreRad b g else 4 * offErr g b csep x k i j

/-- The constant of the row sums, `8 C + 5760 (1 + 5/csep)³ / csep`. -/
def errConst (CB csep : ℝ) : ℝ := 8 * CB + 5760 * (1 + 5 / csep) ^ 3 / csep

theorem errConst_pos {CB csep : ℝ} (hCB : 0 < CB) (hcsep : 0 < csep) : 0 < errConst CB csep := by
  unfold errConst
  positivity

theorem errMat_nonneg {CB : ℝ} (hcsep : 0 < csep) (hCB : 0 ≤ CB) (x : Fin m → Plane) (k : ℂ)
    (i j : Fin m) : 0 ≤ errMat g b csep CB x k i j := by
  have := Disks.coreRad_pos b g
  have := offErr_nonneg (g := g) (b := b) hcsep x k i j
  unfold errMat
  split_ifs <;> positivity

theorem errMat_comm {CB : ℝ} (x : Fin m → Plane) (k : ℂ) (i j : Fin m) :
    errMat g b csep CB x k i j = errMat g b csep CB x k j i := by
  unfold errMat offErr
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), norm_sub_rev]

theorem sum_offErr_le (H : Disks.LocalCores g ν b csep Z m x) (hcsep : 0 < csep) {k : ℂ}
    (hk : 0 < k.re) (i : Fin m) :
    ∑ j, offErr g b csep x k i j ≤
      80 * (Disks.coreRad b g / csep) * (18 * (1 + 4 / (k.re * csep)) ^ 3) := by
  have h := sum_exp_neg_dist_le Finset.univ x (x i) hcsep (α := k.re / 4) (by positivity)
    (fun i _ j _ hij => H.sep i j hij)
  have e : ∀ j, offErr g b csep x k i j =
      80 * (Disks.coreRad b g / csep) * Real.exp (-(k.re / 4 * dist (x j) (x i))) := by
    intro j
    rw [offErr, dist_comm, dist_eq_norm,
      show k.re / 4 * ‖x i - x j‖ = k.re * ‖x i - x j‖ / 4 by ring]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
  have h2 : 1 / (k.re / 4 * csep) = 4 / (k.re * csep) := by
    have := hk.ne'
    have := hcsep.ne'
    field_simp
  rw [h2] at h
  have := Disks.coreRad_pos b g
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cube_le_exp {T κ csep : ℝ} (hT : 0 ≤ T) (hcsep : 0 < csep)
    (hκ : 7 / 8 * Real.exp (-(27 * T)) ≤ κ) :
    (1 + 4 / (κ * csep)) ^ 3 ≤ (1 + 5 / csep) ^ 3 * Real.exp (81 * T) := by
  have he : 1 ≤ Real.exp (27 * T) := Real.one_le_exp (by linarith)
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hκe : 7 / 8 ≤ Real.exp (27 * T) * κ := by
    have h := mul_le_mul_of_nonneg_left hκ (Real.exp_pos (27 * T)).le
    have e : Real.exp (27 * T) * (7 / 8 * Real.exp (-(27 * T))) = 7 / 8 := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have h1 : 4 / (κ * csep) ≤ 5 * Real.exp (27 * T) / csep := by
    rw [div_le_div_iff₀ (by positivity) hcsep]
    nlinarith [mul_le_mul_of_nonneg_right hκe hcsep.le]
  have h2 : 1 + 4 / (κ * csep) ≤ Real.exp (27 * T) * (1 + 5 / csep) := by
    have e : Real.exp (27 * T) * (1 + 5 / csep) =
        Real.exp (27 * T) + 5 * Real.exp (27 * T) / csep := by ring
    rw [e]
    linarith
  calc (1 + 4 / (κ * csep)) ^ 3 ≤ (Real.exp (27 * T) * (1 + 5 / csep)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
    _ = (1 + 5 / csep) ^ 3 * Real.exp (81 * T) := by
        rw [mul_pow, ← Real.exp_nat_mul,
          show ((3 : ℕ) : ℝ) * (27 * T) = 81 * T by push_cast; ring]
        ring

theorem sum_errMat_le (H : Disks.LocalCores g ν b csep Z m x) (hcsep : 0 < csep) {CB : ℝ}
    (hCB : 0 ≤ CB) {k : ℂ} {T : ℝ} (hT : 0 ≤ T) (hκ : 7 / 8 * Real.exp (-(27 * T)) ≤ k.re)
    (i : Fin m) :
    ∑ j, errMat g b csep CB x k i j ≤
      errConst CB csep * Real.exp (81 * T) * Disks.coreRad b g := by
  have hk : 0 < k.re := lt_of_lt_of_le (by positivity) hκ
  have hd0 := Disks.coreRad_pos b g
  have hterm : ∀ j, errMat g b csep CB x k i j ≤
      (if i = j then 8 * CB * Disks.coreRad b g else 0) + 4 * offErr g b csep x k i j := by
    intro j
    have := offErr_nonneg (g := g) (b := b) hcsep x k i j
    unfold errMat
    split_ifs <;> linarith
  have hs := sum_offErr_le (g := g) (b := b) H hcsep hk i
  have hc := cube_le_exp hT hcsep hκ
  have he : 1 ≤ Real.exp (81 * T) := Real.one_le_exp (by linarith)
  have hcsep' := hcsep.ne'
  calc ∑ j, errMat g b csep CB x k i j ≤
      ∑ j, ((if i = j then 8 * CB * Disks.coreRad b g else 0) +
        4 * offErr g b csep x k i j) := Finset.sum_le_sum fun j _ => hterm j
    _ = 8 * CB * Disks.coreRad b g + 4 * ∑ j, offErr g b csep x k i j := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
          Finset.mul_sum]
    _ ≤ 8 * CB * Disks.coreRad b g +
        4 * (80 * (Disks.coreRad b g / csep) *
          (18 * ((1 + 5 / csep) ^ 3 * Real.exp (81 * T)))) := by
        gcongr
        exact hs.trans (by gcongr)
    _ ≤ 8 * CB * Real.exp (81 * T) * Disks.coreRad b g +
        5760 * (1 + 5 / csep) ^ 3 / csep * Real.exp (81 * T) * Disks.coreRad b g := by
        have h8 : 8 * CB * Disks.coreRad b g ≤
            8 * CB * Real.exp (81 * T) * Disks.coreRad b g := by
          have : 0 ≤ 8 * CB * Disks.coreRad b g := by positivity
          nlinarith
        have e : 4 * (80 * (Disks.coreRad b g / csep) *
            (18 * ((1 + 5 / csep) ^ 3 * Real.exp (81 * T)))) =
            5760 * (1 + 5 / csep) ^ 3 / csep * Real.exp (81 * T) * Disks.coreRad b g := by
          field_simp
          ring
        rw [e]
        linarith
    _ = errConst CB csep * Real.exp (81 * T) * Disks.coreRad b g := by
        unfold errConst
        ring

theorem sum_errMat_le' (H : Disks.LocalCores g ν b csep Z m x) (hcsep : 0 < csep) {CB : ℝ}
    (hCB : 0 ≤ CB) {k : ℂ} {T : ℝ} (hT : 0 ≤ T) (hκ : 7 / 8 * Real.exp (-(27 * T)) ≤ k.re)
    (j : Fin m) :
    ∑ i, errMat g b csep CB x k i j ≤
      errConst CB csep * Real.exp (81 * T) * Disks.coreRad b g := by
  calc ∑ i, errMat g b csep CB x k i j = ∑ i, errMat g b csep CB x k j i :=
        Finset.sum_congr rfl fun i _ => errMat_comm x k i j
    _ ≤ _ := sum_errMat_le H hcsep hCB hT hκ j

/-! ### The three bounds -/

theorem exp_setup {T : ℝ} {z : ℂ} (hz1 : -(27 * T) < z.re) (hz2 : z.re < 1 / 2)
    (hz3 : |z.im| < 1 / 2) :
    0 < (Complex.exp z).re ∧ |(Complex.exp z).im| ≤ (Complex.exp z).re ∧
      ‖Complex.exp z‖ ≤ 2 ∧ 7 / 8 * Real.exp (-(27 * T)) ≤ (Complex.exp z).re := by
  obtain ⟨hki, hkre⟩ := exp_mem_sector hz3
  have hκ : 7 / 8 * Real.exp (-(27 * T)) ≤ (Complex.exp z).re :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hz1.le) (by norm_num)).trans hkre
  exact ⟨lt_of_lt_of_le (by positivity) hκ, hki, norm_exp_le_two hz2, hκ⟩

/-- **The charge block**: `‖(2g)⁻¹ G(z) - M(e^z)‖ ≤ K e^{81T} d`. -/
theorem charge_block_bound (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (hd : 4 * Disks.coreRad b g ≤ csep)
    (hd1 : Disks.coreRad b g ≤ 1 / 4) {CB : ℝ} (hCB : 0 < CB)
    (hCBk : ∀ (k : ℂ) (p r : ℝ), 0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r →
      r ≤ 1 / 2 →
        ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
          CB * r)
    {z : ℂ} (hz1 : -(27 * Scales.T g) < z.re) (hz2 : z.re < 1 / 2) (hz3 : |z.im| < 1 / 2) :
    ‖((2 * g : ℝ) : ℂ)⁻¹ • gramC g b Z x z - markMatC (markAt g b Z x) x z‖ ≤
      errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g := by
  have hcsep : 0 < csep := lt_of_lt_of_le (by have := Disks.coreRad_pos b g; linarith) hd
  obtain ⟨hk, hki, hk2, hκ⟩ := exp_setup hz1 hz2 hz3
  have hT : 0 ≤ Scales.T g := (Scales.T_pos hg).le
  have hK := errConst_pos hCB hcsep
  have hd0 := Disks.coreRad_pos b g
  refine norm_matrix_le_of_rows _ (errMat g b csep CB x (Complex.exp z)) (by positivity) ?_
    (fun i => sum_errMat_le H hcsep hCB.le hT hκ i)
    (fun j => sum_errMat_le' H hcsep hCB.le hT hκ j)
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, markMatC, Matrix.of_apply, errMat]
  split_ifs with hij
  · subst hij
    exact norm_gram_diag_le hg hZ H hν0 hν hd hd1 hCB hCBk hk hki hk2 hz3 _
  · exact norm_gram_off_le hg hZ H hν0 hν hd hk hki hij

/-- **Charge–neutral coupling on the cores**: `‖1_D P A Σ a_j ζ_j‖ ≤ 2 K e^{81T} d |a|`. -/
theorem core_coupling_bound (hg : 0 < g) (hg1 : g ≤ 1) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16)
    (hd : 4 * Disks.coreRad b g ≤ csep) (hd1 : Disks.coreRad b g ≤ 1 / 4) {CB : ℝ} (hCB : 0 < CB)
    (hCBk : ∀ (k : ℂ) (p r : ℝ), 0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r →
      r ≤ 1 / 2 →
        ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
          CB * r)
    {z : ℂ} (hz1 : -(27 * Scales.T g) < z.re) (hz2 : z.re < 1 / 2) (hz3 : |z.im| < 1 / 2)
    (a : Fin m → ℂ) :
    ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ ≤
      2 * (errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g) *
        √(∑ j, ‖a j‖ ^ 2) := by
  have hcsep : 0 < csep := lt_of_lt_of_le (by have := Disks.coreRad_pos b g; linarith) hd
  obtain ⟨hk, hki, hk2, hκ⟩ := exp_setup hz1 hz2 hz3
  have hT : 0 ≤ Scales.T g := (Scales.T_pos hg).le
  have hK := errConst_pos hCB hcsep
  have hd0 := Disks.coreRad_pos b g
  have hν1 : ν < 1 := by linarith
  have hentry : ∀ i j, ∃ c : ℂ,
      ‖diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x j)) -
          diskC g b x i (poleVecC g b Z x j) - c • chargeVecC g b Z x i‖ ≤
        2 * errMat g b csep CB x (Complex.exp z) i j := by
    intro i j
    have hζ := norm_poleVecC_le_two hg hZ H hν0 hν j
    by_cases hij : i = j
    · subst hij
      have h := norm_diskC_bsC_diskC_diag_le hg hZ H hν1.le hd1 hCB hCBk hk hki hk2 i
        (poleVecC g b Z x i)
      rw [diskC_poleVecC_self hg hZ H hν1 hd i, bsC_poleVecC hg hZ H hν1 i] at h
      rw [diskC_poleVecC_self hg hZ H hν1 hd i]
      refine ⟨_, h.trans ?_⟩
      simp only [errMat, ite_true]
      calc 8 * CB * g * Disks.coreRad b g * ‖poleVecC g b Z x i‖ =
          (8 * CB * Disks.coreRad b g) * (g * ‖poleVecC g b Z x i‖) := by ring
        _ ≤ (8 * CB * Disks.coreRad b g) * (1 * 2) := by gcongr
        _ = 2 * (8 * CB * Disks.coreRad b g) := by ring
    · have h := norm_diskC_bsC_diskC_off_le hg hZ H hν1.le hd hk hki hij (poleVecC g b Z x j)
      rw [diskC_poleVecC_self hg hZ H hν1 hd j] at h
      rw [diskC_poleVecC hg hZ H hν1 hd i j, ite_eq_right hij, sub_zero]
      refine ⟨_, h.trans ?_⟩
      have hδ := offErr_nonneg (g := g) (b := b) hcsep x (Complex.exp z) i j
      simp only [errMat, ite_eq_right hij]
      calc 4 * g * offErr g b csep x (Complex.exp z) i j * ‖poleVecC g b Z x j‖ =
          (4 * offErr g b csep x (Complex.exp z) i j) * (g * ‖poleVecC g b Z x j‖) := by ring
        _ ≤ (4 * offErr g b csep x (Complex.exp z) i j) * (1 * 2) := by gcongr
        _ = 2 * (4 * offErr g b csep x (Complex.exp z) i j) := by ring
  choose c hc using hentry
  have hdisk : ∀ i, ‖diskC g b x i (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ ≤
      ∑ j, 2 * errMat g b csep CB x (Complex.exp z) i j * ‖a j‖ := by
    intro i
    refine (norm_diskC_projN_le hg hZ H hd _ i (∑ j, a j * c i j)).trans ?_
    have e1 : formOpC Z z (poleComb g b Z x a) =
        ∑ j, a j • (bsC Z (Complex.exp z) (poleVecC g b Z x j) - poleVecC g b Z x j) := by
      simp only [formOpC, poleComb, sub_apply,
        one_apply_eq_self, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    have e : diskC g b x i (formOpC Z z (poleComb g b Z x a)) -
        (∑ j, a j * c i j) • chargeVecC g b Z x i =
        ∑ j, a j • (diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x j)) -
          diskC g b x i (poleVecC g b Z x j) - c i j • chargeVecC g b Z x i) := by
      rw [e1, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_sub, mul_smul, ← smul_sub]
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    calc ‖a j‖ * ‖diskC g b x i (bsC Z (Complex.exp z) (poleVecC g b Z x j)) -
          diskC g b x i (poleVecC g b Z x j) - c i j • chargeVecC g b Z x i‖ ≤
        ‖a j‖ * (2 * errMat g b csep CB x (Complex.exp z) i j) :=
          mul_le_mul_of_nonneg_left (hc i j) (norm_nonneg _)
      _ = 2 * errMat g b csep CB x (Complex.exp z) i j * ‖a j‖ := by ring
  have hrow : ∀ i, ∑ j, 2 * errMat g b csep CB x (Complex.exp z) i j ≤
      2 * (errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g) := by
    intro i
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_errMat_le H hcsep hCB.le hT hκ i) zero_le_two
  have hcol : ∀ j, ∑ i, 2 * errMat g b csep CB x (Complex.exp z) i j ≤
      2 * (errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g) := by
    intro j
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_errMat_le' H hcsep hCB.le hT hκ j) zero_le_two
  have hsq : ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
      (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ ^ 2 ≤
      (2 * (errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g)) ^ 2 *
        ∑ j, ‖a j‖ ^ 2 := by
    rw [norm_sq_restrC_coreRegion H hd]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hdisk i) 2).trans ?_
    exact sum_sq_le_of_rows (fun i j => 2 * errMat g b csep CB x (Complex.exp z) i j)
      (fun j => ‖a j‖) (by positivity)
      (fun i j => mul_nonneg zero_le_two (errMat_nonneg hcsep hCB.le x _ i j)) hrow hcol
  calc _ = √(‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((2 * (errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g)) ^ 2 *
        ∑ j, ‖a j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **The neutral core block**: `‖1_D P B_Z(e^z) P 1_D‖ ≤ 1/2` once `K e^{81T} d ≤ 1/4`. -/
theorem neutral_core_bound (hg : 0 < g) (hg1 : g ≤ 1) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16)
    (hd : 4 * Disks.coreRad b g ≤ csep) (hd1 : Disks.coreRad b g ≤ 1 / 4) {CB : ℝ} (hCB : 0 < CB)
    (hCBk : ∀ (k : ℂ) (p r : ℝ), 0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r →
      r ≤ 1 / 2 →
        ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
          CB * r)
    {z : ℂ} (hz1 : -(27 * Scales.T g) < z.re) (hz2 : z.re < 1 / 2) (hz3 : |z.im| < 1 / 2)
    (hsmall : errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g ≤ 1 / 4) :
    ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x) ∘L projN g b Z x ∘L
        bsC Z (Complex.exp z) ∘L projN g b Z x ∘L
        restrC (coreRegion g b x) (measurableSet_coreRegion g b x)‖ ≤ 1 / 2 := by
  have hcsep : 0 < csep := lt_of_lt_of_le (by have := Disks.coreRad_pos b g; linarith) hd
  obtain ⟨hk, hki, hk2, hκ⟩ := exp_setup hz1 hz2 hz3
  have hT : 0 ≤ Scales.T g := (Scales.T_pos hg).le
  have hK := errConst_pos hCB hcsep
  have hd0 := Disks.coreRad_pos b g
  have hν1 : ν < 1 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  simp only [ContinuousLinearMap.comp_apply]
  obtain ⟨v, hvdef⟩ : ∃ v, v = projN g b Z x
      (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f) := ⟨_, rfl⟩
  rw [← hvdef]
  have hv_le : ‖v‖ ≤ ‖f‖ := by
    rw [hvdef]
    exact (norm_projN_apply_le _).trans (norm_restrC_apply_le _ _)
  have hDw : ∀ l, restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
      (chargeVecC g b Z x l) = chargeVecC g b Z x l := by
    intro l
    rw [restrC_coreRegion_eq_sum H hd]
    simp only [diskC_chargeVecC hg hZ H hd, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hDv : restrC (coreRegion g b x) (measurableSet_coreRegion g b x) v = v := by
    obtain ⟨cc, hcc⟩ := exists_sub_projN_eq (g := g) (b := b) (Z := Z) (x := x)
      (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f)
    rw [← hvdef] at hcc
    have hv : v = restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f -
        ∑ l, cc l • chargeVecC g b Z x l := by
      rw [← hcc]
      abel
    rw [hv, map_sub, map_sum, restrC_restrC_of_subset _ _ subset_rfl]
    simp only [map_smul, hDw]
  have hGperp : ∀ j, ⟪chargeVecC g b Z x j, diskC g b x j v⟫_ℂ = 0 := by
    intro j
    have e := inner_restrC_left (measurableSet_ball (x := x j) (ε := Disks.coreRad b g))
      (chargeVecC g b Z x j) v
    have e2 : diskC g b x j (chargeVecC g b Z x j) = chargeVecC g b Z x j := by
      simp only [diskC_chargeVecC hg hZ H hd j j, ite_true]
    simp only [diskC] at e2
    rw [e2] at e
    rw [← e, hvdef]
    exact inner_chargeVecC_projN _ j
  have hvsum : v = ∑ j, diskC g b x j v := by
    conv_lhs => rw [← hDv]
    exact restrC_coreRegion_eq_sum H hd v
  have hvnorm : ‖v‖ ^ 2 = ∑ j, ‖diskC g b x j v‖ ^ 2 := norm_sq_eq_sum_diskC H hd hDv
  have hentry : ∀ i j, ∃ c : ℂ,
      ‖diskC g b x i (bsC Z (Complex.exp z) (diskC g b x j v)) -
          (if j = i then bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (diskC g b x i v)
            else 0) -
          c • chargeVecC g b Z x i‖ ≤
        errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      refine ⟨_, (norm_diskC_bsC_diskC_diag_le hg hZ H hν1.le hd1 hCB hCBk hk hki hk2 i
        v).trans ?_⟩
      simp only [errMat, ite_true]
      have : 0 ≤ 8 * CB * Disks.coreRad b g * ‖diskC g b x i v‖ := by positivity
      nlinarith
    · rw [ite_eq_right (Ne.symm hij), sub_zero]
      refine ⟨_, (norm_diskC_bsC_diskC_off_le hg hZ H hν1.le hd hk hki hij v).trans ?_⟩
      have hδ := offErr_nonneg (g := g) (b := b) hcsep x (Complex.exp z) i j
      simp only [errMat, ite_eq_right hij]
      have : 0 ≤ 4 * offErr g b csep x (Complex.exp z) i j * ‖diskC g b x j v‖ := by
        positivity
      nlinarith
  choose c hc using hentry
  have hN : ∀ i, ∃ β : ℂ, ‖bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (diskC g b x i v) -
      β • chargeVecC g b Z x i‖ ≤ ν * ‖diskC g b x i v‖ :=
    fun i => exists_norm_bsC_coreAt_sub_le hg hZ H i (hGperp i)
  choose β hβ using hN
  have hdisk : ∀ i, ‖diskC g b x i (projN g b Z x (bsC Z (Complex.exp z) v))‖ ≤
      ν * ‖diskC g b x i v‖ +
        ∑ j, errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖ := by
    intro i
    refine (norm_diskC_projN_le hg hZ H hd _ i (β i + ∑ j, c i j)).trans ?_
    have hexp : diskC g b x i (bsC Z (Complex.exp z) v) =
        ∑ j, diskC g b x i (bsC Z (Complex.exp z) (diskC g b x j v)) := by
      conv_lhs => rw [hvsum]
      rw [map_sum, map_sum]
    have e : diskC g b x i (bsC Z (Complex.exp z) v) -
        (β i + ∑ j, c i j) • chargeVecC g b Z x i =
        (bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (diskC g b x i v) -
          β i • chargeVecC g b Z x i) +
        ∑ j, (diskC g b x i (bsC Z (Complex.exp z) (diskC g b x j v)) -
          (if j = i then bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (diskC g b x i v)
            else 0) -
          c i j • chargeVecC g b Z x i) := by
      rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), add_smul, Finset.sum_smul]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hβ i) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hc i j)))
  have hR0 : 0 ≤ errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g := by
    positivity
  have hrows := sum_sq_le_of_rows (errMat g b csep CB x (Complex.exp z))
    (fun j => ‖diskC g b x j v‖) hR0 (errMat_nonneg hcsep hCB.le x _)
    (fun i => sum_errMat_le H hcsep hCB.le hT hκ i)
    (fun j => sum_errMat_le' H hcsep hCB.le hT hκ j)
  rw [← hvnorm] at hrows
  have hsq : ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
      (projN g b Z x (bsC Z (Complex.exp z) v))‖ ^ 2 ≤ (1 / 2 * ‖f‖) ^ 2 := by
    rw [norm_sq_restrC_coreRegion H hd]
    set R := errConst CB csep * Real.exp (81 * Scales.T g) * Disks.coreRad b g with hRdef
    calc ∑ i, ‖diskC g b x i (projN g b Z x (bsC Z (Complex.exp z) v))‖ ^ 2 ≤
        ∑ i, (ν * ‖diskC g b x i v‖ +
          ∑ j, errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hdisk i) 2
      _ ≤ ∑ i, (2 * ν ^ 2 * ‖diskC g b x i v‖ ^ 2 +
          2 * (∑ j, errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (ν * ‖diskC g b x i v‖ -
            ∑ j, errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖)]
      _ = 2 * ν ^ 2 * ∑ i, ‖diskC g b x i v‖ ^ 2 +
          2 * ∑ i, (∑ j, errMat g b csep CB x (Complex.exp z) i j * ‖diskC g b x j v‖) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * ν ^ 2 * ‖v‖ ^ 2 + 2 * (R ^ 2 * ‖v‖ ^ 2) := by
          rw [← hvnorm]
          gcongr
      _ ≤ (1 / 2 * ‖f‖) ^ 2 := by
          have hν2 : ν ^ 2 ≤ 1 / 256 := by nlinarith
          have hR2 : R ^ 2 ≤ 1 / 16 := by nlinarith
          have hv2 : ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
          have h0 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hν2 h0, mul_le_mul_of_nonneg_right hR2 h0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- From `(8K + 4) e d ≤ E ≤ 1` with `e ≥ 1`: `d ≤ 1/4`, `K e d ≤ E`, `2 K e d ≤ E`,
`K e d ≤ 1/4`. -/
theorem small_of_main {K E e d : ℝ} (hK : 0 ≤ K) (he : 1 ≤ e) (hd : 0 < d) (hE : E ≤ 1)
    (h : (8 * K + 4) * e * d ≤ E) :
    d ≤ 1 / 4 ∧ K * e * d ≤ E ∧ 2 * (K * e * d) ≤ E ∧ K * e * d ≤ 1 / 4 := by
  have he0 : 0 < e := by linarith
  have hKed : 0 ≤ K * e * d := by positivity
  have hed : d ≤ e * d := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end LTSmallExp.Local.Schur.CoresAux
