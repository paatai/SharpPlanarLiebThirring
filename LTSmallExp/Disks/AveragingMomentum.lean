import LTSmallExp.Disks.Averaging

/-!
# Averaging at small momentum with restricted norms at momentum one (paper, lines 337–343, 449–453)

* **Schur's test with the weight `√X`** (`lintegral_mul_kernel_le`): for a nonnegative symmetric
  kernel `m` with `∫ m(x, z) X(z) dz ≤ E` for all `x`,

    ∫∫ ψ(x) √X(x) m(x, y) √X(y) ψ(y) ≤ E ∫ ψ².

* **Averaging lemma at momentum `k ≤ 1`** (`norm_bsMul_le_sup_one_add`): since
  `G_k = G₁ w_ρ + (G_k - G₁ w_ρ)` with both parts nonnegative for `k ≤ 1`,

    ‖B_X(k)‖ ≤ sup_y ‖B_{X 1_{B(y,ρ)}}(1)‖ + sup_x ∫ (G_k(x - z) - G₁(x - z) w_ρ(x, z)) X(z) dz.

  The first part of the kernel is averaged over the disks as in `norm_bsMul_le_sup_add`; the second
  is bounded by Schur's test.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul bsKernel freeKernel L2)

/-- `G₁ ≤ G_k` for `0 < k ≤ 1`. -/
theorem freeKernel_one_le {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (v : Plane) :
    freeKernel 1 v ≤ freeKernel k v := by
  unfold freeKernel
  rcases (norm_nonneg v).eq_or_lt with h0 | hv
  · rw [← h0, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_mul]
    exact LTFixedRank.besselK0_antitoneOn (Set.mem_Ioi.2 (mul_pos hk hv)) (Set.mem_Ioi.2 hv)
      (mul_le_of_le_one_left hv.le hk1)

/-- **Schur's test with the weight `√X`**: for a nonnegative symmetric kernel `m` with
`∫ m(x, z) X(z) dz ≤ E`, `∫∫ ψ(x) √X(x) m(x, y) √X(y) ψ(y) ≤ E ∫ ψ²`. -/
theorem lintegral_mul_kernel_le {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x)
    {m : Plane → Plane → ℝ} (hm0 : ∀ x y, 0 ≤ m x y) (hmsymm : ∀ x y, m y x = m x y)
    (hmm : Measurable fun z : Plane × Plane => m z.1 z.2) {E : ℝ}
    (hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (m x y * X y) ≤ ENNReal.ofReal E)
    {ψ : Plane → ℝ} (hψm : Measurable ψ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * (√(X x) * m x y * √(X y)) * ψ y) ≤
      ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
  set A : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal (ψ x ^ 2 * (m x y * X y)) with hA
  have hpt : ∀ x y, ENNReal.ofReal (ψ x * (√(X x) * m x y * √(X y)) * ψ y) ≤
      ENNReal.ofReal (1 / 2) * A x y + ENNReal.ofReal (1 / 2) * A y x := by
    intro x y
    simp only [hA]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by have := hm0 x y; have := hX0 y; positivity)
        (by have := hm0 y x; have := hX0 x; positivity), hmsymm x y]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := two_mul_le_aux (a := ψ x) (b := ψ y) (sx := √(X x)) (sy := √(X y))
      (hm0 x y) zero_le_one
    rw [Real.sq_sqrt (hX0 x), Real.sq_sqrt (hX0 y)] at key
    linarith
  have hAm : Measurable fun z : Plane × Plane => A z.1 z.2 := by
    have := (((hψm.comp measurable_fst).pow_const 2).mul
      (hmm.mul (hXm.comp measurable_snd))).ennreal_ofReal
    exact this
  have hA' : Measurable fun z : Plane × Plane => A z.2 z.1 := by
    have := hAm.comp measurable_swap
    exact this
  have hrowA : ∫⁻ x, ∫⁻ y, A x y ≤ ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
    calc ∫⁻ x, ∫⁻ y, A x y = ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) *
          ∫⁻ y, ENNReal.ofReal (m x y * X y) := by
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
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * (√(X x) * m x y * √(X y)) * ψ y)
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

/-- **Averaging lemma at momentum `k ≤ 1`** (paper, lines 337–343, 449–453): for a potential `X`,
`0 < k ≤ 1` and `ρ > 0`,
`‖B_X(k)‖ ≤ sup_y ‖B_{X 1_{B(y,ρ)}}(1)‖ + sup_x ∫ (G_k(x - z) - G₁(x - z) w_ρ(x, z)) X(z) dz`. -/
theorem norm_bsMul_le_sup_one_add {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    {k ρ S E : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hρ : 0 < ρ)
    (hS : ∀ y, ‖bsMul ((Metric.ball y ρ).indicator X) 1‖ ≤ S)
    (hE : ∀ x, ∫ z, (freeKernel k (x - z) - freeKernel 1 (x - z) * overlap ρ x z) * X z ≤ E) :
    ‖bsMul X k‖ ≤ S + E := by
  set m : Plane → Plane → ℝ := fun x y => freeKernel k (x - y) - freeKernel 1 (x - y) *
    overlap ρ x y with hmdef
  have hm0 : ∀ x y, 0 ≤ m x y := fun x y => by
    simp only [hmdef, sub_nonneg]
    calc freeKernel 1 (x - y) * overlap ρ x y ≤ freeKernel 1 (x - y) * 1 :=
          mul_le_mul_of_nonneg_left (overlap_le_one hρ x y) (LTFixedRank.freeKernel_nonneg _ _)
      _ ≤ freeKernel k (x - y) := by rw [mul_one]; exact freeKernel_one_le hk hk1 _
  have hmsymm : ∀ x y, m y x = m x y := fun x y => by
    simp only [hmdef]
    rw [← neg_sub x y, LTFixedRank.freeKernel_neg, LTFixedRank.freeKernel_neg, overlap_comm]
  have hmm : Measurable fun z : Plane × Plane => m z.1 z.2 := by
    have h1 : ∀ u : ℝ, Measurable fun z : Plane × Plane => freeKernel u (z.1 - z.2) := fun u =>
      (LTFixedRank.measurable_freeKernel u).comp measurable_sub
    exact (h1 k).sub ((h1 1).mul (measurable_overlap ρ))
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hE0 : 0 ≤ E :=
    le_trans (integral_nonneg fun z => mul_nonneg (hm0 0 z) (hX.nonneg z)) (hE 0)
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (m x y * X y) ≤ ENNReal.ofReal E := by
    intro x
    have hint : Integrable fun y => m x y * X y := by
      have h1 := integrable_freeKernel_mul_of_abs_le hk (r := 1 + γ) (by linarith) hX.memLp
        (t := X) hX.measurable.aestronglyMeasurable (fun y => le_rfl) x
      have h2 := integrable_freeKernel_mul_of_abs_le one_pos (r := 1 + γ) (by linarith) hX.memLp
        (t := fun y => overlap ρ x y * X y)
        ((measurable_overlap_left ρ x).mul hX.measurable).aestronglyMeasurable
        (fun y => by
          rw [abs_mul, abs_of_nonneg (hX.nonneg y), abs_of_nonneg (overlap_nonneg ρ x y)]
          exact mul_le_of_le_one_left (hX.nonneg y) (overlap_le_one hρ x y)) x
      refine (h1.sub h2).congr (ae_of_all _ fun y => ?_)
      simp only [hmdef, Pi.sub_apply]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => mul_nonneg (hm0 x y) (hX.nonneg y))]
    exact ENNReal.ofReal_le_ofReal (hE x)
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
        ENNReal.ofReal (‖φ x‖ * bsKernel X 1 x y * ‖φ y‖ * overlap ρ x y) +
        ENNReal.ofReal (‖φ x‖ * (√(X x) * m x y * √(X y)) * ‖φ y‖) := fun x y => by
      have hP0 : 0 ≤ ‖φ x‖ * bsKernel X 1 x y * ‖φ y‖ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (bsKernel_nonneg _ _ _ _)) (norm_nonneg _)
      have hQ0 : 0 ≤ ‖φ x‖ * (√(X x) * m x y * √(X y)) * ‖φ y‖ := by
        have := hm0 x y
        positivity
      rw [← ENNReal.ofReal_add (mul_nonneg hP0 (overlap_nonneg ρ x y)) hQ0]
      congr 1
      simp only [bsKernel, hmdef]
      ring
    have hm1 : Measurable fun z : Plane × Plane =>
        ENNReal.ofReal (‖φ z.1‖ * bsKernel X 1 z.1 z.2 * ‖φ z.2‖ * overlap ρ z.1 z.2) := by
      have := ((measurable_mul_bsKernel_mul hX.measurable hψm 1).mul
        (measurable_overlap ρ)).ennreal_ofReal
      exact this
    have hm1x : ∀ x, Measurable fun y =>
        ENNReal.ofReal (‖φ x‖ * bsKernel X 1 x y * ‖φ y‖ * overlap ρ x y) := fun x => by
      have := hm1.comp (measurable_prodMk_left (x := x) (β := Plane))
      exact this
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖)
        = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X 1 x y * ‖φ y‖ * overlap ρ x y)) +
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * (√(X x) * m x y * √(X y)) * ‖φ y‖) := by
          rw [← lintegral_add_left hm1.lintegral_prod_right']
          refine lintegral_congr fun x => ?_
          rw [← lintegral_add_left (hm1x x)]
          exact lintegral_congr fun y => hsplit x y
      _ ≤ ENNReal.ofReal S * (∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2)) +
          ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) :=
          add_le_add (lintegral_mul_overlap_le hγ hX one_pos hρ hS hψm hψ2 fun x => norm_nonneg _)
            (lintegral_mul_kernel_le hX.measurable hX.nonneg hm0 hmsymm hmm hrow hψm)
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

end LTSmallExp.Disks
