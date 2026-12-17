import LTFixedRank.Selection.Cells
import LTFixedRank.Selection.DropLemma
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Optimizer.Existence.Basic

/-!
# Auxiliary bounds for `Selection.price_small_ball`

* `one_le_eig_bsMul_of_test`: the test function `√W` in the Birman–Schwinger form gives
  `1 ≤ λ₁(B_W(u))` as soon as `∫ W ≤ ∫∫ W(x) G_u(x - y) W(y)`.
* `rankOne_lower`: `c m² ≤ ∫∫ W W G + m √(∫∫ W W (G - c)²)` with `m = ∫ W` (Cauchy–Schwarz).
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace PriceSmallBall

variable {γ u : ℝ} {W : Plane → ℝ}

theorem memLp_sqrt (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hWi : Integrable W) :
    MemLp (fun x => Real.sqrt (W x)) 2 := by
  refine (memLp_two_iff_integrable_sq hWm.sqrt.aestronglyMeasurable).2 ?_
  refine hWi.congr (Eventually.of_forall fun x => ?_)
  simp [Real.sq_sqrt (hW0 x)]

/-- The test function `√W` for the Birman–Schwinger form of `W`. -/
theorem one_le_eig_bsMul_of_test (hγ : 0 < γ) (hW : Admissible γ W) (hWi : Integrable W)
    (hu : 0 < u)
    (hle : ∫ x, W x ≤ ∫ z : Plane × Plane, W z.1 * (freeKernel u (z.1 - z.2) * W z.2)
      ∂(volume.prod volume)) :
    1 ≤ eig (bsMul W u) 1 := by
  have hf := memLp_sqrt hW.1 hW.2.1 hWi
  set f : L2 := hf.toLp _
  have hfa := hf.coeFn_toLp
  have hk : IsBoundedKernel volume (bsKernel W u) := isBoundedKernel_bs_of_admissible hγ hW hu
  have hnorm : ‖f‖ ^ 2 = ∫ x, W x := by
    rw [Cells.norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [hfa] with x hx
    rw [hx, Real.sq_sqrt (hW.2.1 x)]
  have hq : ⟪f, bsMul W u f⟫_ℝ = ∫ z : Plane × Plane, W z.1 * (freeKernel u (z.1 - z.2) * W z.2)
      ∂(volume.prod volume) := by
    rw [DropLemma.inner_bsMul hk]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
        f z.1 = Real.sqrt (W z.1) := Measure.quasiMeasurePreserving_fst.ae hfa
    have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
        f z.2 = Real.sqrt (W z.2) := Measure.quasiMeasurePreserving_snd.ae hfa
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, bsKernel]
    have a1 := Real.mul_self_sqrt (hW.2.1 z.1)
    have a2 := Real.mul_self_sqrt (hW.2.1 z.2)
    calc Real.sqrt (W z.1) * (Real.sqrt (W z.1) * freeKernel u (z.1 - z.2) * Real.sqrt (W z.2) *
          Real.sqrt (W z.2))
        = (Real.sqrt (W z.1) * Real.sqrt (W z.1)) * (freeKernel u (z.1 - z.2) *
          (Real.sqrt (W z.2) * Real.sqrt (W z.2))) := by ring
      _ = _ := by rw [a1, a2]
  have hT := bsMul_isPositive hγ hW hu
  have hc := bsMul_isCompact hγ hW hu
  have hf0 : f ≠ 0 := by
    intro h0
    have : ∫ x, W x = 0 := by rw [← hnorm, h0, norm_zero]; ring
    have hae : W =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => hW.2.1 x) hWi).1 this
    exact hW.2.2.2 hae
  refine (le_eig_iff hT hc le_rfl one_pos).2 ⟨Submodule.span ℝ {f}, finrank_span_singleton hf0,
    fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, inner_smul_left, inner_smul_right, norm_smul, mul_pow, real_inner_comm, hq,
    Real.norm_eq_abs, sq_abs, hnorm]
  simp only [RCLike.conj_to_real]
  have := sq_nonneg t
  nlinarith

/-- Rank-one lower bound: `c m² ≤ ∫∫ W k W + m √H` when `∫∫ W W (k - c)² ≤ H`, `m = ∫ W`. -/
theorem rankOne_lower (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hWi : Integrable W)
    {c : ℝ} (hc : 0 ≤ c) {k : Plane → Plane → ℝ} (hk0 : ∀ x y, 0 ≤ k x y)
    (hkm : Measurable (Function.uncurry k)) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y * (k x y - c) ^ 2) ≤ ENNReal.ofReal H)
    (hIint : Integrable (fun z : Plane × Plane => W z.1 * (k z.1 z.2 * W z.2))
      (volume.prod volume)) :
    c * (∫ x, W x) ^ 2 ≤ ∫ z : Plane × Plane, W z.1 * (k z.1 z.2 * W z.2) ∂(volume.prod volume) +
      (∫ x, W x) * Real.sqrt H := by
  set μ := (volume.prod volume : Measure (Plane × Plane))
  set m := ∫ x, W x
  have hm0 : 0 ≤ m := integral_nonneg hW0
  set F : Plane × Plane → ℝ := fun z => W z.1 * W z.2
  have hF0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (hW0 _) (hW0 _)
  have hFm : Measurable F := (hWm.comp measurable_fst).mul (hWm.comp measurable_snd)
  have hFi : Integrable F μ := hWi.mul_prod hWi
  have hFint : ∫ z, F z ∂μ = m ^ 2 := by
    rw [sq]; exact integral_prod_mul (f := W) (g := W)
  set I := ∫ z : Plane × Plane, W z.1 * (k z.1 z.2 * W z.2) ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hW0 _) (mul_nonneg (hk0 _ _) (hW0 _))
  have hkcm : Measurable fun z : Plane × Plane => k z.1 z.2 := hkm
  have hpt : ∀ z, ENNReal.ofReal (c * F z) ≤ ENNReal.ofReal (W z.1 * (k z.1 z.2 * W z.2)) +
      ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) * ENNReal.ofReal |k z.1 z.2 - c|) := by
    intro z
    have e : ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) * ENNReal.ofReal |k z.1 z.2 - c|) =
        ENNReal.ofReal (F z) * ENNReal.ofReal |k z.1 z.2 - c| := by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [e, ← ENNReal.ofReal_mul (hF0 z), ← ENNReal.ofReal_add
        (mul_nonneg (hW0 _) (mul_nonneg (hk0 _ _) (hW0 _))) (mul_nonneg (hF0 z) (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c ≤ k z.1 z.2 + |k z.1 z.2 - c| := by
      have := neg_abs_le (k z.1 z.2 - c); linarith
    have := mul_le_mul_of_nonneg_left h1 (hF0 z)
    simp only [F] at this ⊢
    nlinarith
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun z => ENNReal.ofReal (F z) ^ (1 / 2 : ℝ))
    (g := fun z => ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) * ENNReal.ofReal |k z.1 z.2 - c|)
    (hFm.ennreal_ofReal.pow_const _).aemeasurable
    ((hFm.ennreal_ofReal.pow_const _).mul (hkcm.sub_const c).abs.ennreal_ofReal).aemeasurable
  have hf2 : ∫⁻ z, (ENNReal.ofReal (F z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (m ^ 2) := by
    simp_rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [← hFint, ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF0)]
  have hg2 : ∫⁻ z, (ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) * ENNReal.ofReal |k z.1 z.2 - c|) ^ (2 : ℝ)
      ∂μ ≤ ENNReal.ofReal H := by
    refine le_trans (le_of_eq ?_) hH
    rw [lintegral_prod _ ?_]
    · refine lintegral_congr fun x => lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← ENNReal.ofReal_mul (hF0 _)]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    · exact (((hFm.ennreal_ofReal.pow_const _).mul
        (hkcm.sub_const c).abs.ennreal_ofReal).pow_const _).aemeasurable
  have hmain : ENNReal.ofReal (c * m ^ 2) ≤ ENNReal.ofReal (I + m * Real.sqrt H) := by
    have e1 : ENNReal.ofReal (c * m ^ 2) = ∫⁻ z, ENNReal.ofReal (c * F z) ∂μ := by
      rw [← hFint, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hFi.const_mul c)
        (Eventually.of_forall fun z => mul_nonneg hc (hF0 z))]
    rw [e1]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left' (hIint.aemeasurable.ennreal_ofReal)]
    rw [ENNReal.ofReal_add hI0 (mul_nonneg hm0 (Real.sqrt_nonneg _)),
      ← ofReal_integral_eq_lintegral_ofReal hIint
        (Eventually.of_forall fun z => mul_nonneg (hW0 _) (mul_nonneg (hk0 _ _) (hW0 _)))]
    gcongr
    refine hCS.trans ?_
    rw [hf2, ENNReal.ofReal_mul hm0, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), show (m ^ 2) ^ (1 / 2 : ℝ) = m by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm0]]
    gcongr
    calc (∫⁻ z, (ENNReal.ofReal (F z) ^ (1 / 2 : ℝ) * ENNReal.ofReal |k z.1 z.2 - c|) ^ (2 : ℝ)
          ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal H ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt H) := by
          rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hH0 (by norm_num)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain

/-- Integrability of the test form `W(x) G_u(x - y) W(y)`. -/
theorem integrable_test_form (hγ : 0 < γ) (hW : Admissible γ W) (hWi : Integrable W)
    (hu : 0 < u) :
    Integrable (fun z : Plane × Plane => W z.1 * (freeKernel u (z.1 - z.2) * W z.2))
      (volume.prod volume) := by
  have hf := memLp_sqrt hW.1 hW.2.1 hWi
  set f : L2 := hf.toLp _
  have hfa := hf.coeFn_toLp
  have hk : IsBoundedKernel volume (bsKernel W u) := isBoundedKernel_bs_of_admissible hγ hW hu
  refine (integrable_kernel_prod hk f f).congr ?_
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
      f z.1 = Real.sqrt (W z.1) := Measure.quasiMeasurePreserving_fst.ae hfa
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Plane × Plane)),
      f z.2 = Real.sqrt (W z.2) := Measure.quasiMeasurePreserving_snd.ae hfa
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, bsKernel]
  have a1 := Real.mul_self_sqrt (hW.2.1 z.1)
  have a2 := Real.mul_self_sqrt (hW.2.1 z.2)
  calc Real.sqrt (W z.1) * (Real.sqrt (W z.1) * freeKernel u (z.1 - z.2) * Real.sqrt (W z.2) *
        Real.sqrt (W z.2))
      = (Real.sqrt (W z.1) * Real.sqrt (W z.1)) * (freeKernel u (z.1 - z.2) *
        (Real.sqrt (W z.2) * Real.sqrt (W z.2))) := by ring
    _ = _ := by rw [a1, a2]

/-- A nearly rank-one Birman–Schwinger form: `1 ≤ λ₁(B_W(u))` if `c ∫ W ≥ 1 + √H` with
`∫∫ W W (G_u - c)² ≤ H`. -/
theorem one_le_eig_of_rankOne (hγ : 0 < γ) (hW : Admissible γ W) (hWi : Integrable W)
    (hu : 0 < u) {c H : ℝ} (hc : 0 ≤ c) (hH0 : 0 ≤ H)
    (hH : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y * (freeKernel u (x - y) - c) ^ 2) ≤
      ENNReal.ofReal H)
    (hcm : 1 + Real.sqrt H ≤ c * ∫ x, W x) : 1 ≤ eig (bsMul W u) 1 := by
  refine one_le_eig_bsMul_of_test hγ hW hWi hu ?_
  have hm0 : 0 ≤ ∫ x, W x := integral_nonneg hW.2.1
  have h := rankOne_lower (k := fun x y => freeKernel u (x - y)) hW.1 hW.2.1 hWi hc
    (fun x y => freeKernel_nonneg _ _)
    ((measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)) hH0 hH
    (integrable_test_form hγ hW hWi hu)
  nlinarith [mul_le_mul_of_nonneg_left hcm hm0]


end PriceSmallBall

open PriceSmallBall in
/-- **Trimming.** A ball of native radius `ρ e^{-t/γ}`, `t → ∞`, in a selected cell carries
vanishing native price: the rest of the annulus keeps the top momentum `≥ e^{-η/(2γ)}`, hence
price `≥ e^{-η}`, while the whole cell has price `1 + o(1)`. -/
theorem Selection.price_small_ball_of {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ}
    {Y : ℕ → Plane → ℝ} (S : Selection γ d a Y) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (Y n))
    (i : Fin d) (ha : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ a n i ^ Exps.r (γ n))
    (z : ℕ → Plane) (t : ℕ → ℝ) (ht : Tendsto t (𝔘 : Filter ℕ) atTop) :
    Tendsto (fun n => price (γ n) (rescale (S.P n i) (S.x n i) ((S.E n i).indicator (Y n)))
        (Metric.ball (z n) (refRadius (γ n) * Real.exp (-(t n / γ n))))) (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨c, hc, hac⟩ := ha
  set Z : ℕ → Plane → ℝ := fun n => rescale (S.P n i) (S.x n i) ((S.E n i).indicator (Y n))
  have OS := S.one_scale i
  obtain ⟨Cd, hCd⟩ := OS.small_disc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η ≤ ε / 2 := min_le_left _ _
  set δ := c * min (1 / 2) (ε / 8)
  have hδ : 0 < δ := mul_pos hc (lt_min (by norm_num) (by positivity))
  have hγsmall : ∀ᶠ n in (𝔘 : Filter ℕ), γ n ≤ η / 8 :=
    hγ0.eventually (ge_mem_nhds (by positivity))
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), γ n ≤ 1 := hγ0.eventually (ge_mem_nhds one_pos)
  have hdisc : ∀ᶠ n in (𝔘 : Filter ℕ), max Cd 0 * Real.exp (-t n) ≤ η / 16 ∧ 0 ≤ t n := by
    have h1 : Tendsto (fun n => max Cd 0 * Real.exp (-t n)) (𝔘 : Filter ℕ) (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
      simpa using this.const_mul (max Cd 0)
    filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < η / 16 by positivity)),
      ht.eventually (eventually_ge_atTop 0)] with n h1 h2 using ⟨h1, h2⟩
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ),
      (1 - η / 16) * (4 * π * γ n) ≤ mass (Z n) (cellAnnulus (γ n) (S.v n i) 0) := by
    filter_upwards [OS.mass_ann.eventually (Metric.ball_mem_nhds 0 (by positivity :
      (0 : ℝ) < η / 16))] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn
    have h4 : 0 < 4 * π * γ n := by have := hγ n; positivity
    have := hn.1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ h4] at this
    linarith
  have hhs := OS.hs ((η / 8) ^ 2) (by positivity)
  filter_upwards [hY, hac, hγsmall, hγ1, hdisc, hmass, hhs, hCd,
    (S.momentum i).eventually (Metric.ball_mem_nhds 0 hδ),
    (S.price_cell i).eventually (Metric.ball_mem_nhds 0 hδ)] with
    n hYn hcn hγn hγ1n hdn hmn hhn hCdn hmom hpc
  have hγ' := hγ n
  have hP := S.P_pos n i
  set A := cellAnnulus (γ n) (S.v n i) 0 with hAdef
  set B := Metric.ball (z n) (refRadius (γ n) * Real.exp (-(t n / γ n))) with hBdef
  set Zn := Z n with hZndef
  have hAm : MeasurableSet A := by
    simp only [A, cellAnnulus]
    exact (measurableSet_le measurable_const (measurable_id.sub_const _).norm).inter
      (measurableSet_le (measurable_id.sub_const _).norm measurable_const)
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hEm := S.measurable n i
  have hEY0 : ∀ x, 0 ≤ (S.E n i).indicator (Y n) x :=
    fun x => Set.indicator_nonneg (fun y _ => hYn.2.1 y) x
  have hZ0 : ∀ x, 0 ≤ Zn x := fun x => mul_nonneg (by positivity) (hEY0 _)
  have hZm : Measurable Zn :=
    measurable_const.mul ((hYn.1.indicator hEm).comp
      (measurable_const.add (measurable_const_smul _)))
  have hZp : MemLp Zn (ENNReal.ofReal (1 + γ n)) :=
    Cells.memLp_rescale hγ' hP _ (hYn.1.indicator hEm) hEY0
      (hYn.2.2.1.indicator hEm.nullMeasurableSet)
  have hZpi : Integrable fun x => Zn x ^ Exps.p (γ n) := integrable_rpow_p_of_memLp hγ' hZ0 hZp
  have hL0 : 0 ≤ L1 (γ n) := ENNReal.toReal_nonneg
  -- the price of the whole cell
  have htot : price (γ n) Zn Set.univ ≤ 1 + ε / 2 := by
    rw [hZndef, Cells.price_rescale hP _ hEY0, Cells.price_indicator hγ' hEm]
    rw [Real.dist_eq, sub_zero, abs_lt] at hmom hpc
    have hδc : δ ≤ c / 2 := by
      simp only [δ]; nlinarith [min_le_left (1 / 2 : ℝ) (ε / 8)]
    have hδε : δ ≤ c * (ε / 8) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    have hPr : 0 < S.P n i ^ Exps.r (γ n) := by linarith
    rw [Real.rpow_neg hP.le, ← div_eq_inv_mul, div_le_iff₀ hPr]
    nlinarith
  -- the annulus outside the ball
  set Z' := (A \ B).indicator Zn
  have hAB : MeasurableSet (A \ B) := hAm.diff hBm
  have hZ'0 : ∀ x, 0 ≤ Z' x := fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
  have hZ'm : Measurable Z' := hZm.indicator hAB
  have hZ'i : Integrable Z' := ((OS.int_ann n).mono_set Set.diff_subset).integrable_indicator hAB
  have hmA : mass Zn A = (∫ x, Z' x) + mass Zn (A ∩ B) := by
    rw [show (∫ x, Z' x) = ∫ x in A \ B, Zn x from integral_indicator hAB, mass, mass]
    have hU : A = (A \ B) ∪ (A ∩ B) := (Set.diff_union_inter A B).symm
    conv_lhs => rw [hU]
    exact setIntegral_union (Set.disjoint_sdiff_inter) (hAm.inter hBm)
      ((OS.int_ann n).mono_set Set.diff_subset) ((OS.int_ann n).mono_set Set.inter_subset_left)
  have hmA0 : 0 ≤ mass Zn A := setIntegral_nonneg hAm fun x _ => hZ0 x
  have hball : mass Zn (A ∩ B) ≤ η / 16 * mass Zn A := by
    have h1 := hCdn (z n) (t n) hdn.2
    refine h1.trans ?_
    have hp : Exps.p (γ n) ≤ 2 := by simp only [Exps.p]; linarith
    have h2 : Real.exp (-(2 * t n / Exps.p (γ n))) ≤ Real.exp (-t n) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ (Exps.p_pos hγ')]; nlinarith [hdn.2]
    calc Cd * Real.exp (-(2 * t n / Exps.p (γ n))) * mass Zn A
        ≤ max Cd 0 * Real.exp (-t n) * mass Zn A := by
          gcongr
          · exact le_max_left _ _
      _ ≤ η / 16 * mass Zn A := by gcongr; exact hdn.1
  set m' := ∫ x, Z' x
  have hm' : (1 - η / 16) ^ 2 * (4 * π * γ n) ≤ m' := by
    have h4 : 0 ≤ 4 * π * γ n := by positivity
    have : (1 - η / 16) * mass Zn A ≤ m' := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmn (by linarith : (0 : ℝ) ≤ 1 - η / 16)]
  have hm'pos : 0 < m' := by
    have h1 : 0 < 1 - η / 16 := by linarith
    have := hγ n
    exact lt_of_lt_of_le (by positivity) hm'
  have hZ'adm : Admissible (γ n) Z' := by
    refine ⟨hZ'm, hZ'0, hZp.indicator hAB.nullMeasurableSet, fun h0 => ?_⟩
    have : m' = 0 := by
      show ∫ x, Z' x = 0
      rw [integral_congr_ae h0]; simp
    linarith
  -- the test momentum
  set u := Real.exp (-(η / (2 * γ n)))
  have hu : 0 < u := Real.exp_pos _
  set cu := (2 * π)⁻¹ * besselK0 (u * refRadius (γ n))
  have hcu0 : 0 ≤ cu := mul_nonneg (by positivity) (besselK0_nonneg _)
  have hcu : (2 * π)⁻¹ * ((1 + η) / (2 * γ n) - 1) ≤ cu := by
    have hz : 0 < u * refRadius (γ n) := mul_pos hu (Real.exp_pos _)
    have h1 := log_inv_sub_one_le_besselK0 hz
    have e : Real.log (u * refRadius (γ n))⁻¹ = (1 + η) / (2 * γ n) := by
      rw [Real.log_inv, refRadius, ← Real.exp_add, Real.log_exp]; field_simp; ring
    rw [e] at h1
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hHS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Z' x * Z' y * (freeKernel u (x - y) - cu) ^ 2) ≤
      ENNReal.ofReal ((η / 8) ^ 2) := by
    refine le_trans ?_ (hhn u hu)
    refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    have hx : Z' x ≤ A.indicator Zn x := Set.indicator_le_indicator_of_subset Set.diff_subset
      (fun y => hZ0 y) x
    have hy : Z' y ≤ A.indicator Zn y := Set.indicator_le_indicator_of_subset Set.diff_subset
      (fun y => hZ0 y) y
    have := mul_le_mul hx hy (hZ'0 y) (Set.indicator_nonneg (fun y _ => hZ0 y) x)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hcm : 1 + Real.sqrt ((η / 8) ^ 2) ≤ cu * m' := by
    rw [Real.sqrt_sq (by positivity)]
    have h1 : (2 * π)⁻¹ * ((1 + η) / (2 * γ n) - 1) * ((1 - η / 16) ^ 2 * (4 * π * γ n)) =
        (1 + η - 2 * γ n) * (1 - η / 16) ^ 2 := by field_simp; ring
    have h2 : 0 ≤ (2 * π)⁻¹ * ((1 + η) / (2 * γ n) - 1) := by
      refine mul_nonneg (by positivity) ?_
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    have h3 : (1 + η - 2 * γ n) * (1 - η / 16) ^ 2 ≤ cu * m' := by
      rw [← h1]
      exact mul_le_mul hcu hm' (by positivity) hcu0
    have hw : 1 - η / 8 ≤ (1 - η / 16) ^ 2 := by nlinarith
    have hv : 1 + 3 * η / 4 ≤ 1 + η - 2 * γ n := by linarith
    have h4 : (1 + 3 * η / 4) * (1 - η / 8) ≤ (1 + η - 2 * γ n) * (1 - η / 16) ^ 2 :=
      mul_le_mul hv hw (by linarith) (by linarith)
    nlinarith
  have heig := one_le_eig_of_rankOne hγ' hZ'adm hZ'i hu hcu0 (sq_nonneg _) hHS hcm
  have hk := (bs_count hγ' hZ'adm hu le_rfl).2 heig
  have hk' := kSq_one_rpow_le hγ' (V := Z') ⟨hZ'adm.1, hZ'adm.2.1, hZ'adm.2.2.1⟩
  have hu2 : ENNReal.ofReal (u ^ 2) ^ γ n = ENNReal.ofReal (Real.exp (-η)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ'.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hu.le, Real.exp_eq_exp_ℝ, ← Real.exp_eq_exp_ℝ]
    simp only [u]
    rw [← Real.exp_mul]
    congr 2; push_cast; field_simp
  have hZ'pi : Integrable fun x => Z' x ^ (1 + γ n) := by
    have := integrable_rpow_p_of_memLp hγ' hZ'0 hZ'adm.2.2.1
    simpa [Exps.p] using this
  have hpZ' : Real.exp (-η) ≤ price (γ n) Z' Set.univ := by
    have h1 : ENNReal.ofReal (Real.exp (-η)) ≤ L 1 (γ n) * potentialNorm (γ n) Z' :=
      hu2 ▸ (ENNReal.rpow_le_rpow hk hγ'.le).trans hk'
    have hpn : potentialNorm (γ n) Z' = ENNReal.ofReal (potInt (γ n) Z' Set.univ) := by
      rw [potentialNorm, potInt, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal (by simpa [Exps.p] using hZ'pi)
          (Eventually.of_forall fun x => Real.rpow_nonneg (hZ'0 x) _)]
      rfl
    rw [hpn] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (L_one_ne_top hγ') ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ potInt (γ n) Z' Set.univ from
        setIntegral_nonneg MeasurableSet.univ fun x _ => Real.rpow_nonneg (hZ'0 x) _)] at h2
    exact h2
  rw [Cells.price_indicator hγ' hAB] at hpZ'
  -- additivity
  have hadd : price (γ n) Zn B + price (γ n) Zn (A \ B) ≤ price (γ n) Zn Set.univ := by
    simp only [price, potInt]
    rw [← mul_add, ← setIntegral_union (Set.disjoint_left.2 fun x (hxB : x ∈ B) (hxAB : x ∈ A \ B) => hxAB.2 hxB) hAB
      hZpi.integrableOn hZpi.integrableOn, Measure.restrict_univ]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hZpi
      (Eventually.of_forall fun x => Real.rpow_nonneg (hZ0 x) _)) hL0
  have hp0 : 0 ≤ price (γ n) Zn B :=
    mul_nonneg hL0 (setIntegral_nonneg hBm fun x _ => Real.rpow_nonneg (hZ0 x) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp0]
  have hexp : 1 - η < Real.exp (-η) := by
    have := Real.add_one_lt_exp (show -η ≠ 0 by linarith); linarith
  linarith

end LTFixedRank
