import LTFixedRank.Shallow.Budget.PosDef
import LTFixedRank.Shallow.Budget.Weighted
import LTFixedRank.Spectral.BSKernel
import LTFixedRank.Scalar.RankOne

/-!
# The `L^{2Q}` bound for the free potential of a cell (`(scalar)`, dual form)

For a source `f ≥ 0` of finite free energy `ν = ⟪f, f⟫_G` and `ψ = G_P * f`,
`∫ ψ^{2Q} ≤ (L₁ / P^r)^{1/γ} ν^Q` (`lintegral_freePot_rpow_le`). On the truncations
`Y_N = 𝟙_{B_N} min(ψ, N)^{2Q-2}` the free-kernel Cauchy–Schwarz inequality gives
`∫_{B_N} min(ψ, N)^{2Q} ≤ ‖B_{Y_N}(P)‖ ν`, and `(scalar)` bounds `‖B_{Y_N}(P)‖` by the same
integral; monotone convergence removes the truncation.
-/

open MeasureTheory Set Real Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Budget

variable {γ : ℝ}

theorem freePot_eq (u : ℝ) (f : Plane → ℝ) (x : Plane) :
    freePot u f x = ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y)) * ENNReal.ofReal (f y) := by
  unfold freePot
  exact lintegral_congr fun y => ENNReal.ofReal_mul (freeKernel_nonneg u _)

theorem kerForm_eq_freePot (u : ℝ) (a : Plane → ℝ≥0∞) (f : Plane → ℝ) (hf : Measurable f) :
    kerForm u a (fun y => ENNReal.ofReal (f y)) = ∫⁻ x, a x * freePot u f x := by
  unfold kerForm
  refine lintegral_congr fun x => ?_
  rw [freePot_eq, ← lintegral_const_mul]
  · exact lintegral_congr fun y => by ring
  · exact (ENNReal.measurable_ofReal.comp ((measurable_freeKernel u).comp
      (measurable_const.sub measurable_id))).mul (ENNReal.measurable_ofReal.comp hf)

/-- `⟪√Y h, √Y h⟫_G = ⟪h, B_Y(u) h⟫ ≤ ‖B_Y(u)‖ ‖h‖²` for `0 ≤ h ∈ L²`. -/
theorem kerForm_sqrt_le (hγ : 0 < γ) {Y : Plane → ℝ} (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) (h : L2)
    (hh : ∀ᵐ x ∂volume, 0 ≤ h x) :
    kerForm u (fun x => ENNReal.ofReal (Real.sqrt (Y x) * h x))
        (fun x => ENNReal.ofReal (Real.sqrt (Y x) * h x)) ≤
      ENNReal.ofReal (‖bsMul Y u‖ * ‖h‖ ^ 2) := by
  have hk := isBoundedKernel_bs hγ hY hY0 hYp hu
  set kb : Plane → Plane → ℝ := fun x y => Real.sqrt (Y x) * freeKernel u (x - y) * Real.sqrt (Y y)
    with hkb
  have hkb0 : ∀ x y, 0 ≤ kb x y := fun x y =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (freeKernel_nonneg u _)) (Real.sqrt_nonneg _)
  have hin := inner_kernelOp hk h h
  have hB : bsMul Y u = kernelOp volume kb := rfl
  have hle : ⟪h, bsMul Y u h⟫_ℝ ≤ ‖bsMul Y u‖ * ‖h‖ ^ 2 := by
    calc ⟪h, bsMul Y u h⟫_ℝ ≤ ‖h‖ * ‖bsMul Y u h‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖bsMul Y u‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left ((bsMul Y u).le_opNorm h) (norm_nonneg _)
      _ = _ := by ring
  rw [← hB] at hin
  have hprod := integrable_kernel_prod hk h h
  have hiter : ∫ x, h x * ∫ y, kb x y * h y =
      ∫ p, h p.1 * (kb p.1 p.2 * h p.2) ∂(volume.prod volume) := by
    rw [integral_prod _ hprod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (integral_const_mul _ _).symm)
  have hnn : ∀ᵐ p ∂((volume : Measure Plane).prod volume), 0 ≤ h p.1 * (kb p.1 p.2 * h p.2) := by
    have h1 := QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
        (ν := (volume : Measure Plane))) hh
    have h2 := QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
        (ν := (volume : Measure Plane))) hh
    filter_upwards [h1, h2] with p hp1 hp2
    exact mul_nonneg hp1 (mul_nonneg (hkb0 _ _) hp2)
  have hof : ENNReal.ofReal ⟪h, bsMul Y u h⟫_ℝ =
      kerForm u (fun x => ENNReal.ofReal (Real.sqrt (Y x) * h x))
        (fun x => ENNReal.ofReal (Real.sqrt (Y x) * h x)) := by
    rw [hin, hiter, ofReal_integral_eq_lintegral_ofReal hprod hnn,
      lintegral_prod _ hprod.aemeasurable.ennreal_ofReal]
    unfold kerForm
    refine lintegral_congr_ae ?_
    filter_upwards [hh] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hh] with y hy
    simp only [hkb]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hx),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)
        (freeKernel_nonneg u _))]
    congr 1
    ring
  rw [← hof]
  exact ENNReal.ofReal_le_ofReal hle

theorem kerForm_congr_ae {u : ℝ} {a a' b b' : Plane → ℝ≥0∞} (ha : a =ᵐ[volume] a')
    (hb : b =ᵐ[volume] b') : kerForm u a b = kerForm u a' b' := by
  unfold kerForm
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hb] with y hy
  rw [hx, hy]

/-- The real inequality closing the truncation argument. -/
theorem trunc_arith (hγ : 0 < γ) {I b ν L P : ℝ} (hI : 0 ≤ I) (hb : 0 ≤ b) (hν : 0 ≤ ν)
    (hL : 0 ≤ L) (hP : 0 < P) (h1 : I ^ 2 ≤ b * I * ν)
    (h2 : P ^ Exps.r γ * b ^ Exps.p γ ≤ L * I) :
    I ≤ (L / P ^ Exps.r γ) ^ (1 / γ) * ν ^ Exps.Q γ := by
  rcases hI.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hp := Exps.p_pos hγ
  have hPr : 0 < P ^ Exps.r γ := rpow_pos_of_pos hP _
  have hIb : I ≤ b * ν := by
    have : I * I ≤ (b * ν) * I := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hpos
  -- `I^p ≤ (L I / P^r) ν^p`
  have hbp : b ^ Exps.p γ ≤ L * I / P ^ Exps.r γ := by
    rw [le_div_iff₀ hPr]; linarith
  have h3 : I ^ Exps.p γ ≤ L * I / P ^ Exps.r γ * ν ^ Exps.p γ := by
    calc I ^ Exps.p γ ≤ (b * ν) ^ Exps.p γ := rpow_le_rpow hI hIb hp.le
      _ = b ^ Exps.p γ * ν ^ Exps.p γ := mul_rpow hb hν
      _ ≤ _ := mul_le_mul_of_nonneg_right hbp (rpow_nonneg hν _)
  -- divide by `I`: `I^γ ≤ (L / P^r) ν^p`
  have h4 : I ^ γ ≤ L / P ^ Exps.r γ * ν ^ Exps.p γ := by
    have e : I ^ Exps.p γ = I * I ^ γ := by
      rw [show Exps.p γ = 1 + γ from rfl, rpow_add hpos, rpow_one]
    rw [e] at h3
    have : I * I ^ γ ≤ I * (L / P ^ Exps.r γ * ν ^ Exps.p γ) := by
      calc I * I ^ γ ≤ L * I / P ^ Exps.r γ * ν ^ Exps.p γ := h3
        _ = I * (L / P ^ Exps.r γ * ν ^ Exps.p γ) := by ring
    exact le_of_mul_le_mul_left this hpos
  have h5 := rpow_le_rpow (rpow_nonneg hI _) h4 (by positivity : (0 : ℝ) ≤ 1 / γ)
  rw [← rpow_mul hI, mul_one_div_cancel hγ.ne', rpow_one,
    mul_rpow (div_nonneg hL hPr.le) (rpow_nonneg hν _), ← rpow_mul hν] at h5
  calc I ≤ _ := h5
    _ = _ := by
        congr 2
        simp only [Exps.p, Exps.Q]; field_simp


/-- One truncation: with `m = min(ψ, N)`, `t = m.toReal`, `I_N = ∫_{B_N} m^{2Q}`,
`I_N ≤ (L₁/P^r)^{1/γ} ν^Q`. -/
theorem trunc_bound (hγ : 0 < γ) {P : ℝ} (hP : 0 < P) {f : Plane → ℝ} (hfm : Measurable f)
    (hA : kerForm P (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (f x)) ≠ ⊤)
    (N : ℕ) :
    ∫⁻ x in ball (0 : Plane) N, min (freePot P f x) (N : ℝ≥0∞) ^ (2 * Exps.Q γ) ≤
      ENNReal.ofReal ((L1 γ / P ^ Exps.r γ) ^ (1 / γ) *
        (kerForm P (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (f x))).toReal ^
          Exps.Q γ) := by
  set ψ := freePot P f with hψ
  have hψm : Measurable ψ := measurable_freePot P hfm
  have hQ := Exps.Q_pos hγ
  have hQ1 := Exps.one_lt_Q hγ
  set B := ball (0 : Plane) N with hBdef
  have hBm : MeasurableSet B := measurableSet_ball
  have hBfin : volume B < ⊤ := measure_ball_lt_top
  set m : Plane → ℝ≥0∞ := fun x => min (ψ x) (N : ℝ≥0∞) with hm
  have hmm : Measurable m := hψm.min measurable_const
  have hmN : ∀ x, m x ≤ N := fun x => min_le_right _ _
  have hmtop : ∀ x, m x ≠ ⊤ := fun x => ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (hmN x)
  set t : Plane → ℝ := fun x => (m x).toReal with ht
  have htm : Measurable t := hmm.ennreal_toReal
  have ht0 : ∀ x, 0 ≤ t x := fun x => ENNReal.toReal_nonneg
  have htN : ∀ x, t x ≤ N := fun x => by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (hmN x); simpa using this
  have hmt : ∀ x, m x = ENNReal.ofReal (t x) := fun x => (ENNReal.ofReal_toReal (hmtop x)).symm
  set I := ∫⁻ x in B, m x ^ (2 * Exps.Q γ) with hI
  have hIeq : I = ∫⁻ x in B, ENNReal.ofReal (t x ^ (2 * Exps.Q γ)) :=
    setLIntegral_congr_fun hBm fun x _ => by
      rw [hmt x, ENNReal.ofReal_rpow_of_nonneg (ht0 x) (by positivity)]
  have hItop : I ≠ ⊤ := by
    have hle : I ≤ (N : ℝ≥0∞) ^ (2 * Exps.Q γ) * volume B :=
      calc I ≤ ∫⁻ x in B, (N : ℝ≥0∞) ^ (2 * Exps.Q γ) :=
            setLIntegral_mono' hBm fun x _ => ENNReal.rpow_le_rpow (hmN x) (by positivity)
        _ = _ := setLIntegral_const _ _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.natCast_ne_top N)) hBfin.ne) hle
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
  -- the truncated potential and the test function
  set Y : Plane → ℝ := B.indicator (fun x => t x ^ (2 * Exps.Q γ - 2)) with hYdef
  set hf : Plane → ℝ := B.indicator (fun x => t x ^ Exps.Q γ) with hhfdef
  have hYm : Measurable Y := (htm.pow_const _).indicator hBm
  have hhfm : Measurable hf := (htm.pow_const _).indicator hBm
  have hY0 : ∀ x, 0 ≤ Y x := fun x => Set.indicator_nonneg (fun x _ => rpow_nonneg (ht0 x) _) x
  have hhf0 : ∀ x, 0 ≤ hf x := fun x => Set.indicator_nonneg (fun x _ => rpow_nonneg (ht0 x) _) x
  have hmemB : ∀ {g : Plane → ℝ} {q : ℝ≥0∞} (C : ℝ), Measurable g → (∀ x, |g x| ≤ C) →
      MemLp (B.indicator g) q := by
    intro g q C hg hgC
    rw [memLp_indicator_iff_restrict hBm.nullMeasurableSet]
    exact MemLp.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgC x)
  have hYp : MemLp Y (ENNReal.ofReal (1 + γ)) :=
    hmemB ((N : ℝ) ^ (2 * Exps.Q γ - 2)) (htm.pow_const _) fun x => by
      rw [abs_of_nonneg (rpow_nonneg (ht0 x) _)]
      exact rpow_le_rpow (ht0 x) (htN x) (by linarith)
  have hhfp : MemLp hf 2 :=
    hmemB ((N : ℝ) ^ Exps.Q γ) (htm.pow_const _) fun x => by
      rw [abs_of_nonneg (rpow_nonneg (ht0 x) _)]
      exact rpow_le_rpow (ht0 x) (htN x) hQ.le
  set h : L2 := hhfp.toLp hf with hhdef
  have hhae : (h : Plane → ℝ) =ᵐ[volume] hf := MemLp.coeFn_toLp hhfp
  have hh0 : ∀ᵐ x ∂volume, 0 ≤ h x := by
    filter_upwards [hhae] with x hx; rw [hx]; exact hhf0 x
  -- `√Y h = 𝟙_B t^{2Q-1}`
  have hsq : ∀ x, Real.sqrt (Y x) * hf x = B.indicator (fun x => t x ^ (2 * Exps.Q γ - 1)) x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hYdef, hhfdef, Set.indicator_of_mem hx]
      have e1 : t x ^ (2 * Exps.Q γ - 2) = (t x ^ (Exps.Q γ - 1)) ^ 2 := by
        rw [← rpow_natCast, ← rpow_mul (ht0 x)]; congr 1; push_cast; ring
      rw [e1, Real.sqrt_sq (rpow_nonneg (ht0 x) _), ← rpow_add' (ht0 x) (by linarith)]
      congr 1; ring
    · simp [hYdef, hhfdef, Set.indicator_of_notMem hx]
  set a : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (Y x) * hf x) with hadef
  have ham : Measurable a :=
    ENNReal.measurable_ofReal.comp ((hYm.sqrt).mul hhfm)
  set F : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (f x) with hFdef
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hfm
  set A := kerForm P F F with hAdef
  -- `⟪a, a⟫_G ≤ ‖B_Y‖ ‖h‖²`
  have hYmem := hYp
  have haa : kerForm P a a ≤ ENNReal.ofReal (‖bsMul Y P‖ * ‖h‖ ^ 2) := by
    have hcong : (fun x => ENNReal.ofReal (Real.sqrt (Y x) * h x)) =ᵐ[volume] a := by
      filter_upwards [hhae] with x hx; simp only [hadef, hx]
    rw [← kerForm_congr_ae hcong hcong]
    exact kerForm_sqrt_le hγ hYm hY0 hYp hP h hh0
  have hnormh : ‖h‖ ^ 2 = I.toReal := by
    rw [hhdef, Lp.norm_toLp, eLpNorm_two_eq hhfm.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, ← rpow_natCast, ← rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [hIeq, ← lintegral_indicator hBm]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B
    · simp only [hhfdef, Set.indicator_of_mem hx]
      rw [Real.eNorm_eq_ofReal (rpow_nonneg (ht0 x) _), ← ENNReal.ofReal_pow
        (rpow_nonneg (ht0 x) _), ← rpow_natCast, ← rpow_mul (ht0 x)]
      norm_num [mul_comm]
    · simp [hhfdef, Set.indicator_of_notMem hx]
  -- `⟪a, f⟫_G ≥ I`
  have haf : I ≤ kerForm P a F := by
    rw [hFdef, kerForm_eq_freePot P a f hfm, hIeq, ← lintegral_indicator hBm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have ha' : a x = ENNReal.ofReal (t x ^ (2 * Exps.Q γ - 1)) := by
        simp only [hadef]; rw [hsq x, Set.indicator_of_mem hx]
      rw [ha']
      calc ENNReal.ofReal (t x ^ (2 * Exps.Q γ))
          = ENNReal.ofReal (t x ^ (2 * Exps.Q γ - 1)) * ENNReal.ofReal (t x) := by
            rw [← ENNReal.ofReal_mul (rpow_nonneg (ht0 x) _),
              ← rpow_add_one' (ht0 x) (by linarith)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (t x ^ (2 * Exps.Q γ - 1)) * ψ x := by
            gcongr
            rw [← hmt x]; exact min_le_left _ _
    · rw [Set.indicator_of_notMem hx]; positivity
  -- Cauchy–Schwarz
  have hcs := kerForm_sq_le hP ham hFm
  have hI2 : I ^ 2 ≤ ENNReal.ofReal (‖bsMul Y P‖ * I.toReal) * A := by
    rw [← hnormh]
    calc I ^ 2 ≤ kerForm P a F ^ 2 := pow_le_pow_left₀ (by positivity) haf 2
      _ ≤ kerForm P a a * kerForm P F F := hcs
      _ ≤ _ := by gcongr
  set Ir := I.toReal with hIr
  set ν := A.toReal with hν
  have hIofr : I = ENNReal.ofReal Ir := (ENNReal.ofReal_toReal hItop).symm
  have hAofr : A = ENNReal.ofReal ν := (ENNReal.ofReal_toReal hA).symm
  have hIr0 : 0 ≤ Ir := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ ν := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ ‖bsMul Y P‖ := norm_nonneg _
  have h1 : Ir ^ 2 ≤ ‖bsMul Y P‖ * Ir * ν := by
    rw [hIofr, hAofr, ← ENNReal.ofReal_pow hIr0, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hI2
    simpa [ENNReal.toReal_ofReal hIr0] using hI2
  rw [hIofr]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hYz : Y =ᵐ[volume] 0
  · -- the truncation vanishes
    have : I = 0 := by
      rw [hIeq, ← lintegral_indicator hBm]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hYz] with x hx
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        simp only [hYdef, Set.indicator_of_mem hxB, Pi.zero_apply] at hx
        have ht : t x = 0 := by
          by_contra hne
          exact (rpow_pos_of_pos (lt_of_le_of_ne (ht0 x) (Ne.symm hne)) _).ne' hx
        simp [ht, zero_rpow (by positivity : (2 * Exps.Q γ) ≠ 0)]
      · rw [Set.indicator_of_notMem hxB]
    have hIr' : Ir = 0 := by rw [hIr, this]; rfl
    rw [hIr']
    exact mul_nonneg (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (rpow_nonneg hP.le _)) _)
      (rpow_nonneg hν0 _)
  have hadm : Admissible γ Y := ⟨hYm, hY0, hYp, hYz⟩
  have hsb := scalar_bound hγ hadm hP
  have hpot : potInt γ Y Set.univ = Ir := by
    unfold potInt
    rw [Measure.restrict_univ]
    have e : ∀ x, Y x ^ Exps.p γ = B.indicator (fun x => t x ^ (2 * Exps.Q γ)) x := by
      intro x
      by_cases hx : x ∈ B
      · simp only [hYdef, Set.indicator_of_mem hx]
        rw [← rpow_mul (ht0 x)]
        congr 1
        simp only [Exps.p, Exps.Q]; field_simp; ring
      · simp only [hYdef, Set.indicator_of_notMem hx]
        exact zero_rpow (Exps.p_pos hγ).ne'
    simp_rw [e]
    rw [integral_indicator hBm, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => rpow_nonneg (ht0 x) _)
      (htm.pow_const _).aestronglyMeasurable, hIr, hIeq]
  rw [price, hpot] at hsb
  exact trunc_arith hγ hIr0 hb0 hν0 ENNReal.toReal_nonneg hP h1 hsb

/-- **`(scalar)`, dual form, for free potentials**: `∫ ψ^{2Q} ≤ (L₁/P^r)^{1/γ} ν^Q` for
`ψ = G_P * f`, `f ≥ 0`, `ν = ⟪f, f⟫_G < ∞`. -/
theorem lintegral_freePot_rpow_le (hγ : 0 < γ) {P : ℝ} (hP : 0 < P) {f : Plane → ℝ}
    (hfm : Measurable f)
    (hA : kerForm P (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (f x)) ≠ ⊤) :
    ∫⁻ x, freePot P f x ^ (2 * Exps.Q γ) ≤
      ENNReal.ofReal ((L1 γ / P ^ Exps.r γ) ^ (1 / γ) *
        (kerForm P (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (f x))).toReal ^
          Exps.Q γ) := by
  set ψ := freePot P f with hψ
  have hψm : Measurable ψ := measurable_freePot P hfm
  have hQ := Exps.Q_pos hγ
  set g : ℕ → Plane → ℝ≥0∞ := fun N => (ball (0 : Plane) N).indicator
    (fun x => min (ψ x) (N : ℝ≥0∞) ^ (2 * Exps.Q γ)) with hg
  have hgm : ∀ N, Measurable (g N) := fun N =>
    ((hψm.min measurable_const).pow_const _).indicator measurableSet_ball
  have hmono : Monotone g := by
    intro N N' hNN' x
    simp only [hg]
    by_cases hx : x ∈ ball (0 : Plane) N
    · have hx' : x ∈ ball (0 : Plane) N' :=
        ball_subset_ball (by exact_mod_cast hNN') hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hNN')) (by positivity)
    · rw [Set.indicator_of_notMem hx]; positivity
  have hsup : ∀ x, ψ x ^ (2 * Exps.Q γ) = ⨆ N, g N x := by
    intro x
    refine le_antisymm ?_ (iSup_le fun N => ?_)
    · -- choose `N` past `‖x‖` and `ψ x`
      obtain ⟨N0, hN0⟩ := exists_nat_gt ‖x‖
      by_cases htop : ψ x = ⊤
      · rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
        refine (iSup_eq_top.2 fun b hb => ?_).ge
        obtain ⟨N1, hN1⟩ := exists_nat_gt (b.toReal + 1)
        set N := max N0 N1 with hNdef
        have hxb : x ∈ ball (0 : Plane) (N : ℕ) := by
          rw [mem_ball, dist_zero_right]
          exact lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left _ _)
        refine ⟨N, ?_⟩
        simp only [hg, Set.indicator_of_mem hxb, htop, min_eq_right le_top]
        have hN1' : (1 : ℝ≥0∞) ≤ N := by
          have : (1 : ℝ) ≤ N := by
            have := ENNReal.toReal_nonneg (a := b)
            exact le_trans (by linarith) (le_trans hN1.le (by exact_mod_cast le_max_right _ _))
          exact_mod_cast this
        have hbN : b < N := by
          rw [← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
            (by linarith [(show (N1 : ℝ) ≤ N by exact_mod_cast le_max_right _ _)])
        calc b < N := hbN
          _ = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ (N : ℝ≥0∞) ^ (2 * Exps.Q γ) :=
              ENNReal.rpow_le_rpow_of_exponent_le hN1' (by linarith [Exps.one_lt_Q hγ])
      · obtain ⟨N1, hN1⟩ := exists_nat_gt (ψ x).toReal
        refine le_iSup_of_le (max N0 N1) (le_of_eq ?_)
        have hxb : x ∈ ball (0 : Plane) (max N0 N1 : ℕ) := by
          rw [mem_ball, dist_zero_right]
          exact lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left _ _)
        simp only [hg, Set.indicator_of_mem hxb]
        congr 1
        refine (min_eq_left ?_).symm
        rw [← ENNReal.ofReal_toReal htop]
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_trans hN1.le (by exact_mod_cast le_max_right _ _))
    · simp only [hg]
      by_cases hx : x ∈ ball (0 : Plane) N
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_left _ _) (by positivity)
      · rw [Set.indicator_of_notMem hx]; positivity
  simp_rw [hsup]
  rw [lintegral_iSup hgm hmono]
  refine iSup_le fun N => ?_
  simp only [hg]
  rw [lintegral_indicator measurableSet_ball]
  exact trunc_bound hγ hP hfm hA N


end Budget

end LTFixedRank
