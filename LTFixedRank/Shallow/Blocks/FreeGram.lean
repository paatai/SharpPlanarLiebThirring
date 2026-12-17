import LTFixedRank.Shallow.Blocks.DiagDer
import LTFixedRank.Shallow.Blocks.PoleMoments
import LTFixedRank.Spectral.Resolvent.Extensions.Compose

/-!
# The free Gram operator on a tiny core (paper, Section 5.4, `(diagder)` for `W = 0`)

For `K₀ = u R_u^0 √Y` (`freeResSqrt`):

* `norm_freeResSqrt_le`: `‖K₀‖² ≤ μ/(4π)` (Hilbert–Schmidt, `‖G_u‖₂² = 1/(4πu²)`);
* `two_adjoint_freeResSqrt`: `2 K₀* K₀` has kernel `√Y(x) P(u|x-y|) √Y(y) / (2π)` (kernel
  composition and the Gram identity);
* `norm_free_diagder_le`: `‖2 K₀* K₀ - (μ/2π)|w⟩⟨w|‖ ≤ 4uρ μ/(2π)` for `Y` supported in a ball
  of radius `ρ`, from `|P(t) - 1| ≤ t`.

These give the hypotheses `hK0` and `hfree0` of `diagder_of`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- A lintegral Hilbert–Schmidt bound gives a bounded kernel and the operator-norm bound. -/
theorem hs_kernel_bound {k : Plane → Plane → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry k) (volume.prod volume)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    IsBoundedKernel volume k ∧ ‖kernelOp volume k‖ ≤ M := by
  have hE : eLpNorm (Function.uncurry k) 2 (volume.prod volume) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    have hpt : ∀ p : Plane × Plane, ‖Function.uncurry k p‖ₑ ^ (ENNReal.toReal 2) =
        ENNReal.ofReal (Function.uncurry k p ^ 2) := by
      intro p
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp_rw [hpt]
    have hmeas : AEMeasurable (fun p : Plane × Plane => ENNReal.ofReal (Function.uncurry k p ^ 2))
        (volume.prod volume) := (hm.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hmeas, ENNReal.toReal_ofNat]
    calc (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Function.uncurry k (x, y) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (M ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hM]
  have hk : MemLp (Function.uncurry k) 2 (volume.prod volume) :=
    lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  refine ⟨isBoundedKernel_of_memLp hk, (norm_kernelOp_le hm (kernelBound_hilbertSchmidt hk)).trans ?_⟩
  rw [ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_le_of_le_ofReal hM hE

lemma integral_freeKernel_sq {u : ℝ} (hu : 0 < u) (y : Plane) :
    Integrable (fun x => freeKernel u (x - y) ^ 2) ∧
      ∫ x, freeKernel u (x - y) ^ 2 = (4 * Real.pi * u ^ 2)⁻¹ := by
  have h := integral_freeKernel_mul_freeKernel hu y y
  rw [sub_self, norm_zero, mul_zero, besselPInt_zero, one_div] at h
  simp_rw [← sq] at h
  refine ⟨?_, h⟩
  by_contra hni
  rw [integral_undef hni] at h
  have : (0 : ℝ) < (4 * Real.pi * u ^ 2)⁻¹ := by positivity
  linarith

/-- The kernel of `u R_u^0 √Y`. -/
def freeResKernel (Y : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  u * freeKernel u (x - y) * Real.sqrt (Y y)

lemma measurable_freeResKernel {Y : Plane → ℝ} (hYm : Measurable Y) (u : ℝ) :
    Measurable (Function.uncurry (freeResKernel Y u)) := by
  have hG : Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
    (measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)
  exact (hG.const_mul u).mul ((hYm.comp measurable_snd).sqrt)

/-- `‖u R_u^0 √Y‖² ≤ μ/(4π)` by the Hilbert–Schmidt norm. -/
theorem freeResSqrt_bound {Y : Plane → ℝ} {u : ℝ} (hu : 0 < u) (hYm : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYint : Integrable Y) :
    IsBoundedKernel volume (freeResKernel Y u) ∧
      ‖freeResSqrt Y u‖ ≤ Real.sqrt ((∫ x, Y x) / (4 * Real.pi)) := by
  have hμ0 : 0 ≤ ∫ x, Y x := integral_nonneg hY0
  have hm := measurable_freeResKernel hYm u
  refine hs_kernel_bound hm.aestronglyMeasurable (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]
  have hpt : ∀ x y, ENNReal.ofReal (freeResKernel Y u x y ^ 2) =
      ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (freeKernel u (x - y) ^ 2) := by
    intro x y
    rw [← ENNReal.ofReal_mul (by have := hY0 y; positivity)]
    congr 1
    simp only [freeResKernel]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hY0 y)]
    ring
  simp_rw [hpt]
  have hjoint : AEMeasurable (Function.uncurry fun x y =>
      ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (freeKernel u (x - y) ^ 2))
      (volume.prod volume) := by
    have hG : Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
      (measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)
    exact ((((hYm.comp measurable_snd).const_mul _).ennreal_ofReal).mul
      ((hG.pow_const 2).ennreal_ofReal)).aemeasurable
  rw [lintegral_lintegral_swap hjoint]
  have hin : ∀ y, ∫⁻ x, ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (freeKernel u (x - y) ^ 2) =
      ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (4 * Real.pi * u ^ 2)⁻¹ := by
    intro y
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    obtain ⟨hint, hval⟩ := integral_freeKernel_sq hu y
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _),
      hval]
  simp_rw [hin]
  have hin2 : ∀ y, ENNReal.ofReal (u ^ 2 * Y y) * ENNReal.ofReal (4 * Real.pi * u ^ 2)⁻¹ =
      ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal (Y y) := by
    intro y
    rw [← ENNReal.ofReal_mul (by have := hY0 y; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  simp_rw [hin2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hYint (Eventually.of_forall hY0),
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The kernel `√Y(x) P(u|x-y|) √Y(y) / (2π)` of `2 K₀* K₀`. -/
def freeGramKernel (Y : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  Real.sqrt (Y x) * Real.sqrt (Y y) * besselPInt (u * ‖x - y‖) / (2 * Real.pi)

lemma lintegral_sqrt_mul_sqrt_sq {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYint : Integrable Y) (c : ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (c ^ 2 * Y x * Y y) =
      ENNReal.ofReal (c ^ 2 * (∫ x, Y x) * (∫ x, Y x)) := by
  have hYe : Measurable fun y => ENNReal.ofReal (Y y) := hYm.ennreal_ofReal
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (c ^ 2 * Y x * Y y) =
      ENNReal.ofReal (c ^ 2 * Y x) * ENNReal.ofReal (∫ y, Y y) := by
    intro x
    simp_rw [ENNReal.ofReal_mul (by have := hY0 x; positivity : 0 ≤ c ^ 2 * Y x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal hYint (Eventually.of_forall hY0)]
  simp_rw [hin]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hYint (Eventually.of_forall hY0),
    ← ENNReal.ofReal_mul (sq_nonneg c),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg c) (integral_nonneg hY0))]

/-- A kernel bounded by `c √Y(x) √Y(y)` has operator norm at most `c μ`. -/
theorem kernel_bound_of_sqrt {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYint : Integrable Y) {k : Plane → Plane → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry k) (volume.prod volume)) {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ x y, |k x y| ≤ c * Real.sqrt (Y x) * Real.sqrt (Y y)) :
    IsBoundedKernel volume k ∧ ‖kernelOp volume k‖ ≤ c * ∫ x, Y x := by
  have hμ0 : 0 ≤ ∫ x, Y x := integral_nonneg hY0
  refine hs_kernel_bound hm (by positivity) ?_
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y ^ 2)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (c ^ 2 * Y x * Y y) := by
        refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
        have h := hk x y
        have h0 : 0 ≤ c * Real.sqrt (Y x) * Real.sqrt (Y y) := by positivity
        calc k x y ^ 2 = |k x y| ^ 2 := (sq_abs _).symm
          _ ≤ (c * Real.sqrt (Y x) * Real.sqrt (Y y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = c ^ 2 * Y x * Y y := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (hY0 x), Real.sq_sqrt (hY0 y)]
    _ = ENNReal.ofReal (c ^ 2 * (∫ x, Y x) * (∫ x, Y x)) :=
        lintegral_sqrt_mul_sqrt_sq hYm hY0 hYint c
    _ = ENNReal.ofReal ((c * ∫ x, Y x) ^ 2) := by congr 1; ring

lemma measurable_freeGramKernel {Y : Plane → ℝ} (hYm : Measurable Y) (u : ℝ) :
    Measurable (Function.uncurry (freeGramKernel Y u)) := by
  have hP : Measurable fun p : Plane × Plane => besselPInt (u * ‖p.1 - p.2‖) :=
    continuous_besselPInt.measurable.comp ((measurable_fst.sub measurable_snd).norm.const_mul u)
  exact ((((hYm.comp measurable_fst).sqrt).mul ((hYm.comp measurable_snd).sqrt)).mul hP).div_const _

/-- `2 K₀* K₀` is the integral operator with kernel `√Y(x) P(u|x-y|) √Y(y) / (2π)`. -/
theorem two_adjoint_freeResSqrt {Y : Plane → ℝ} {u : ℝ} (hu : 0 < u) (hYm : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYint : Integrable Y) :
    (2 : ℝ) • (ContinuousLinearMap.adjoint (freeResSqrt Y u) ∘L freeResSqrt Y u) =
      kernelOp volume (freeGramKernel Y u) := by
  set k0 := freeResKernel Y u
  have hk : IsBoundedKernel volume k0 := (freeResSqrt_bound hu hYm hY0 hYint).1
  have hT : ∀ z : Plane, |(fun _ : Plane => (1 : ℝ)) z| ≤ 1 := fun _ => by simp
  have hcomp := kernelOp_compKernel hk.swap hk measurable_const hT
  have hid : mulL2 (fun _ : Plane => (1 : ℝ)) measurable_const hT ∘L kernelOp volume k0 =
      kernelOp volume k0 := by
    ext1 g
    simp only [ContinuousLinearMap.comp_apply]
    refine Lp.ext ((coeFn_mulL2 measurable_const hT _).trans ?_)
    exact Eventually.of_forall fun x => one_mul _
  have hval : (2 : ℝ) • compKernel (fun x y => k0 y x) (fun _ => 1) k0 = freeGramKernel Y u := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, compKernel, freeGramKernel, k0, freeResKernel]
    have : (fun z => u * freeKernel u (z - x) * Real.sqrt (Y x) * 1 *
        (u * freeKernel u (z - y) * Real.sqrt (Y y))) = fun z =>
          (Real.sqrt (Y x) * Real.sqrt (Y y) * u ^ 2) *
            (freeKernel u (z - x) * freeKernel u (z - y)) := by
      funext z; ring
    rw [this, integral_const_mul]
    have h2 := two_mul_sq_integral_freeKernel_mul hu x y
    calc 2 * (Real.sqrt (Y x) * Real.sqrt (Y y) * u ^ 2 *
          ∫ z, freeKernel u (z - x) * freeKernel u (z - y))
        = Real.sqrt (Y x) * Real.sqrt (Y y) *
            (2 * u ^ 2 * ∫ z, freeKernel u (z - x) * freeKernel u (z - y)) := by ring
      _ = _ := by rw [h2]; ring
  have hkc : IsBoundedKernel volume (compKernel (fun x y => k0 y x) (fun _ => 1) k0) :=
    hk.swap.comp hk measurable_const hT
  change (2 : ℝ) • (ContinuousLinearMap.adjoint (kernelOp volume k0) ∘L kernelOp volume k0) = _
  rw [adjoint_kernelOp hk, ← hid, hcomp.symm, ← kernelOp_smul _ hkc, hval]

/-- **The free diagonal derivative**: for `Y` supported in a ball of radius `ρ`,
`‖2 K₀* K₀ - (μ/2π)|w⟩⟨w|‖ ≤ (uρ/π) μ`. -/
theorem norm_free_diagder_le {Y : Plane → ℝ} {u ρ : ℝ} (hu : 0 < u) (hρ : 0 ≤ ρ)
    (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x) (hYint : Integrable Y) (c : Plane)
    (hsupp : ∀ x, Y x ≠ 0 → x ∈ closedBall c ρ) :
    ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (freeResSqrt Y u) ∘L freeResSqrt Y u) -
        chargeRankOne Y‖ ≤ u * ρ / Real.pi * ∫ x, Y x := by
  rw [two_adjoint_freeResSqrt hu hYm hY0 hYint]
  set kR : Plane → Plane → ℝ := fun x y => (2 * Real.pi)⁻¹ * Real.sqrt (Y x) * Real.sqrt (Y y)
  have hmR : Measurable (Function.uncurry kR) :=
    (((hYm.comp measurable_fst).sqrt).const_mul _).mul ((hYm.comp measurable_snd).sqrt)
  have hmR' : Measurable (Function.uncurry ((-1 : ℝ) • kR)) := by
    exact hmR.const_mul (-1)
  have hmP := measurable_freeGramKernel hYm u
  have hmD : Measurable (Function.uncurry (freeGramKernel Y u + (-1 : ℝ) • kR)) := by
    exact hmP.add hmR'
  have hP1 : ∀ z, 0 ≤ z → |besselPInt z| ≤ 1 := fun z hz => by
    rw [abs_of_pos (besselPInt_pos z)]; exact besselPInt_le_one z
  have hbP : IsBoundedKernel volume (freeGramKernel Y u) :=
    (kernel_bound_of_sqrt hYm hY0 hYint hmP.aestronglyMeasurable (c := (2 * Real.pi)⁻¹)
      (by positivity) fun x y => by
        simp only [freeGramKernel]
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (Y x) * Real.sqrt (Y y)),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have := hP1 (u * ‖x - y‖) (by positivity)
        have h0 : 0 ≤ Real.sqrt (Y x) * Real.sqrt (Y y) := by positivity
        rw [div_le_iff₀ (by positivity)]
        calc Real.sqrt (Y x) * Real.sqrt (Y y) * |besselPInt (u * ‖x - y‖)|
            ≤ Real.sqrt (Y x) * Real.sqrt (Y y) * 1 := by gcongr
          _ = _ := by field_simp).1
  have hbR : IsBoundedKernel volume ((-1 : ℝ) • kR) :=
    (kernel_bound_of_sqrt hYm hY0 hYint hmR'.aestronglyMeasurable
      (c := (2 * Real.pi)⁻¹) (by positivity) fun x y => by
        simp only [kR, Pi.smul_apply, smul_eq_mul, neg_one_mul, abs_neg]
        rw [abs_of_nonneg (by positivity)]).1
  have hsplit : kernelOp volume (freeGramKernel Y u) - chargeRankOne Y =
      kernelOp volume (freeGramKernel Y u + (-1 : ℝ) • kR) := by
    have hbR' : IsBoundedKernel volume kR :=
      (kernel_bound_of_sqrt hYm hY0 hYint hmR.aestronglyMeasurable
        (c := (2 * Real.pi)⁻¹) (by positivity) fun x y => by
          simp only [kR]; rw [abs_of_nonneg (by positivity)]).1
    rw [kernelOp_add hbP hbR, kernelOp_smul _ hbR', sub_eq_add_neg]
    congr 1
    rw [show chargeRankOne Y = kernelOp volume kR from rfl]
    exact (neg_one_smul ℝ _).symm
  rw [hsplit]
  refine (kernel_bound_of_sqrt hYm hY0 hYint
    hmD.aestronglyMeasurable (c := u * ρ / Real.pi)
    (by positivity) fun x y => ?_).2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, freeGramKernel, kR]
  have h0 : 0 ≤ Real.sqrt (Y x) * Real.sqrt (Y y) := by positivity
  by_cases hx : Y x = 0
  · simp [hx]
  by_cases hy : Y y = 0
  · simp [hy]
  have hxy : ‖x - y‖ ≤ 2 * ρ := by
    have h1 := hsupp x hx; have h2 := hsupp y hy
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have hP := abs_gram_sub_le hu x y
  rw [two_mul_sq_integral_freeKernel_mul hu] at hP
  have heq : Real.sqrt (Y x) * Real.sqrt (Y y) * besselPInt (u * ‖x - y‖) / (2 * Real.pi) +
      -1 * ((2 * Real.pi)⁻¹ * Real.sqrt (Y x) * Real.sqrt (Y y)) =
      Real.sqrt (Y x) * Real.sqrt (Y y) *
        (besselPInt (u * ‖x - y‖) / (2 * Real.pi) - (2 * Real.pi)⁻¹) := by ring
  rw [heq, abs_mul, abs_of_nonneg h0]
  calc Real.sqrt (Y x) * Real.sqrt (Y y) *
        |besselPInt (u * ‖x - y‖) / (2 * Real.pi) - (2 * Real.pi)⁻¹|
      ≤ Real.sqrt (Y x) * Real.sqrt (Y y) * (u * ‖x - y‖ / (2 * Real.pi)) := by gcongr
    _ ≤ Real.sqrt (Y x) * Real.sqrt (Y y) * (u * (2 * ρ) / (2 * Real.pi)) := by gcongr
    _ = u * ρ / Real.pi * Real.sqrt (Y x) * Real.sqrt (Y y) := by field_simp

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem ShallowCells.eventually_mass_le (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n := by
  rw [eventually_all]
  intro i
  filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
  have hγn := T.γ_pos n
  have h := (abs_lt.1 hn).2
  simp only [LTFixedRank.mass, Measure.restrict_univ] at h
  have h4 : (0 : ℝ) < 4 * Real.pi * T.γ n := by positivity
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h4] at h
  linarith

/-- The hypothesis `hK0` of `diagder_of`: `‖u R_u^0 √Y_i‖ ≤ √2 √γ`. -/
theorem freeResSqrt_cells_bound (C : ShallowCells F) (hYm : ∀ n i, Measurable (C.Y n i))
    (hYint : ∀ n i, Integrable (C.Y n i)) :
    ∃ M : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖freeResSqrt (C.Y n i) u‖ ≤ M * Real.sqrt (T.γ n) := by
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  refine ⟨Real.sqrt 2, ?_⟩
  filter_upwards [hpos, C.eventually_mass_le] with n hhn hmn
  intro u hu i
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  refine (freeResSqrt_bound hu0 (hYm n i) (C.cell_nonneg n i) (hYint n i)).2.trans ?_
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by positivity)]
  have := hmn i
  nlinarith [Real.pi_pos]

/-- The hypothesis `hfree0` of `diagder_of`: `‖2 K₀* K₀ - (μ_i/2π)|w_i⟩⟨w_i|‖ = o(γ)`. -/
theorem free_diagder_cells (C : ShallowCells F) (hYm : ∀ n i, Measurable (C.Y n i))
    (hYint : ∀ n i, Integrable (C.Y n i)) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (freeResSqrt (C.Y n i) u) ∘L
          freeResSqrt (C.Y n i) u) - chargeRankOne (C.Y n i)‖ ≤ ε * T.γ n := by
  intro ε hε
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  filter_upwards [hpos, C.eventually_mass_le, cell_radius_small C (ε / 16) (by positivity)] with
    n hhn hmn hrn
  intro u hu i
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hr0 : 0 ≤ C.rad n := by rw [C.rad_eq.choose_spec.2 n]; exact (Real.exp_pos _).le
  have h := norm_free_diagder_le hu0 (by positivity : 0 ≤ 2 * C.rad n) (hYm n i)
    (C.cell_nonneg n i) (hYint n i) (C.x n i) fun x hx => (C.mem_of_Y_ne_zero hx).1
  refine h.trans ?_
  have hur := hrn.1 u hu
  have hμ := hmn i
  have hμ0 : 0 ≤ ∫ x, C.Y n i x := integral_nonneg (C.cell_nonneg n i)
  calc u * (2 * C.rad n) / Real.pi * ∫ x, C.Y n i x
      ≤ u * (2 * C.rad n) / Real.pi * (8 * Real.pi * T.γ n) := by gcongr
    _ = 16 * (u * C.rad n) * T.γ n := by field_simp; ring
    _ ≤ 16 * (ε / 16) * T.γ n := by gcongr
    _ = ε * T.γ n := by ring

/-- `(diagder)` from the whole-plane resolvent estimate alone. -/
theorem diagder_of_resolvent (C : ShallowCells F) (hYm : ∀ n i, Measurable (C.Y n i))
    (hYint : ∀ n i, Integrable (C.Y n i))
    (hres : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖resSqrt (C.bg n) (C.Y n i) u - freeResSqrt (C.Y n i) u‖ ≤ ε * Real.sqrt (T.γ n)) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (resSqrt (C.bg n) (C.Y n i) u) ∘L
          resSqrt (C.bg n) (C.Y n i) u) - chargeRankOne (C.Y n i)‖ ≤ ε * T.γ n :=
  diagder_of C (freeResSqrt_cells_bound C hYm hYint) hres (free_diagder_cells C hYm hYint)

end LTFixedRank
