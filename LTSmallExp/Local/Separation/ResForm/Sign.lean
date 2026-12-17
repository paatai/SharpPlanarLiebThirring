import LTSmallExp.Local.Separation.ResForm.Compact

/-!
# The sign of `Im B_Z(k)` and invertibility off the real axis

For `Re k > 0` and `φ ∈ L²(ℝ²; ℂ)`, with `H = G_{k̄} * (√Z φ)` (`halfC`),
`⟨φ, B_Z(k) φ⟩ - ⟨φ, B_Z(k̄) φ⟩ = (k̄² - k²) ‖H‖²` (`inner_bsOpC_sub_conj`): this is the resolvent
identity `(k̄² - k²) G_k * G_{k̄} = G_k - G_{k̄}` integrated against `√Z φ` on both sides, all
integrals converging absolutely by `G_u * G_u ≤ 4/(3u²) G_{u/2}` and the boundedness of the real
kernel at `u/2` (`lintegral_triple_lt_top`). Since `B_Z(k̄)` is the adjoint of `B_Z(k)`
(`inner_bsOpC_conj`), `Im ⟨φ, B_Z(k) φ⟩ = -Im(k²) ‖H‖²`; this is the sign behind the Herglotz
property of `f` (paper, lines 908–910).

If `Im k² ≠ 0` and `B_Z(k) φ = φ`, then `H = 0`, so `B_Z(k̄) φ = √Z H = 0` and
`‖φ‖² = ⟨φ, B_Z(k̄) φ⟩ = 0`; by the Fredholm alternative `B_Z(k) - 1` is invertible
(`isUnit_bsOpC_sub_one`).
-/

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (freeKernel freeKernel_nonneg measurable_freeKernel BSData)

variable {γ : ℝ} {Z : Plane → ℝ}

/-- `B_Z(k̄)` is the adjoint of `B_Z(k)`. -/
theorem inner_bsOpC_conj (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) (φ ψ : L2C) :
    ⟪φ, bsOpC Z (conj k) ψ⟫_ℂ = conj ⟪ψ, bsOpC Z k φ⟫_ℂ :=
  inner_kernelOpC_swap (isBoundedKernelC_bsKerC hγ hZ hk)
    (isBoundedKernelC_bsKerC hγ hZ (by rwa [Complex.conj_re])) (fun x y ↦ by
      simp only [bsKerC, greenC_conj, map_mul, Complex.conj_ofReal, greenC_sub_comm k y x]
      ring) φ ψ

/-- `√Z φ`. -/
def sqrtMul (Z : Plane → ℝ) (φ : Plane → ℂ) (x : Plane) : ℂ := (Real.sqrt (Z x) : ℂ) * φ x

/-- `G_k * (√Z φ)`. -/
def halfC (Z : Plane → ℝ) (k : ℂ) (φ : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ y, greenC k (z - y) * sqrtMul Z φ y

theorem measurable_sqrtMul (hZ : Measurable Z) (φ : L2C) : Measurable (sqrtMul Z φ) :=
  (Complex.measurable_ofReal.comp hZ.sqrt).mul (Lp.stronglyMeasurable φ).measurable

theorem stronglyMeasurable_halfC (hZ : Measurable Z) (k : ℂ) (φ : L2C) :
    StronglyMeasurable (halfC Z k φ) :=
  StronglyMeasurable.integral_prod_right (f := fun z y ↦ greenC k (z - y) * sqrtMul Z φ y)
    (((measurable_greenC k).comp measurable_sub).mul
      ((measurable_sqrtMul hZ φ).comp measurable_snd)).stronglyMeasurable

theorem enorm_greenC_le (k : ℂ) (v : Plane) :
    ‖greenC k v‖ₑ ≤ ENNReal.ofReal (freeKernel k.re v) := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_greenC_le k v)

theorem enorm_halfC_le (k : ℂ) (φ : Plane → ℂ) (z : Plane) :
    ‖halfC Z k φ z‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (freeKernel k.re (z - y)) * ‖sqrtMul Z φ y‖ₑ :=
  (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ by
    rw [eNorm_mul]; gcongr; exact enorm_greenC_le k _)

theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

theorem enorm_sqrtMul (φ : Plane → ℂ) (x : Plane) :
    ‖sqrtMul Z φ x‖ₑ = ENNReal.ofReal (Real.sqrt (Z x)) * ‖φ x‖ₑ := by
  rw [sqrtMul, eNorm_mul, enorm_ofReal_of_nonneg (Real.sqrt_nonneg _)]

theorem enorm_bsKerC_ofReal (Z : Plane → ℝ) (u : ℝ) (x y : Plane) :
    ‖bsKerC Z u x y‖ₑ = ENNReal.ofReal (Real.sqrt (Z x)) *
      ENNReal.ofReal (freeKernel u (x - y)) * ENNReal.ofReal (Real.sqrt (Z y)) := by
  rw [bsKerC, greenC_ofReal, eNorm_mul, eNorm_mul, enorm_ofReal_of_nonneg (Real.sqrt_nonneg _),
    enorm_ofReal_of_nonneg (Real.sqrt_nonneg _), enorm_ofReal_of_nonneg (freeKernel_nonneg u _)]

/-! ### Absolute convergence -/

section Triple

variable {u : ℝ}

theorem measurable_triple (hZ : Measurable Z) (u : ℝ) (φ : L2C) :
    Measurable fun x ↦ ∫⁻ y, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ *
      (ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y))) *
        ‖sqrtMul Z φ y‖ₑ := by
  have hA := (measurable_sqrtMul hZ φ).eNorm
  have hG : Measurable fun v ↦ ENNReal.ofReal (freeKernel u v) :=
    ENNReal.measurable_ofReal.comp (measurable_freeKernel u)
  have h3 : Measurable fun q : (Plane × Plane) × Plane ↦ ‖sqrtMul Z φ q.1.1‖ₑ *
      (ENNReal.ofReal (freeKernel u (q.1.1 - q.2)) *
        ENNReal.ofReal (freeKernel u (q.2 - q.1.2))) * ‖sqrtMul Z φ q.1.2‖ₑ :=
    ((hA.comp (measurable_fst.comp measurable_fst)).mul
      ((hG.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
        (hG.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))).mul
      (hA.comp (measurable_snd.comp measurable_fst))
  exact h3.lintegral_prod_right'.lintegral_prod_right'

/-- The triple integral `∫∫∫ |√Z φ|(x) G_u(x - z) G_u(z - y) |√Z φ|(y)` is finite: the
`z`-integral is at most `4/(3u²) G_{u/2}(x - y)` off the diagonal, and the real kernel at `u/2`
is bounded on `L²`. -/
theorem lintegral_triple_lt_top (hγ : 0 < γ) (hZ : BSData γ Z) (hu : 0 < u) (φ : L2C) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ *
      (ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y))) *
        ‖sqrtMul Z φ y‖ₑ < ∞ := by
  have hu2 : 0 < ((u / 2 : ℝ) : ℂ).re := by simpa using half_pos hu
  have hfin := lintegral_kernelC_lt_top (isBoundedKernelC_bsKerC hγ hZ hu2) φ φ
  set c : ℝ := 4 / (3 * u ^ 2)
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ x y, ‖sqrtMul Z φ x‖ₑ * ENNReal.ofReal (c * freeKernel (u / 2) (x - y)) *
      ‖sqrtMul Z φ y‖ₑ =
      ENNReal.ofReal c * (‖φ x‖ₑ * ‖bsKerC Z ((u / 2 : ℝ) : ℂ) x y‖ₑ * ‖φ y‖ₑ) := by
    intro x y
    rw [enorm_sqrtMul, enorm_sqrtMul, enorm_bsKerC_ofReal, ENNReal.ofReal_mul hc]
    ring
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ *
        (ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y))) *
          ‖sqrtMul Z φ y‖ₑ
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal c *
          (‖φ x‖ₑ * ‖bsKerC Z ((u / 2 : ℝ) : ℂ) x y‖ₑ * ‖φ y‖ₑ) := by
        refine lintegral_mono fun x ↦ lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
        rw [lintegral_mul_const' _ _ eNorm_ne_top, lintegral_const_mul' _ _ eNorm_ne_top,
          ← hpt x y]
        gcongr
        exact lintegral_freeKernel_mul_freeKernel_le hu (Ne.symm hy)
    _ = ENNReal.ofReal c *
          ∫⁻ x, ∫⁻ y, ‖φ x‖ₑ * ‖bsKerC Z ((u / 2 : ℝ) : ℂ) x y‖ₑ * ‖φ y‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem lintegral_triple_lt_top' (hγ : 0 < γ) (hZ : BSData γ Z) (hu : 0 < u) (φ : L2C) :
    ∫⁻ x, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ * ENNReal.ofReal (freeKernel u (x - z)) *
      ∫⁻ y, ENNReal.ofReal (freeKernel u (z - y)) * ‖sqrtMul Z φ y‖ₑ < ∞ := by
  refine lt_of_eq_of_lt ?_ (lintegral_triple_lt_top hγ hZ hu φ)
  congr 1; funext x
  have hA := (measurable_sqrtMul hZ.1 φ).eNorm
  have hG : Measurable fun v ↦ ENNReal.ofReal (freeKernel u v) :=
    ENNReal.measurable_ofReal.comp (measurable_freeKernel u)
  have hm : Measurable fun p : Plane × Plane ↦ ‖sqrtMul Z φ x‖ₑ *
      (ENNReal.ofReal (freeKernel u (x - p.2)) * ENNReal.ofReal (freeKernel u (p.2 - p.1))) *
        ‖sqrtMul Z φ p.1‖ₑ :=
    (measurable_const.mul ((hG.comp (measurable_const.sub measurable_snd)).mul
      (hG.comp (measurable_snd.sub measurable_fst)))).mul (hA.comp measurable_fst)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1; funext z
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
  congr 1; funext y
  ring

theorem ae_lintegral_triple_lt_top (hγ : 0 < γ) (hZ : BSData γ Z) (hu : 0 < u) (φ : L2C) :
    ∀ᵐ x, ∫⁻ y, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ *
      (ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (freeKernel u (z - y))) *
        ‖sqrtMul Z φ y‖ₑ < ∞ :=
  ae_lt_top (measurable_triple hZ.1 u φ) (lintegral_triple_lt_top hγ hZ hu φ).ne

end Triple

section Identity

variable {k k' : ℂ}

theorem integrable_triple_section (hZ : Measurable Z) (hkk' : k'.re = k.re) (φ : L2C)
    {x : Plane} (hx : ∫⁻ y, ∫⁻ z, ‖sqrtMul Z φ x‖ₑ *
      (ENNReal.ofReal (freeKernel k.re (x - z)) * ENNReal.ofReal (freeKernel k.re (z - y))) *
        ‖sqrtMul Z φ y‖ₑ < ∞) :
    Integrable (Function.uncurry fun y z ↦ conj (sqrtMul Z φ x) * greenC k (x - z) *
      (greenC k' (z - y) * sqrtMul Z φ y)) (volume.prod volume) := by
  have hf := measurable_sqrtMul hZ φ
  have hm : Measurable (Function.uncurry fun y z ↦ conj (sqrtMul Z φ x) * greenC k (x - z) *
      (greenC k' (z - y) * sqrtMul Z φ y)) :=
    (measurable_const.mul ((measurable_greenC k).comp (measurable_const.sub measurable_snd))).mul
      (((measurable_greenC k').comp (measurable_snd.sub measurable_fst)).mul
        (hf.comp measurable_fst))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ lintegral_mono fun z ↦ ?_) hx
  simp only [Function.uncurry_apply_pair]
  rw [eNorm_mul, eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
  calc ‖sqrtMul Z φ x‖ₑ * ‖greenC k (x - z)‖ₑ * (‖greenC k' (z - y)‖ₑ * ‖sqrtMul Z φ y‖ₑ)
      ≤ ‖sqrtMul Z φ x‖ₑ * ENNReal.ofReal (freeKernel k.re (x - z)) *
          (ENNReal.ofReal (freeKernel k.re (z - y)) * ‖sqrtMul Z φ y‖ₑ) := by
        gcongr
        · exact enorm_greenC_le k _
        · exact hkk' ▸ enorm_greenC_le k' _
    _ = _ := by ring

theorem integrable_pair (hγ : 0 < γ) (hZ : BSData γ Z) (hk : 0 < k.re) (hkk' : k'.re = k.re)
    (φ : L2C) :
    Integrable (Function.uncurry fun x z ↦ conj (sqrtMul Z φ x) * greenC k (x - z) *
      halfC Z k' φ z) (volume.prod volume) := by
  have hf := measurable_sqrtMul hZ.1 φ
  have hH := stronglyMeasurable_halfC hZ.1 k' φ
  have hm : StronglyMeasurable (Function.uncurry fun x z ↦ conj (sqrtMul Z φ x) *
      greenC k (x - z) * halfC Z k' φ z) :=
    (((Complex.continuous_conj.measurable.comp (hf.comp measurable_fst)).mul
      ((measurable_greenC k).comp measurable_sub)).stronglyMeasurable).mul
      (hH.comp_measurable measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.aestronglyMeasurable.eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ lintegral_mono fun z ↦ ?_)
    (lintegral_triple_lt_top' hγ hZ hk φ)
  simp only [Function.uncurry_apply_pair]
  rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
  gcongr
  · exact enorm_greenC_le k _
  · have h := enorm_halfC_le (Z := Z) k' φ z
    rwa [hkk'] at h

/-- `B_Z(k) φ = √Z (G_k * (√Z φ))`. -/
theorem bsOpC_ae_eq (hγ : 0 < γ) (hZ : BSData γ Z) (hk : 0 < k.re) (φ : L2C) :
    (bsOpC Z k φ : Plane → ℂ) =ᵐ[volume]
      fun x ↦ (Real.sqrt (Z x) : ℂ) * halfC Z k φ x := by
  filter_upwards [kernelOpC_ae_eq (isBoundedKernelC_bsKerC hγ hZ hk) φ] with x hx
  rw [bsOpC, hx, kernelApplyC, halfC, ← integral_const_mul]
  congr 1; funext y
  simp only [bsKerC, sqrtMul]
  ring

/-- **The resolvent identity in quadratic form**: with `H = G_{k̄} * (√Z φ)`,
`⟨φ, B_Z(k) φ⟩ - ⟨φ, B_Z(k̄) φ⟩ = (k̄² - k²) ‖H‖²`. -/
theorem inner_bsOpC_sub_conj (hγ : 0 < γ) (hZ : BSData γ Z) (hk : 0 < k.re) (φ : L2C) :
    Integrable (fun z ↦ ‖halfC Z (conj k) φ z‖ ^ 2) ∧
      ⟪φ, bsOpC Z k φ⟫_ℂ - ⟪φ, bsOpC Z (conj k) φ⟫_ℂ =
        (conj k ^ 2 - k ^ 2) * ((∫ z, ‖halfC Z (conj k) φ z‖ ^ 2 : ℝ) : ℂ) := by
  have hkk' : (conj k).re = k.re := Complex.conj_re k
  have hk' : 0 < (conj k).re := hkk' ▸ hk
  have hI := integrable_pair hγ hZ hk hkk' φ
  have hx : ∀ z, ∫ x, conj (sqrtMul Z φ x) * greenC k (x - z) * halfC Z (conj k) φ z =
      ((‖halfC Z (conj k) φ z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [integral_mul_const]
    have e : ∫ x, conj (sqrtMul Z φ x) * greenC k (x - z) = conj (halfC Z (conj k) φ z) := by
      rw [halfC, ← integral_conj]
      congr 1; funext x
      rw [map_mul, greenC_conj, Complex.conj_conj, greenC_sub_comm k z x]
      ring
    rw [e, Complex.conj_mul', Complex.ofReal_pow]
  have hint : Integrable (fun z ↦ ‖halfC Z (conj k) φ z‖ ^ 2) := by
    refine hI.integral_prod_right.re.congr (Eventually.of_forall fun z ↦ ?_)
    change RCLike.re (∫ x, conj (sqrtMul Z φ x) * greenC k (x - z) * halfC Z (conj k) φ z) = _
    rw [hx z]
    exact Complex.ofReal_re _
  refine ⟨hint, ?_⟩
  have hK := isBoundedKernelC_bsKerC hγ hZ hk
  have hK' := isBoundedKernelC_bsKerC hγ hZ hk'
  rw [← inner_sub_right, ← sub_apply, bsOpC, bsOpC, ← kernelOpC_sub hK hK',
    inner_kernelOpC (hK.sub hK')]
  have hae : ∀ᵐ x, conj (φ x) * ∫ y, (bsKerC Z k - bsKerC Z (conj k)) x y * φ y =
      (conj k ^ 2 - k ^ 2) *
        ∫ z, conj (sqrtMul Z φ x) * greenC k (x - z) * halfC Z (conj k) φ z := by
    filter_upwards [ae_lintegral_triple_lt_top hγ hZ hk φ] with x hxT
    have hxI := integrable_triple_section hZ.1 hkk' φ hxT
    have e1 : conj (φ x) * ∫ y, (bsKerC Z k - bsKerC Z (conj k)) x y * φ y =
        ∫ y, conj (sqrtMul Z φ x) *
          ((greenC k (x - y) - greenC (conj k) (x - y)) * sqrtMul Z φ y) := by
      rw [← integral_const_mul]
      congr 1; funext y
      simp only [Pi.sub_apply, bsKerC, sqrtMul, map_mul, Complex.conj_ofReal]
      ring
    have e2 : ∀ᵐ y, conj (sqrtMul Z φ x) *
        ((greenC k (x - y) - greenC (conj k) (x - y)) * sqrtMul Z φ y) =
        (conj k ^ 2 - k ^ 2) * ∫ z, conj (sqrtMul Z φ x) * greenC k (x - z) *
          (greenC (conj k) (z - y) * sqrtMul Z φ y) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
      rw [← sub_sq_mul_integral_greenC hk hk' (Ne.symm hy)]
      have e : (fun z ↦ conj (sqrtMul Z φ x) * greenC k (x - z) *
          (greenC (conj k) (z - y) * sqrtMul Z φ y)) = fun z ↦
          (conj (sqrtMul Z φ x) * sqrtMul Z φ y) *
            (greenC k (x - z) * greenC (conj k) (z - y)) := by
        funext z; ring
      rw [e, integral_const_mul]
      ring
    rw [e1, integral_congr_ae e2, integral_const_mul, integral_integral_swap hxI]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change ∫ y, conj (sqrtMul Z φ x) * greenC k (x - z) *
      (greenC (conj k) (z - y) * sqrtMul Z φ y) = _
    rw [integral_const_mul]
    rfl
  rw [integral_congr_ae hae, integral_const_mul, integral_integral_swap hI]
  congr 1
  simp_rw [hx]
  exact integral_ofReal

end Identity

/-! ### Invertibility off the real axis -/

theorem eq_zero_of_bsOpC_eq (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re)
    (hk2 : (k ^ 2).im ≠ 0) {φ : L2C} (hφ : bsOpC Z k φ = φ) : φ = 0 := by
  obtain ⟨hint, hid⟩ := inner_bsOpC_sub_conj hγ hZ hk φ
  have h1 : ⟪φ, bsOpC Z k φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hφ, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪φ, bsOpC Z (conj k) φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_bsOpC_conj hγ hZ hk, h1, Complex.conj_ofReal]
  rw [h1, h2, sub_self] at hid
  have hκ : conj k ^ 2 - k ^ 2 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [← map_pow, Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    exact hk2 (by linarith)
  have hI : ∫ z, ‖halfC Z (conj k) φ z‖ ^ 2 = 0 := by
    exact_mod_cast (mul_eq_zero.1 hid.symm).resolve_left hκ
  have hH : halfC Z (conj k) φ =ᵐ[volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) hint).1 hI]
      with z hz
    simpa using hz
  have hB : bsOpC Z (conj k) φ = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [bsOpC_ae_eq hγ hZ (by rwa [Complex.conj_re]) φ, hH] with x hx hHx
    rw [hx, hHx, Pi.zero_apply, mul_zero]
  rw [hB, inner_zero_right] at h2
  have h3 : ‖φ‖ ^ 2 = 0 := by exact_mod_cast h2.symm
  simpa using h3

/-- **Invertibility off the real axis**: `B_Z(k) - 1` is invertible when `Im k² ≠ 0`. -/
theorem isUnit_bsOpC_sub_one (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re)
    (hk2 : (k ^ 2).im ≠ 0) : IsUnit (bsOpC Z k - 1) := by
  rcases (isCompactOperator_bsOpC hγ hZ hk).hasEigenvalue_or_mem_resolventSet
    (μ := (1 : ℂ)) one_ne_zero with h | h
  · exfalso
    obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
    have hB : bsOpC Z k ψ = ψ := by simpa using hψ.apply_eq_smul
    exact hψ.2 (eq_zero_of_bsOpC_eq hγ hZ hk hk2 hB)
  · rw [spectrum.mem_resolventSet_iff] at h
    have h' := h.neg
    simpa using h'

end LTSmallExp.Local.ResForm
