import LTSmallExp.Trace.DiscMeanPolar
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier series on circles

For `g : ℝ → ℂ` let `ĝ(l) = (2π)⁻¹ ∫₀^{2π} g(θ) e^{-ilθ} dθ` (`circleCoeff`). For continuous `g`:

* `hasSum_sq_circleCoeff` (Parseval): `Σ_l |ĝ(l)|² = (2π)⁻¹ ∫₀^{2π} |g|²`;
* `hasSum_circleCoeff` (inversion): if `g` is `2π`-periodic and `Σ_l ĝ(l)` converges, then
  `g(θ) = Σ_l ĝ(l) e^{ilθ}` for every `θ`.

Both are Mathlib's Fourier theory on `AddCircle (2π)`. Also:

* `exists_eq_smul_circlePt`: every `w` in the plane is `|w| e(θ)` for some `θ`;
* `tsum_tail_le`: `Σ_{l ∈ ℤ, |l| ≥ m} r^{|l|} ≤ 2 r^m/(1 - r)` for `0 ≤ r < 1`;
* `tsum_mul_sq_le`: Cauchy–Schwarz for nonnegative series;
* `integral_annulus_le`: for `F ≥ 0` integrable,
  `∫_A^B ρ ∫₀^{2π} F(c + ρe(θ)) dθ dρ ≤ ∫ F` (polar coordinates about `c`).
-/

open MeasureTheory Set Complex Filter Topology
open scoped Real ENNReal

noncomputable section

namespace LTSmallExp.Local.Modes

open LTSmallExp.Trace (circlePt norm_circlePt continuous_circlePt)

/-- The `l`-th Fourier coefficient of `g` on `[0, 2π]`. -/
def circleCoeff (g : ℝ → ℂ) (l : ℤ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ * Complex.exp (-((l : ℂ) * θ * I))

theorem fourier_coe_eq_exp {T : ℝ} (hT : T = 2 * π) (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle T) = Complex.exp ((n : ℂ) * x * I) := by
  rw [fourier_coe_apply, hT]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  congr 1
  push_cast
  field_simp

theorem fourierCoeffOn_eq_circleCoeff (g : ℝ → ℂ) (l : ℤ) {a b : ℝ} (ha : a = 0)
    (hb : b = 2 * π) (hab : a < b) : fourierCoeffOn hab g l = circleCoeff g l := by
  subst ha hb
  rw [fourierCoeffOn_eq_integral, circleCoeff, Complex.real_smul]
  congr 1
  · push_cast
    ring
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [fourier_coe_eq_exp (by ring), smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring

/-- **Parseval's identity** on `[0, 2π]` for continuous functions. -/
theorem hasSum_sq_circleCoeff {g : ℝ → ℂ} (hg : Continuous g) :
    HasSum (fun l : ℤ => ‖circleCoeff g l‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g θ‖ ^ 2) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) (2 * π)))
  have hL2 : MemLp g 2 (volume.restrict (Ioc 0 (2 * π))) :=
    MemLp.of_bound hg.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun θ hθ => hC θ (Ioc_subset_Icc_self hθ)))
  have h := hasSum_sq_fourierCoeffOn h2π hL2
  rw [sub_zero, smul_eq_mul] at h
  simpa only [fourierCoeffOn_eq_circleCoeff g _ rfl rfl h2π] using h

/-- **Fourier inversion** on `[0, 2π]`: a continuous `2π`-periodic function with summable
coefficients is the sum of its Fourier series at every point. -/
theorem hasSum_circleCoeff {g : ℝ → ℂ} (hg : Continuous g) (hper : Function.Periodic g (2 * π))
    (hs : Summable (circleCoeff g)) (θ : ℝ) :
    HasSum (fun l : ℤ => circleCoeff g l * Complex.exp ((l : ℂ) * θ * I)) (g θ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have : Fact ((0 : ℝ) < 2 * π) := ⟨h2π⟩
  let G : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIco (2 * π) 0 g,
    AddCircle.liftIco_continuous (by simpa using (hper 0).symm) hg.continuousOn⟩
  have hcoeff : ∀ l, fourierCoeff G l = circleCoeff g l := fun l => by
    change fourierCoeff (AddCircle.liftIco (2 * π) 0 g) l = _
    rw [fourierCoeff_liftIco_eq]
    exact fourierCoeffOn_eq_circleCoeff g l rfl (zero_add _) _
  have hG : fourierCoeff G = circleCoeff g := funext hcoeff
  have h := has_pointwise_sum_fourier_series_of_summable (f := G)
    (by rw [hG]; exact hs) (θ : AddCircle (2 * π))
  have hGθ : G θ = g θ := by
    have hmem := toIcoMod_mem_Ico h2π 0 θ
    have hsub := self_sub_toIcoDiv_zsmul h2π 0 θ
    have hcoe : (θ : AddCircle (2 * π)) = ((toIcoMod h2π 0 θ : ℝ) : AddCircle (2 * π)) := by
      rw [← hsub, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        sub_zero]
    change AddCircle.liftIco (2 * π) 0 g θ = g θ
    rw [hcoe, AddCircle.liftIco_coe_apply hmem, ← hsub, hper.sub_zsmul_eq]
  rw [hGθ] at h
  refine h.congr_fun fun l => ?_
  rw [hcoeff, fourier_coe_eq_exp rfl, smul_eq_mul]

/-- Polar form of a point of the plane. -/
theorem exists_eq_smul_circlePt (w : Plane) : ∃ θ : ℝ, w = ‖w‖ • circlePt θ := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, by simp⟩
  set z : ℂ := ⟨w 0, w 1⟩ with hz_def
  have hnorm : ‖w‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp [z, Real.norm_eq_abs, sq]
  have hz : z ≠ 0 := by
    intro h
    apply hw
    have h0 : w 0 = 0 := by simpa [z] using congrArg Complex.re h
    have h1 : w 1 = 0 := by simpa [z] using congrArg Complex.im h
    ext i
    fin_cases i <;> simp [h0, h1]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · simp only [circlePt, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero]
    rw [Complex.cos_arg hz, hnorm, mul_div_cancel₀ _ hzn]
  · simp only [circlePt, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Complex.sin_arg, hnorm, mul_div_cancel₀ _ hzn]

/-! ### Series over `ℤ` -/

theorem tsum_natAbs_le {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n) (hs : Summable h) :
    Summable (fun l : ℤ => h l.natAbs) ∧ ∑' l : ℤ, h l.natAbs ≤ 2 * ∑' n, h n := by
  have e2 : (fun n : ℕ => h ((-((n : ℤ) + 1)).natAbs)) = fun n => h (n + 1) := by
    funext n
    congr 1
  have h1 : Summable fun n : ℕ => h ((n : ℤ).natAbs) := by simpa using hs
  have h2 : Summable fun n : ℕ => h ((-((n : ℤ) + 1)).natAbs) := by
    rw [e2]
    exact (summable_nat_add_iff 1).2 hs
  refine ⟨Summable.of_nat_of_neg_add_one h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one h1 h2, e2]
  have e3 := hs.sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton] at e3
  simp only [Int.natAbs_natCast]
  linarith [h0 0]

/-- `Σ_{l ∈ ℤ, |l| ≥ m} r^{|l|} ≤ 2 r^m/(1 - r)` for `0 ≤ r < 1`. -/
theorem tsum_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable (fun l : ℤ => if m ≤ l.natAbs then r ^ l.natAbs else 0) ∧
      ∑' l : ℤ, (if m ≤ l.natAbs then r ^ l.natAbs else 0) ≤ 2 * (r ^ m / (1 - r)) := by
  set h : ℕ → ℝ := fun n => if m ≤ n then r ^ n else 0 with hh
  have h0 : ∀ n, 0 ≤ h n := fun n => by
    simp only [hh]
    split_ifs <;> positivity
  have hle : ∀ n, h n ≤ r ^ n := fun n => by
    simp only [hh]
    split_ifs
    · exact le_rfl
    · positivity
  have hs : Summable h := (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le h0 hle
  have hval : ∑' n, h n = r ^ m / (1 - r) := by
    rw [← hs.sum_add_tsum_nat_add m]
    have hz : ∑ i ∈ Finset.range m, h i = 0 := Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [hh]
      split_ifs with hmi
      · omega
      · rfl
    have hsh : ∀ i, h (i + m) = r ^ m * r ^ i := fun i => by
      simp only [hh]
      split_ifs with hmi
      · ring
      · omega
    rw [hz, zero_add]
    simp_rw [hsh]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  obtain ⟨hs', hle'⟩ := tsum_natAbs_le h0 hs
  exact ⟨hs', hval ▸ hle'⟩

/-- Cauchy–Schwarz for nonnegative square summable series. -/
theorem tsum_mul_sq_le {ι : Type*} {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i => f i ^ 2) (hg2 : Summable fun i => g i ^ 2) :
    Summable (fun i => f i * g i) ∧
      (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have hfg : Summable fun i => f i * g i :=
    ((hf2.add hg2).div_const 2).of_nonneg_of_le (fun i => mul_nonneg (hf i) (hg i))
      (fun i => by nlinarith [sq_nonneg (f i - g i)])
  refine ⟨hfg, ?_⟩
  have hP : 0 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 :=
    mul_nonneg (tsum_nonneg fun i => sq_nonneg _) (tsum_nonneg fun i => sq_nonneg _)
  have hle : ∑' i, f i * g i ≤ Real.sqrt ((∑' i, f i ^ 2) * ∑' i, g i ^ 2) := by
    refine hfg.tsum_le_of_sum_le fun s => (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq s f g
      _ ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 :=
          mul_le_mul (hf2.sum_le_tsum s fun i _ => sq_nonneg _)
            (hg2.sum_le_tsum s fun i _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
            (tsum_nonneg fun i => sq_nonneg _)
  have h0 : 0 ≤ ∑' i, f i * g i := tsum_nonneg fun i => mul_nonneg (hf i) (hg i)
  calc (∑' i, f i * g i) ^ 2 ≤ Real.sqrt ((∑' i, f i ^ 2) * ∑' i, g i ^ 2) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = _ := Real.sq_sqrt hP

/-! ### Polar coordinates on annuli -/

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

/-- Polar coordinates about `c` on the annulus `A < |z - c| ≤ B`, as an upper bound:
`∫_{(A, B]} ρ ∫₀^{2π} F(c + ρe(θ)) dθ dρ ≤ ∫ F` for measurable integrable `F ≥ 0`, with the outer
integral taken in `[0, ∞]`. -/
theorem lintegral_annulus_le {F : Plane → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFi : Integrable F) (c : Plane) {A B : ℝ} (hA : 0 ≤ A) :
    ∫⁻ ρ in Ioc A B, ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π), F (c + ρ • circlePt θ)) ≤
      ENNReal.ofReal (∫ z, F z) := by
  have hpolar := Trace.DiscMean.lintegral_eq_polar (F := fun z => ENNReal.ofReal (F z))
    hFm.ennreal_ofReal c
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF0)] at hpolar
  have hinner : ∀ ρ ∈ Ioc A B,
      ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π), F (c + ρ • circlePt θ)) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ENNReal.ofReal (F (c + ρ • circlePt θ)) := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := hA.trans hρ.1.le
    have hper : Function.Periodic (fun θ => F (c + ρ • circlePt θ)) (2 * π) := fun θ => by
      simp only [Trace.DiscMean.circlePt_add_two_pi]
    have hmeas : Measurable fun θ : ℝ => ENNReal.ofReal (F (c + ρ • circlePt θ)) :=
      (hFm.comp (continuous_const.add (continuous_circlePt.const_smul ρ)).measurable).ennreal_ofReal
    rw [← Trace.DiscMean.setIntegral_Ioo_neg_pi_pi hper, ENNReal.ofReal_mul hρ0,
      lintegral_const_mul _ hmeas]
    gcongr
    exact ofReal_integral_le_lintegral (Eventually.of_forall fun θ => hF0 _)
  have hsub : Ioc A B ⊆ Ioi (0 : ℝ) := fun ρ hρ => lt_of_le_of_lt hA hρ.1
  rw [hpolar]
  calc ∫⁻ ρ in Ioc A B, ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π), F (c + ρ • circlePt θ))
      ≤ ∫⁻ ρ in Ioc A B, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * ENNReal.ofReal (F (c + ρ • circlePt θ)) :=
        setLIntegral_mono' measurableSet_Ioc hinner
    _ ≤ ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * ENNReal.ofReal (F (c + ρ • circlePt θ)) :=
        lintegral_mono_set hsub

/-- Polar coordinates about `c` on the annulus `A < |z - c| ≤ B`, as an upper bound:
`∫_A^B ρ ∫₀^{2π} F(c + ρe(θ)) dθ dρ ≤ ∫ F` for measurable integrable `F ≥ 0`. -/
theorem integral_annulus_le {F : Plane → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFi : Integrable F) (c : Plane) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ∫ ρ in A..B, ρ * ∫ θ in (0 : ℝ)..(2 * π), F (c + ρ • circlePt θ) ≤ ∫ z, F z := by
  have key : ENNReal.ofReal (∫ ρ in A..B, ρ * ∫ θ in (0 : ℝ)..(2 * π), F (c + ρ • circlePt θ)) ≤
      ENNReal.ofReal (∫ z, F z) := by
    rw [intervalIntegral.integral_of_le hAB]
    refine le_trans (ofReal_integral_le_lintegral ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun ρ hρ => mul_nonneg (hA.trans hρ.1.le)
        (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hF0 _))))
      (lintegral_annulus_le hFm hF0 hFi c hA)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hF0)).1 key

end LTSmallExp.Local.Modes
