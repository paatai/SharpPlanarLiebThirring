import LTSmallExp.Foundations.Hilbert.Kernel

/-!
# The truncated Hilbert transform is bounded on `L²(ℝ)`

For `φ ∈ L²(ℝ)` and `ε > 0` the truncated Hilbert transform
`H_ε φ(x) = ∫_{|x - t| > ε} φ(t) / (x - t) dt` (an absolutely convergent integral) satisfies
`‖H_ε φ‖₂ ≤ C ‖φ‖₂` with `C` independent of `ε`: the kernel `1_{ε < |s| < R} / s` has Fourier
transform `-2i ∫_ε^R sin(sξ)/s ds`, bounded by `2 sup |Si|` uniformly in `ε` and `R`.

Used in the Herglotz step of the separation argument (paper, Section 5, lines 900–925): with the
exponential Herglotz inequality (`herglotz_log_sub_le`) it bounds the logarithmic oscillation of a
Herglotz function off a set of small measure, `|HΦ| ≤ T'^{-3}` off a set of measure
`≤ C T'^6 ‖Φ‖₂²` (Chebyshev). Plan: `docs/blueprint/local-separation.md` §1, step 6.

## Proof

The proof is real-variable (`T T*`). Write `H_ε φ(x) = ∫ k_ε(x - t) φ(t) dt` with
`k_ε(s) = 1_{ε < |s|} / s`. For `φ ∈ L¹ ∩ L²`, Fubini's theorem gives
`∫ (H_ε φ)² = ∬ φ(t) φ(t') K_ε(t - t') dt dt'`, where `K_ε(s) = ∫ k_ε(u) k_ε(u + s) du`, and
`|K_ε| ≤ 40 P_ε` with the Poisson kernel `P_ε(s) = ε / (s² + ε²)`, `∫ P_ε = π`
(`HilbertL2.abs_acorr_le_poisson`). Schur's test then gives `∫ (H_ε φ)² ≤ 40π ∫ φ²`. For general
`φ ∈ L²` apply this to `1_{[-n, n]} φ` and pass to the limit with dominated convergence in `t`
and Fatou's lemma in `x`. The constant obtained is `C = 40π`.
-/

open MeasureTheory Set Filter Real
open scoped Topology

namespace LTSmallExp

namespace HilbertL2

variable {ε : ℝ}

/-- For `φ ∈ L²` the function `t ↦ k_ε(x - t) φ(t)` is integrable. -/
lemma integrable_ker_mul_of_memLp (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) (x : ℝ) :
    Integrable (fun t => ker ε (x - t) * φ t) := by
  have hb : Integrable (fun t => (2 / ε * poisson ε (x - t) + φ t ^ 2) / 2) :=
    ((((integrable_poisson hε).comp_sub_left x).const_mul (2 / ε)).add
      hφ.integrable_sq).div_const 2
  refine hb.mono' ((measurable_ker.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    |>.mul hφ.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have h := ker_sq_le hε (x - t)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|ker ε (x - t)| - |φ t|), sq_abs (ker ε (x - t)), sq_abs (φ t)]

/-- **Schur's test** for the kernel `K_ε(t - t')`:
`∬ φ(t) φ(t') K_ε(t - t') ≤ 40π ∫ φ²`. -/
lemma ofReal_integral_acorr_le (hε : 0 < ε) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 volume) :
    ENNReal.ofReal (∫ p : ℝ × ℝ, φ p.1 * φ p.2 * acorr ε (p.1 - p.2) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) := by
  have hP := measurable_poisson (ε := ε)
  have hpt : ∀ p : ℝ × ℝ, ‖φ p.1 * φ p.2 * acorr ε (p.1 - p.2)‖ₑ ≤
      ENNReal.ofReal (20 * φ p.1 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)) +
        ENNReal.ofReal (20 * φ p.2 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)) := by
    intro p
    have hK := abs_acorr_le_poisson hε (p.1 - p.2)
    have h0 := poisson_nonneg hε (p.1 - p.2)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul]
    calc |φ p.1| * |φ p.2| * |acorr ε (p.1 - p.2)|
        ≤ |φ p.1| * |φ p.2| * (40 * poisson ε (p.1 - p.2)) := by gcongr
      _ ≤ (φ p.1 ^ 2 + φ p.2 ^ 2) / 2 * (40 * poisson ε (p.1 - p.2)) := by
          gcongr
          nlinarith [sq_nonneg (|φ p.1| - |φ p.2|), sq_abs (φ p.1), sq_abs (φ p.2)]
      _ = 20 * φ p.1 ^ 2 * poisson ε (p.1 - p.2) + 20 * φ p.2 ^ 2 * poisson ε (p.1 - p.2) := by
          ring
  have hm1 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (20 * φ p.1 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)) := by fun_prop
  have hm2 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (20 * φ p.2 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)) := by fun_prop
  have hφ20 : ∫⁻ t, ENNReal.ofReal (20 * φ t ^ 2) = ENNReal.ofReal (20 * ∫ x, φ x ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hφ.integrable_sq.const_mul 20)
      (ae_of_all _ fun t => by positivity)]
  have h1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (20 * φ p.1 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2))
      ∂(volume.prod volume) = ENNReal.ofReal (20 * ∫ x, φ x ^ 2) * ENNReal.ofReal π := by
    rw [lintegral_prod _ hm1.aemeasurable]
    have : ∀ t : ℝ, ∫⁻ t', ENNReal.ofReal (20 * φ t ^ 2) * ENNReal.ofReal (poisson ε (t - t')) =
        ENNReal.ofReal (20 * φ t ^ 2) * ENNReal.ofReal π := by
      intro t
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_sub_left_eq_self (fun u => ENNReal.ofReal (poisson ε u)) t, lintegral_poisson hε]
    simp_rw [this]
    rw [lintegral_mul_const _ (by fun_prop), hφ20]
  have h2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (20 * φ p.2 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2))
      ∂(volume.prod volume) = ENNReal.ofReal (20 * ∫ x, φ x ^ 2) * ENNReal.ofReal π := by
    rw [lintegral_prod_symm _ hm2.aemeasurable]
    have : ∀ t' : ℝ, ∫⁻ t, ENNReal.ofReal (20 * φ t' ^ 2) * ENNReal.ofReal (poisson ε (t - t')) =
        ENNReal.ofReal (20 * φ t' ^ 2) * ENNReal.ofReal π := by
      intro t'
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (poisson ε u)) t',
        lintegral_poisson hε]
    simp_rw [this]
    rw [lintegral_mul_const _ (by fun_prop), hφ20]
  have hA : 0 ≤ 20 * ∫ x, φ x ^ 2 := mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  calc ENNReal.ofReal (∫ p : ℝ × ℝ, φ p.1 * φ p.2 * acorr ε (p.1 - p.2) ∂(volume.prod volume))
      ≤ ‖∫ p : ℝ × ℝ, φ p.1 * φ p.2 * acorr ε (p.1 - p.2) ∂(volume.prod volume)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ p : ℝ × ℝ, ‖φ p.1 * φ p.2 * acorr ε (p.1 - p.2)‖ₑ ∂(volume.prod volume) :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (20 * φ p.1 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)) +
          ENNReal.ofReal (20 * φ p.2 ^ 2) * ENNReal.ofReal (poisson ε (p.1 - p.2)))
          ∂(volume.prod volume) := lintegral_mono hpt
    _ = ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) := by
        rw [lintegral_add_left hm1, h1, h2, ← ENNReal.ofReal_mul hA,
          ← ENNReal.ofReal_add (mul_nonneg hA pi_pos.le) (mul_nonneg hA pi_pos.le)]
        congr 1
        ring

/-- **The `T T*` bound** for `φ ∈ L¹ ∩ L²`: `∫ (H_ε φ)² ≤ 40π ∫ φ²`. -/
lemma lintegral_sq_le_of_integrable (hε : 0 < ε) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 volume) (hφ1 : Integrable φ) :
    ∫⁻ x, ENNReal.ofReal ((∫ t, ker ε (x - t) * φ t) ^ 2) ≤
      ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) := by
  have hk := measurable_ker (ε := ε)
  set g : ℝ × (ℝ × ℝ) → ℝ :=
    fun z => (ker ε (z.1 - z.2.1) * φ z.2.1) * (ker ε (z.1 - z.2.2) * φ z.2.2) with hg_def
  have hgm : Measurable g := by fun_prop
  have hgi : Integrable g (volume.prod (volume.prod volume)) := by
    rw [integrable_prod_iff' hgm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · refine ((integrable_ker_mul hε p.1 p.2).const_mul (φ p.1 * φ p.2)).congr
        (ae_of_all _ fun x => ?_)
      simp only [hg_def]
      ring
    · refine Integrable.mono' ((hφ1.norm.mul_prod hφ1.norm).const_mul (2 * π / ε))
        hgm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      have h1 : ∀ x, ‖g (x, p)‖ = |φ p.1| * |φ p.2| * |ker ε (x - p.1) * ker ε (x - p.2)| := by
        intro x
        simp only [hg_def, Real.norm_eq_abs, abs_mul]
        ring
      rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      simp_rw [h1, integral_const_mul]
      calc |φ p.1| * |φ p.2| * ∫ x, |ker ε (x - p.1) * ker ε (x - p.2)|
          ≤ |φ p.1| * |φ p.2| * (2 * π / ε) := by
            gcongr
            exact integral_abs_ker_mul_le hε _ _
        _ = 2 * π / ε * (‖φ p.1‖ * ‖φ p.2‖) := by
            simp only [Real.norm_eq_abs]
            ring
  have hsq : ∀ x, (∫ t, ker ε (x - t) * φ t) ^ 2 = ∫ p, g (x, p) ∂(volume.prod volume) := by
    intro x
    rw [sq, ← integral_prod_mul (fun t => ker ε (x - t) * φ t) (fun t => ker ε (x - t) * φ t)]
  have hinner : ∀ p : ℝ × ℝ, ∫ x, g (x, p) = φ p.1 * φ p.2 * acorr ε (p.1 - p.2) := by
    intro p
    have h1 : ∀ x, g (x, p) =
        φ p.1 * φ p.2 * (ker ε (x - p.1) * ker ε (x - p.1 + (p.1 - p.2))) := by
      intro x
      simp only [hg_def, sub_add_sub_cancel]
      ring
    have h2 := integral_sub_right_eq_self (μ := volume)
      (fun u => ker ε u * ker ε (u + (p.1 - p.2))) p.1
    simp_rw [h1, integral_const_mul]
    rw [h2]
    rfl
  have hint : Integrable (fun x => (∫ t, ker ε (x - t) * φ t) ^ 2) := by
    simp_rw [hsq]
    exact hgi.integral_prod_left
  have heq : ∫ x, (∫ t, ker ε (x - t) * φ t) ^ 2 =
      ∫ p : ℝ × ℝ, φ p.1 * φ p.2 * acorr ε (p.1 - p.2) ∂(volume.prod volume) := by
    simp_rw [hsq]
    rw [← integral_prod g hgi, integral_prod_symm g hgi]
    simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _), heq]
  exact ofReal_integral_acorr_le hε hφm hφ

/-- The `L²` bound `∫ (H_ε φ)² ≤ 40π ∫ φ²` for measurable `φ ∈ L²`, by truncation of `φ` to
`[-n, n]` and Fatou's lemma. -/
lemma lintegral_sq_le_of_measurable (hε : 0 < ε) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((∫ t, ker ε (x - t) * φ t) ^ 2) ≤
      ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) := by
  have hk := measurable_ker (ε := ε)
  have hφnm : ∀ n : ℕ, Measurable ((Icc (-(n : ℝ)) n).indicator φ) := fun n =>
    hφm.indicator measurableSet_Icc
  have hφn2 : ∀ n : ℕ, MemLp ((Icc (-(n : ℝ)) n).indicator φ) 2 volume := fun n =>
    hφ.indicator measurableSet_Icc.nullMeasurableSet
  have hφn1 : ∀ n : ℕ, Integrable ((Icc (-(n : ℝ)) n).indicator φ) := fun n =>
    IntegrableOn.integrable_indicator ((hφ.restrict (Icc (-(n : ℝ)) n)).integrable one_le_two)
      measurableSet_Icc
  have hsq : ∀ n : ℕ, ∫ x, (Icc (-(n : ℝ)) n).indicator φ x ^ 2 ≤ ∫ x, φ x ^ 2 := fun n =>
    integral_mono (hφn2 n).integrable_sq hφ.integrable_sq fun x => by
      by_cases hx : x ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hx, le_refl]
      · simpa only [indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using sq_nonneg (φ x)
  have hbound : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((∫ t, ker ε (x - t) * (Icc (-(n : ℝ)) n).indicator φ t) ^ 2) ≤
        ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) := fun n =>
    (lintegral_sq_le_of_integrable hε (hφnm n) (hφn2 n) (hφn1 n)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsq n) (by positivity)))
  have hlim : ∀ x, Tendsto (fun n : ℕ => ∫ t, ker ε (x - t) * (Icc (-(n : ℝ)) n).indicator φ t)
      atTop (𝓝 (∫ t, ker ε (x - t) * φ t)) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun t => ‖ker ε (x - t) * φ t‖)
      (fun n => ((hk.comp (measurable_const.sub measurable_id)).mul
        (hφnm n)).aestronglyMeasurable)
      (integrable_ker_mul_of_memLp hε hφ x).norm (fun n => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self φ t) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
      have ht : t ∈ Icc (-(n : ℝ)) n := abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
      rw [indicator_of_mem ht]
  have hmeas : ∀ n : ℕ, Measurable fun x =>
      ENNReal.ofReal ((∫ t, ker ε (x - t) * (Icc (-(n : ℝ)) n).indicator φ t) ^ 2) := by
    intro n
    have h := hφnm n
    have hm : Measurable fun z : ℝ × ℝ => ker ε (z.1 - z.2) * (Icc (-(n : ℝ)) n).indicator φ z.2 :=
      by fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((∫ t, ker ε (x - t) * φ t) ^ 2)
      = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal
          ((∫ t, ker ε (x - t) * (Icc (-(n : ℝ)) n).indicator φ t) ^ 2)) atTop := by
        refine lintegral_congr fun x => ?_
        exact (((ENNReal.continuous_ofReal.tendsto _).comp
          ((hlim x).pow 2))).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
          ((∫ t, ker ε (x - t) * (Icc (-(n : ℝ)) n).indicator φ t) ^ 2)) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (40 * π * ∫ x, φ x ^ 2) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end HilbertL2

/-- **The truncated Hilbert transforms are uniformly bounded on `L²(ℝ)`.** -/
theorem hilbert_trunc_lintegral_sq_le : ∃ C : ℝ, 0 < C ∧
    ∀ φ : ℝ → ℝ, MemLp φ 2 volume → ∀ ε : ℝ, 0 < ε →
      ∫⁻ x, ENNReal.ofReal ((∫ t in {t : ℝ | ε < |x - t|}, φ t / (x - t)) ^ 2) ≤
        ENNReal.ofReal (C * ∫ x, φ x ^ 2) := by
  refine ⟨40 * π, by positivity, fun φ hφ ε hε => ?_⟩
  have hψm : Measurable (hφ.aestronglyMeasurable.mk φ) :=
    hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : φ =ᵐ[volume] hφ.aestronglyMeasurable.mk φ := hφ.aestronglyMeasurable.ae_eq_mk
  have hψ : MemLp (hφ.aestronglyMeasurable.mk φ) 2 volume := hφ.ae_eq hae
  have h1 : ∀ x, ∫ t in {t : ℝ | ε < |x - t|}, φ t / (x - t) =
      ∫ t, HilbertL2.ker ε (x - t) * hφ.aestronglyMeasurable.mk φ t := by
    intro x
    rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
    refine integral_congr_ae (hae.mono fun t ht => ?_)
    simp only [indicator_apply, mem_ofPred_eq, HilbertL2.ker]
    split_ifs
    · rw [ht, div_eq_inv_mul]
    · rw [zero_mul]
  have h2 : ∫ x, φ x ^ 2 = ∫ x, hφ.aestronglyMeasurable.mk φ x ^ 2 :=
    integral_congr_ae (hae.mono fun x hx => by simp only [hx])
  simp_rw [h1, h2]
  exact HilbertL2.lintegral_sq_le_of_measurable hε hψm hψ

end LTSmallExp
