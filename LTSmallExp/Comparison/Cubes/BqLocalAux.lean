import LTSmallExp.Comparison.Cubes.BqPiece

/-!
# Localization of the columns on annuli: facts on `L²`

* `toL2CFun f` is the class of a square integrable `f`, and the classes of finitely many square
  integrable functions add;
* `‖√q h‖² = ∫ q |h|²` for bounded measurable `q ≥ 0`;
* `u ↦ B_q u` is a bounded linear map, `‖B_q u‖ ≤ ‖√q u‖ ≤ ‖√q‖ ‖u‖` (`norm_bqVec_le`);
* `χU ∈ L²` for continuous `0 ≤ χ ≤ 1` and `U ∈ L²`, and `Θ_M U → U` in `L²` as `M → ∞`
  (dominated convergence: `|Θ_M U − U| ≤ |U|` and `Θ_M → 1` pointwise).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.CubesBq.LocalAux

open LTFixedRank (L2C)

theorem toL2CFun_eq {f : Plane → ℂ} (hf : MemLp f 2) : toL2CFun f = hf.toLp f := by
  rw [toL2CFun, dite_eq_left hf]

theorem coeFn_toL2CFun {f : Plane → ℂ} (hf : MemLp f 2) :
    (toL2CFun f : Plane → ℂ) =ᵐ[volume] f := by
  rw [toL2CFun_eq hf]
  exact hf.coeFn_toLp

theorem norm_toL2CFun_sq {f : Plane → ℂ} (hf : MemLp f 2) :
    ‖toL2CFun f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((coeFn_toL2CFun hf).mono fun y hy => by simp only [hy])

theorem toL2CFun_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2) :
    ∑ i ∈ s, toL2CFun (f i) = toL2CFun fun y => ∑ i ∈ s, f i y := by
  refine Lp.ext ?_
  have hall : ∀ᵐ y ∂(volume : Measure Plane), ∀ i ∈ s, (toL2CFun (f i) : Plane → ℂ) y = f i y :=
    (eventually_all_finset s).2 fun i hi => coeFn_toL2CFun (hf i hi)
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i => toL2CFun (f i), hall,
    coeFn_toL2CFun (memLp_finsetSum s hf)] with y h1 h2 h3
  rw [h1, h3]
  exact Finset.sum_congr rfl h2

/-- `√q h = √q · h` almost everywhere, for bounded measurable `q`. -/
theorem coeFn_sqrtMulC {q : Plane → ℝ} (hqm : Measurable q) (hqb : BddAbove (Set.range q))
    (h : L2C) :
    (sqrtMulC q h : Plane → ℂ) =ᵐ[volume] fun y => ((Real.sqrt (q y) : ℝ) : ℂ) * h y := by
  obtain ⟨B, hB⟩ := hqb
  have hsm : Measurable fun y => ((Real.sqrt (q y) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hqm.sqrt
  refine coeFn_mulL2C hsm (b := Real.sqrt B) (fun y => ?_) h
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hB ⟨y, rfl⟩)

/-- `‖√q h‖² = ∫ q |h|²` for bounded measurable `q ≥ 0`. -/
theorem norm_sqrtMulC_sq {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (Set.range q)) (h : L2C) :
    ‖sqrtMulC q h‖ ^ 2 = ∫ y, q y * ‖(h : Plane → ℂ) y‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtMulC hqm hqb h] with y hy
  rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hq0 y)]

/-- `u ↦ B_q u` as a bounded linear map: `‖B_q u‖ ≤ ‖√q u‖ ≤ ‖√q‖ ‖u‖`. -/
def bqVecL (q : Plane → ℝ) : L2C →L[ℂ] PiLp 2 (fun _ : Fin 4 => L2C) :=
  (bqVecₗ q).mkContinuous ‖sqrtMulC q‖ fun u => by
    rw [bqVecₗ_apply]
    exact (norm_bqVec_le q u).trans ((sqrtMulC q).le_opNorm u)

theorem bqVecL_apply (q : Plane → ℝ) (u : L2C) : bqVecL q u = FastF.bqVec q u := rfl

/-- `χU ∈ L²` for continuous `0 ≤ χ ≤ 1` and `U ∈ L²`. -/
theorem memLp_smul {χ : Plane → ℝ} (hχ : Continuous χ) (h0 : ∀ y, 0 ≤ χ y)
    (h1 : ∀ y, χ y ≤ 1) {U : Plane → ℂ} (hU : MemLp U 2) : MemLp (fun y => χ y • U y) 2 :=
  hU.of_le (hχ.aestronglyMeasurable.smul hU.aestronglyMeasurable) (Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_of_nonneg (h0 y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 y))

theorem memLp_cutR_smul (c : Plane) (r : ℝ) {U : Plane → ℂ} (hU : MemLp U 2) :
    MemLp (fun y => cutR c r y • U y) 2 :=
  memLp_smul (lipschitzWith_cutR c r).continuous (cutR_nonneg c r) (cutR_le_one c r) hU

/-- **`Θ_M U → U` in `L²`** as `M → ∞`, for `U ∈ L²`: dominated convergence with
`|Θ_M U − U|² ≤ |U|²` and `Θ_M → 1` pointwise. -/
theorem tendsto_toL2CFun_cutR (c : Plane) {U : Plane → ℂ} (hU : MemLp U 2) :
    Tendsto (fun M : ℕ => toL2CFun fun y => cutR c M y • U y) atTop (𝓝 (toL2CFun U)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hU2 : Integrable (fun y => ‖U y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  have e : ∀ M : ℕ, ‖toL2CFun (fun y => cutR c M y • U y) - toL2CFun U‖ =
      Real.sqrt (∫ y, ‖cutR c M y • U y - U y‖ ^ 2) := fun M => by
    have h := norm_sq_eq_integral (toL2CFun (fun y => cutR c M y • U y) - toL2CFun U)
    rw [integral_congr_ae (g := fun y => ‖cutR c M y • U y - U y‖ ^ 2) (by
      filter_upwards [Lp.coeFn_sub (toL2CFun (fun y => cutR c M y • U y)) (toL2CFun U),
        coeFn_toL2CFun (memLp_cutR_smul c M hU), coeFn_toL2CFun hU] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3])] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hle : ∀ (M : ℕ) (y : Plane), ‖cutR c M y • U y - U y‖ ≤ ‖U y‖ := fun M y => by
    rw [show cutR c M y • U y - U y = (cutR c M y - 1) • U y by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [cutR_le_one c (M : ℝ) y])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [cutR_nonneg c (M : ℝ) y])
  have hmeas : ∀ M : ℕ, AEStronglyMeasurable (fun y => ‖cutR c M y • U y - U y‖ ^ 2) volume :=
    fun M => (continuous_norm.pow 2).comp_aestronglyMeasurable
      ((memLp_cutR_smul c M hU).aestronglyMeasurable.sub hU.aestronglyMeasurable)
  have hlim : Tendsto (fun M : ℕ => ∫ y, ‖cutR c M y • U y - U y‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun (M : ℕ) y => ‖cutR c M y • U y - U y‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun y => ‖U y‖ ^ 2) hmeas hU2
      (fun M => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hle M y) 2)
      (Eventually.of_forall fun y => by
        have hc : Continuous fun t : ℝ => ‖t • U y - U y‖ ^ 2 := by fun_prop
        simpa [Function.comp_def] using (hc.tendsto 1).comp (tendsto_cutR c y))
    simpa using h
  have h := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h
  exact h.congr fun M => (e M).symm

end LTSmallExp.Comparison.CubesBq.LocalAux
