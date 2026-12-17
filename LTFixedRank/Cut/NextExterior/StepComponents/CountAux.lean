import LTFixedRank.Cut.NextExterior.Counts
import LTFixedRank.Cut.NextExterior.FinalUnits
import LTFixedRank.Cut.NextExterior.Transition

/-!
# Tools for the spectral counts of the next stage

* `CountAux.inner_bsMul_le_hs`: the Birman–Schwinger form of a cell `δ`-close in Hilbert–Schmidt
  norm to its rank-one part is at most `(δ + G_u(ρ) ∫ W) ‖f‖²` for every `f` (the rank-one part
  contributes `G_u(ρ) (∫ √W f)² ≤ G_u(ρ) ∫ W ‖f‖²`);
* `CountAux.tendsto_eig_slow`: if moreover `∫ W` stays bounded and `u ρ → ∞`, the top
  Birman–Schwinger value of the cell vanishes;
* `CountAux.poleCells_hs_phys`, `CountAux.poleCells_integral_le`, `CountAux.poleCells_admissible`:
  the physical rank-one bound (reference radius `ρ / s_l`), the mass bound and the admissibility of
  the cells of a `PoleCells` record;
* `CountAux.cut_counts_ev`: `cut_counts` with admissible cells only `𝔘`-eventually;
* `CountAux.native_dichotomy`, `CountAux.poleCells_slow`: natives `s_l = k_{g_l}` with zero gaps
  give either `s_C ≤ s_l` or `γ log(s_C/s_l) → ∞`, and then the cell is negligible at `s_C/2`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace CountAux

theorem freeKernelAt_nonneg (u ρ : ℝ) : 0 ≤ freeKernelAt u ρ :=
  mul_nonneg (by positivity) (besselK0_nonneg _)

/-- The Birman–Schwinger form of a cell close to rank one, on all of `L²`. -/
theorem inner_bsMul_le_hs {γ u ρ δ : ℝ} {W : Plane → ℝ}
    (hW : Admissible γ W) (hWi : Integrable W) (hδ : 0 ≤ δ)
    (hHS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) ≤ ENNReal.ofReal (δ ^ 2))
    (f : L2) :
    ⟪f, bsMul W u f⟫_ℝ ≤ (δ + freeKernelAt u ρ * ∫ x, W x) * ‖f‖ ^ 2 := by
  open Stability in
  obtain ⟨hWm, hW0, -, -⟩ := hW
  set c := freeKernelAt u ρ
  have hc : 0 ≤ c := freeKernelAt_nonneg u ρ
  set h : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (W x) * (freeKernel u (x - y) - c) * Real.sqrt (W y)
  set r : Plane → Plane → ℝ := fun x y => c * (Real.sqrt (W x) * Real.sqrt (W y))
  have hsq : Measurable fun x => Real.sqrt (W x) := hWm.sqrt
  have hhm : Measurable (Function.uncurry h) :=
    ((hsq.comp measurable_fst).mul ((measurable_freeKernel_sub u).sub measurable_const)).mul
      (hsq.comp measurable_snd)
  have hrm : Measurable (Function.uncurry r) :=
    measurable_const.mul ((hsq.comp measurable_fst).mul (hsq.comp measurable_snd))
  have hh2 : ∫⁻ z, ‖Function.uncurry h z‖ₑ ^ 2 ∂(volume.prod volume) ≤ ENNReal.ofReal (δ ^ 2) := by
    rw [lintegral_prod _ (hhm.eNorm.pow_const 2).aemeasurable]
    refine le_trans (le_of_eq ?_) hHS
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [Function.uncurry_apply_pair, h, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_sqrt_mul_mul_sqrt (hW0 x) (hW0 y)]
  have hhL : MemLp (Function.uncurry h) 2 (volume.prod volume) := by
    rw [memLp_iff, eLpNorm_two_eq hhm.aestronglyMeasurable]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh2))
  have hrL : MemLp (Function.uncurry r) 2 (volume.prod volume) := by
    refine (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).2 ?_
    have := (hWi.mul_prod hWi).const_mul (c ^ 2)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, r]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hW0 _), Real.sq_sqrt (hW0 _)]
  have hhk := isBoundedKernel_of_memLp hhL
  have hrk := isBoundedKernel_of_memLp hrL
  have hsplit : bsMul W u = kernelOp volume h + kernelOp volume r := by
    rw [bsMul, ← kernelOp_add hhk hrk]
    refine kernelOp_congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, bsKernel, h, r, Pi.add_apply]
    ring
  rw [hsplit, add_apply, inner_add_right]
  -- the charge `√W` and the rank-one part
  have hcL : MemLp (fun x => Real.sqrt (W x)) 2 :=
    (memLp_two_iff_integrable_sq hsq.aestronglyMeasurable).2
      (hWi.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hW0 x)).symm))
  set φ : L2 := hcL.toLp _
  set I := ∫ y, Real.sqrt (W y) * f y
  have hI : I = ⟪φ, f⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hcL] with a ha
    rw [ha]
    simp [mul_comm]
  have hφ : ‖φ‖ ^ 2 = ∫ x, W x := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hcL] with a ha
    rw [ha]
    rw [RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (hW0 a)]
  have hr : ⟪f, kernelOp volume r f⟫_ℝ = c * I ^ 2 := by
    rw [inner_kernelOp hrk]
    have hx : ∀ x, ∫ y, r x y * f y = c * (Real.sqrt (W x) * I) := fun x => by
      simp only [r, I]
      simp_rw [mul_assoc, integral_const_mul]
    simp only [hx]
    have : ∀ x, (f x : ℝ) * (c * (Real.sqrt (W x) * I)) = (c * I) * (Real.sqrt (W x) * f x) :=
      fun x => by ring
    simp only [this, integral_const_mul]
    ring
  have hI2 : I ^ 2 ≤ (∫ x, W x) * ‖f‖ ^ 2 := by
    rw [hI, ← hφ, ← mul_pow]
    have := abs_real_inner_le_norm φ f
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hnorm : ‖kernelOp volume h‖ ≤ δ := by
    refine (norm_kernelOp_le hhm.aestronglyMeasurable (kernelBound_hilbertSchmidt hhL)).trans ?_
    rw [ENNReal.coe_toNNReal_eq_toReal]
    refine ENNReal.toReal_le_of_le_ofReal hδ ?_
    rw [eLpNorm_two_eq hhm.aestronglyMeasurable]
    calc (∫⁻ z, ‖Function.uncurry h z‖ₑ ^ 2 ∂(volume.prod volume)) ^ (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (δ ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hh2 (by norm_num)
      _ = ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hδ]
  have hh : ⟪f, kernelOp volume h f⟫_ℝ ≤ δ * ‖f‖ ^ 2 :=
    calc ⟪f, kernelOp volume h f⟫_ℝ ≤ ‖f‖ * ‖kernelOp volume h f‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖kernelOp volume h‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((kernelOp volume h).le_opNorm f) (norm_nonneg _)
      _ ≤ ‖f‖ * (δ * ‖f‖) := by gcongr
      _ = δ * ‖f‖ ^ 2 := by ring
  rw [hr]
  nlinarith [mul_le_mul_of_nonneg_left hI2 hc]

theorem eig_one_le_of_inner_le {T : L2 →L[ℝ] L2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : L2, ⟪f, T f⟫_ℝ ≤ c * ‖f‖ ^ 2) : eig T 1 ≤ c := by
  refine eig_le_of_forall hc fun V hV => ?_
  obtain ⟨x, hx, h0⟩ := exists_ne_zero_of_finrank hV le_rfl
  refine (minRayleigh_le hx h0).trans (rayleigh_le_of_inner_le h0 ?_)
  rw [real_inner_comm]
  exact h x

theorem tendsto_freeKernelAt {ι : Type*} {l : Filter ι} {u ρ : ι → ℝ}
    (huρ : Tendsto (fun n => u n * ρ n) l atTop) :
    Tendsto (fun n => freeKernelAt (u n) (ρ n)) l (𝓝 0) := by
  have h2 : Tendsto (fun n => Real.log (1 + 2 / (u n * ρ n))) l (𝓝 0) := by
    have h1 : Tendsto (fun n => 1 + 2 / (u n * ρ n)) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop huρ |>.const_add 1
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at this
    exact this
  have h3 := h2.const_mul (2 * Real.pi)⁻¹
  rw [mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => freeKernelAt_nonneg _ _) ?_ h3
  filter_upwards [huρ.eventually_gt_atTop 0] with n hn
  exact mul_le_mul_of_nonneg_left (besselK0_le_log hn) (by positivity)

/-- A cell uniformly close to rank one, of bounded mass, tested far beyond its reference
scale (`u ρ → ∞`), is Birman–Schwinger negligible. -/
theorem tendsto_eig_slow {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {W : ℕ → Plane → ℝ}
    (hW : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (W n)) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hHS : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W n x * W n y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n)) ^ 2) ≤ ENNReal.ofReal ε)
    (hint : ∃ M, ∀ᶠ n in (𝔘 : Filter ℕ), ∫ x, W n x ≤ M)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (huρ : Tendsto (fun n => u n * ρ n) (𝔘 : Filter ℕ) atTop) :
    Tendsto (fun n => eig (bsMul (W n) (u n)) 1) (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hint
  have hK := tendsto_freeKernelAt huρ
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hW] with n hn
    exact lt_of_lt_of_le ha (eig_nonneg (bsMul_isPositive (hγ n) hn (hu n)) 1)
  · set M' := max M 0 + 1
    have hM' : 0 < M' := by positivity
    filter_upwards [hW, hM, hHS ((a / 4) ^ 2) (by positivity),
      (tendsto_order.1 hK).2 (a / (4 * M')) (by positivity)] with n hn hMn hH hKn
    have hWi := Stability.integrable_of_hs (hγ n) (hu n) (hρ n) hn (hH (u n) (hu n))
    have hint0 : 0 ≤ ∫ x, W n x := integral_nonneg hn.2.1
    have hK0 := freeKernelAt_nonneg (u n) (ρ n)
    have hb : freeKernelAt (u n) (ρ n) * ∫ x, W n x ≤ a / 4 := by
      calc freeKernelAt (u n) (ρ n) * ∫ x, W n x ≤ a / (4 * M') * M' := by
            gcongr
            exact hMn.trans ((le_max_left M 0).trans (by simp [M']))
        _ = a / 4 := by field_simp
    have he := eig_one_le_of_inner_le (by positivity) (inner_bsMul_le_hs hn hWi
      (by positivity : (0 : ℝ) ≤ a / 4) (hH (u n) (hu n)))
    linarith

section PoleCells

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {npole : ℕ} {X : ℕ → Fin npole → Plane}
  {s : ℕ → Fin npole → ℝ}

/-- The rank-one bound of a pole cell in physical units, about `ρ_l / s_l`. -/
theorem poleCells_hs_phys (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (hs : ∀ n l, 0 < s n l) (PC : PoleCells γ W npole X s) (l : Fin npole) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((PC.seed n l + PC.add n l) x * (PC.seed n l + PC.add n l) y *
        (freeKernel u (x - y) - freeKernelAt u (PC.ρ n l / s n l)) ^ 2) ≤ ENNReal.ofReal ε := by
  intro ε hε
  filter_upwards [FinalUnits.poleCells_hs hγ hγ0 hs PC l ε hε] with n hn u hu
  have h := hn (u / s n l) (div_pos hu (hs n l))
  rwa [FinalUnits.hs_affine (hs n l), div_mul_cancel₀ _ (hs n l).ne'] at h

theorem poleCells_integrable (PC : PoleCells γ W npole X s) (n : ℕ) (l : Fin npole) :
    Integrable (PC.seed n l + PC.add n l) :=
  (PC.seed_integrable n l).add (PC.add_integrable n l)

/-- The cells have mass `O(γ)`. -/
theorem poleCells_integral_le (hγ : ∀ n, 0 < γ n) (hs : ∀ n l, 0 < s n l)
    (PC : PoleCells γ W npole X s) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∫ x, (PC.seed n l + PC.add n l) x ≤ C * γ n := by
  obtain ⟨c, C, hc, hm⟩ := PC.seed_mass
  refine ⟨C + 1, ?_⟩
  filter_upwards [hm, PC.add_log 1 one_pos] with n h1 h2 l
  have hγn := hγ n
  have hC : 0 ≤ C * γ n := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 ((h1 l).1.trans (h1 l).2) with h | h
    · nlinarith [mul_pos hc hγn]
    · nlinarith [mul_pos hc hγn]
  have hsd : ∫ x, PC.seed n l x ≤ C * γ n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (PC.seed_nonneg n l))
      (PC.seed_measurable n l).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC (h1 l).2
  have ha : ∫ x, PC.add n l x ≤ 1 * γ n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (PC.add_nonneg n l))
      (PC.add_measurable n l).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono fun x => ?_).trans (h2 l))
    refine ENNReal.ofReal_le_ofReal ?_
    have hl : 0 ≤ Real.log (2 + s n l * ‖x - X n l‖) := Real.log_nonneg (by
      have : 0 ≤ s n l * ‖x - X n l‖ := mul_nonneg (hs n l).le (norm_nonneg _)
      linarith)
    have h1' : 1 ≤ (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2 := by
      nlinarith [mul_nonneg hγn.le hl]
    nlinarith [PC.add_nonneg n l x]
  rw [show (fun x => (PC.seed n l + PC.add n l) x) = fun x => PC.seed n l x + PC.add n l x from rfl,
    integral_add (PC.seed_integrable n l) (PC.add_integrable n l)]
  linarith

/-- The cells are eventually admissible (their seeds have positive mass). -/
theorem poleCells_admissible (hγ : ∀ n, 0 < γ n) (PC : PoleCells γ W npole X s) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, Admissible (γ n) (PC.seed n l + PC.add n l) := by
  obtain ⟨c, C, hc, hm⟩ := PC.seed_mass
  filter_upwards [hm] with n hn l
  refine ⟨(PC.seed_measurable n l).add (PC.add_measurable n l),
    fun x => add_nonneg (PC.seed_nonneg n l x) (PC.add_nonneg n l x),
    (PC.seed_memLp n l).add (PC.add_memLp n l), fun h0 => ?_⟩
  have hz : ∫⁻ x, ENNReal.ofReal (PC.seed n l x) = 0 := by
    refine (lintegral_congr_ae (h0.mono fun x hx => ?_)).trans lintegral_zero
    have h1 := PC.seed_nonneg n l x
    have h2 := PC.add_nonneg n l x
    simp only [Pi.add_apply, Pi.zero_apply] at hx
    rw [show PC.seed n l x = 0 by linarith, ENNReal.ofReal_zero]
  have := (hn l).1
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  nlinarith [hγ n]

end PoleCells

/-- `cut_counts` with admissible cells only `𝔘`-eventually: off the good indices all data are
replaced by the data at one good index. -/
theorem cut_counts_ev (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {npole nc M : ℕ} (V : ℕ → Plane → ℝ) (hV : ∀ n, Admissible (γ n) (V n))
    (cell : ℕ → Fin npole → Plane → ℝ) (ρ : ℕ → Fin npole → ℝ) (hρ : ∀ n l, 0 < ρ n l)
    (hcell : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, Admissible (γ n) (cell n l))
    (hle : ∀ n x, ∑ l, cell n l x ≤ V n x)
    (hdisj : ∀ n, Pairwise fun l l' =>
      Disjoint (Function.support (cell n l)) (Function.support (cell n l')))
    (hHS : ∀ l, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cell n l x * cell n l y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n l)) ^ 2) ≤ ENNReal.ofReal ε)
    (s : ℕ → Fin npole → ℝ) (hs : ∀ n l, 0 < s n l)
    (comp : Fin npole → Fin nc) (centre : ℕ → Fin nc → Plane) (A sC : ℕ → Fin nc → ℝ)
    (hA : ∀ n c, 0 < A n c) (hsC : ∀ n l, sC n (comp l) ≤ s n l)
    (hsC_eq : ∀ n c, ∃ l, comp l = c ∧ sC n c = s n l)
    (cell_in : ∀ n l x, cell n l x ≠ 0 → ‖x - centre n (comp l)‖ ≤ A n (comp l))
    (hsep : ∀ c c', c ≠ c' →
      Tendsto (fun n => sC n c * (‖centre n c - centre n c'‖ - A n c - A n c'))
        (𝔘 : Filter ℕ) atTop)
    (κ : ℕ → Fin M → ℝ) (e : ℕ → Fin M → H1) (hκ : ∀ n i, 0 < κ n i)
    (horth : ∀ n, Orthonormal ℝ fun i => toL2 (e n i))
    (heig : ∀ n i, IsEigenfunction (V n) (κ n i) (e n i))
    (idx : Fin npole → Fin M) (hidx : Function.Injective idx)
    (hmark : ∀ n l, s n l ≤ κ n (idx l))
    (hmass : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ∫⁻ x, ENNReal.ofReal ((V n x - ∑ l, cell n l x) * toL2 (e n i) x ^ 2) ≤
        ENNReal.ofReal (ε * κ n i ^ 2))
    (hslow : ∀ c l, comp l ≠ c → (∀ᶠ n in (𝔘 : Filter ℕ), sC n c ≤ s n l) ∨
      Tendsto (fun n => eig (bsMul (cell n l) (sC n c / 2)) 1) (𝔘 : Filter ℕ) (𝓝 0)) :
    (∀ᶠ n in (𝔘 : Filter ℕ), (∀ l, ENNReal.ofReal (s n l ^ 2 / 2) ≤
        kSq (∑ l, cell n l) (Finset.univ.filter fun l' => s n l ≤ s n l').card) ∧
      kSq (∑ l, cell n l) (npole + 1) = 0) ∧
    ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ),
      ENNReal.ofReal (sC n c ^ 2 / 4) ≤
        kSq ((closedBall (centre n c) (A n c)).indicator (∑ l, cell n l))
          (Finset.univ.filter fun l => comp l = c).card ∧
      kSq ((closedBall (centre n c) (A n c)).indicator (∑ l, cell n l))
          ((Finset.univ.filter fun l => comp l = c).card + 1) = 0 := by
  classical
  obtain ⟨n₀, hn₀⟩ := hcell.exists
  obtain ⟨σ, hσ, hgood⟩ : ∃ σ : ℕ → ℕ, (∀ᶠ n in (𝔘 : Filter ℕ), σ n = n) ∧
      ∀ n l, Admissible (γ (σ n)) (cell (σ n) l) := by
    refine ⟨fun n => if ∀ l, Admissible (γ n) (cell n l) then n else n₀,
      hcell.mono fun n hn => by simp [hn], fun n l => ?_⟩
    by_cases h : ∀ l, Admissible (γ n) (cell n l)
    · beta_reduce; rw [if_pos h]; exact h l
    · beta_reduce; rw [if_neg h]; exact hn₀ l
  have tr : ∀ {lb : Filter ℝ} (f : ℕ → ℝ), Tendsto f (𝔘 : Filter ℕ) lb →
      Tendsto (fun n => f (σ n)) (𝔘 : Filter ℕ) lb := fun f hf =>
    hf.congr' (hσ.mono fun n hn => by show f n = f (σ n); rw [hn])
  have H := cut_counts (fun n => γ (σ n)) (fun n => hγ _) (tr γ hγ0) (fun n => V (σ n))
    (fun n => hV _) (fun n => cell (σ n)) (fun n => ρ (σ n)) (fun n => hρ _) hgood
    (fun n => hle _) (fun n => hdisj _)
    (fun l ε hε => by
      filter_upwards [hHS l ε hε, hσ] with n h1 h2
      rw [h2]; exact h1)
    (fun n => s (σ n)) (fun n => hs _) comp (fun n => centre (σ n)) (fun n => A (σ n))
    (fun n => sC (σ n)) (fun n => hA _) (fun n => hsC _) (fun n => hsC_eq _) (fun n => cell_in _)
    (fun c c' h => tr _ (hsep c c' h)) (fun n => κ (σ n)) (fun n => e (σ n)) (fun n => hκ _)
    (fun n => horth _) (fun n => heig _) idx hidx (fun n => hmark _)
    (fun ε hε => by
      filter_upwards [hmass ε hε, hσ] with n h1 h2
      rw [h2]; exact h1)
    (fun c l hl => by
      rcases hslow c l hl with h | h
      · left
        filter_upwards [h, hσ] with n h1 h2
        rw [h2]; exact h1
      · right
        exact tr _ h)
  refine ⟨?_, fun c => ?_⟩
  · filter_upwards [H.1, hσ] with n h1 h2
    rw [h2] at h1; exact h1
  · filter_upwards [H.2 c, hσ] with n h1 h2
    rw [h2] at h1; exact h1

/-- From the natives `s_l = k_{g_l}`, with zero gaps after every native that is not the largest:
for a component `c` (slowest momentum `sC`) and a site `l`, either `sC ≤ s_l` or
`γ log(sC/s_l) → ∞`. -/
theorem native_dichotomy {j N nc : ℕ} (T : OptSeq j) (g : Fin N → ℕ) (hg1 : ∀ l, 1 ≤ g l)
    (hgj : ∀ l, g l < j) (hz : ∀ l l', g l < g l' → T.ZeroGap (g l))
    (s : ℕ → Fin N → ℝ) (hs : ∀ n l, s n l = T.k n (g l))
    (comp : Fin N → Fin nc) (sC : ℕ → Fin nc → ℝ) (hsC : ∀ n l, sC n (comp l) ≤ s n l)
    (hsC_eq : ∀ n c, ∃ l, comp l = c ∧ sC n c = s n l) (c : Fin nc) (l : Fin N) :
    (∀ n, sC n c ≤ s n l) ∨
      Tendsto (fun n => T.γ n * Real.log (sC n c / s n l)) (𝔘 : Filter ℕ) atTop := by
  classical
  have hj : 1 ≤ j := by have := hg1 l; have := hgj l; omega
  obtain ⟨l₁, hl₁, -⟩ := hsC_eq 0 c
  obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l' => comp l' = c).exists_max_image g
    ⟨l₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₁⟩⟩
  have hl₀c : comp l₀ = c := (Finset.mem_filter.1 hl₀).2
  have hk : ∀ n i, 1 ≤ i → i ≤ j → 0 < T.k n i := fun n i h1 h2 => stepK_pos T hj n h1 h2
  have hsCeq : ∀ n, sC n c = T.k n (g l₀) := by
    intro n
    refine le_antisymm ?_ ?_
    · have := hsC n l₀; rw [hl₀c, hs] at this; exact this
    · obtain ⟨l₂, hl₂, he⟩ := hsC_eq n c
      rw [he, hs]
      exact stepK_antitone T n (hg1 l₂) (hmax l₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₂⟩))
  rcases le_or_gt (g l) (g l₀) with hle | hlt
  · left
    intro n
    rw [hsCeq, hs]
    exact stepK_antitone T n (hg1 l) hle
  · right
    refine tendsto_atTop_mono (fun n => ?_) (deep_new (hg1 l₀) (hgj l₀) (hz l₀ l hlt))
    rw [hsCeq, hs]
    refine mul_le_mul_of_nonneg_left ?_ (T.γ_pos n).le
    have h0 := hk n (g l₀) (hg1 l₀) (hgj l₀).le
    have h1 := hk n (g l₀ + 1) (by omega) (by have := hgj l₀; omega)
    have h2 := hk n (g l) (hg1 l) (hgj l).le
    refine Real.log_le_log (div_pos h0 h1) (div_le_div_of_nonneg_left h0.le h2 ?_)
    exact stepK_antitone T n (by omega) (by omega)

/-- `γ log v → ∞` and `γ |log ρ| = O(1)` give `v ρ → ∞`. -/
theorem tendsto_mul_of_log {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {v ρ : ℕ → ℝ} (hv : ∀ n, 0 < v n) (hρ : ∀ n, 0 < ρ n)
    (hρC : ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), γ n * |Real.log (ρ n)| ≤ C)
    (hvl : Tendsto (fun n => γ n * Real.log (v n)) (𝔘 : Filter ℕ) atTop) :
    Tendsto (fun n => v n * ρ n) (𝔘 : Filter ℕ) atTop := by
  obtain ⟨C, hC⟩ := hρC
  have hlog : Tendsto (fun n => Real.log (v n * ρ n)) (𝔘 : Filter ℕ) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hC, hvl.eventually_ge_atTop (max M 0 + C), (tendsto_order.1 hγ0).2 1 one_pos]
      with n h1 h2 h3
    have hγn := hγ n
    have e : Real.log (v n * ρ n) = Real.log (v n) + Real.log (ρ n) :=
      Real.log_mul (hv n).ne' (hρ n).ne'
    have h4 : -C ≤ γ n * Real.log (ρ n) := by
      have := neg_abs_le (Real.log (ρ n))
      nlinarith
    have h5 : max M 0 ≤ γ n * Real.log (v n * ρ n) := by rw [e]; nlinarith
    have h6 : 0 ≤ Real.log (v n * ρ n) := by
      by_contra hneg; push Not at hneg
      nlinarith [le_max_right M 0]
    have h7 : γ n * Real.log (v n * ρ n) ≤ Real.log (v n * ρ n) := by nlinarith
    linarith [le_max_left M 0]
  refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
  exact Real.exp_log (mul_pos (hv n) (hρ n))

/-- A pole cell tested at momenta `u` with `γ log(u/s_l) → ∞` is Birman–Schwinger negligible. -/
theorem poleCells_slow {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {npole : ℕ} {X : ℕ → Fin npole → Plane}
    {s : ℕ → Fin npole → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (hs : ∀ n l, 0 < s n l) (PC : PoleCells γ W npole X s) (l : Fin npole) {u : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) (hul : Tendsto (fun n => γ n * Real.log (u n / s n l)) (𝔘 : Filter ℕ) atTop) :
    Tendsto (fun n => eig (bsMul (PC.seed n l + PC.add n l) (u n)) 1) (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := poleCells_integral_le hγ hs PC
  obtain ⟨Cρ, hCρ⟩ := PC.ρ_log
  have hρ : ∀ n, 0 < PC.ρ n l / s n l := fun n => div_pos (PC.ρ_pos n l) (hs n l)
  have huρ := tendsto_mul_of_log hγ hγ0 (fun n => div_pos (hu n) (hs n l)) (fun n => PC.ρ_pos n l)
    ⟨Cρ, hCρ.mono fun n hn => hn l⟩ hul
  refine tendsto_eig_slow hγ ((poleCells_admissible hγ PC).mono fun n hn => hn l) hρ
    (poleCells_hs_phys hγ hγ0 hs PC l) ⟨|C|, ?_⟩ hu (huρ.congr fun n => ?_)
  · filter_upwards [hC, (tendsto_order.1 hγ0).2 1 one_pos] with n h1 h2
    have := hγ n
    calc ∫ x, (PC.seed n l + PC.add n l) x ≤ C * γ n := h1 l
      _ ≤ |C| * γ n := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  · have := (hs n l).ne'
    field_simp

end CountAux

end LTFixedRank
