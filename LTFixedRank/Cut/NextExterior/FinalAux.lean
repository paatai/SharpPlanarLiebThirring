import LTFixedRank.Cut.NextExterior.Defs

/-!
# Generic tools for the last transitions

Shared by `Cut/NextExterior/PositiveGap.lean` and `Cut/NextExterior/Final.lean`:

* `hsInt` and its dilation law `hsInt_rescale`;
* the shallow seed sets cut out of a `Selection` by the one-scale annuli (`seedSet`) with their
  measurability, disjointness, radii, masses, rank-one Hilbert–Schmidt bounds and residual price;
* momenta, powered ratios and the shallow window when there is no strict gap (`pow_div_tendsto`,
  `shallowWindow_sub`);
* `selection_congr`: transferring a selection along eventual equality of its data.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace FinalAux

/-! ### Affine changes of variables -/

theorem lintegral_affine {s : ℝ} (hs : 0 < s) (x₀ : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x₀ + s⁻¹ • x) = ENNReal.ofReal (s ^ 2) * ∫⁻ y, g y := by
  rw [lintegral_smul_comp_eq (inv_pos.2 hs) (g := fun z => g (x₀ + z))
    (hg.comp (measurable_const_add x₀)), lintegral_add_left_eq_self g x₀, inv_pow, inv_inv]

theorem lintegral_affine₂ {s : ℝ} (hs : 0 < s) (x₀ : Plane) {F : Plane × Plane → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (x₀ + s⁻¹ • x, x₀ + s⁻¹ • y) =
      ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (s ^ 2) * ∫⁻ a, ∫⁻ b, F (a, b) := by
  have hin : ∀ a, ∫⁻ y, F (a, x₀ + s⁻¹ • y) = ENNReal.ofReal (s ^ 2) * ∫⁻ b, F (a, b) :=
    fun a => lintegral_affine hs x₀ (hF.comp measurable_prodMk_left)
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine hs x₀ (g := fun a => ∫⁻ b, F (a, b)) hF.lintegral_prod_right', mul_assoc]

/-! ### Hilbert–Schmidt kernel integrals -/

/-- `∬ W(x) W(y) (G_u(x - y) - G_u(ρ))² dx dy` as a `lintegral`. -/
def hsInt (W : Plane → ℝ) (u ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y * (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2)

theorem measurable_freeKernel (u : ℝ) : Measurable (freeKernel u) := by
  unfold freeKernel
  exact measurable_const.mul (measurable_besselK0.comp (measurable_const.mul measurable_norm))

theorem freeKernel_smul {s : ℝ} (hs : 0 < s) (u : ℝ) (z : Plane) :
    freeKernel u (s • z) = freeKernel (u * s) z := by
  simp only [freeKernel, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_assoc]

theorem freeKernelAt_div {s : ℝ} (hs : 0 < s) (u ρ : ℝ) :
    freeKernelAt u ρ = freeKernelAt (u * s) (ρ / s) := by
  simp only [freeKernelAt]
  congr 2
  field_simp

/-- Dilation law: `hsInt (rescale s x₀ W) u ρ = hsInt W (u s) (ρ/s)`. -/
theorem hsInt_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) {W : Plane → ℝ} (hW : Measurable W)
    (u ρ : ℝ) :
    hsInt (rescale s x₀ W) u ρ = hsInt W (u * s) (ρ / s) := by
  set F : Plane × Plane → ℝ≥0∞ := fun p => ENNReal.ofReal (W p.1 * W p.2 *
    (freeKernel (u * s) (p.1 - p.2) - freeKernelAt (u * s) (ρ / s)) ^ 2)
  have hF : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((hW.comp measurable_fst).mul (hW.comp measurable_snd)).mul ?_
    exact (((measurable_freeKernel _).comp (measurable_fst.sub measurable_snd)).sub_const _).pow_const _
  have hpt : ∀ x y, ENNReal.ofReal (rescale s x₀ W x * rescale s x₀ W y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) =
      ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s⁻¹ ^ 2) *
        F (x₀ + s⁻¹ • x, x₀ + s⁻¹ • y) := by
    intro x y
    have e : x - y = s • ((x₀ + s⁻¹ • x) - (x₀ + s⁻¹ • y)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [rescale, F]
    rw [e, freeKernel_smul hs, freeKernelAt_div hs u ρ]
    ring
  unfold hsInt
  simp_rw [hpt]
  have hc : ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s⁻¹ ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simp_rw [lintegral_const_mul' _ _ hc]
  rw [lintegral_affine₂ hs x₀ hF]
  have h1 : ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s⁻¹ ^ 2) *
      (ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (s ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show s⁻¹ ^ 2 * s⁻¹ ^ 2 * (s ^ 2 * s ^ 2) = 1 by field_simp, ENNReal.ofReal_one]
  rw [← mul_assoc, h1, one_mul]

/-! ### Rescaled masses and prices on sets -/

theorem integral_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (V : Plane → ℝ) :
    ∫ x, rescale s x₀ V x = ∫ y, V y := by
  have := Cells.integral_mul_rescale hs x₀ (fun _ => 1) V
  simpa using this

theorem mass_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (V : Plane → ℝ) {A : Set Plane}
    (hA : MeasurableSet A) (hU : MeasurableSet (Cells.unscaleSet s x₀ A)) :
    mass (rescale s x₀ V) A = mass V (Cells.unscaleSet s x₀ A) := by
  rw [mass, mass, ← integral_indicator hA, Cells.indicator_rescale hs, integral_rescale hs,
    integral_indicator hU]

theorem measurableSet_unscale {s : ℝ} (x₀ : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    MeasurableSet (Cells.unscaleSet s x₀ A) :=
  ((measurable_id.sub_const x₀).const_smul s) hA

theorem potInt_univ_indicator {γ : ℝ} (hγ : 0 < γ) (V : Plane → ℝ) {A : Set Plane}
    (hA : MeasurableSet A) : potInt γ (A.indicator V) Set.univ = potInt γ V A := by
  rw [Cells.potInt_indicator' hγ Set.univ hA, Set.univ_inter]

theorem price_univ_indicator {γ : ℝ} (hγ : 0 < γ) (V : Plane → ℝ) {A : Set Plane}
    (hA : MeasurableSet A) : price γ (A.indicator V) Set.univ = price γ V A := by
  rw [price, price, potInt_univ_indicator hγ V hA]

/-! ### Seeds from a selection -/

section Seeds

variable {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ} {V' : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane}

/-- The one-scale annulus of a selected cell, in the original units. -/
def annSet (S : Selection γ d a (fun n => (Ω n).indicator (V' n))) (n : ℕ) (i : Fin d) :
    Set Plane :=
  Cells.unscaleSet (S.P n i) (S.x n i) (cellAnnulus (γ n) (S.v n i) 0)

/-- The final seed set: the selected cell cut by its annulus, inside `Ω`. -/
def seedSet (S : Selection γ d a (fun n => (Ω n).indicator (V' n))) (n : ℕ) (i : Fin d) :
    Set Plane :=
  S.E n i ∩ annSet S n i ∩ Ω n

/-- The reference radius of a seed, `ρ/P` (capped so that `ρ_i ≥ e^{-3/(2γ)}` for every `n`). -/
def seedRadius (S : Selection γ d a (fun n => (Ω n).indicator (V' n))) (n : ℕ) (i : Fin d) : ℝ :=
  refRadius (γ n) / min (S.P n i) (Real.exp (1 / γ n))

variable (S : Selection γ d a (fun n => (Ω n).indicator (V' n)))

theorem measurableSet_annSet (n : ℕ) (i : Fin d) : MeasurableSet (annSet S n i) :=
  measurableSet_unscale _ (OneScaleAux.measurableSet_cellAnnulus _ _ _)

theorem measurableSet_seedSet (hΩ : ∀ n, MeasurableSet (Ω n)) (n : ℕ) (i : Fin d) :
    MeasurableSet (seedSet S n i) :=
  ((S.measurable n i).inter (measurableSet_annSet S n i)).inter (hΩ n)

theorem seedSet_disjoint (n : ℕ) : Pairwise fun i i' => Disjoint (seedSet S n i) (seedSet S n i') :=
  fun i i' h => ((S.disjoint n h).mono Set.inter_subset_left Set.inter_subset_left).mono
    Set.inter_subset_left Set.inter_subset_left

theorem seedSet_subset_Ω (n : ℕ) (i : Fin d) : seedSet S n i ⊆ Ω n := Set.inter_subset_right

/-- `1_{seed} V' = 1_{E ∩ ann} 1_Ω V'`. -/
theorem indicator_seedSet (n : ℕ) (i : Fin d) :
    (seedSet S n i).indicator (V' n) =
      (annSet S n i).indicator ((S.E n i).indicator ((Ω n).indicator (V' n))) := by
  ext x
  by_cases h1 : x ∈ S.E n i <;> by_cases h2 : x ∈ annSet S n i <;> by_cases h3 : x ∈ Ω n <;>
    simp [seedSet, Set.indicator, h1, h2, h3]

/-- The annular part of the rescaled cell is the rescaled seed. -/
theorem cellAnnulus_indicator_rescale (n : ℕ) (i : Fin d) :
    (cellAnnulus (γ n) (S.v n i) 0).indicator
        (rescale (S.P n i) (S.x n i) ((S.E n i).indicator ((Ω n).indicator (V' n)))) =
      rescale (S.P n i) (S.x n i) ((seedSet S n i).indicator (V' n)) := by
  rw [Cells.indicator_rescale (S.P_pos n i), indicator_seedSet]
  rfl

end Seeds

section SeedAsymp

variable {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ} {V' : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane}
  (S : Selection γ d a (fun n => (Ω n).indicator (V' n)))
  (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
  (hflat : ∀ i, Tendsto (fun n => a n i ^ Exps.r (γ n)) (𝔘 : Filter ℕ) (𝓝 1))

include hflat in
theorem tendsto_P_pow (i : Fin d) :
    Tendsto (fun n => S.P n i ^ Exps.r (γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  have := Filter.Tendsto.add (S.momentum i) (hflat i)
  rw [zero_add] at this
  exact this.congr fun n => by ring

include hflat in
theorem tendsto_gamma_log_P (i : Fin d) :
    Tendsto (fun n => γ n * Real.log (S.P n i)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h := (tendsto_P_pow S hflat i).log one_ne_zero
  rw [Real.log_one] at h
  have := h.div_const 2
  rw [zero_div] at this
  refine this.congr fun n => ?_
  rw [Real.log_rpow (S.P_pos n i), Exps.r]; ring

include hγ hflat in
/-- Radii: `seedSet ⊆ B(x_i, e^{-(1/2 - ε)/γ})` eventually. -/
theorem seed_radius {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, seedSet S n i ⊆
      closedBall (S.x n i) (Real.exp (-(1 / 2 - ε) / γ n)) := by
  rw [Filter.eventually_all]
  intro i
  filter_upwards [(tendsto_order.1 (S.one_scale i).v_lim).2 (ε / 2) (by linarith),
    (tendsto_order.1 (tendsto_gamma_log_P S hflat i)).1 (-(ε / 2)) (by linarith)]
    with n hv hP y hy
  have hγn := hγ n
  have hPn := S.P_pos n i
  have hann := hy.1.2
  simp only [annSet, Cells.unscaleSet, cellAnnulus, refRadius, Set.mem_ofPred_eq, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos hPn] at hann
  rw [mem_closedBall, dist_eq_norm]
  have h1 : ‖y - S.x n i‖ ≤ Real.exp (-(1 / (2 * γ n))) * Real.exp (S.v n i / γ n) / S.P n i := by
    rw [le_div_iff₀ hPn, mul_comm]; exact hann.2
  refine h1.trans ?_
  rw [← Real.exp_add]
  conv_lhs => rw [← Real.exp_log hPn]
  rw [← Real.exp_sub, Real.exp_le_exp]
  have e1 : -(1 / (2 * γ n)) + S.v n i / γ n - Real.log (S.P n i) =
      (-(1 / 2) + S.v n i - γ n * Real.log (S.P n i)) / γ n := by field_simp
  rw [e1]
  apply div_le_div_of_nonneg_right _ hγn.le
  linarith

/-- Masses: `∫_{seed} V' / (4πγ) → 1`. -/
theorem seed_mass (hΩ : ∀ n, MeasurableSet (Ω n)) (i : Fin d) :
    IsO1 fun n => mass (V' n) (seedSet S n i) / (4 * Real.pi * γ n) - 1 := by
  refine (S.one_scale i).mass_ann.congr fun n => ?_
  congr 2
  rw [mass, ← integral_indicator (OneScaleAux.measurableSet_cellAnnulus _ _ _),
    cellAnnulus_indicator_rescale, integral_rescale (S.P_pos n i), mass,
    integral_indicator (measurableSet_seedSet S hΩ n i)]

/-- The capped reference radii are at least `e^{-3/(2γ)}`. -/
theorem seedRadius_ge (hγ : ∀ n, 0 < γ n) (n : ℕ) (i : Fin d) :
    Real.exp (-((3 / 2) / γ n)) ≤ seedRadius S n i := by
  have hγn := hγ n
  have hm : 0 < min (S.P n i) (Real.exp (1 / γ n)) := lt_min (S.P_pos n i) (Real.exp_pos _)
  calc Real.exp (-((3 / 2) / γ n)) = refRadius (γ n) / Real.exp (1 / γ n) := by
        rw [refRadius, ← Real.exp_sub]; congr 1; field_simp; ring
    _ ≤ seedRadius S n i := div_le_div_of_nonneg_left (Real.exp_pos _).le hm (min_le_right _ _)

include hγ hflat in
/-- Uniform rank-one Hilbert–Schmidt bound for each seed about its reference radius. -/
theorem seed_hs (hV'm : ∀ n, Measurable (V' n)) (hΩ : ∀ n, MeasurableSet (Ω n)) (i : Fin d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      hsInt ((seedSet S n i).indicator (V' n)) u (seedRadius S n i) ≤ ENNReal.ofReal δ := by
  filter_upwards [(S.one_scale i).hs δ hδ, (tendsto_order.1 (tendsto_gamma_log_P S hflat i)).2 1
    one_pos] with n hn hP u hu
  have hPn := S.P_pos n i
  have hγn := hγ n
  have hmin : min (S.P n i) (Real.exp (1 / γ n)) = S.P n i := by
    apply min_eq_left
    rw [← Real.exp_log hPn, Real.exp_le_exp, le_div_iff₀ hγn]
    linarith
  have hW : Measurable ((seedSet S n i).indicator (V' n)) :=
    (hV'm n).indicator (measurableSet_seedSet S hΩ n i)
  have h := hn (u / S.P n i) (div_pos hu hPn)
  rw [cellAnnulus_indicator_rescale] at h
  change hsInt (rescale (S.P n i) (S.x n i) ((seedSet S n i).indicator (V' n)))
    (u / S.P n i) (refRadius (γ n)) ≤ _ at h
  rw [hsInt_rescale hPn _ hW, div_mul_cancel₀ u hPn.ne'] at h
  rwa [seedRadius, hmin]

include hγ in
/-- The price of a selected cell outside its annulus is `P^r` times the outside price of the
rescaled cell. -/
theorem price_cell_off (hV'0 : ∀ n x, 0 ≤ V' n x) (n : ℕ) (i : Fin d) :
    price (γ n) ((Ω n).indicator (V' n)) (S.E n i ∩ (annSet S n i)ᶜ) =
      S.P n i ^ Exps.r (γ n) * price (γ n)
        (rescale (S.P n i) (S.x n i) ((S.E n i).indicator ((Ω n).indicator (V' n))))
        (cellAnnulus (γ n) (S.v n i) 0)ᶜ := by
  have hPn := S.P_pos n i
  have hγn := hγ n
  have hA := (OneScaleAux.measurableSet_cellAnnulus (γ n) (S.v n i) 0).compl
  have h0 : ∀ x, 0 ≤ ((annSet S n i)ᶜ.indicator ((S.E n i).indicator ((Ω n).indicator (V' n)))) x :=
    fun x => Set.indicator_nonneg (fun y _ => Set.indicator_nonneg
      (fun z _ => Set.indicator_nonneg (fun w _ => hV'0 n w) z) y) x
  rw [← price_univ_indicator hγn _ hA, Cells.indicator_rescale hPn, Cells.unscaleSet_compl,
    show (Cells.unscaleSet (S.P n i) (S.x n i) (cellAnnulus (γ n) (S.v n i) 0))ᶜ =
      (annSet S n i)ᶜ from rfl, Cells.price_rescale hPn _ h0, price_univ_indicator hγn _ (measurableSet_annSet S n i).compl,
    price, price, Cells.potInt_indicator' hγn _ (S.measurable n i), Set.inter_comm, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add hPn, add_neg_cancel, Real.rpow_zero, one_mul]

include hγ in
set_option maxHeartbeats 800000 in
/-- The residual price of the seeds vanishes, for momenta bounded on the power scale. -/
theorem seed_residual_gen
    (hPb : ∀ i, ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), S.P n i ^ Exps.r (γ n) ≤ C) (hV'0 : ∀ n x, 0 ≤ V' n x) (hΩ : ∀ n, MeasurableSet (Ω n))
    (hYp : ∀ n, Integrable fun x => ((Ω n).indicator (V' n)) x ^ Exps.p (γ n)) :
    IsO1 fun n => price (γ n) (V' n) (Ω n \ ⋃ i, seedSet S n i) := by
  have hY0 : ∀ n x, 0 ≤ (Ω n).indicator (V' n) x := fun n x => Set.indicator_nonneg (fun y _ => hV'0 n y) x
  have hbd : ∀ n, price (γ n) (V' n) (Ω n \ ⋃ i, seedSet S n i) ≤
      price (γ n) ((Ω n).indicator (V' n)) (⋃ i, S.E n i)ᶜ + ∑ i, price (γ n) ((Ω n).indicator (V' n)) (S.E n i ∩ (annSet S n i)ᶜ) := by
    intro n
    have hγn := hγ n
    set A := Ω n \ ⋃ i, seedSet S n i
    have hAm : MeasurableSet A :=
      (hΩ n).diff (MeasurableSet.iUnion fun i => measurableSet_seedSet S hΩ n i)
    have hBm : MeasurableSet (⋃ i, S.E n i)ᶜ := (MeasurableSet.iUnion fun i => S.measurable n i).compl
    have hCm : ∀ i, MeasurableSet (S.E n i ∩ (annSet S n i)ᶜ) := fun i =>
      (S.measurable n i).inter (measurableSet_annSet S n i).compl
    have e : price (γ n) (V' n) A = price (γ n) ((Ω n).indicator (V' n)) A := by
      simp only [price]
      rw [Cells.potInt_indicator' hγn _ (hΩ n)]
      congr 2
      exact (Set.inter_eq_left.2 Set.sdiff_subset).symm
    rw [e]
    set f := fun x => (Ω n).indicator (V' n) x ^ Exps.p (γ n)
    have hf0 : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (hY0 n x) _
    have hfi : Integrable f := hYp n
    have hpot : potInt (γ n) ((Ω n).indicator (V' n)) A ≤ potInt (γ n) ((Ω n).indicator (V' n)) (⋃ i, S.E n i)ᶜ +
        ∑ i, potInt (γ n) ((Ω n).indicator (V' n)) (S.E n i ∩ (annSet S n i)ᶜ) := by
      simp only [potInt]
      rw [← integral_indicator hAm, ← integral_indicator hBm]
      simp_rw [← integral_indicator (hCm _)]
      rw [← integral_finsetSum _ fun i _ => hfi.indicator (hCm i),
        ← integral_add (hfi.indicator hBm) (integrable_finsetSum _ fun i _ => hfi.indicator (hCm i))]
      refine integral_mono (hfi.indicator hAm)
        ((hfi.indicator hBm).add (integrable_finsetSum _ fun i _ => hfi.indicator (hCm i)))
        fun x => ?_
      have hsum0 : 0 ≤ ∑ i, (S.E n i ∩ (annSet S n i)ᶜ).indicator f x :=
        Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun y _ => hf0 y) x
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        by_cases hxE : x ∈ ⋃ i, S.E n i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxE
          have hxann : x ∉ annSet S n i := fun h =>
            hxA.2 (Set.mem_iUnion.2
              (⟨i, (⟨⟨hi, h⟩, hxA.1⟩ : x ∈ seedSet S n i)⟩ : ∃ i, x ∈ seedSet S n i))
          have : f x ≤ ∑ i, (S.E n i ∩ (annSet S n i)ᶜ).indicator f x := by
            calc f x = (S.E n i ∩ (annSet S n i)ᶜ).indicator f x :=
                  (Set.indicator_of_mem (show x ∈ S.E n i ∩ (annSet S n i)ᶜ from ⟨hi, hxann⟩) f).symm
              _ ≤ _ := Finset.single_le_sum (f := fun i => (S.E n i ∩ (annSet S n i)ᶜ).indicator f x)
                  (fun i _ => Set.indicator_nonneg (fun y _ => hf0 y) x) (Finset.mem_univ i)
          have := Set.indicator_nonneg (s := (⋃ i, S.E n i)ᶜ) (fun y _ => hf0 y) x
          linarith
        · rw [Set.indicator_of_mem (show x ∈ (⋃ i, S.E n i)ᶜ from hxE)]
          linarith
      · rw [Set.indicator_of_notMem hxA]
        have := Set.indicator_nonneg (s := (⋃ i, S.E n i)ᶜ) (fun y _ => hf0 y) x
        linarith
    simp only [price]
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpot ENNReal.toReal_nonneg
  have hterm : ∀ i, Tendsto (fun n => price (γ n) ((Ω n).indicator (V' n)) (S.E n i ∩ (annSet S n i)ᶜ))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    intro i
    obtain ⟨C, hC⟩ := hPb i
    have hbd : IsBoundedUnder (· ≤ ·) (𝔘 : Filter ℕ)
        (fun n => ‖S.P n i ^ Exps.r (γ n)‖) := ⟨C, Filter.eventually_map.2 (hC.mono fun n hn => by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (S.P_pos n i).le _)])⟩
    have := ((S.one_scale i).price_out.zero_mul_isBoundedUnder_le hbd)
    refine this.congr fun n => ?_
    rw [price_cell_off S hγ hV'0 n i]
    ring
  have hlim := Filter.Tendsto.add S.price_unused (tendsto_finsetSum Finset.univ fun i _ => hterm i)
  rw [Finset.sum_const_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => OneScaleAux.price_nonneg' (hV'0 n) _) hbd

include hγ hflat in
/-- The residual price of the seeds vanishes. -/
theorem seed_residual (hV'0 : ∀ n x, 0 ≤ V' n x) (hΩ : ∀ n, MeasurableSet (Ω n))
    (hYp : ∀ n, Integrable fun x => ((Ω n).indicator (V' n)) x ^ Exps.p (γ n)) :
    IsO1 fun n => price (γ n) (V' n) (Ω n \ ⋃ i, seedSet S n i) :=
  seed_residual_gen S hγ (fun i => ⟨2, (tendsto_P_pow S hflat i).eventually
    (eventually_le_nhds (by norm_num))⟩) hV'0 hΩ hYp

end SeedAsymp


/-! ### Seeds of a selection at an individual scale -/

section SeedGen

variable {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ} {V' : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane}
  (S : Selection γ d a (fun n => (Ω n).indicator (V' n))) (hγ : ∀ n, 0 < γ n)

include hγ in
/-- Radii at an individual scale `κ`: if `γ log(P_i/κ) → 0`, then
`seedSet ⊆ B(x_i, e^{-(1/2 - ε)/γ}/κ)` eventually. -/
theorem seed_radius_gen (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (i : Fin d)
    (hlog : Tendsto (fun n => γ n * Real.log (S.P n i / κ n)) (𝔘 : Filter ℕ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), seedSet S n i ⊆
      closedBall (S.x n i) (Real.exp (-(1 / 2 - ε) / γ n) / κ n) := by
  filter_upwards [(tendsto_order.1 (S.one_scale i).v_lim).2 (ε / 2) (by linarith),
    (tendsto_order.1 hlog).1 (-(ε / 2)) (by linarith)] with n hv hP y hy
  have hγn := hγ n
  have hPn := S.P_pos n i
  have hκn := hκ n
  have hann := hy.1.2
  simp only [annSet, Cells.unscaleSet, cellAnnulus, refRadius, Set.mem_ofPred_eq, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos hPn] at hann
  rw [mem_closedBall, dist_eq_norm]
  have h1 : ‖y - S.x n i‖ ≤ Real.exp (-(1 / (2 * γ n))) * Real.exp (S.v n i / γ n) / S.P n i := by
    rw [le_div_iff₀ hPn, mul_comm]; exact hann.2
  refine h1.trans ?_
  have hPκ : S.P n i = κ n * Real.exp (Real.log (S.P n i / κ n)) := by
    rw [Real.exp_log (div_pos hPn hκn)]; field_simp
  rw [hPκ, ← Real.exp_add, div_le_div_iff₀ (by positivity) hκn, mul_comm (Real.exp _) (κ n),
    show Real.exp (-(1 / 2 - ε) / γ n) * (κ n * Real.exp (Real.log (S.P n i / κ n))) =
      κ n * Real.exp (-(1 / 2 - ε) / γ n + Real.log (S.P n i / κ n)) by rw [Real.exp_add]; ring]
  apply mul_le_mul_of_nonneg_left _ hκn.le
  apply Real.exp_le_exp.2
  have e1 : -(1 / (2 * γ n)) + S.v n i / γ n =
      (-(1 / 2) + S.v n i) / γ n := by field_simp
  have e2 : -(1 / 2 - ε) / γ n + Real.log (S.P n i / κ n) =
      (-(1 / 2 - ε) + γ n * Real.log (S.P n i / κ n)) / γ n := by field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hγn.le
  linarith

include hγ in
/-- Hilbert–Schmidt bound of a seed whose momentum is eventually at most `e^{1/γ}`. -/
theorem seed_hs_gen (hV'm : ∀ n, Measurable (V' n)) (hΩ : ∀ n, MeasurableSet (Ω n)) (i : Fin d)
    (hPle : ∀ᶠ n in (𝔘 : Filter ℕ), S.P n i ≤ Real.exp (1 / γ n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      hsInt ((seedSet S n i).indicator (V' n)) u (seedRadius S n i) ≤ ENNReal.ofReal δ := by
  filter_upwards [(S.one_scale i).hs δ hδ, hPle] with n hn hP u hu
  have hPn := S.P_pos n i
  have hmin : min (S.P n i) (Real.exp (1 / γ n)) = S.P n i := min_eq_left hP
  have hW : Measurable ((seedSet S n i).indicator (V' n)) :=
    (hV'm n).indicator (measurableSet_seedSet S hΩ n i)
  have h := hn (u / S.P n i) (div_pos hu hPn)
  rw [cellAnnulus_indicator_rescale] at h
  change hsInt (rescale (S.P n i) (S.x n i) ((seedSet S n i).indicator (V' n)))
    (u / S.P n i) (refRadius (γ n)) ≤ _ at h
  rw [hsInt_rescale hPn _ hW, div_mul_cancel₀ u hPn.ne'] at h
  rwa [seedRadius, hmin]

end SeedGen

/-! ### The flat case: momenta, ratios and windows -/

section Flat

variable {j : ℕ} (T : OptSeq j)

theorem k_pos (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : 0 < T.k n i := by
  unfold OptSeq.k momentum OptSeq.V
  refine Real.sqrt_pos.2 (ENNReal.toReal_pos ?_ (kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi))
  exact (lt_of_lt_of_le (T.opt n).top_pos (kSq_antitone _ hij)).ne'

theorem k_anti (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') : T.k n i' ≤ T.k n i :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono (kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi)
    (kSq_antitone _ hii'))

theorem ratio_le_one (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) : T.ratio n i ≤ 1 := by
  unfold OptSeq.ratio
  have h0 := k_pos T n hi (by omega)
  refine Real.rpow_le_one (div_nonneg (k_pos T n (by omega) hij).le h0.le) ?_
    (Exps.r_pos (T.γ_pos n)).le
  rw [div_le_one h0]; exact k_anti T n hi (by omega)

theorem ratio_tendsto_one {i : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) (hs : ¬ T.StrictGap i) :
    Tendsto (fun n => T.ratio n i) (𝔘 : Filter ℕ) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n =>
    lt_of_le_of_lt (ratio_le_one T n hi hij) hb⟩
  have : ¬ ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n i ≤ b := fun h => hs ⟨b, hb, h⟩
  have := (Ultrafilter.eventually_not (f := 𝔘)).2 this
  exact this.mono fun n hn => lt_of_not_ge hn

theorem pow_div_tendsto {a : ℕ} (ha : 1 ≤ a)
    (hs : ∀ b, a ≤ b → b < j → ¬ T.StrictGap b) :
    ∀ t, a + t ≤ j →
      Tendsto (fun n => (T.k n (a + t) / T.k n a) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine tendsto_const_nhds.congr fun n => ?_
    rw [add_zero, div_self (k_pos T n ha (by omega)).ne', Real.one_rpow]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := ratio_tendsto_one T (i := a + t) (by omega) (by omega) (hs _ (by omega) (by omega))
    have := h2.mul h1
    rw [one_mul] at this
    refine this.congr fun n => ?_
    unfold OptSeq.ratio
    have hk1 := k_pos T n (i := a + t) (by omega) (by omega)
    have hk2 := k_pos T n (i := a) ha (by omega)
    have hk3 := k_pos T n (i := a + t + 1) (by omega) ht
    rw [← Real.mul_rpow (by positivity) (by positivity), ← add_assoc]
    congr 1
    field_simp

theorem tendsto_gamma_log_flat {a : ℕ} (ha : 1 ≤ a) (haj : a ≤ j)
    (hflat : Tendsto (fun n => (T.k n j / T.k n a) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1)) :
    Tendsto (fun n => T.γ n * Real.log (T.k n j / T.k n a)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h := hflat.log one_ne_zero
  rw [Real.log_one] at h
  have := h.div_const 2
  rw [zero_div] at this
  refine this.congr fun n => ?_
  have : 0 < T.k n j / T.k n a := div_pos (k_pos T n (by omega) le_rfl) (k_pos T n ha haj)
  rw [Real.log_rpow this, Exps.r]; ring

/-- Eventually the shallow window lies in `[e^{-1/γ}, e^{1/γ}]`. -/
theorem shallowWindow_sub {γ h : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (hh : ∀ n, 0 < h n) (hlog : Tendsto (fun n => γ n * Real.log (h n)) (𝔘 : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (γ n) (h n),
      Real.exp (-(1 / γ n)) ≤ u ∧ u ≤ Real.exp (1 / γ n) := by
  have hsq : Tendsto (fun n => γ n ^ (1 / 2 : ℝ)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := hγ0.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have hlin : Tendsto (fun n => 2 * (γ n * Real.log (h n)) - γ n ^ (1 / 2 : ℝ) - γ n * Real.log 2)
      (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using ((hlog.const_mul 2).sub hsq).sub (hγ0.mul_const (Real.log 2))
  have hlin' : Tendsto (fun n => γ n * Real.log 2 - γ n * Real.log (h n) + γ n ^ (1 / 2 : ℝ))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using ((hγ0.mul_const (Real.log 2)).sub hlog).add hsq
  filter_upwards [(tendsto_order.1 hlin).1 (-1) (by norm_num),
    (tendsto_order.1 hlin').2 1 one_pos] with n h1 h2 u hu
  have hγn := hγ n
  have hhn := hh n
  have hroot : γ n * γ n ^ (-(1 / 2 : ℝ)) = γ n ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hγn.le (by norm_num)]; norm_num
  obtain ⟨hu1, hu2⟩ := hu
  constructor
  · refine le_trans ?_ hu1
    have e : h n ^ 2 * Real.exp (-(γ n ^ (-(1 / 2 : ℝ)))) / 2 =
        Real.exp (2 * Real.log (h n) - γ n ^ (-(1 / 2 : ℝ)) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg,
        show 2 * Real.log (h n) = Real.log (h n ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
      field_simp
    rw [e, Real.exp_le_exp]
    rw [← mul_le_mul_iff_of_pos_left hγn]
    have : γ n * (2 * Real.log (h n) - γ n ^ (-(1 / 2 : ℝ)) - Real.log 2) =
        2 * (γ n * Real.log (h n)) - γ n ^ (1 / 2 : ℝ) - γ n * Real.log 2 := by
      rw [← hroot]; ring
    rw [this, show γ n * -(1 / γ n) = -1 by field_simp]
    linarith
  · refine hu2.trans ?_
    have e : 2 * (h n)⁻¹ * Real.exp (γ n ^ (-(1 / 2 : ℝ))) =
        Real.exp (Real.log 2 - Real.log (h n) + γ n ^ (-(1 / 2 : ℝ))) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hhn]
      field_simp
    rw [e, Real.exp_le_exp, ← mul_le_mul_iff_of_pos_left hγn]
    have : γ n * (Real.log 2 - Real.log (h n) + γ n ^ (-(1 / 2 : ℝ))) =
        γ n * Real.log 2 - γ n * Real.log (h n) + γ n ^ (1 / 2 : ℝ) := by
      rw [← hroot]; ring
    rw [this, show γ n * (1 / γ n) = 1 by field_simp]
    linarith

end Flat

/-! ### Transferring a selection along eventual equality -/

def selection_congr {γ : ℕ → ℝ} {d : ℕ} {a a' : ℕ → Fin d → ℝ} {Y Y' : ℕ → Plane → ℝ}
    (S' : Selection γ d a' Y') (ha : ∀ᶠ n in (𝔘 : Filter ℕ), a' n = a n)
    (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Y' n = Y n)
    (hint : ∀ n i, IntegrableOn (rescale (S'.P n i) (S'.x n i) ((S'.E n i).indicator (Y n)))
      (cellAnnulus (γ n) (S'.v n i) 0)) :
    Selection γ d a Y where
  E := S'.E
  x := S'.x
  P := S'.P
  v := S'.v
  measurable := S'.measurable
  disjoint := S'.disjoint
  P_pos := S'.P_pos
  momentum i := (S'.momentum i).congr' (ha.mono fun n hn => by simp only [hn])
  price_cell i := (S'.price_cell i).congr' (by filter_upwards [ha, hY] with n h1 h2; simp only [h1, h2])
  price_unused := S'.price_unused.congr' (hY.mono fun n hn => by simp only [hn])
  row i ε hε := by
    filter_upwards [S'.row i ε hε, hY] with n h1 h2; rwa [h2] at h1
  one_scale i := Cells.oneScale_congr (hY.mono fun n hn => by simp only [hn]) (fun n => hint n i)
    (S'.one_scale i)

end FinalAux

end LTFixedRank
