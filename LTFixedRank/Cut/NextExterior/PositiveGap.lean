import LTFixedRank.Cut.NextExterior.Step
import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.FinalAux
import LTFixedRank.Cut.NextExterior.FinalUnits
import LTFixedRank.Selection.FreeCounts
import LTFixedRank.Cut.Fields.Group
import LTFixedRank.Selection.PriceSmallBall
import LTFixedRank.Cut.NextExterior.PositiveGapFields

/-!
# The cut at the last strict gap (paper §4.3, last group)

At the last group (no zero gap after `a`) with the last strict power gap at `m ≥ a`, the selection
of the whole list `a, …, j`, the retained prefix `a, …, m` and the transition at the strict gap
produce the pre-final stage at `m + 1` (`positive_gap_step`). The poles retained here are deep only
at the finite rate `c/γ ≤ log(s_l/k_{m+1})`; the background and `(screenout)` live on the shallow
window at the momenta `k_{m+1} u`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace PosGap

variable {j : ℕ} {T : OptSeq j}

/-- The selected units are bounded below on the power scale (window). -/
theorem units_lower (S : GroupStage T) {b : ℕ}
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      c ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) := by
  have hka : ∀ n, 0 < T.k n S.a := fun n =>
    stepK_pos T (S.one_le_a.trans S.a_le_j) n S.one_le_a S.a_le_j
  obtain ⟨Cw, hCw⟩ := hwin
  refine ⟨Real.exp (-(2 * Cw)), Real.exp_pos _, ?_⟩
  filter_upwards [hCw] with n hn l
  have hγn := T.γ_pos n
  have hlo := (hn (S.a + l) (Finset.mem_Icc.2 ⟨by omega, by have := l.2; omega⟩)).1
  have h1 : Real.exp (-(Cw / T.γ n)) ≤ groupUnits T S.a n l := by
    unfold groupUnits
    rw [le_div_iff₀ (hka n)]; linarith
  calc Real.exp (-(2 * Cw)) = Real.exp (-(Cw / T.γ n)) ^ Exps.r (T.γ n) := by
        rw [← Real.exp_mul, Exps.r]; congr 1; field_simp
    _ ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) :=
        Real.rpow_le_rpow (Real.exp_pos _).le h1 (Exps.r_pos hγn).le

/-- The stage exterior is admissible (last group). -/
theorem stage_admissible (hj : 2 ≤ j) (S : GroupStage T)
    (hnz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b) :
    ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (stageExterior T S n) := by
  have ha1 := S.one_le_a
  have haj := S.a_le_j
  have hwin := window_of_no_zeroGap hj ha1 le_rfl (fun i h1 h2 => hnz i h1 h2)
  have hcount := hcount_of_free_counts S j haj le_rfl (free_counts hj S j haj le_rfl hwin)
  filter_upwards [hcount (1 / 2) (by norm_num)] with n hn
  refine ⟨StepAux.stageExterior_measurable S n, StepAux.stageExterior_nonneg S n,
    StepAux.stageExterior_memLp S n, fun h0 => ?_⟩
  have := hn ⟨0, by omega⟩
  rw [Cells.bsMul_eq_zero_of_ae h0, Cells.eig_zero_op] at this
  norm_num at this

/-- The seeds of the whole list `a, …, j` (no zero gap after `a`). -/
theorem exists_groupSeeds_top (hj : 2 ≤ j) (S : GroupStage T)
    (hnz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b) :
    Nonempty (GroupSeeds T S j) := by
  have ha1 := S.one_le_a
  have haj := S.a_le_j
  have hj1 : 1 ≤ j := by omega
  have hwin := window_of_no_zeroGap hj ha1 le_rfl (fun i h1 h2 => hnz i h1 h2)
  have hcount := hcount_of_free_counts S j haj le_rfl (free_counts hj S j haj le_rfl hwin)
  have hka : ∀ n, 0 < T.k n S.a := fun n => stepK_pos T hj1 n ha1 haj
  have hki : ∀ n (l : Fin (j + 1 - S.a)), 0 < T.k n (S.a + l) := fun n l =>
    stepK_pos T hj1 n (by omega) (by have := l.2; omega)
  have hc := units_lower S hwin
  have hY := stage_admissible hj S hnz
  have hprice : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (stageExterior T S n) Set.univ ≤
      ∑ l : Fin (j + 1 - S.a), groupUnits T S.a n l ^ Exps.r (T.γ n) + ε := by
    intro ε hε
    filter_upwards [StepAux.price_stageExterior_le S hε] with n hn
    rw [StepAux.sum_Icc_eq_sum_fin] at hn
    simpa only [groupUnits] using hn
  obtain ⟨Sel⟩ := selection T.γ T.γ_pos T.γ_lim (j + 1 - S.a) (groupUnits T S.a)
    (fun n l => ⟨div_pos (hki n l) (hka n), (div_le_one (hka n)).2
      (stepK_antitone T n ha1 (by omega))⟩)
    (fun n l l' h => div_le_div_of_nonneg_right (stepK_antitone T n (by omega)
      (by have : (l : ℕ) ≤ l' := h; omega)) (hka n).le)
    hc (stageExterior T S) hY hprice hcount
  exact ⟨⟨Sel⟩⟩

/-- A strict gap at `m` is a finite-rate depth `c ≤ γ log(k_m / k_{m+1})`. -/
theorem gap_of_strictGap {m : ℕ} (hm1 : 1 ≤ m) (hmj : m < j) (h : T.StrictGap m) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)) := by
  obtain ⟨θ, hθ, hev⟩ := h
  have hj1 : 1 ≤ j := by omega
  -- the ratio is positive, so `θ > 0` may be assumed
  set θ' := max θ (1 / 2)
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨-Real.log θ' / 2, by have := Real.log_neg hθ'0 hθ'1; linarith, ?_⟩
  filter_upwards [hev] with n hn
  have hγn := T.γ_pos n
  have hkm := stepK_pos T hj1 n hm1 hmj.le
  have hk1 := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hr : T.ratio n m ≤ θ' := hn.trans (le_max_left _ _)
  unfold OptSeq.ratio at hr
  have hl := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hk1 hkm) _) hr
  rw [Real.log_rpow (div_pos hk1 hkm), Exps.r, Real.log_div hk1.ne' hkm.ne'] at hl
  rw [Real.log_div hkm.ne' hk1.ne']
  nlinarith

/-- No strict gap after `m`: the shallow powers from `m + 1` are asymptotically equal. -/
theorem flat_after {m : ℕ} (hmj : m < j)
    (hns : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') :
    Tendsto (fun n => (T.k n j / T.k n (m + 1)) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  have := FinalAux.pow_div_tendsto T (a := m + 1) (by omega)
    (fun b h1 h2 => hns b (by omega) h2) (j - (m + 1)) (by omega)
  rwa [show m + 1 + (j - (m + 1)) = j by omega] at this

/-- Depth at rate `c/γ` of the retained sites at the momentum `k_{m+1}`: old poles are infinitely
deep at `k_a`, the retained new sites have native momentum `k_m`. -/
theorem deep_rate (S : GroupStage T) {b m : ℕ} (Sel : GroupSeeds T S b) (hm : m ≤ b)
    (ham : S.a ≤ m) (hmj : m < j)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1))) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      c / T.γ n ≤ Real.log (stepSR Sel hm n l / T.k n (m + 1)) := by
  obtain ⟨c, hc, hev⟩ := hgap
  have ha1 := S.one_le_a
  refine ⟨min c 1, lt_min hc one_pos, ?_⟩
  have hold : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin S.npole,
      1 ≤ T.γ n * Real.log (S.s n l / T.k n (m + 1)) := by
    rw [Filter.eventually_all]
    intro l
    exact (deep_old S (b := m) ham hmj l).eventually_ge_atTop 1
  filter_upwards [hev, hold] with n hn ho l
  have hγ := T.γ_pos n
  rw [div_le_iff₀ hγ]
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [stepSR, Fin.append_left]
    have := ho l
    have := min_le_right c 1
    nlinarith
  · simp only [stepSR, Fin.append_right]
    have := min_le_left c 1
    nlinarith

/-- The native momentum of a retained site is at most its level's momentum. -/
theorem pole_le_R (S : GroupStage T) {b m : ℕ} (Sel : GroupSeeds T S b) (hm : m ≤ b)
    (ham : S.a ≤ m) (n : ℕ) (l : Fin (S.npole + (m + 1 - S.a))) :
    stepSR Sel hm n l ≤ T.k n ((l : ℕ) + 1) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simpa [stepSR] using S.pole_le n l
  · have hl : (l : ℕ) + S.a < m + 1 := Nat.add_lt_of_lt_sub l.2
    have := S.npole_eq
    have := S.one_le_a
    simp only [stepSR, Fin.append_right, Fin.val_natAdd]
    exact stepK_antitone T n (by omega) (by omega)

/-! ### The shallow seeds of the last list -/

/-- The seed fields of a pre-final stage at `a'` with exterior `Ω'`. -/
structure ShallowSeeds (T : OptSeq j) (a' : ℕ) (Ω' : ℕ → Set Plane) where
  seed : ℕ → Fin (j - a' + 1) → Plane
  seedSet : ℕ → Fin (j - a' + 1) → Set Plane
  seed_meas : ∀ n i, MeasurableSet (seedSet n i)
  seed_disjoint : ∀ n, Pairwise fun i i' => Disjoint (seedSet n i) (seedSet n i')
  seed_in_Ω : ∀ n i, seedSet n i ⊆ Ω' n
  seed_radius : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, seedSet n i ⊆
    Metric.closedBall (seed n i) (Real.exp (-(1 / 2 - ε) / T.γ n) / T.k n a')
  seed_mass : ∀ i, IsO1 fun n => mass (T.V n) (seedSet n i) / (4 * Real.pi * T.γ n) - 1
  seed_hs : ∃ ρ : ℕ → Fin (j - a' + 1) → ℝ,
    (∃ C : ℝ, ∀ n i, Real.exp (-(C / T.γ n)) ≤ T.k n a' * ρ n i) ∧
    ∀ i, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedSet n i).indicator (T.V n) x *
        (seedSet n i).indicator (T.V n) y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal δ
  seed_residual : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    price (T.γ n) (T.V n) (Ω' n \ ⋃ i, seedSet n i) ≤ ε * T.k n a' ^ Exps.r (T.γ n)
  seed_sep : ∀ i i', i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.exp (-(ε / T.γ n)) ≤ T.k n j * ‖seed n i - seed n i'‖

section Shallow

variable (S : GroupStage T)

/-- The stage exterior in units of `k_a`, as an indicator. -/
def ΩN (n : ℕ) : Set Plane := {x : Plane | (T.k n S.a)⁻¹ • x ∈ S.Ω n}

/-- The potential in units of `k_a`. -/
def VN (T : OptSeq j) (S : GroupStage T) (n : ℕ) : Plane → ℝ := rescale (T.k n S.a) 0 (T.V n)

theorem ka_pos (n : ℕ) : 0 < T.k n S.a :=
  stepK_pos T (S.one_le_a.trans S.a_le_j) n S.one_le_a S.a_le_j

theorem unscale_ΩN (n : ℕ) : Cells.unscaleSet (T.k n S.a) 0 (ΩN S n) = S.Ω n := by
  ext y
  simp only [Cells.unscaleSet, ΩN, Set.mem_ofPred_eq, sub_zero, smul_smul,
    inv_mul_cancel₀ (ka_pos S n).ne', one_smul]

theorem stageExterior_eq_N (n : ℕ) : stageExterior T S n = (ΩN S n).indicator (VN T S n) := by
  rw [stageExterior, VN, Cells.indicator_rescale (ka_pos S n), unscale_ΩN]

theorem measurableSet_ΩN (n : ℕ) : MeasurableSet (ΩN S n) :=
  (measurable_const_smul _) (S.Ω_meas n)

theorem VN_measurable (n : ℕ) : Measurable (VN T S n) := by
  unfold VN rescale
  exact measurable_const.mul ((T.opt n).admissible.1.comp
    (measurable_const.add (measurable_const_smul _)))

theorem VN_nonneg (n : ℕ) (x : Plane) : 0 ≤ VN T S n x := by
  unfold VN rescale; exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

theorem hint_stage (n : ℕ) {P : ℝ} (hP : 0 < P) (x : Plane) {E : Set Plane}
    (hE : MeasurableSet E) (v : ℝ) :
    IntegrableOn (rescale P x (E.indicator (stageExterior T S n))) (cellAnnulus (T.γ n) v 0) := by
  have hm : MemLp (rescale P x (E.indicator (stageExterior T S n))) (ENNReal.ofReal (1 + T.γ n)) :=
    Cells.memLp_rescale (T.γ_pos n) hP _ ((StepAux.stageExterior_measurable S n).indicator hE)
      (fun x => Set.indicator_nonneg (fun y _ => StepAux.stageExterior_nonneg S n y) x)
      ((StepAux.stageExterior_memLp S n).indicator hE.nullMeasurableSet)
  have : IsFiniteMeasure (volume.restrict (cellAnnulus (T.γ n) v 0)) :=
    isFiniteMeasure_restrict.2 (OneScaleAux.volume_cellAnnulus_ne_top _ _)
  exact (hm.restrict _).integrable (by simp; linarith [T.γ_pos n])

theorem integrable_pow_N (n : ℕ) :
    Integrable fun x => ((ΩN S n).indicator (VN T S n)) x ^ Exps.p (T.γ n) := by
  rw [← stageExterior_eq_N]
  have hp : 0 < 1 + T.γ n := by linarith [T.γ_pos n]
  have := (integrable_norm_rpow_iff (StepAux.stageExterior_measurable S n).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).2 (StepAux.stageExterior_memLp S n)
  rw [ENNReal.toReal_ofReal hp.le] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (StepAux.stageExterior_nonneg S n x)]
  rfl

/-- The selection of the list `a, …, j` in units of `k_a`, over the indicator form. -/
def selN (Sel : GroupSeeds T S j) :
    Selection T.γ (j + 1 - S.a) (groupUnits T S.a) (fun n => (ΩN S n).indicator (VN T S n)) :=
  FinalAux.selection_congr Sel.sel (Eventually.of_forall fun n => rfl)
    (Eventually.of_forall fun n => stageExterior_eq_N S n) fun n i => by
      rw [← stageExterior_eq_N S n]
      exact hint_stage S n (Sel.sel.P_pos n i) _ (Sel.sel.measurable n i) _

/-- The full seed set of the selected index `l`, in normalized units. -/
def seedA (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) : Set Plane :=
  Cells.unscaleSet (T.k n S.a) 0 (FinalAux.seedSet (selN S Sel) n l)

/-- The shallow indices `a' - a, …, j - a` among the selected ones. -/
def shIdx {a' : ℕ} (h1 : S.a ≤ a') (h2 : a' ≤ j) (i : Fin (j - a' + 1)) : Fin (j + 1 - S.a) :=
  ⟨a' - S.a + i, by have := i.2; omega⟩

theorem shIdx_injective {a' : ℕ} (h1 : S.a ≤ a') (h2 : a' ≤ j) :
    Function.Injective (shIdx S h1 h2) := by
  intro i i' h
  simp only [shIdx, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem measurableSet_seedA (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) :
    MeasurableSet (seedA S Sel n l) :=
  FinalAux.measurableSet_unscale 0 (FinalAux.measurableSet_seedSet _ (measurableSet_ΩN S) n l)

theorem seedA_disjoint (Sel : GroupSeeds T S j) (n : ℕ) :
    Pairwise fun l l' => Disjoint (seedA S Sel n l) (seedA S Sel n l') := fun l l' h =>
  (FinalAux.seedSet_disjoint (selN S Sel) n h).preimage (fun y => T.k n S.a • (y - 0))

theorem seedA_subset (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) :
    seedA S Sel n l ⊆ S.Ω n := fun y hy => by
  have h := FinalAux.seedSet_subset_Ω (selN S Sel) n l hy
  rw [← unscale_ΩN S n]; exact h

end Shallow

/-! ### Native coordinates of a selected cell -/

section Native

theorem rescale_comp {P k : ℝ} (hP : 0 < P) (hk : 0 < k) (x₀ : Plane) (h : Plane → ℝ) :
    rescale P x₀ (rescale k 0 h) = rescale (P * k) (k⁻¹ • x₀) h := by
  ext y
  simp only [rescale, zero_add, smul_add, smul_smul]
  rw [show k⁻¹ * P⁻¹ = (P * k)⁻¹ by rw [mul_inv]; ring]
  ring

theorem unscale_comp {P k : ℝ} (hP : 0 < P) (hk : 0 < k) (x₀ : Plane) (A : Set Plane) :
    Cells.unscaleSet (P * k) (k⁻¹ • x₀) A = {y | P • (k • y - x₀) ∈ A} := by
  ext y
  simp only [Cells.unscaleSet, Set.mem_ofPred_eq]
  rw [show (P * k) • (y - k⁻¹ • x₀) = P • (k • y - x₀) by
    rw [mul_smul, smul_sub, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]]

theorem mass_indicator (g : Plane → ℝ) {F : Set Plane} (hF : MeasurableSet F) (U : Set Plane) :
    mass (F.indicator g) U = mass g (U ∩ F) := by
  rw [mass, mass, setIntegral_indicator hF]

/-- Mass of a selected cell in native coordinates, in physical terms. -/
theorem mass_native {P k : ℝ} (hP : 0 < P) (hk : 0 < k) (x₀ : Plane) (g : Plane → ℝ)
    {E A : Set Plane} (hE : MeasurableSet E) (hA : MeasurableSet A) :
    mass (rescale P x₀ (E.indicator (rescale k 0 g))) A =
      mass g ({y | P • (k • y - x₀) ∈ A} ∩ Cells.unscaleSet k 0 E) := by
  have hU : MeasurableSet (Cells.unscaleSet (P * k) (k⁻¹ • x₀) A) :=
    FinalAux.measurableSet_unscale _ hA
  rw [Cells.indicator_rescale hk, rescale_comp hP hk,
    FinalAux.mass_rescale (mul_pos hP hk) _ _ hA hU,
    mass_indicator _ (FinalAux.measurableSet_unscale 0 hE), unscale_comp hP hk]

/-- Price of a selected cell in native coordinates, in physical terms. -/
theorem price_native {γ P k : ℝ} (hγ : 0 < γ) (hP : 0 < P) (hk : 0 < k) (x₀ : Plane)
    {g : Plane → ℝ} (hg0 : ∀ x, 0 ≤ g x) {E A : Set Plane} (hE : MeasurableSet E)
    (hA : MeasurableSet A) :
    price γ g ({y | P • (k • y - x₀) ∈ A} ∩ Cells.unscaleSet k 0 E) =
      (P * k) ^ Exps.r γ * price γ (rescale P x₀ (E.indicator (rescale k 0 g))) A := by
  have hPk := mul_pos hP hk
  have hF := FinalAux.measurableSet_unscale (s := k) 0 hE
  have hU : MeasurableSet (Cells.unscaleSet (P * k) (k⁻¹ • x₀) A) :=
    FinalAux.measurableSet_unscale _ hA
  rw [Cells.indicator_rescale hk, rescale_comp hP hk,
    ← FinalAux.price_univ_indicator hγ _ hA, Cells.indicator_rescale hPk,
    Cells.price_rescale hPk _ (fun x => Set.indicator_nonneg (fun y _ =>
      Set.indicator_nonneg (fun z _ => hg0 z) y) x),
    FinalAux.price_univ_indicator hγ _ hU, ← mul_assoc, ← Real.rpow_add hPk, add_neg_cancel,
    Real.rpow_zero, one_mul, price, price, Cells.potInt_indicator' hγ _ hF, unscale_comp hP hk]

end Native

/-! ### The part of a shallow seed removed by the cut -/

section Removed

theorem setIntegral_le_sum {ι : Type*} [Fintype ι] {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    {A : Set Plane} (B : ι → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hint : ∀ i, IntegrableOn f (B i)) (hAB : A ⊆ ⋃ i, B i) :
    ∫ x in A, f x ≤ ∑ i, ∫ x in B i, f x := by
  have hU : IntegrableOn f (⋃ i, B i) := integrableOn_finite_iUnion.2 hint
  refine (setIntegral_mono_set hU (Eventually.of_forall fun x => hf0 x)
    (Eventually.of_forall hAB)).trans ?_
  have hfin : ∀ i, ∫⁻ x in B i, ENNReal.ofReal (f x) ≠ ⊤ := fun i =>
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hf0 x)).1 (hint i).2 |>.ne
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf0 x)
    hU.aestronglyMeasurable]
  simp_rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf0 x)
    (hint _).aestronglyMeasurable]
  rw [← ENNReal.toReal_sum fun i _ => hfin i]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hfin i) ?_
  exact (lintegral_iUnion_le _ _).trans (by rw [tsum_fintype])

variable (S : GroupStage T)

theorem mem_seedA (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) (y : Plane) :
    y ∈ seedA S Sel n l ↔ T.k n S.a • y ∈ Sel.sel.E n l ∧
      Sel.sel.P n l • (T.k n S.a • y - Sel.sel.x n l) ∈
        cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∧ y ∈ S.Ω n := by
  simp only [seedA, FinalAux.seedSet, FinalAux.annSet, Cells.unscaleSet, ΩN, sub_zero,
    Set.mem_inter_iff, Set.mem_ofPred_eq, smul_smul, inv_mul_cancel₀ (ka_pos S n).ne', one_smul]
  exact and_assoc

theorem seedA_newProt (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) :
    seedA S Sel n l ⊆ newProt Sel n l := fun y hy => by
  rw [mem_seedA] at hy
  obtain ⟨hE, hann, -⟩ := hy
  refine ⟨hE, ?_⟩
  have hk := ka_pos S n
  have hP := Sel.sel.P_pos n l
  have h2 := hann.2
  rw [sub_zero, norm_smul, Real.norm_of_nonneg hP.le] at h2
  have he : y - seedX Sel n l = (T.k n S.a)⁻¹ • (T.k n S.a • y - Sel.sel.x n l) := by
    rw [seedX, smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), seedR, le_div_iff₀ (mul_pos hP hk)]
  calc (T.k n S.a)⁻¹ * ‖T.k n S.a • y - Sel.sel.x n l‖ * (Sel.sel.P n l * T.k n S.a)
      = Sel.sel.P n l * ‖T.k n S.a • y - Sel.sel.x n l‖ := by field_simp
    _ ≤ _ := h2

theorem integrableOn_V_of_native (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a))
    {B : Set Plane} (hB : B ⊆ {y | Sel.sel.P n l • (T.k n S.a • y - Sel.sel.x n l) ∈
      cellAnnulus (T.γ n) (Sel.sel.v n l) 0}) :
    IntegrableOn (T.V n) B := by
  have hk := ka_pos S n
  have hP := Sel.sel.P_pos n l
  set R := refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n)
  refine (Cells.integrableOn_closedBall (T.γ_pos n) (T.opt n).admissible.2.2.1
    (‖seedX Sel n l‖ + R / (Sel.sel.P n l * T.k n S.a))).mono_set fun y hy => ?_
  have h2 := (hB hy).2
  rw [sub_zero, norm_smul, Real.norm_of_nonneg hP.le] at h2
  have he : y - seedX Sel n l = (T.k n S.a)⁻¹ • (T.k n S.a • y - Sel.sel.x n l) := by
    rw [seedX, smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have h3 : ‖y - seedX Sel n l‖ ≤ R / (Sel.sel.P n l * T.k n S.a) := by
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), le_div_iff₀ (mul_pos hP hk)]
    calc (T.k n S.a)⁻¹ * ‖T.k n S.a • y - Sel.sel.x n l‖ * (Sel.sel.P n l * T.k n S.a)
        = Sel.sel.P n l * ‖T.k n S.a • y - Sel.sel.x n l‖ := by field_simp
      _ ≤ _ := h2
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y‖ = ‖seedX Sel n l + (y - seedX Sel n l)‖ := by rw [add_sub_cancel]
    _ ≤ ‖seedX Sel n l‖ + ‖y - seedX Sel n l‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The native ball around an old pole, in physical terms. -/
def poleBall (Sel : GroupSeeds T S j) (l : Fin (j + 1 - S.a)) (t : ℕ → Fin S.npole → ℝ)
    (n : ℕ) (i : Fin S.npole) : Set Plane :=
  Metric.ball (Sel.sel.P n l • (T.k n S.a • S.X n i - Sel.sel.x n l))
    (refRadius (T.γ n) * Real.exp (-(t n i / T.γ n)))

/-- Mass of the removed part of a shallow seed: `o(γ)`. -/
theorem removed_mass (Sel : GroupSeeds T S j) (l : Fin (j + 1 - S.a)) (Ω' : ℕ → Set Plane)
    (t : ℕ → Fin S.npole → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) (𝔘 : Filter ℕ) atTop)
    (hball : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ newProt Sel n l, x ∉ Ω' n → ∃ i : Fin S.npole,
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ poleBall S Sel l t n i) :
    IsO1 fun n => mass (T.V n) (seedA S Sel n l \ Ω' n) / T.γ n := by
  have O := Sel.sel.one_scale l
  obtain ⟨C, hC⟩ := O.small_disc
  set Z := fun n => rescale (Sel.sel.P n l) (Sel.sel.x n l)
    ((Sel.sel.E n l).indicator (stageExterior T S n))
  set M := fun n => mass (Z n) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)
  have hM : Tendsto (fun n => M n / T.γ n) (𝔘 : Filter ℕ) (𝓝 (4 * Real.pi)) := by
    have h := (tendsto_sub_nhds_zero_iff.1 O.mass_ann).const_mul (4 * Real.pi)
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have := T.γ_pos n
    have := Real.pi_pos
    field_simp
    rfl
  have hup : Tendsto (fun n => ∑ i, max C 0 * Real.exp (-t n i) * (M n / T.γ n))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin S.npole)) fun i _ =>
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht i)).const_mul (max C 0)).mul hM
    simpa using this
  have hZ0 : ∀ n x, 0 ≤ Z n x := fun n x => by
    simp only [Z, rescale]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg
      (fun y _ => StepAux.stageExterior_nonneg S n y) _)
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ t n i :=
    eventually_all.2 fun i => (ht i).eventually (eventually_ge_atTop 0)
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (integral_nonneg fun x => (T.opt n).admissible.2.1 x) (T.γ_pos n).le) ?_ hup
  filter_upwards [hball, hC, hev, T.γ_lim (Iic_mem_nhds one_pos)] with n hb hsd ht0 hγ1
  have hγ := T.γ_pos n
  have hk := ka_pos S n
  have hP := Sel.sel.P_pos n l
  have hE := Sel.sel.measurable n l
  have hM0 : 0 ≤ M n := integral_nonneg fun x => hZ0 n x
  set F := Cells.unscaleSet (T.k n S.a) 0 (Sel.sel.E n l)
  set B := fun i => ({y | Sel.sel.P n l • (T.k n S.a • y - Sel.sel.x n l) ∈
    cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∩ poleBall S Sel l t n i} ∩ F) ∩ S.Ω n
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    (((measurable_const_smul _).comp ((measurable_const_smul _).sub_const _))
      ((OneScaleAux.measurableSet_cellAnnulus _ _ _).inter Metric.isOpen_ball.measurableSet)).inter
      (FinalAux.measurableSet_unscale 0 hE) |>.inter (S.Ω_meas n)
  have hcov : seedA S Sel n l \ Ω' n ⊆ ⋃ i, B i := fun y ⟨hy, hy'⟩ => by
    obtain ⟨i, hi⟩ := hb y (seedA_newProt S Sel n l hy) hy'
    rw [mem_seedA] at hy
    refine Set.mem_iUnion.2 ⟨i, ⟨⟨⟨hy.2.1, hi⟩, ?_⟩, hy.2.2⟩⟩
    simp only [F, Cells.unscaleSet, Set.mem_ofPred_eq, sub_zero]
    exact hy.1
  have hBi : ∀ i, mass (T.V n) (B i) ≤ max C 0 * Real.exp (-t n i) * M n := fun i => by
    have h1 : mass (T.V n) (B i) = mass (Z n) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∩
        poleBall S Sel l t n i) := by
      simp only [Z, stageExterior, poleBall]
      rw [mass_native hP hk _ _ hE
        ((OneScaleAux.measurableSet_cellAnnulus _ _ _).inter Metric.isOpen_ball.measurableSet),
        mass_indicator _ (S.Ω_meas n)]
      rfl
    rw [h1]
    refine (hsd _ _ (ht0 i)).trans ?_
    have hp : Exps.p (T.γ n) ≤ 2 := by simp only [Exps.p]; linarith [show T.γ n ≤ 1 from hγ1]
    have he : Real.exp (-(2 * t n i / Exps.p (T.γ n))) ≤ Real.exp (-t n i) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ (Exps.p_pos hγ)]; nlinarith [ht0 i]
    calc C * Real.exp (-(2 * t n i / Exps.p (T.γ n))) * M n
        ≤ max C 0 * Real.exp (-(2 * t n i / Exps.p (T.γ n))) * M n := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 0 * Real.exp (-t n i) * M n := by
          gcongr
  have hle := setIntegral_le_sum (fun x => (T.opt n).admissible.2.1 x) B hBm (fun i =>
    integrableOn_V_of_native S Sel n l fun y hy => hy.1.1.1) hcov
  rw [div_le_iff₀ hγ, Finset.sum_mul]
  refine hle.trans (Finset.sum_le_sum fun i _ => (hBi i).trans (le_of_eq ?_))
  field_simp

/-- Price of the removed part of a shallow seed: `o((P_l k_a)^r)`. -/
theorem removed_price (Sel : GroupSeeds T S j) (l : Fin (j + 1 - S.a)) (Ω' : ℕ → Set Plane)
    (t : ℕ → Fin S.npole → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) (𝔘 : Filter ℕ) atTop)
    (hball : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ newProt Sel n l, x ∉ Ω' n → ∃ i : Fin S.npole,
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ poleBall S Sel l t n i)
    (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (stageExterior T S n))
    (ha : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ groupUnits T S.a n l ^ Exps.r (T.γ n)) :
    IsO1 fun n => price (T.γ n) (T.V n) (seedA S Sel n l \ Ω' n) /
      (Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) := by
  set Z := fun n => rescale (Sel.sel.P n l) (Sel.sel.x n l)
    ((Sel.sel.E n l).indicator (stageExterior T S n))
  have hsb : ∀ i, Tendsto (fun n => price (T.γ n) (Z n) (poleBall S Sel l t n i))
      (𝔘 : Filter ℕ) (𝓝 0) := fun i =>
    Selection.price_small_ball Sel.sel T.γ_pos T.γ_lim hY l ha _ _ (ht i)
  have hup : Tendsto (fun n => ∑ i, price (T.γ n) (Z n) (poleBall S Sel l t n i))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin S.npole)) fun i _ => hsb i
  have hL : ∀ γ, 0 ≤ L1 γ := fun γ => ENNReal.toReal_nonneg
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (mul_nonneg (hL _)
    (integral_nonneg fun x => Real.rpow_nonneg ((T.opt n).admissible.2.1 x) _))
    (Real.rpow_nonneg (mul_pos (Sel.sel.P_pos n l) (ka_pos S n)).le _)) ?_ hup
  filter_upwards [hball] with n hb
  have hγ := T.γ_pos n
  have hk := ka_pos S n
  have hP := Sel.sel.P_pos n l
  have hE := Sel.sel.measurable n l
  have hPk := Real.rpow_pos_of_pos (mul_pos hP hk) (Exps.r (T.γ n))
  set F := Cells.unscaleSet (T.k n S.a) 0 (Sel.sel.E n l)
  set B := fun i => ({y | Sel.sel.P n l • (T.k n S.a • y - Sel.sel.x n l) ∈
    poleBall S Sel l t n i} ∩ F) ∩ S.Ω n
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    (((measurable_const_smul _).comp ((measurable_const_smul _).sub_const _))
      Metric.isOpen_ball.measurableSet).inter
      (FinalAux.measurableSet_unscale 0 hE) |>.inter (S.Ω_meas n)
  have hcov : seedA S Sel n l \ Ω' n ⊆ ⋃ i, B i := fun y ⟨hy, hy'⟩ => by
    obtain ⟨i, hi⟩ := hb y (seedA_newProt S Sel n l hy) hy'
    rw [mem_seedA] at hy
    refine Set.mem_iUnion.2 ⟨i, ⟨⟨hi, ?_⟩, hy.2.2⟩⟩
    simp only [F, Cells.unscaleSet, Set.mem_ofPred_eq, sub_zero]
    exact hy.1
  have hp : Integrable fun x => T.V n x ^ Exps.p (T.γ n) := by
    have hp1 : 0 < 1 + T.γ n := by linarith
    have := (integrable_norm_rpow_iff (T.opt n).admissible.1.aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hp1).ne' ENNReal.ofReal_ne_top).2 (T.opt n).admissible.2.2.1
    rw [ENNReal.toReal_ofReal hp1.le] at this
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg ((T.opt n).admissible.2.1 x)]
    rfl
  have hle := setIntegral_le_sum (fun x => Real.rpow_nonneg ((T.opt n).admissible.2.1 x) _) B
    hBm (fun i => hp.integrableOn) hcov
  have hBi : ∀ i, price (T.γ n) (T.V n) (B i) =
      (Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) *
        price (T.γ n) (Z n) (poleBall S Sel l t n i) := fun i => by
    simp only [Z, stageExterior, poleBall]
    rw [← price_native (g := (S.Ω n).indicator (T.V n)) hγ hP hk _
      (fun x => Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x) hE
      Metric.isOpen_ball.measurableSet, price, price, Cells.potInt_indicator' hγ _ (S.Ω_meas n)]
    rfl
  rw [div_le_iff₀ hPk, Finset.sum_mul]
  calc price (T.γ n) (T.V n) (seedA S Sel n l \ Ω' n)
      ≤ ∑ i, price (T.γ n) (T.V n) (B i) := by
        simp only [price, potInt, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hle (hL _)
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hBi, mul_comm]

/-- The removed part of a shallow seed, at the strict gap: mass `o(γ)`, price `o(k_{m+1}^r)`. -/
theorem removed_shallow (hj : 2 ≤ j) (Sel : GroupSeeds T S j) {m : ℕ} (hm : m ≤ j)
    (ham : S.a ≤ m) (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hnz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') {θ σ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (P : ℕ → Prop) :
    ∀ l : Fin (j + 1 - S.a), m < S.a + l →
      (IsO1 fun n => mass (T.V n) (seedA S Sel n l \ stepΩR Sel hm θ σ P n) / T.γ n) ∧
      ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (T.V n)
        (seedA S Sel n l \ stepΩR Sel hm θ σ P n) ≤ ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by
  intro l hl
  have ha1 := S.one_le_a
  have hwin := window_of_no_zeroGap hj ha1 le_rfl (fun i h1 h2 => hnz i h1 h2)
  obtain ⟨t, ht, hb⟩ := shallow_cut_small_balls hj S Sel hm ham hmj F hwin hgap hnostrict hθ0 hθ P
  have hball : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ newProt Sel n l, x ∉ stepΩR Sel hm θ σ P n →
      ∃ i : Fin S.npole, Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈
        poleBall S Sel l (fun n => t n l) n i := hb.mono fun n hn => hn l hl
  refine ⟨removed_mass S Sel l _ _ (fun i => ht l i) hball, fun ε hε => ?_⟩
  obtain ⟨c, hc, hcl⟩ := units_lower S hwin
  have hpr := removed_price S Sel l _ _ (fun i => ht l i) hball (stage_admissible hj S hnz)
    ⟨c, hc, hcl.mono fun n hn => hn l⟩
  have hlog := tendsto_gamma_log_P_div Sel le_rfl hwin l
  have hrat : Tendsto (fun n => Real.exp (2 * (T.γ n *
      Real.log (Sel.sel.P n l / groupUnits T S.a n l)))) (𝔘 : Filter ℕ) (𝓝 1) := by
    have h2 := hlog.const_mul 2
    rw [mul_zero] at h2
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rw [Real.exp_zero] at h3
    exact h3
  filter_upwards [hpr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    hrat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn h2
  have hγ := T.γ_pos n
  have hk := ka_pos S n
  have hP := Sel.sel.P_pos n l
  have hkl := stepK_pos T (by omega) n (show 1 ≤ S.a + l by omega)
    (show S.a + l ≤ j by have := l.2; omega)
  have hkm := stepK_pos T (by omega) n (show 1 ≤ m + 1 by omega) hmj
  have hr := Exps.r_pos hγ
  have hgu : 0 < groupUnits T S.a n l := div_pos hkl hk
  have hPk : (Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) ≤
      2 * T.k n (m + 1) ^ Exps.r (T.γ n) := by
    have he : (Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) =
        Real.exp (2 * (T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l))) *
          T.k n (S.a + l) ^ Exps.r (T.γ n) := by
      rw [show Sel.sel.P n l * T.k n S.a =
          (Sel.sel.P n l / groupUnits T S.a n l) * T.k n (S.a + l) by
        unfold groupUnits; field_simp,
        Real.mul_rpow (div_pos hP hgu).le hkl.le, Real.rpow_def_of_pos (div_pos hP hgu), Exps.r]
      congr 1; ring_nf
    rw [he]
    have hanti : T.k n (S.a + l) ^ Exps.r (T.γ n) ≤ T.k n (m + 1) ^ Exps.r (T.γ n) :=
      Real.rpow_le_rpow hkl.le (stepK_antitone T n (by omega) (by omega)) hr.le
    have := Real.rpow_pos_of_pos hkl (Exps.r (T.γ n))
    nlinarith [Real.exp_pos (2 * (T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l)))]
  have hPk0 := Real.rpow_pos_of_pos (mul_pos hP hk) (Exps.r (T.γ n))
  rw [div_lt_iff₀ hPk0] at hn
  nlinarith [Real.rpow_pos_of_pos hkm (Exps.r (T.γ n))]

end Removed

/-! ### The shallow seeds at the cut -/

section SeedsAtCut

variable (S : GroupStage T)

theorem integrable_V_pow (n : ℕ) : Integrable fun x => T.V n x ^ Exps.p (T.γ n) := by
  have hp1 : 0 < 1 + T.γ n := by linarith [T.γ_pos n]
  have := (integrable_norm_rpow_iff (T.opt n).admissible.1.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hp1).ne' ENNReal.ofReal_ne_top).2 (T.opt n).admissible.2.2.1
  rw [ENNReal.toReal_ofReal hp1.le] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg ((T.opt n).admissible.2.1 x)]
  rfl

theorem price_mono_set {γ : ℝ} {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVp : Integrable fun x => V x ^ Exps.p γ) {A B : Set Plane} (hAB : A ⊆ B) :
    price γ V A ≤ price γ V B :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_set hVp.integrableOn
    (Eventually.of_forall fun x => Real.rpow_nonneg (hV0 x) _) (Eventually.of_forall hAB))
    ENNReal.toReal_nonneg

theorem mass_seedA (Sel : GroupSeeds T S j) (n : ℕ) (l : Fin (j + 1 - S.a)) :
    mass (T.V n) (seedA S Sel n l) = mass (VN T S n) (FinalAux.seedSet (selN S Sel) n l) := by
  rw [VN, FinalUnits.mass_rescale_set (ka_pos S n) _
    (FinalAux.measurableSet_seedSet _ (measurableSet_ΩN S) n l)]
  rfl

theorem price_resid (Sel : GroupSeeds T S j) (n : ℕ) :
    price (T.γ n) (T.V n) (S.Ω n \ ⋃ l, seedA S Sel n l) = T.k n S.a ^ Exps.r (T.γ n) *
      price (T.γ n) (VN T S n) (ΩN S n \ ⋃ l, FinalAux.seedSet (selN S Sel) n l) := by
  have hk := ka_pos S n
  have hA : MeasurableSet (ΩN S n \ ⋃ l, FinalAux.seedSet (selN S Sel) n l) :=
    (measurableSet_ΩN S n).diff (MeasurableSet.iUnion fun l =>
      FinalAux.measurableSet_seedSet _ (measurableSet_ΩN S) n l)
  rw [VN, FinalUnits.price_rescale_set' (V := T.V n) (T.γ_pos n) hk
    (fun x => (T.opt n).admissible.2.1 x) hA, ← mul_assoc,
    ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero, one_mul]
  congr 1
  ext y
  simp only [seedA, Cells.unscaleSet, ΩN, Set.mem_diff, Set.mem_iUnion, Set.mem_ofPred_eq,
    sub_zero, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- A shallow selected site is separated from every other selected site at the scale `k_j`. -/
theorem sep_shallow (Sel : GroupSeeds T S j) {m : ℕ} (hm : m ≤ j) (hmj : m < j)
    (F : GroupFieldsR S j m hm Sel) (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (l l' : Fin (j + 1 - S.a)) (hl : m < S.a + l) (hll : l ≠ l') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(ε / T.γ n)) ≤ T.k n j * ‖Sel.X n l - Sel.X n l'‖ := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  set δ := min ε (1 / 8) / 2 with hδd
  have hδ : 0 < δ := by positivity
  have hδε : 2 * δ ≤ ε := by have := min_le_left ε (1 / 8); linarith
  have hδ16 : δ ≤ 1 / 16 := by have := min_le_right ε (1 / 8); linarith
  obtain ⟨Cw, hCw⟩ := hwin
  have hl2 := l.2
  have hl'2 := l'.2
  have hflat := tendsto_gamma_log_flat_tail T hmj hnostrict
  -- the shallow factor tends to zero
  have hA : Tendsto (fun n => Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have hup := hflat.const_mul 2
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
      (fun n => ?_)
    · have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (show S.a + (l : ℕ) ≤ j by omega)
      have hkj := stepK_pos T hj1 n hj1 le_rfl
      exact mul_nonneg (Exps.r_pos (T.γ_pos n)).le (Real.log_nonneg ((one_le_div hkj).2
        (stepK_antitone T n (by omega) (by omega))))
    · have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (show S.a + (l : ℕ) ≤ j by omega)
      have hkj := stepK_pos T hj1 n hj1 le_rfl
      have hkm := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
      simp only [Exps.r]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos hkl hkj) (div_le_div_of_nonneg_right (stepK_antitone T n (by omega) (by omega))
          hkj.le)) (T.γ_pos n).le) (by norm_num)
  have hR : ∀ i : Fin (j + 1 - S.a), ∀ᶠ n in (𝔘 : Filter ℕ),
      T.k n j * Sel.R n i ≤ Real.exp (-((1 / 4) / T.γ n)) := fun i => by
    have hv := (Sel.sel.one_scale i).v_lim
    have hP := tendsto_gamma_log_P_div Sel le_rfl ⟨Cw, hCw⟩ i
    filter_upwards [(tendsto_order.1 hv).2 (1 / 8) (by norm_num),
      (tendsto_order.1 hP).1 (-(1 / 8)) (by norm_num)] with n hv hP
    have hi := i.2
    refine (k_mul_seedR_le Sel le_rfl n i (stepK_antitone T n (by omega) (by omega))).trans ?_
    refine Real.exp_le_exp.2 ?_
    have hγ := T.γ_pos n
    rw [show -((1 : ℝ) / 4 / T.γ n) = (-(1 / 4)) / T.γ n by ring,
      div_le_div_iff_of_pos_right hγ]; linarith
  filter_upwards [F.separation l l' hll δ hδ, hR l, hR l', hCw,
    (tendsto_order.1 hA).2 (δ ^ 2 / (2 * |Cw| + 1)) (by positivity),
    T.γ_lim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / Real.log 4 by
      have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); positivity))]
    with n hs hRl hRl' hw hAn hγs
  have hγ := T.γ_pos n
  have hkj := stepK_pos T hj1 n hj1 le_rfl
  have hka := ka_pos S n
  have hkl' := stepK_pos T hj1 n (show 1 ≤ S.a + l' by omega) (show S.a + (l' : ℕ) ≤ j by omega)
  have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (show S.a + (l : ℕ) ≤ j by omega)
  have hRpos : ∀ i : Fin (j + 1 - S.a), 0 < Sel.R n i := fun i => by
    unfold GroupSeeds.R refRadius; have := Sel.sel.P_pos n i; positivity
  -- the other factor is bounded by the window
  set A := Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j)
  set B := Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n j)
  have hA0 : 0 ≤ A := mul_nonneg (Exps.r_pos hγ).le (Real.log_nonneg ((one_le_div hkj).2
    (stepK_antitone T n (by omega) (by omega))))
  have hB0 : 0 ≤ B := mul_nonneg (Exps.r_pos hγ).le (Real.log_nonneg ((one_le_div hkj).2
    (stepK_antitone T n (by omega) (by omega))))
  have hB : B ≤ 2 * |Cw| + 1 := by
    have hlo := (hw j (Finset.mem_Icc.2 ⟨S.a_le_j, le_rfl⟩)).1
    have h1 : Real.log (T.k n (S.a + l') / T.k n j) ≤ Cw / T.γ n := by
      rw [Real.log_le_iff_le_exp (div_pos hkl' hkj), div_le_iff₀ hkj]
      calc T.k n (S.a + l') ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
        _ = T.k n S.a * Real.exp (-(Cw / T.γ n)) * Real.exp (Cw / T.γ n) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ T.k n j * Real.exp (Cw / T.γ n) := by gcongr
        _ = _ := mul_comm _ _
    have : B ≤ 2 * Cw := by
      simp only [B, Exps.r]
      calc 2 * T.γ n * Real.log (T.k n (S.a + l') / T.k n j) ≤ 2 * T.γ n * (Cw / T.γ n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Cw := by field_simp
    linarith [le_abs_self Cw]
  have hAB : Real.sqrt (A * B) ≤ δ := by
    rw [Real.sqrt_le_left hδ.le]
    calc A * B ≤ A * (2 * |Cw| + 1) := mul_le_mul_of_nonneg_left hB hA0
      _ ≤ δ ^ 2 / (2 * |Cw| + 1) * (2 * |Cw| + 1) := by gcongr
      _ = δ ^ 2 := by field_simp
  set D := ‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'
  have hD : 0 < T.k n j * D := mul_pos hkj (by
    have := hRpos l; have := hRpos l'; positivity)
  have hlog : Real.log (1 / (T.k n j * D)) ≤ δ / T.γ n := by
    have h2 : 2 * T.γ n * Real.log (1 / (T.k n j * D)) ≤ 2 * δ := by linarith [hs, hAB]
    rw [le_div_iff₀ hγ]; nlinarith
  have hkD : Real.exp (-(δ / T.γ n)) ≤ T.k n j * D := by
    rw [Real.log_le_iff_le_exp (one_div_pos.2 hD), one_div] at hlog
    rw [Real.exp_neg]
    exact (inv_le_comm₀ hD (Real.exp_pos _)).1 hlog
  set q := Real.exp (-(δ / T.γ n))
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q ≤ 1 / 4 := by
    have : Real.log 4 ≤ δ / T.γ n := by
      rw [le_div_iff₀ hγ]
      have hl4 := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
      rw [lt_div_iff₀ hl4] at hγs; linarith
    calc q ≤ Real.exp (-(Real.log 4)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have he4 : Real.exp (-((1 / 4) / T.γ n)) ≤ q ^ 4 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : 4 * (δ / T.γ n) ≤ 1 / 4 / T.γ n := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hγ]; linarith
    push_cast; linarith
  have hq2 : Real.exp (-(ε / T.γ n)) ≤ q ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : 2 * (δ / T.γ n) ≤ ε / T.γ n := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hγ]; linarith
    push_cast; linarith
  have hsplit : T.k n j * D = T.k n j * ‖Sel.X n l - Sel.X n l'‖ + T.k n j * Sel.R n l +
      T.k n j * Sel.R n l' := by simp only [D]; ring
  have hq3 : q ^ 2 ≤ q - 2 * q ^ 4 := by
    have : q ^ 3 ≤ 1 / 64 := by
      calc q ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hq0.le hq4 3
        _ = 1 / 64 := by norm_num
    nlinarith
  linarith

/-- The shallow seed package at the cut: the full seeds of the shallow sites `m < a + l`, cut by
the next exterior. -/
theorem exists_shallowSeeds (Sel : GroupSeeds T S j) {m : ℕ} (hm : m ≤ j) (ham : S.a ≤ m)
    (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    (Ω' : ℕ → Set Plane) (hΩ' : ∀ n, MeasurableSet (Ω' n))
    (hsub : ∀ᶠ n in (𝔘 : Filter ℕ), Ω' n ⊆ S.Ω n)
    (hret : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a), S.a + (l : ℕ) ≤ m →
      Disjoint (seedA S Sel n l) (Ω' n))
    (hrem : ∀ l : Fin (j + 1 - S.a), m < S.a + l →
      IsO1 fun n => mass (T.V n) (seedA S Sel n l \ Ω' n) / T.γ n) :
    ∃ Sh : ShallowSeeds T (m + 1) Ω', ∀ l : Fin (j + 1 - S.a), S.a + (l : ℕ) ≤ m →
      ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
        Real.exp (-(ε / T.γ n)) ≤ T.k n (m + 1) * ‖Sh.seed n i - Sel.X n l‖ := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  have h1 : S.a ≤ m + 1 := by omega
  have h2 : m + 1 ≤ j := hmj
  set sh := shIdx S h1 h2 with hshd
  have hsh : ∀ i, m < S.a + (sh i : ℕ) := fun i => by simp only [sh, shIdx]; omega
  have hshj : ∀ i, S.a + (sh i : ℕ) ≤ j := fun i => by
    have := (sh i).2; omega
  obtain ⟨Cw, hCw⟩ := hwin
  have hflat := tendsto_gamma_log_flat_tail T hmj hnostrict
  have hka := ka_pos S
  have hkm : ∀ n, 0 < T.k n (m + 1) := fun n => stepK_pos T hj1 n (by omega) hmj
  have hlogP : ∀ l, Tendsto (fun n => T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l))
      (𝔘 : Filter ℕ) (𝓝 0) := fun l => tendsto_gamma_log_P_div Sel le_rfl ⟨Cw, hCw⟩ l
  -- `k_{m+1} ≥ k_a e^{-Cw/γ}` on the window
  have hwm : ∀ᶠ n in (𝔘 : Filter ℕ), T.k n S.a * Real.exp (-(Cw / T.γ n)) ≤ T.k n (m + 1) :=
    hCw.mono fun n hn => (hn (m + 1) (Finset.mem_Icc.2 ⟨h1, h2⟩)).1
  refine ⟨{
    seed := fun n i => Sel.X n (sh i)
    seedSet := fun n i => seedA S Sel n (sh i) ∩ Ω' n
    seed_meas := fun n i => (measurableSet_seedA S Sel n _).inter (hΩ' n)
    seed_disjoint := fun n i i' h =>
      (seedA_disjoint S Sel n ((shIdx_injective S h1 h2).ne h)).mono Set.inter_subset_left
        Set.inter_subset_left
    seed_in_Ω := fun n i => Set.inter_subset_right
    seed_radius := ?_
    seed_mass := ?_
    seed_hs := ?_
    seed_residual := ?_
    seed_sep := fun i i' h ε hε => sep_shallow S Sel hm hmj F hnostrict ⟨Cw, hCw⟩ (sh i) (sh i')
      (hsh i) ((shIdx_injective S h1 h2).ne h) hε }, ?_⟩
  · -- radius
    intro ε hε
    refine eventually_all.2 fun i => ?_
    set l := sh i
    have hlog : Tendsto (fun n => T.γ n * Real.log ((selN S Sel).P n l /
        (T.k n (m + 1) / T.k n S.a))) (𝔘 : Filter ℕ) (𝓝 0) := by
      have hfl : Tendsto (fun n => T.γ n * Real.log (T.k n (S.a + l) / T.k n (m + 1)))
          (𝔘 : Filter ℕ) (𝓝 0) := by
        have hlo := hflat.neg
        rw [neg_zero] at hlo
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n => ?_)
          (fun n => ?_)
        · have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (hshj i)
          have hkj := stepK_pos T hj1 n hj1 le_rfl
          rw [← mul_neg, ← Real.log_inv, inv_div]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hkj (hkm n))
            (div_le_div_of_nonneg_right (stepK_antitone T n (by omega) (hshj i)) (hkm n).le))
            (T.γ_pos n).le
        · have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (hshj i)
          exact mul_nonpos_of_nonneg_of_nonpos (T.γ_pos n).le (Real.log_nonpos
            (div_pos hkl (hkm n)).le ((div_le_one (hkm n)).2
              (stepK_antitone T n (by omega) (by have := hsh i; omega))))
      have := (hlogP l).add hfl
      rw [add_zero] at this
      refine this.congr fun n => ?_
      have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (hshj i)
      have hP := Sel.sel.P_pos n l
      have hgu : 0 < groupUnits T S.a n l := div_pos hkl (hka n)
      rw [← mul_add, ← Real.log_mul (div_pos hP hgu).ne' (div_pos hkl (hkm n)).ne']
      congr 2
      simp only [selN, FinalAux.selection_congr, groupUnits]
      field_simp
    filter_upwards [FinalAux.seed_radius_gen (selN S Sel) T.γ_pos (fun n => T.k n (m + 1) / T.k n S.a)
      (fun n => div_pos (hkm n) (hka n)) l hlog hε] with n hn y hy
    have hy' := hn hy.1
    simp only [Metric.mem_closedBall, dist_eq_norm] at hy' ⊢
    have hk := hka n
    have he : y - Sel.X n l = (T.k n S.a)⁻¹ • (T.k n S.a • (y - 0) - (selN S Sel).x n l) := by
      simp only [GroupSeeds.X, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      rfl
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
    calc (T.k n S.a)⁻¹ * ‖T.k n S.a • (y - 0) - (selN S Sel).x n l‖
        ≤ (T.k n S.a)⁻¹ * (Real.exp (-(1 / 2 - ε) / T.γ n) / (T.k n (m + 1) / T.k n S.a)) :=
          mul_le_mul_of_nonneg_left hy' (inv_nonneg.2 hk.le)
      _ = _ := by field_simp
  · -- mass
    intro i
    set l := sh i
    have h1' := FinalAux.seed_mass (selN S Sel) (measurableSet_ΩN S) l
    have h2' := (hrem l (hsh i)).div_const (4 * Real.pi)
    rw [zero_div] at h2'
    have := h1'.sub h2'
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have hγ := T.γ_pos n
    have hπ := Real.pi_pos
    have hint := integrableOn_V_of_native S Sel n l fun y hy => ((mem_seedA S Sel n l y).1 hy).2.1
    have hsplit := integral_inter_add_sdiff (hΩ' n) hint
    rw [← mass_seedA]
    simp only [mass] at hsplit ⊢
    rw [← hsplit]
    field_simp
    ring
  · -- Hilbert–Schmidt
    set C' := 3 / 2 + Cw
    refine ⟨fun n i => max (FinalAux.seedRadius (selN S Sel) n (sh i) / T.k n S.a)
      (Real.exp (-(C' / T.γ n)) / T.k n (m + 1)), ⟨C', fun n i => ?_⟩, fun i δ hδ => ?_⟩
    · calc Real.exp (-(C' / T.γ n)) = T.k n (m + 1) * (Real.exp (-(C' / T.γ n)) / T.k n (m + 1)) := by
            field_simp [(hkm n).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (hkm n).le
    set l := sh i
    have hPle : ∀ᶠ n in (𝔘 : Filter ℕ), (selN S Sel).P n l ≤ Real.exp (1 / T.γ n) := by
      filter_upwards [(tendsto_order.1 (hlogP l)).2 1 one_pos] with n hn
      have hγ := T.γ_pos n
      have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (hshj i)
      have hP := Sel.sel.P_pos n l
      have hgu : 0 < groupUnits T S.a n l := div_pos hkl (hka n)
      have hgu1 : groupUnits T S.a n l ≤ 1 :=
        (div_le_one (hka n)).2 (stepK_antitone T n ha1 (by omega))
      have : Real.log (Sel.sel.P n l / groupUnits T S.a n l) ≤ 1 / T.γ n := by
        rw [le_div_iff₀ hγ]; linarith
      rw [Real.log_le_iff_le_exp (div_pos hP hgu), div_le_iff₀ hgu] at this
      calc (selN S Sel).P n l = Sel.sel.P n l := rfl
        _ ≤ Real.exp (1 / T.γ n) * groupUnits T S.a n l := this
        _ ≤ Real.exp (1 / T.γ n) := mul_le_of_le_one_right (Real.exp_pos _).le hgu1
    filter_upwards [FinalAux.seed_hs_gen (selN S Sel) T.γ_pos (VN_measurable S) (measurableSet_ΩN S) l
      hPle hδ, hwm] with n hn hw u hu
    have hγ := T.γ_pos n
    have hk := hka n
    have hR := FinalAux.seedRadius_ge (selN S Sel) T.γ_pos n l
    have heq : max (FinalAux.seedRadius (selN S Sel) n l / T.k n S.a)
        (Real.exp (-(C' / T.γ n)) / T.k n (m + 1)) =
        FinalAux.seedRadius (selN S Sel) n l / T.k n S.a := by
      refine max_eq_left ?_
      rw [div_le_div_iff₀ (hkm n) hk]
      have he : Real.exp (-(C' / T.γ n)) = Real.exp (-((3 / 2) / T.γ n)) *
          Real.exp (-(Cw / T.γ n)) := by
        rw [← Real.exp_add]; congr 1; simp only [C']; ring
      rw [he]
      calc Real.exp (-((3 / 2) / T.γ n)) * Real.exp (-(Cw / T.γ n)) * T.k n S.a
          = Real.exp (-((3 / 2) / T.γ n)) * (T.k n S.a * Real.exp (-(Cw / T.γ n))) := by ring
        _ ≤ FinalAux.seedRadius (selN S Sel) n l * T.k n (m + 1) :=
          mul_le_mul hR hw (by positivity) ((Real.exp_pos _).le.trans hR)
    simp only [l] at heq
    rw [heq]
    have hind : (FinalAux.seedSet (selN S Sel) n l).indicator (VN T S n) =
        rescale (T.k n S.a) 0 ((seedA S Sel n l).indicator (T.V n)) := by
      rw [VN, Cells.indicator_rescale hk]; rfl
    have e := FinalUnits.hs_affine hk 0 ((seedA S Sel n l).indicator (T.V n)) (u / T.k n S.a)
      (FinalAux.seedRadius (selN S Sel) n l)
    rw [div_mul_cancel₀ u hk.ne', ← hind] at e
    have hle : ∀ x, ((seedA S Sel n l ∩ Ω' n).indicator (T.V n)) x ≤
        (seedA S Sel n l).indicator (T.V n) x := fun x =>
      Set.indicator_le_indicator_of_subset Set.inter_subset_left
        (fun y => (T.opt n).admissible.2.1 y) x
    have h0 : ∀ (A : Set Plane) x, 0 ≤ A.indicator (T.V n) x := fun A x =>
      Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedA S Sel n l ∩ Ω' n).indicator (T.V n) x *
          (seedA S Sel n l ∩ Ω' n).indicator (T.V n) y *
          (freeKernel u (x - y) - freeKernelAt u (FinalAux.seedRadius (selN S Sel) n l /
            T.k n S.a)) ^ 2)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedA S Sel n l).indicator (T.V n) x *
          (seedA S Sel n l).indicator (T.V n) y *
          (freeKernel u (x - y) - freeKernelAt u (FinalAux.seedRadius (selN S Sel) n l /
            T.k n S.a)) ^ 2) :=
          lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (mul_le_mul (hle x) (hle y) (h0 _ y) (h0 _ x))
              (sq_nonneg _))
      _ = FinalAux.hsInt ((FinalAux.seedSet (selN S Sel) n l).indicator (VN T S n))
            (u / T.k n S.a) (FinalAux.seedRadius (selN S Sel) n l) := e.symm
      _ ≤ ENNReal.ofReal δ := hn _ (div_pos hu hk)
  · -- residual
    intro ε hε
    have hPb : ∀ l, ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), (selN S Sel).P n l ^ Exps.r (T.γ n) ≤ C :=
      fun l => ⟨2, by
        filter_upwards [(tendsto_order.1 (Sel.sel.momentum l)).2 1 one_pos] with n hn
        have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega)
          (show S.a + (l : ℕ) ≤ j by have := l.2; omega)
        have hgu1 : groupUnits T S.a n l ^ Exps.r (T.γ n) ≤ 1 :=
          Real.rpow_le_one (div_pos hkl (hka n)).le
            ((div_le_one (hka n)).2 (stepK_antitone T n ha1 (by omega))) (Exps.r_pos (T.γ_pos n)).le
        change Sel.sel.P n l ^ Exps.r (T.γ n) ≤ 2
        linarith⟩
    have hres := FinalAux.seed_residual_gen (selN S Sel) T.γ_pos hPb (fun n x => VN_nonneg S n x)
      (measurableSet_ΩN S) (fun n => integrable_pow_N S n)
    have hδ : 0 < ε * Real.exp (-(2 * Cw)) := mul_pos hε (Real.exp_pos _)
    filter_upwards [(tendsto_order.1 hres).2 _ hδ, hsub, hret, hwm] with n hn hs hr hw
    have hγ := T.γ_pos n
    have hk := hka n
    have hsubset : Ω' n \ ⋃ i, (seedA S Sel n (sh i) ∩ Ω' n) ⊆ S.Ω n \ ⋃ l, seedA S Sel n l := by
      rintro y ⟨hy, hny⟩
      refine ⟨hs hy, fun hyU => ?_⟩
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hyU
      by_cases hlm : S.a + (l : ℕ) ≤ m
      · exact Set.disjoint_left.1 (hr l hlm) hl hy
      · refine hny (Set.mem_iUnion.2 ⟨⟨(l : ℕ) - (m + 1 - S.a), by have := l.2; omega⟩, ?_, hy⟩)
        have : sh ⟨(l : ℕ) - (m + 1 - S.a), by have := l.2; omega⟩ = l := by
          ext; simp only [sh, shIdx]; omega
        rw [this]; exact hl
    have hkr : T.k n S.a ^ Exps.r (T.γ n) ≤ Real.exp (2 * Cw) * T.k n (m + 1) ^ Exps.r (T.γ n) := by
      have h3 : T.k n S.a ≤ Real.exp (Cw / T.γ n) * T.k n (m + 1) := by
        have := mul_le_mul_of_nonneg_left hw (Real.exp_pos (Cw / T.γ n)).le
        rwa [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one] at this
      calc T.k n S.a ^ Exps.r (T.γ n) ≤ (Real.exp (Cw / T.γ n) * T.k n (m + 1)) ^ Exps.r (T.γ n) :=
            Real.rpow_le_rpow hk.le h3 (Exps.r_pos hγ).le
        _ = Real.exp (2 * Cw) * T.k n (m + 1) ^ Exps.r (T.γ n) := by
            rw [Real.mul_rpow (Real.exp_pos _).le (hkm n).le, ← Real.exp_mul, Exps.r]
            congr 2; field_simp
    have hp0 : 0 ≤ price (T.γ n) (VN T S n) (ΩN S n \ ⋃ l, FinalAux.seedSet (selN S Sel) n l) :=
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x => Real.rpow_nonneg (VN_nonneg S n x) _)
    calc price (T.γ n) (T.V n) (Ω' n \ ⋃ i, (seedA S Sel n (sh i) ∩ Ω' n))
        ≤ price (T.γ n) (T.V n) (S.Ω n \ ⋃ l, seedA S Sel n l) :=
          price_mono_set (fun x => (T.opt n).admissible.2.1 x) (integrable_V_pow n) hsubset
      _ = T.k n S.a ^ Exps.r (T.γ n) *
          price (T.γ n) (VN T S n) (ΩN S n \ ⋃ l, FinalAux.seedSet (selN S Sel) n l) :=
          price_resid S Sel n
      _ ≤ Real.exp (2 * Cw) * T.k n (m + 1) ^ Exps.r (T.γ n) * (ε * Real.exp (-(2 * Cw))) :=
          mul_le_mul hkr hn.le hp0 (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hkm n) _)).le
      _ = ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by
          rw [show Real.exp (2 * Cw) * T.k n (m + 1) ^ Exps.r (T.γ n) * (ε * Real.exp (-(2 * Cw))) =
            ε * T.k n (m + 1) ^ Exps.r (T.γ n) * (Real.exp (2 * Cw) * Real.exp (-(2 * Cw))) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · -- separation from the retained new sites
    intro l hl i ε hε
    filter_upwards [sep_shallow S Sel hm hmj F hnostrict ⟨Cw, hCw⟩ (sh i) l (hsh i)
      (fun h => by have := congrArg Fin.val h; have := hsh i; omega) hε] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (stepK_antitone T n (by omega) hmj)
      (norm_nonneg _))

/-- Protected sets of the cut miss the next exterior. -/
theorem stepKR_not_nextΩR {b : ℕ} (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b)
    {θ σ ν C₁ C₂ : ℝ} (n : ℕ) (H : (transDataR Sel hm n).Hyp θ σ ν C₁ C₂) (hν : 0 ≤ ν)
    (hT : ∀ i, 0 ≤ (transDataR Sel hm n).T i)
    (hprim : ∀ i, closedBall ((transDataR Sel hm n).x i) (Cut.physA (transDataR Sel hm n).T θ i) ⊆
      Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i)
    (i : Fin (S.npole + (m + 1 - S.a))) {x : Plane} (hi : x ∈ stepKR Sel hm n i) :
    x ∉ nextΩR Sel hm θ σ n := by
  intro hx
  have hK : T.k n (m + 1) • x ∈ (transDataR Sel hm n).K i := Set.smul_mem_smul_set hi
  have hball := H.K_sub i hK
  have hle : Cut.physA (transDataR Sel hm n).T θ i * Real.exp (-ν * (transDataR Sel hm n).T i) ≤
      Cut.physA (transDataR Sel hm n).T θ i := by
    have : Real.exp (-ν * (transDataR Sel hm n).T i) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hT i])
    exact mul_le_of_le_one_right (Cut.physA_pos _).le this
  have hcb : T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i)
      (Cut.physA (transDataR Sel hm n).T θ i) :=
    mem_closedBall.2 ((mem_ball.1 hball).le.trans hle)
  exact hx (Set.mem_iUnion.2 ⟨i, ball_subset_closedBall (hprim i hcb)⟩)

/-- Geometry of the next exterior at a valid index. -/
theorem geo_of_transGoodR {b : ℕ} (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (ham : S.a ≤ m)
    (hmj : m < j) {θ σ ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))}
    (hν : 0 ≤ ν) {n : ℕ} (hn : TransGoodR Sel hm θ σ ν C₁ C₂ G n) :
    nextΩR Sel hm θ σ n ⊆ S.Ω n ∧
      (∀ x ∈ nextΩR Sel hm θ σ n, ∀ i, Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) <
        stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖) ∧ ∀ i, T.k n m ≤ stepSR Sel hm n i := by
  obtain ⟨hH, hcov, -, hprim, -, hT, -⟩ := hn
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hkb := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
  refine ⟨nextΩ_subsetR Sel hm n hH hν hT hprim hcov, fun x hx i =>
    clearance_of_nextΩR Sel hm n hkp (stepS_posR Sel hm hmj ham n) hprim hx i, fun i => ?_⟩
  have h := hH.Tm_le i
  simp only [transDataR, Cut.unitsData] at h
  have hs := stepS_posR Sel hm hmj ham n i
  have := Real.exp_le_exp.2 h
  rw [Real.exp_log (div_pos hkb hkp), Real.exp_log (div_pos hs hkp)] at this
  exact (div_le_div_iff_of_pos_right hkp).1 this

end SeedsAtCut

end PosGap

theorem positive_gap_step {j : ℕ} (hj : 2 ≤ j) : PositiveGapStep j := by
  intro T S m ham hmj hnz hstrict hnostrict
  have ha1 := S.one_le_a
  have haj := S.a_le_j
  have hj1 : 1 ≤ j := by omega
  have hm : m ≤ j := hmj.le
  have hwin := window_of_no_zeroGap hj ha1 le_rfl (fun i h1 h2 => hnz i h1 h2)
  have hcount := hcount_of_free_counts S j haj le_rfl (free_counts hj S j haj le_rfl hwin)
  obtain ⟨Sel⟩ := PosGap.exists_groupSeeds_top hj S hnz
  have F := group_fieldsR hj S j m ham hm le_rfl (Or.inr ⟨rfl, hmj, hstrict⟩)
    (fun b h1 h2 => hnz b h1 h2) hcount Sel
  have hgap := PosGap.gap_of_strictGap (by omega) hmj hstrict
  have hY := PosGap.stage_admissible hj S hnz
  obtain ⟨θ, hθ1, hθ2, c, c₁, C₂, ε, h⟩ := transition_cutSeqHypR hj S Sel hm ham hmj le_rfl
    (retDeepFar_of_fieldsR F hmj) hwin hgap
    (smalladd_positive_band hj S Sel hm ham hmj F hwin hgap hnostrict hY)
  set σ₀ : ℝ := 1 / (64 * j * ((S.npole + (m + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2) with hσ₀
  set ν₀ : ℝ := 1 / (32 * j) with hν₀
  have hν0 : 0 ≤ ν₀ := by positivity
  obtain ⟨G, hP⟩ := exists_transGoodR Sel hm h
  set Ω' := stepΩR Sel hm θ σ₀ (TransGoodR Sel hm θ σ₀ ν₀ j C₂ G) with hΩ'
  obtain ⟨Pc, hPc, hPcX⟩ := step_cellsR hj S ham hm hmj le_rfl Sel F hwin h G hP
  obtain ⟨Cc, hext, hdisc, hdeep, hsmall, hsep, hslow, hpolein, hinner, hcnt⟩ :=
    step_componentsR hj S ham hm hmj le_rfl Sel F hwin h G hP Pc hPc
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have ha1' : (1 : ℝ) ≤ S.a := by exact_mod_cast ha1
  have haj' : (S.a : ℝ) ≤ j := by exact_mod_cast haj
  have hθ0 : 0 < θ := by
    have : (0 : ℝ) ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
    linarith
  have hθ4 : θ ≤ 1 / 4 := by
    have : 2 * (S.a : ℝ) / (16 * j) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hkm : ∀ n, 0 < T.k n (m + 1) := fun n => stepK_pos T hj1 n (by omega) hmj
  have hgeo := hP.mono fun n hn => PosGap.geo_of_transGoodR S Sel hm ham hmj hν0 hn
  have hsub : ∀ᶠ n in (𝔘 : Filter ℕ), Ω' n ⊆ S.Ω n := by
    filter_upwards [hP] with n hn
    rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hn]
    exact (PosGap.geo_of_transGoodR S Sel hm ham hmj hν0 hn).1
  have hret : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a), S.a + (l : ℕ) ≤ m →
      Disjoint (PosGap.seedA S Sel n l) (Ω' n) := by
    filter_upwards [hP] with n hn l hl
    rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hn]
    obtain ⟨hH, -, -, hprim, -, hT, -⟩ := hn
    refine Set.disjoint_left.2 fun x hx hxΩ => ?_
    have hlc : Sel.ret hm (⟨l, by omega⟩ : Fin (m + 1 - S.a)) = l := Fin.ext (by simp)
    have hK : x ∈ stepKR Sel hm n (Fin.natAdd S.npole (⟨l, by omega⟩ : Fin (m + 1 - S.a))) := by
      simp only [stepKR, Fin.append_right]
      rw [hlc]
      exact PosGap.seedA_newProt S Sel n l hx
    exact PosGap.stepKR_not_nextΩR S Sel hm n hH hν0 hT hprim _ hK hxΩ
  have hrem : ∀ l : Fin (j + 1 - S.a), m < S.a + l →
      IsO1 fun n => mass (T.V n) (PosGap.seedA S Sel n l \ Ω' n) / T.γ n := fun l hl =>
    (PosGap.removed_shallow S hj Sel hm ham hmj F hnz hgap hnostrict (σ := σ₀) hθ0
      (by linarith) (TransGoodR Sel hm θ σ₀ ν₀ j C₂ G) l hl).1
  obtain ⟨Sh, hShsep⟩ := PosGap.exists_shallowSeeds S Sel hm ham hmj F hwin hnostrict Ω'
    (measurableSet_stepΩR Sel hm θ σ₀ _) hsub hret hrem
  refine ⟨{
    a := m + 1
    one_le_a := by omega
    a_le_j := hmj
    flat := PosGap.flat_after hmj hnostrict
    prev_gap := Or.inr (by rw [Nat.add_sub_cancel]; exact hstrict)
    Ω := Ω'
    Ω_meas := measurableSet_stepΩR Sel hm θ σ₀ _
    Ω_compl_bdd := ?_
    npole := S.npole + (m + 1 - S.a)
    X := stepXR Sel hm
    s := stepSR Sel hm
    s_pos := stepS_posR Sel hm hmj ham
    npole_eq := by have := S.npole_eq; omega
    pole_le := PosGap.pole_le_R S Sel hm ham
    native := ?_
    deep := PosGap.deep_rate S Sel hm ham hmj hgap
    background := ?_
    screen := PosGapFields.screen hj S ham hm hmj Sel F hnz hgap hnostrict h G hP
    exterior_price := ?_
    retainF := retainF_nextR hj S Sel hm ham hmj (retRetainF_of_fieldsR F) hwin hsub
    cells := Pc
    extent := ?_
    components := Cc
    comp_small := hsmall
    clearance := ?_
    seed := Sh.seed
    seedSet := Sh.seedSet
    seed_meas := Sh.seed_meas
    seed_disjoint := Sh.seed_disjoint
    seed_in_Ω := Sh.seed_in_Ω
    seed_radius := Sh.seed_radius
    seed_mass := Sh.seed_mass
    seed_hs := Sh.seed_hs
    seed_residual := Sh.seed_residual
    seed_sep := Sh.seed_sep
    pole_alt := ?_ }, rfl⟩
  · intro n
    by_cases hn : TransGoodR Sel hm θ σ₀ ν₀ j C₂ G n
    · rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hn]
      exact nextΩ_compl_bddR Sel hm θ σ₀ n (hkm n)
    · rw [hΩ', stepΩ_of_badR Sel hm θ σ₀ hn, Set.compl_univ]
      exact Bornology.isBounded_empty
  · intro l
    have := S.npole_eq
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · obtain ⟨g, h1, h2, h3, h4⟩ := S.native l
      exact ⟨g, by simpa using h1, by omega, Or.inl h3, fun n => by simp [stepSR, h4]⟩
    · have hl := l.2
      exact ⟨m, by simp; omega, by omega, Or.inr ⟨by omega, hstrict⟩, fun n => by simp [stepSR]⟩
  · filter_upwards [PosGapFields.background hj S ham hm hmj Sel F hnz hgap hnostrict h G hP]
      with n hn
    exact ⟨hn.1, fun u hu _ => by rw [Nat.add_sub_cancel]; exact hn.2 u hu⟩
  · intro ε' hε'
    filter_upwards [exterior_price_nextR hj S Sel hm ham hmj (retDeepFar_of_fieldsR F hmj) hθ0
      hgap hgeo ε' hε', hP] with n hn hgn
    rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hgn]
    exact hn
  · refine ⟨θ, hθ0, hθ4, ?_, hPcX⟩
    filter_upwards [hP] with n hn
    rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hn]
    exact extent_of_nextΩR Sel hm n (hkm n) (stepS_posR Sel hm hmj ham n)
  · refine ⟨θ, hθ0, ?_⟩
    filter_upwards [hP] with n hn l x hx
    rw [hΩ', stepΩ_of_goodR Sel hm θ σ₀ hn] at hx
    exact ((PosGap.geo_of_transGoodR S Sel hm ham hmj hν0 hn).2.1 x hx l).le
  · intro l
    refine Fin.addCases (fun l => ?_) (fun c => ?_) l
    · left
      simp only [stepSR, Fin.append_left]
      refine tendsto_atTop_mono (fun n => ?_) (S.deep l)
      have hγ := T.γ_pos n
      have hs := S.s_pos n l
      have hka := stepK_pos T hj1 n ha1 haj
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hs hka)
        (div_le_div_of_nonneg_left hs.le (hkm n) (stepK_antitone T n ha1 (by omega)))) hγ.le
    · right
      intro i ε' hε'
      have hc := c.2
      refine (hShsep (Sel.ret hm c) (by simp; omega) i ε' hε').mono fun n hn => ?_
      simp only [stepXR, Fin.append_right]
      exact hn

end LTFixedRank
