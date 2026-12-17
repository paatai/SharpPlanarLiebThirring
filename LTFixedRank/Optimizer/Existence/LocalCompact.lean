import LTFixedRank.Optimizer.Existence.LocalCompact.Mollify
import LTFixedRank.Optimizer.Existence.LocalCompact.Uniform

/-!
# Local compactness: weak convergence and tightness give form convergence

* `tendsto_form_of_weak_tight`: let `Y n → 0` weakly against bounded compactly supported `g`,
  with `∫ |Y n|^p ≤ C` (`p = 1 + γ`) and uniformly small tails `∫_{B_R^c} |Y n|^p`. Then for
  every `δ > 0`, eventually `|∫ Y n f²| ≤ δ (∫ |∇f|² + ∫ f²)` for all test functions `f`.
* `tendsto_form_sub`: the same for `Y n = V n - W`, in the form used by the existence proof.

Proof (no Rellich theorem). The tail is controlled by the form bound for `|Y n| 1_{B_R^c}`. On
`B_R`, write `F = f² = F_ρ + (F - F_ρ)` with a mollifier `ρ` of radius `ε`:
`∫ W F_ρ = ∫ F h_n` with `h_n(y) = ∫ W(x) ρ(x - y) dx`, which tends to `0` pointwise by weak
convergence and is equi-Lipschitz, hence uniformly on the compact set where it can be nonzero;
for `F - F_ρ` split `|W| ≤ T + |W| 1_{|W| > T}`, use the `L¹` translation estimate for the
bounded part and the form bound at exponent `1 + γ/2` for the large part
(`∫ (|W| 1_{|W|>T})^{1+γ/2} ≤ T^{-γ/2} ∫ |W|^{1+γ}`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- A form bound with prescribed relative bound `ε` for all potentials of small `Lᵖ` norm:
`∫ V f² ≤ ε (∫ |∇f|² + ∫ f²)`. -/
theorem exists_small_form_bound {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ V : Plane → ℝ, Measurable V → (∀ x, 0 ≤ V x) →
      potentialNorm γ V ≤ ENNReal.ofReal τ → ∀ f ∈ testFunctions,
        ∫ x, V x * f x ^ 2 ≤ ε * (kin f + massSq f) := by
  obtain ⟨C, hC, hCf⟩ := exists_potTerm_le_eps hγ
  have hC0 : 0 < C := by linarith
  refine ⟨ε ^ (1 + γ) * (1 / C) ^ γ, by positivity, fun V hVm hV0 hP f hf => ?_⟩
  have hP' : potentialNorm γ V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
  have h := hCf V hVm hV0 hP' ε hε f hf
  have ha : (potentialNorm γ V).toReal ≤ ε ^ (1 + γ) * (1 / C) ^ γ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hP
  have hε1 : 0 < ε ^ (1 + γ) := by positivity
  have hb : ((potentialNorm γ V).toReal / ε ^ (1 + γ)) ^ (1 / γ) ≤ 1 / C := by
    calc ((potentialNorm γ V).toReal / ε ^ (1 + γ)) ^ (1 / γ)
        ≤ ((ε ^ (1 + γ) * (1 / C) ^ γ) / ε ^ (1 + γ)) ^ (1 / γ) := by
          gcongr
      _ = 1 / C := by
          rw [mul_div_cancel_left₀ _ hε1.ne', ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hγ.ne', Real.rpow_one]
  have hm := massSq_nonneg f
  have h2 : ε * C * ((potentialNorm γ V).toReal / ε ^ (1 + γ)) ^ (1 / γ) * massSq f ≤
      ε * massSq f := by
    calc ε * C * ((potentialNorm γ V).toReal / ε ^ (1 + γ)) ^ (1 / γ) * massSq f
        ≤ ε * C * (1 / C) * massSq f := by gcongr
      _ = ε * massSq f := by field_simp
  change ∫ x, V x * f x ^ 2 ≤ ε * kin f + _ at h
  linarith

/-- A mollifier of radius `ε`. -/
theorem exists_mollifier {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Plane → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      (∀ x, ρ x ≠ 0 → ‖x‖ < ε) ∧ ∃ K, LipschitzWith K ρ := by
  let φ : ContDiffBump (0 : Plane) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hcd : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  refine ⟨φ.normed volume, hcd.continuous, φ.hasCompactSupport_normed, φ.nonneg_normed,
    φ.integral_normed, fun x hx => ?_,
    hcd.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport_normed one_ne_zero⟩
  have : x ∈ Function.support (φ.normed volume) := hx
  rw [φ.support_normed_eq] at this
  simpa using this

/-- The large part `|W| 1_{|W| > T}`. -/
def bigPart (T : ℝ) (W : Plane → ℝ) (x : Plane) : ℝ := if T < |W x| then |W x| else 0

theorem bigPart_nonneg (T : ℝ) (W : Plane → ℝ) (x : Plane) : 0 ≤ bigPart T W x := by
  unfold bigPart; split_ifs <;> simp

theorem measurable_bigPart (T : ℝ) {W : Plane → ℝ} (hW : Measurable W) :
    Measurable (bigPart T W) :=
  Measurable.ite (measurableSet_lt measurable_const hW.abs) hW.abs measurable_const

theorem abs_le_add_bigPart {T : ℝ} (hT : 0 ≤ T) (W : Plane → ℝ) (x : Plane) :
    |W x| ≤ T + bigPart T W x := by
  unfold bigPart
  split_ifs with h
  · linarith
  · linarith [not_lt.1 h]

theorem bigPart_le_abs (T : ℝ) (W : Plane → ℝ) (x : Plane) : bigPart T W x ≤ |W x| := by
  unfold bigPart; split_ifs <;> simp

/-- `∫ (|W| 1_{|W|>T})^{1+γ/2} ≤ T^{-γ/2} ∫ |W|^{1+γ}`. -/
theorem potentialNorm_bigPart_le {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 0 < T) (W : Plane → ℝ) :
    potentialNorm (γ / 2) (bigPart T W) ≤
      ENNReal.ofReal (T ^ (-(γ / 2))) * potentialNorm γ (fun x => |W x|) := by
  rw [potentialNorm, potentialNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold bigPart
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := rpow_le_trunc (s := 1 + γ / 2) (p := 1 + γ) hT h.le (by linarith)
    convert this using 2; ring_nf
  · simp [Real.zero_rpow (by linarith : (1 : ℝ) + γ / 2 ≠ 0)]

/-- **Inner estimate.** For `W` integrable, `|W| ≤ T + Z` with `Z ≥ 0` satisfying the form bound
`∫ Z g² ≤ ε' (∫ |∇g|² + ∫ g²)`, and a mollifier of radius `ε`:
`|∫ W f²| ≤ |∫ f(y)² h(y) dy| + (T ε + 2 ε') (∫ |∇f|² + ∫ f²)`, `h(y) = ∫ W(x) ρ(x - y) dx`. -/
theorem abs_integral_mul_sq_le_mollify {ρ : Plane → ℝ} {ε : ℝ} (hε : 0 < ε) (hρc : Continuous ρ)
    (hρs : HasCompactSupport ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    (hρε : ∀ x, ρ x ≠ 0 → ‖x‖ < ε) {W : Plane → ℝ} (hWm : Measurable W) (hWi : Integrable W)
    {T : ℝ} (hT : 0 ≤ T) {Z : Plane → ℝ} (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hWZ : ∀ x, |W x| ≤ T + Z x) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hZf : ∀ g ∈ testFunctions, Integrable (fun x => Z x * g x ^ 2) ∧
      ∫ x, Z x * g x ^ 2 ≤ ε' * (kin g + massSq g))
    {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    |∫ x, W x * f x ^ 2| ≤ |∫ y, f y ^ 2 * ∫ x, W x * ρ (x - y)| +
      (T * ε + 2 * ε') * (kin f + massSq f) := by
  set F : Plane → ℝ := fun x => f x ^ 2 with hF_def
  have hF : F ∈ testFunctions := sq_mem_testFunctions hf
  have hK : 0 ≤ kin f + massSq f := add_nonneg (kin_nonneg f) (massSq_nonneg f)
  have hmc := continuous_mollify hρc hρs hF
  obtain ⟨Mm, hMm⟩ := hmc.bounded_above_of_compact_support (hasCompactSupport_mollify hρs hF)
  obtain ⟨MF, hMF⟩ := hF.1.continuous.bounded_above_of_compact_support hF.2
  have hWF : Integrable fun x => W x * F x :=
    hWi.mul_bdd hF.1.continuous.aestronglyMeasurable (Eventually.of_forall hMF)
  have hWM : Integrable fun x => W x * mollify ρ F x :=
    hWi.mul_bdd hmc.aestronglyMeasurable (Eventually.of_forall hMm)
  have hWD : Integrable fun x => W x * (F x - mollify ρ F x) := by
    refine (hWF.sub hWM).congr (Eventually.of_forall fun x => ?_)
    simp [mul_sub]
  have hsplit : ∫ x, W x * F x =
      (∫ y, F y * ∫ x, W x * ρ (x - y)) + ∫ x, W x * (F x - mollify ρ F x) := by
    rw [← integral_mul_mollify_eq hρc hρs hWm hWi hF, ← integral_add hWM hWD]
    congr 1; ext x; ring
  set D : Plane → ℝ≥0∞ := fun x => ∫⁻ h, ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|)
    with hD
  have hDm : Measurable D := by
    have hc := hf.1.continuous
    have : Measurable (Function.uncurry fun (x h : Plane) =>
        ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|)) :=
      (Continuous.measurable ((hρc.comp continuous_snd).mul
        (((hc.comp (continuous_fst.sub continuous_snd)).pow 2).sub
          ((hc.comp continuous_fst).pow 2)).abs)).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hB : ∀ h, ∫⁻ x, ENNReal.ofReal (Z x * f (x - h) ^ 2) ≤
      ENNReal.ofReal (ε' * (kin f + massSq f)) := by
    intro h
    have hg := transl_mem_testFunctions hf h
    obtain ⟨hi, hle⟩ := hZf _ hg
    rw [kin_transl, massSq_transl] at hle
    simp only [transl_apply] at hi hle
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hZ0 x) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hle
  have hrem : ∫⁻ x, ENNReal.ofReal |W x * (F x - mollify ρ F x)| ≤
      ENNReal.ofReal ((T * ε + 2 * ε') * (kin f + massSq f)) := by
    calc ∫⁻ x, ENNReal.ofReal |W x * (F x - mollify ρ F x)|
        ≤ ∫⁻ x, (ENNReal.ofReal T * D x + ENNReal.ofReal (Z x) * D x) := by
          refine lintegral_mono fun x => ?_
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← add_mul]
          gcongr
          · rw [← ENNReal.ofReal_add hT (hZ0 x)]; exact ENNReal.ofReal_le_ofReal (hWZ x)
          · rw [abs_sub_comm]; exact abs_mollify_sub_le hρc hρs hρ0 hρ1 hF x
      _ = ENNReal.ofReal T * (∫⁻ x, D x) + ∫⁻ x, ENNReal.ofReal (Z x) * D x := by
          have hTD : Measurable fun x => ENNReal.ofReal T * D x := measurable_const.mul hDm
          rw [lintegral_add_left hTD, lintegral_const_mul _ hDm]
      _ ≤ ENNReal.ofReal T * ENNReal.ofReal (ε * (kin f + massSq f)) +
            2 * ENNReal.ofReal (ε' * (kin f + massSq f)) := by
          gcongr
          · exact lintegral_abs_sub_mollify_le hρc hρs hρ0 hρ1 hρε hf
          · exact lintegral_mul_abs_sub_mollify_le hρc hρs hρ0 hρ1 hf hZm hZ0 hB
      _ = ENNReal.ofReal ((T * ε + 2 * ε') * (kin f + massSq f)) := by
          rw [← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hremR : |∫ x, W x * (F x - mollify ρ F x)| ≤ (T * ε + 2 * ε') * (kin f + massSq f) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      hWD.abs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hrem
  have e : ∫ x, W x * f x ^ 2 = ∫ x, W x * F x := rfl
  rw [e, hsplit]
  exact (abs_add_le _ _).trans (by gcongr)

theorem abs_indicator_le {S : Set Plane} (Y : Plane → ℝ) (x : Plane) :
    |S.indicator Y x| ≤ |Y x| := by
  simp only [Set.indicator]; split_ifs <;> simp

/-- **Local compactness.** Weak convergence `Y n ⇀ 0` (against bounded compactly supported
functions), a uniform bound `∫ |Y n|^{1+γ} ≤ C` and uniformly small tails give
`|∫ Y n f²| ≤ δ (∫ |∇f|² + ∫ f²)` eventually, uniformly in the test function `f`. -/
theorem tendsto_form_of_weak_tight {γ : ℝ} (hγ : 0 < γ) {ι : Type*} {l : Filter ι}
    {Y : ι → Plane → ℝ} (hYm : ∀ n, Measurable (Y n)) {C : ℝ}
    (hC : ∀ n, potentialNorm γ (fun x => |Y n x|) ≤ ENNReal.ofReal C)
    (hweak : ∀ g : Plane → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) → HasCompactSupport g →
      Tendsto (fun n => ∫ x, Y n x * g x) l (𝓝 0))
    (htight : ∀ τ > 0, ∃ R, ∀ᶠ n in l,
      ∫⁻ x in (Metric.ball (0 : Plane) R)ᶜ, ENNReal.ofReal (|Y n x| ^ (1 + γ)) ≤
        ENNReal.ofReal τ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ f ∈ testFunctions, |∫ x, Y n x * f x ^ 2| ≤ δ * (kin f + massSq f) := by
  set C' := max C 0 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ n, potentialNorm γ (fun x => |Y n x|) ≤ ENNReal.ofReal C' := fun n =>
    (hC n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hPfin : ∀ n, potentialNorm γ (fun x => |Y n x|) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC' n)
  obtain ⟨τ1, hτ1, hF1⟩ := exists_small_form_bound hγ (ε := δ / 4) (by positivity)
  obtain ⟨R, hR⟩ := htight τ1 hτ1
  obtain ⟨τ2, hτ2, hF2⟩ := exists_small_form_bound (half_pos hγ) (ε := δ / 8) (by positivity)
  set T : ℝ := (C' / τ2 + 1) ^ (2 / γ) with hT_def
  have hT : 0 < T := by positivity
  have hTpow : T ^ (-(γ / 2)) * C' ≤ τ2 := by
    have h1 : T ^ (γ / 2) = C' / τ2 + 1 := by
      rw [hT_def, ← Real.rpow_mul (by positivity),
        show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one]
    rw [Real.rpow_neg hT.le, h1, inv_mul_le_iff₀ (by positivity)]
    have h2 : (C' / τ2 + 1) * τ2 = C' + τ2 := by field_simp
    linarith
  set ε : ℝ := δ / (4 * T) with hε_def
  have hε : 0 < ε := by positivity
  have hTε : T * ε = δ / 4 := by rw [hε_def]; field_simp
  obtain ⟨ρ, hρc, hρs, hρ0, hρ1, hρε, K, hK⟩ := exists_mollifier hε
  set S : Set Plane := Metric.ball (0 : Plane) R with hS
  set W : ι → Plane → ℝ := fun n => S.indicator (Y n) with hW_def
  have hWm : ∀ n, Measurable (W n) := fun n => (hYm n).indicator measurableSet_ball
  have hWabs : ∀ n x, |W n x| ≤ |Y n x| := fun n x => abs_indicator_le (Y n) x
  have hWi : ∀ n, Integrable (W n) := fun n =>
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_of_potentialNorm hγ (hYm n) (hPfin n) measure_ball_lt_top.ne)
  set A : ℝ := (volume S).toReal + C' with hA_def
  have hWA : ∀ n, ∫ x, |W n x| ≤ A := by
    intro n
    have h1 : ENNReal.ofReal (∫ x, |W n x|) ≤ ENNReal.ofReal A := by
      rw [ofReal_integral_eq_lintegral_ofReal (hWi n).abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
      have e : ∫⁻ x, ENNReal.ofReal |W n x| = ∫⁻ x in S, ENNReal.ofReal |Y n x| := by
        rw [← lintegral_indicator measurableSet_ball]
        congr 1; ext x; simp only [hW_def, Set.indicator]; split_ifs <;> simp
      rw [e]
      refine (setLIntegral_abs_le hγ (Y n) S).trans ?_
      rw [hA_def, ENNReal.ofReal_add ENNReal.toReal_nonneg hC'0,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      gcongr
      exact hC' n
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  set hk : ι → Plane → ℝ := fun n y => ∫ x, W n x * ρ (x - y) with hk_def
  have hlip : ∀ n y y', |hk n y - hk n y'| ≤ (K * A) * dist y y' := fun n y y' =>
    abs_integral_mul_comp_sub_sub_le hρc hρs (hWi n) hK (hWA n) y y'
  have hlim : ∀ y, Tendsto (fun n => hk n y) l (𝓝 0) := by
    intro y
    obtain ⟨Mρ, hMρ⟩ := hρc.bounded_above_of_compact_support hρs
    have hg := hweak (S.indicator fun x => ρ (x - y))
      ((hρc.comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_ball)
      ⟨max Mρ 0, fun x => by
        simp only [Set.indicator]; split_ifs
        · exact (Real.norm_eq_abs _ ▸ hMρ _).trans (le_max_left _ _)
        · simp⟩
      (HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun x hx => by
        have : x ∉ S := fun h => hx (Metric.ball_subset_closedBall h)
        simp [this])
    refine hg.congr fun n => ?_
    simp only [hk_def, hW_def]
    congr 1; ext x; simp only [Set.indicator]; split_ifs <;> simp
  have hunif := eventually_forall_abs_le_of_lipschitz (isCompact_closedBall (0 : Plane) (R + ε))
    hlip (fun y _ => hlim y) (η := δ / 4) (by positivity)
  have hall : ∀ᶠ n in l, ∀ y, |hk n y| ≤ δ / 4 := by
    filter_upwards [hunif] with n hn y
    by_cases hy : y ∈ Metric.closedBall (0 : Plane) (R + ε)
    · exact hn y hy
    · have hy' : R + ε ≤ ‖y‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
      have hWR : ∀ x, W n x ≠ 0 → ‖x‖ < R := by
        intro x hx
        by_contra h
        have : x ∉ S := by simpa [hS] using h
        exact hx (by simp [hW_def, this])
      rw [hk_def]
      simp only
      rw [integral_mul_comp_sub_eq_zero hρε hWR hy']
      simp; positivity
  filter_upwards [hR, hall] with n hn1 hn2 f hf
  have hKf : 0 ≤ kin f + massSq f := add_nonneg (kin_nonneg f) (massSq_nonneg f)
  -- the tail
  set U : Plane → ℝ := Sᶜ.indicator fun x => |Y n x| with hU
  have hUm : Measurable U := (hYm n).abs.indicator measurableSet_ball.compl
  have hU0 : ∀ x, 0 ≤ U x := fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
  have hUP : potentialNorm γ U ≤ ENNReal.ofReal τ1 := by
    refine le_trans (le_of_eq ?_) hn1
    rw [potentialNorm, ← lintegral_indicator measurableSet_ball.compl]
    congr 1; ext x; simp only [hU, Set.indicator]
    split_ifs <;> simp [Real.zero_rpow (by linarith : (1 : ℝ) + γ ≠ 0)]
  have htail : |∫ x, Sᶜ.indicator (Y n) x * f x ^ 2| ≤ δ / 4 * (kin f + massSq f) := by
    refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_) (hF1 U hUm hU0 hUP f hf))
    congr 1; ext x; simp only [hU, Set.indicator]
    split_ifs <;> simp [abs_mul]
  -- the large part on `B_R`
  set Z := bigPart T (W n) with hZ
  have hZm : Measurable Z := measurable_bigPart T (hWm n)
  have hZP : potentialNorm (γ / 2) Z ≤ ENNReal.ofReal τ2 := by
    refine (potentialNorm_bigPart_le hγ hT (W n)).trans ?_
    calc ENNReal.ofReal (T ^ (-(γ / 2))) * potentialNorm γ (fun x => |W n x|)
        ≤ ENNReal.ofReal (T ^ (-(γ / 2))) * ENNReal.ofReal C' := by
          gcongr; exact (potentialNorm_abs_mono hγ (hWabs n)).trans (hC' n)
      _ = ENNReal.ofReal (T ^ (-(γ / 2)) * C') := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal τ2 := ENNReal.ofReal_le_ofReal hTpow
  have hZf : ∀ g ∈ testFunctions, Integrable (fun x => Z x * g x ^ 2) ∧
      ∫ x, Z x * g x ^ 2 ≤ δ / 8 * (kin g + massSq g) := fun g hg =>
    ⟨integrable_mul_sq hγ hZm (ne_top_of_le_ne_top (hPfin n) (potentialNorm_abs_mono hγ
      fun x => by
        rw [abs_of_nonneg (bigPart_nonneg _ _ _)]
        exact (bigPart_le_abs _ _ _).trans (hWabs n x))) hg,
     hF2 Z hZm (bigPart_nonneg T (W n)) hZP g hg⟩
  have hin := abs_integral_mul_sq_le_mollify hε hρc hρs hρ0 hρ1 hρε (hWm n) (hWi n) hT.le hZm
    (bigPart_nonneg T (W n)) (abs_le_add_bigPart hT.le (W n)) (by positivity) hZf hf
  have ha : |∫ y, f y ^ 2 * hk n y| ≤ δ / 4 * massSq f := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [massSq, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((integrable_sq hf).const_mul _) (Eventually.of_forall fun y => ?_)
    show |f y ^ 2 * hk n y| ≤ δ / 4 * f y ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hn2 y) (sq_nonneg _)
  have hYsplit : ∫ x, Y n x * f x ^ 2 =
      (∫ x, W n x * f x ^ 2) + ∫ x, Sᶜ.indicator (Y n) x * f x ^ 2 := by
    rw [← integral_add
      (integrable_mul_sq hγ (hWm n) (ne_top_of_le_ne_top (hPfin n)
        (potentialNorm_abs_mono hγ (hWabs n))) hf)
      (integrable_mul_sq hγ ((hYm n).indicator measurableSet_ball.compl)
        (ne_top_of_le_ne_top (hPfin n) (potentialNorm_abs_mono hγ fun x => abs_indicator_le _ x))
        hf)]
    congr 1; ext x
    rw [← add_mul, hW_def]
    simp only
    rw [show (Metric.ball (0 : Plane) R)ᶜ = Sᶜ from rfl, Set.indicator_self_add_compl_apply]
  rw [hYsplit]
  have hm := massSq_nonneg f
  have hk0 := kin_nonneg f
  calc |(∫ x, W n x * f x ^ 2) + ∫ x, Sᶜ.indicator (Y n) x * f x ^ 2|
      ≤ |∫ x, W n x * f x ^ 2| + |∫ x, Sᶜ.indicator (Y n) x * f x ^ 2| := abs_add_le _ _
    _ ≤ (δ / 4 * massSq f + (T * ε + 2 * (δ / 8)) * (kin f + massSq f)) +
          δ / 4 * (kin f + massSq f) := by
        gcongr
        exact hin.trans (by gcongr)
    _ ≤ δ * (kin f + massSq f) := by rw [hTε]; nlinarith

/-- The tails of a single potential are small: `∫_{B_R^c} V^{1+γ} → 0`. -/
theorem exists_tail_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) {τ : ℝ}
    (hτ : 0 < τ) : ∃ R : ℝ, ∫⁻ x in (Metric.ball (0 : Plane) R)ᶜ,
      ENNReal.ofReal (V x ^ (1 + γ)) ≤ ENNReal.ofReal τ := by
  set ν := volume.withDensity fun x => ENNReal.ofReal (V x ^ (1 + γ))
  set s : ℕ → Set Plane := fun n => (Metric.ball (0 : Plane) n)ᶜ
  have hs : ∀ n, ν (s n) = ∫⁻ x in s n, ENNReal.ofReal (V x ^ (1 + γ)) := fun n =>
    withDensity_apply _ measurableSet_ball.compl
  have hanti : Antitone s := fun m n hmn =>
    Set.compl_subset_compl.2 (Metric.ball_subset_ball (by exact_mod_cast hmn))
  have hfin : ∃ n, ν (s n) ≠ ⊤ := ⟨0, by
    rw [hs]
    exact ne_top_of_le_ne_top (potentialNorm_ne_top_of_isPot hγ hV)
      (setLIntegral_le_lintegral _ _)⟩
  have hempty : (⋂ n, s n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt,
      Set.mem_empty_iff_false, iff_false, not_forall, not_le, s]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => measurableSet_ball.compl.nullMeasurableSet) hanti hfin
  rw [hempty, measure_empty] at ht
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 ht (ENNReal.ofReal τ) (by simpa using hτ)
  exact ⟨N, (hs N).symm ▸ hN N le_rfl⟩

theorem potentialNorm_abs_eq {γ : ℝ} {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) :
    potentialNorm γ (fun x => |V x|) = potentialNorm γ V := by
  unfold potentialNorm
  congr 1; ext x; simp only [abs_of_nonneg (hV0 x)]

theorem abs_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    |a - b| ^ p ≤ a ^ p + b ^ p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := Real.rpow_le_rpow (by linarith) (by linarith : b - a ≤ b) hp
    linarith [Real.rpow_nonneg ha p]
  · rw [abs_of_nonneg (by linarith)]
    have := Real.rpow_le_rpow (by linarith) (by linarith : a - b ≤ a) hp
    linarith [Real.rpow_nonneg hb p]

theorem integrable_mul_of_bdd {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hP : potentialNorm γ (fun x => |V x|) ≠ ⊤) {g : Plane → ℝ} (hgm : Measurable g) {M : ℝ}
    (hgM : ∀ x, |g x| ≤ M) (hgs : HasCompactSupport g) :
    Integrable (fun x => V x * g x) := by
  have hon : IntegrableOn (fun x => V x * g x) (tsupport g) :=
    (integrableOn_of_potentialNorm hγ hVm hP hgs.measure_lt_top.ne).mul_bdd
      hgm.aestronglyMeasurable (Eventually.of_forall fun x => hgM x)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro x hx
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

/-- **Local compactness**, in the form used by the existence proof: if `V n ⇀ W` weakly in
`L^{1+γ}`, `∫ V n^{1+γ} ≤ 1` and the tails of `V n^{1+γ}` are uniformly small, then
`∫ (V n - W) f² → 0` uniformly on `{∫ |∇f|² + ∫ f² ≤ 1}`. -/
theorem tendsto_form_sub {γ : ℝ} (hγ : 0 < γ) {ι : Type*} {l : Filter ι}
    {V : ι → Plane → ℝ} {W : Plane → ℝ} (hV : ∀ n, IsPot γ (V n)) (hW : IsPot γ W)
    (hVn : ∀ n, potentialNorm γ (V n) ≤ 1)
    (hweak : ∀ g : Plane → ℝ, MemLp g (ENNReal.ofReal ((1 + γ) / γ)) →
      Tendsto (fun n => ∫ x, V n x * g x) l (𝓝 (∫ x, W x * g x)))
    (htight : ∀ ε > 0, ∃ R, ∀ᶠ n in l,
      ∫⁻ x in (Metric.ball (0 : Plane) R)ᶜ, ENNReal.ofReal (V n x ^ (1 + γ)) ≤ ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ f ∈ testFunctions,
      |∫ x, (V n x - W x) * f x ^ 2| ≤ ε * (kin f + massSq f) := by
  have hp : (0 : ℝ) ≤ 1 + γ := by linarith
  have hWfin := potentialNorm_ne_top_of_isPot hγ hW
  set PW := (potentialNorm γ W).toReal
  have hVfin : ∀ n, potentialNorm γ (V n) ≠ ⊤ := fun n => potentialNorm_ne_top_of_isPot hγ (hV n)
  refine tendsto_form_of_weak_tight hγ (Y := fun n x => V n x - W x)
    (fun n => (hV n).1.sub hW.1) (C := 1 + PW) (fun n => ?_) ?_ ?_ hε
  · calc potentialNorm γ (fun x => |V n x - W x|)
        ≤ ∫⁻ x, (ENNReal.ofReal (V n x ^ (1 + γ)) + ENNReal.ofReal (W x ^ (1 + γ))) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg ((hV n).2.1 x) _)
            (Real.rpow_nonneg (hW.2.1 x) _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_rpow_le ((hV n).2.1 x) (hW.2.1 x) hp)
      _ = potentialNorm γ (V n) + potentialNorm γ W :=
          lintegral_add_left (((hV n).1.pow_const _).ennreal_ofReal) _
      _ ≤ 1 + ENNReal.ofReal PW := by
          rw [ENNReal.ofReal_toReal hWfin]; gcongr; exact hVn n
      _ = ENNReal.ofReal (1 + PW) := by
          rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one]
  · intro g hgm ⟨M, hM⟩ hgs
    have hmem : MemLp g (ENNReal.ofReal ((1 + γ) / γ)) := by
      refine (memLp_top_of_bound hgm.aestronglyMeasurable M
        (Eventually.of_forall fun x => by simpa using hM x)).mono_exponent_of_measure_support_ne_top
        (s := tsupport g) (fun x hx => image_eq_zero_of_notMem_tsupport hx)
        hgs.measure_lt_top.ne le_top
    have hiV : ∀ n, Integrable (fun x => V n x * g x) := fun n =>
      integrable_mul_of_bdd hγ (hV n).1 (by rw [potentialNorm_abs_eq (hV n).2.1]; exact hVfin n)
        hgm hM hgs
    have hiW : Integrable (fun x => W x * g x) :=
      integrable_mul_of_bdd hγ hW.1 (by rw [potentialNorm_abs_eq hW.2.1]; exact hWfin) hgm hM hgs
    have h := (hweak g hmem).sub_const (∫ x, W x * g x)
    rw [sub_self] at h
    refine h.congr fun n => ?_
    rw [← integral_sub (hiV n) hiW]
    congr 1; ext x; ring
  · intro τ hτ
    obtain ⟨R1, hR1⟩ := htight (τ / 2) (half_pos hτ)
    obtain ⟨R2, hR2⟩ := exists_tail_le hγ hW (half_pos hτ)
    refine ⟨max R1 R2, ?_⟩
    filter_upwards [hR1] with n hn
    have hsub : ∀ R, R ≤ max R1 R2 →
        (Metric.ball (0 : Plane) (max R1 R2))ᶜ ⊆ (Metric.ball (0 : Plane) R)ᶜ := fun R hR =>
      Set.compl_subset_compl.2 (Metric.ball_subset_ball hR)
    calc ∫⁻ x in (Metric.ball (0 : Plane) (max R1 R2))ᶜ, ENNReal.ofReal (|V n x - W x| ^ (1 + γ))
        ≤ ∫⁻ x in (Metric.ball (0 : Plane) (max R1 R2))ᶜ,
            (ENNReal.ofReal (V n x ^ (1 + γ)) + ENNReal.ofReal (W x ^ (1 + γ))) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg ((hV n).2.1 x) _)
            (Real.rpow_nonneg (hW.2.1 x) _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_rpow_le ((hV n).2.1 x) (hW.2.1 x) hp)
      _ = (∫⁻ x in (Metric.ball (0 : Plane) (max R1 R2))ᶜ, ENNReal.ofReal (V n x ^ (1 + γ))) +
            ∫⁻ x in (Metric.ball (0 : Plane) (max R1 R2))ᶜ, ENNReal.ofReal (W x ^ (1 + γ)) :=
          lintegral_add_left (((hV n).1.pow_const _).ennreal_ofReal) _
      _ ≤ ENNReal.ofReal (τ / 2) + ENNReal.ofReal (τ / 2) := by
          gcongr
          · exact (lintegral_mono_set (hsub R1 (le_max_left _ _))).trans hn
          · exact (lintegral_mono_set (hsub R2 (le_max_right _ _))).trans hR2
      _ = ENNReal.ofReal τ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end LTFixedRank
