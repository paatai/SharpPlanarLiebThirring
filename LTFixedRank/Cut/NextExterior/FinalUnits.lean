import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Cut.NextExterior.Dilation

/-!
# The pre-final stage in final units

`PreFinal` lives in the normalized units `k_1 = 1`; `FinalStage` in the final units `k_a = 1`
(`a = m + 1`). This file transports the background, `(screenout)`, depth, price, `(retainF)` and
clearance fields by the dilation `x ↦ k_a x`: the exterior becomes `k_a Ω`, the poles `k_a X_l`,
the native momenta `s_l / k_a`, and the background `rescale k_a 0 (V 𝟙_{Ωᶜ})`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace FinalUnits

variable {j : ℕ} {T : OptSeq j} (P : PreFinal T)

/-- The exterior in final units. -/
def Ω' (n : ℕ) : Set Plane := {x | (T.k n P.a)⁻¹ • x ∈ P.Ω n}

/-- The potential in final units. -/
def V' (n : ℕ) : Plane → ℝ := rescale (T.k n P.a) 0 (T.V n)

theorem k_pos (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : 0 < T.k n i := by
  unfold OptSeq.k momentum OptSeq.V
  refine Real.sqrt_pos.2 (ENNReal.toReal_pos ?_ (kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi))
  exact (lt_of_lt_of_le (T.opt n).top_pos (kSq_antitone _ hij)).ne'

theorem ka_pos (n : ℕ) : 0 < T.k n P.a := k_pos n P.one_le_a P.a_le_j

theorem unscale_Ω' (n : ℕ) : Cells.unscaleSet (T.k n P.a) 0 (Ω' P n) = P.Ω n := by
  ext y
  simp only [Cells.unscaleSet, Ω', Set.mem_ofPred_eq, sub_zero, smul_smul,
    inv_mul_cancel₀ (ka_pos P n).ne', one_smul]

theorem indicator_compl (n : ℕ) :
    (Ω' P n)ᶜ.indicator (V' P n) = rescale (T.k n P.a) 0 ((P.Ω n)ᶜ.indicator (T.V n)) := by
  rw [V', Cells.indicator_rescale (ka_pos P n), Cells.unscaleSet_compl, unscale_Ω']

theorem measurableSet_Ω' (n : ℕ) : MeasurableSet (Ω' P n) :=
  (measurable_const_smul _) (P.Ω_meas n)

theorem isBounded_compl_Ω' (n : ℕ) : Bornology.IsBounded (Ω' P n)ᶜ := by
  have h : (Ω' P n)ᶜ = (fun x => T.k n P.a • x) '' (P.Ω n)ᶜ := by
    ext x
    simp only [Ω', Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      exact ⟨(T.k n P.a)⁻¹ • x, hx, by rw [smul_smul, mul_inv_cancel₀ (ka_pos P n).ne', one_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [smul_smul, inv_mul_cancel₀ (ka_pos P n).ne', one_smul]
  rw [h, Set.image_smul]
  exact (P.Ω_compl_bdd n).smul₀ _

/-- The background `V 𝟙_{Ωᶜ}` in the normalized units. -/
def W₀ (n : ℕ) : Plane → ℝ := (P.Ω n)ᶜ.indicator (T.V n)

theorem W₀_measurable (n : ℕ) : Measurable (W₀ P n) :=
  (T.opt n).admissible.1.indicator (P.Ω_meas n).compl

theorem W₀_nonneg (n : ℕ) (x : Plane) : 0 ≤ W₀ P n x :=
  Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x

theorem W₀_memLp (n : ℕ) : MemLp (W₀ P n) (ENNReal.ofReal (1 + T.γ n)) :=
  (T.opt n).admissible.2.2.1.indicator (P.Ω_meas n).compl.nullMeasurableSet

theorem W₀_integrable (n : ℕ) : Integrable (W₀ P n) := by
  have hfin : volume (P.Ω n)ᶜ ≠ ⊤ := (P.Ω_compl_bdd n).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (P.Ω n)ᶜ) := isFiniteMeasure_restrict.2 hfin
  have hi : IntegrableOn (T.V n) (P.Ω n)ᶜ :=
    ((T.opt n).admissible.2.2.1.restrict _).integrable (by simp; linarith [T.γ_pos n])
  exact (integrable_indicator_iff (P.Ω_meas n).compl).2 hi

theorem shallowWindow_pos {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

/-- No eigenvalue at the testing momenta `k_a u` of the shallow window. -/
theorem noEigenAt_window :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
      NoEigenAt (W₀ P n) (T.k n P.a * u) := by
  filter_upwards [P.background] with n hn u hu i hi heq
  have hka := ka_pos P n
  have hu0 : 0 < u := shallowWindow_pos (div_pos (k_pos n (by have := P.one_le_a; have := P.a_le_j; omega)
    le_rfl) hka) hu
  have hpos : 0 < ENNReal.ofReal ((T.k n P.a * u) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  rcases le_or_gt P.a i with hai | hai
  · have : kSq (W₀ P n) i = 0 := le_antisymm (hn.1 ▸ kSq_antitone _ hai) bot_le
    rw [this] at heq
    exact hpos.ne' heq.symm
  · have h2 := hn.2 u hu (by omega)
    have h3 : kSq (W₀ P n) (P.a - 1) ≤ kSq (W₀ P n) i := kSq_antitone _ (by omega)
    have h4 : ENNReal.ofReal (4 * (T.k n P.a * u) ^ 2) ≤ ENNReal.ofReal ((T.k n P.a * u) ^ 2) :=
      heq ▸ (h2.trans h3)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith [sq_pos_of_pos (mul_pos hka hu0)]

/-- The background in final units. -/
theorem background_final :
    ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((Ω' P n)ᶜ.indicator (V' P n)) P.a = 0 ∧
        ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
          1 ≤ P.a - 1 → ENNReal.ofReal (4 * u ^ 2) ≤ kSq ((Ω' P n)ᶜ.indicator (V' P n)) (P.a - 1) := by
  filter_upwards [P.background] with n hn
  have hka := ka_pos P n
  rw [indicator_compl, Cells.kSq_rescale hka]
  refine ⟨by rw [hn.1, mul_zero], fun u hu hm => ?_⟩
  rw [Cells.kSq_rescale hka]
  have h := hn.2 u hu (by omega)
  calc ENNReal.ofReal (4 * u ^ 2) = ENNReal.ofReal ((T.k n P.a)⁻¹ ^ 2) *
        ENNReal.ofReal (4 * (T.k n P.a * u) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ _ := by gcongr

/-- `(screenout)` in final units. -/
theorem screen_final : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
      ScreenOut (resolventKernel ((Ω' P n)ᶜ.indicator (V' P n)) u) u (Ω' P n)
        (fun l => T.k n P.a • P.X n l) (fun l => Real.log (P.s n l / T.k n P.a / u)) c C := by
  obtain ⟨c, C, hc, hs⟩ := P.screen
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hs, noEigenAt_window P] with n hn hgap u hu
  have hka := ka_pos P n
  have hu0 : 0 < u := shallowWindow_pos (div_pos (k_pos n (by have := P.one_le_a; have := P.a_le_j; omega)
    le_rfl) hka) hu
  have h := Dilation.screenOut_rescale hka (T.γ_pos n) (W₀_memLp P n) (W₀_integrable P n)
    (W₀_measurable P n) (W₀_nonneg P n) (mul_pos hka hu0) (hgap u hu) (hn u hu)
  rw [mul_div_cancel_left₀ u hka.ne'] at h
  unfold W₀ at h
  rw [indicator_compl]
  have hτ : (fun l => Real.log (P.s n l / T.k n P.a / u)) =
      fun l => Real.log (P.s n l / (T.k n P.a * u)) := by
    ext l; rw [div_div]
  rw [hτ]
  exact h

/-- Exterior price in final units. -/
theorem potInt_final (n : ℕ) :
    potInt (T.γ n) (V' P n) (Ω' P n) =
      T.k n P.a ^ (-Exps.r (T.γ n)) * potInt (T.γ n) (T.V n) (P.Ω n) := by
  have hka := ka_pos P n
  have hγ := T.γ_pos n
  have h1 := Cells.potInt_indicator' hγ Set.univ (measurableSet_Ω' P n) (V' P n)
  rw [Set.univ_inter] at h1
  rw [← h1, V', Cells.indicator_rescale hka, unscale_Ω',
    Cells.potInt_rescale hka 0 (V := (P.Ω n).indicator (T.V n))
      (fun x => Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) x),
    Cells.potInt_indicator' hγ Set.univ (P.Ω_meas n), Set.univ_inter]

theorem exterior_price_final : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    (L j (T.γ n)).toReal * potInt (T.γ n) (V' P n) (Ω' P n) ≤
      ∑ i ∈ Finset.Icc P.a j, (T.k n i / T.k n P.a) ^ Exps.r (T.γ n) + ε := by
  intro ε hε
  filter_upwards [P.exterior_price ε hε] with n hn
  have hka := ka_pos P n
  have hkr : 0 < T.k n P.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hka _
  rw [potInt_final, Real.rpow_neg hka.le]
  have hsum : ∑ i ∈ Finset.Icc P.a j, (T.k n i / T.k n P.a) ^ Exps.r (T.γ n) =
      (∑ i ∈ Finset.Icc P.a j, T.k n i ^ Exps.r (T.γ n)) / T.k n P.a ^ Exps.r (T.γ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_Icc.1 hi
    rw [Real.div_rpow (k_pos n (by have := P.one_le_a; omega) this.2).le hka.le]
  rw [hsum, show (L j (T.γ n)).toReal * ((T.k n P.a ^ Exps.r (T.γ n))⁻¹ *
      potInt (T.γ n) (T.V n) (P.Ω n)) = ((L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (P.Ω n)) /
      T.k n P.a ^ Exps.r (T.γ n) by field_simp, div_le_iff₀ hkr, add_mul,
    div_mul_cancel₀ _ hkr.ne']
  exact hn

theorem retainF_final : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M,
    (i : ℕ) + 1 < P.a → ∀ᵐ x ∂volume, x ∈ Ω' P n →
      |T.k n P.a ^ (-T.γ n) * elField (T.el n) i ((T.k n P.a)⁻¹ • x)| ≤
        C * ((T.el n).κ i / T.k n P.a) ^ T.γ n *
          ∑ l ∈ Finset.univ.filter (fun l => P.s n l / T.k n P.a ≤ (T.el n).κ i / T.k n P.a ∧
              ((T.el n).κ i / T.k n P.a) ^ Exps.r (T.γ n) ≤
                C * (P.s n l / T.k n P.a) ^ Exps.r (T.γ n)),
            Real.exp (-((T.el n).κ i / T.k n P.a) * ‖x - T.k n P.a • P.X n l‖ / 4) := by
  obtain ⟨C, hC⟩ := P.retainF
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn i hi
  have hka := ka_pos P n
  have hκ := (T.el n).κ_pos i
  have hγ := T.γ_pos n
  filter_upwards [(Dilation.qmp_inv_smul hka).ae (hn i hi)] with x hx hxΩ
  have h := hx hxΩ
  have hfilt : Finset.univ.filter (fun l => P.s n l / T.k n P.a ≤ (T.el n).κ i / T.k n P.a ∧
      ((T.el n).κ i / T.k n P.a) ^ Exps.r (T.γ n) ≤ C * (P.s n l / T.k n P.a) ^ Exps.r (T.γ n)) =
      Finset.univ.filter (fun l => P.s n l ≤ (T.el n).κ i ∧
        (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * P.s n l ^ Exps.r (T.γ n)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs := P.s_pos n l
    have hkr : 0 < T.k n P.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hka _
    rw [div_le_div_iff_of_pos_right hka, Real.div_rpow hκ.le hka.le, Real.div_rpow hs.le hka.le,
      ← mul_div_assoc, div_le_div_iff_of_pos_right hkr]
  have hexp : ∀ l, Real.exp (-((T.el n).κ i / T.k n P.a) * ‖x - T.k n P.a • P.X n l‖ / 4) =
      Real.exp (-((T.el n).κ i * ‖(T.k n P.a)⁻¹ • x - P.X n l‖ / 4)) := fun l => by
    congr 1
    rw [show (T.k n P.a)⁻¹ • x - P.X n l = (T.k n P.a)⁻¹ • (x - T.k n P.a • P.X n l) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hka.ne', one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hka)]
    field_simp
  rw [hfilt, Finset.sum_congr rfl fun l _ => hexp l, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hka _), Real.div_rpow hκ.le hka.le, Real.rpow_neg hka.le]
  have hkg : 0 < T.k n P.a ^ T.γ n := Real.rpow_pos_of_pos hka _
  calc (T.k n P.a ^ T.γ n)⁻¹ * |elField (T.el n) i ((T.k n P.a)⁻¹ • x)|
      ≤ (T.k n P.a ^ T.γ n)⁻¹ * (C * (T.el n).κ i ^ T.γ n *
          ∑ l ∈ Finset.univ.filter (fun l => P.s n l ≤ (T.el n).κ i ∧
            (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * P.s n l ^ Exps.r (T.γ n)),
            Real.exp (-((T.el n).κ i * ‖(T.k n P.a)⁻¹ • x - P.X n l‖ / 4))) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hkg.le)
    _ = _ := by field_simp

theorem clearance_final : ∃ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ x ∈ Ω' P n,
    Real.exp (θ * Real.log (P.s n l / T.k n P.a)) ≤
      P.s n l / T.k n P.a * ‖x - T.k n P.a • P.X n l‖ := by
  obtain ⟨θ, hθ, hc⟩ := P.clearance
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hc] with n hn l x hx
  have hka := ka_pos P n
  have h := hn l _ hx
  have e : P.s n l / T.k n P.a * ‖x - T.k n P.a • P.X n l‖ =
      P.s n l * ‖(T.k n P.a)⁻¹ • x - P.X n l‖ := by
    rw [show (T.k n P.a)⁻¹ • x - P.X n l = (T.k n P.a)⁻¹ • (x - T.k n P.a • P.X n l) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hka.ne', one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hka)]
    field_simp
  rw [e]; exact h

theorem gamma_log_h :
    Tendsto (fun n => T.γ n * Real.log (T.k n j / T.k n P.a)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h := P.flat.log one_ne_zero
  rw [Real.log_one] at h
  have := h.div_const 2
  rw [zero_div] at this
  refine this.congr fun n => ?_
  have : 0 < T.k n j / T.k n P.a :=
    div_pos (k_pos n (by have := P.one_le_a; have := P.a_le_j; omega) le_rfl) (ka_pos P n)
  rw [Real.log_rpow this, Exps.r]; ring

/-- Eventually the shallow window lies below `e^{c/γ}`. -/
theorem window_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
      Real.log u ≤ c / T.γ n := by
  have hsq : Tendsto (fun n => T.γ n ^ (1 / 2 : ℝ)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := T.γ_lim.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have hlin : Tendsto (fun n => T.γ n * Real.log 2 - T.γ n * Real.log (T.k n j / T.k n P.a) +
      T.γ n ^ (1 / 2 : ℝ)) (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using ((T.γ_lim.mul_const (Real.log 2)).sub (gamma_log_h P)).add hsq
  filter_upwards [(tendsto_order.1 hlin).2 c hc] with n hn u hu
  have hγn := T.γ_pos n
  have hh : 0 < T.k n j / T.k n P.a :=
    div_pos (k_pos n (by have := P.one_le_a; have := P.a_le_j; omega) le_rfl) (ka_pos P n)
  have hu0 := shallowWindow_pos hh hu
  have hroot : T.γ n * T.γ n ^ (-(1 / 2 : ℝ)) = T.γ n ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hγn.le (by norm_num)]; norm_num
  have h2 := hu.2
  have e : 2 * (T.k n j / T.k n P.a)⁻¹ * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) =
      Real.exp (Real.log 2 - Real.log (T.k n j / T.k n P.a) + T.γ n ^ (-(1 / 2 : ℝ))) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hh]
    field_simp
  rw [e] at h2
  have hl := Real.log_le_log hu0 h2
  rw [Real.log_exp] at hl
  rw [le_div_iff₀ hγn]
  have : (Real.log 2 - Real.log (T.k n j / T.k n P.a) + T.γ n ^ (-(1 / 2 : ℝ))) * T.γ n =
      T.γ n * Real.log 2 - T.γ n * Real.log (T.k n j / T.k n P.a) + T.γ n ^ (1 / 2 : ℝ) := by
    rw [← hroot]; ring
  nlinarith

theorem deep_final : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n P.a),
      c / T.γ n ≤ Real.log (P.s n l / T.k n P.a / u) := by
  obtain ⟨c, hc, hd⟩ := P.deep
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hd, window_le P (c := c / 2) (by positivity)] with n hn hw l u hu
  have hka := ka_pos P n
  have hh : 0 < T.k n j / T.k n P.a :=
    div_pos (k_pos n (by have := P.one_le_a; have := P.a_le_j; omega) le_rfl) hka
  have hu0 := shallowWindow_pos hh hu
  rw [Real.log_div (div_pos (P.s_pos n l) hka).ne' hu0.ne']
  have := hn l
  have := hw u hu
  have e : c / T.γ n = c / 2 / T.γ n + c / 2 / T.γ n := by ring
  linarith

theorem gap_final (hm : 1 ≤ P.a - 1) : ∃ θ < 1, ∀ᶠ n in (𝔘 : Filter ℕ),
    (T.k n (P.a - 1 + 1) / T.k n (P.a - 1)) ^ Exps.r (T.γ n) ≤ θ := by
  rcases P.prev_gap with h | ⟨θ, hθ, hev⟩
  · omega
  · exact ⟨θ, hθ, hev⟩

/-! ### Pole cells in final units -/

section PoleCellsRescale

variable {k : ℝ}

theorem lintegral_inv_smul₂ (hk : 0 < k) (F : Plane → Plane → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, F (k⁻¹ • x) (k⁻¹ • y) =
      ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (k ^ 2) * ∫⁻ a, ∫⁻ b, F a b := by
  simp_rw [Dilation.lintegral_inv_smul hk (F (k⁻¹ • _))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Dilation.lintegral_inv_smul hk (fun a => ∫⁻ b, F a b), mul_assoc]

theorem rescale_apply (k : ℝ) (f : Plane → ℝ) (x : Plane) :
    rescale k 0 f x = k⁻¹ ^ 2 * f (k⁻¹ • x) := by
  simp [rescale]

theorem rescale_rescale (hk : 0 < k) {s : ℝ} (hs : 0 < s) (X : Plane) (f : Plane → ℝ) :
    rescale (s / k) (k • X) (rescale k 0 f) = rescale s X f := by
  ext x
  simp only [rescale, zero_add, smul_add, smul_smul]
  rw [show k⁻¹ * k = 1 from inv_mul_cancel₀ hk.ne', one_smul,
    show k⁻¹ * (s / k)⁻¹ = s⁻¹ by field_simp]
  field_simp

theorem rescale_measurable (k : ℝ) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (rescale k 0 f) := by
  unfold rescale
  exact measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_nonneg (k : ℝ) {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Plane) :
    0 ≤ rescale k 0 f x := by
  unfold rescale; exact mul_nonneg (sq_nonneg _) (hf _)

theorem rescale_add (k : ℝ) (f g : Plane → ℝ) :
    rescale k 0 (f + g) = rescale k 0 f + rescale k 0 g := by
  ext x; simp only [rescale, Pi.add_apply]; ring

theorem rescale_sum (k : ℝ) {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ) :
    rescale k 0 (∑ i ∈ s, f i) = ∑ i ∈ s, rescale k 0 (f i) := by
  ext x; simp only [rescale, Finset.sum_apply, Finset.mul_sum]

theorem support_rescale (hk : 0 < k) (f : Plane → ℝ) (x : Plane) :
    rescale k 0 f x ≠ 0 ↔ f (k⁻¹ • x) ≠ 0 := by
  rw [rescale_apply]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (by positivity) h

theorem disjoint_support_rescale (hk : 0 < k) {f g : Plane → ℝ}
    (h : Disjoint (Function.support f) (Function.support g)) :
    Disjoint (Function.support (rescale k 0 f)) (Function.support (rescale k 0 g)) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hf hg
  exact h ((support_rescale hk f x).1 hf) ((support_rescale hk g x).1 hg)

theorem lintegral_ofReal_rescale (hk : 0 < k) (f : Plane → ℝ) :
    ∫⁻ x, ENNReal.ofReal (rescale k 0 f x) = ∫⁻ x, ENNReal.ofReal (f x) := by
  have e : ∀ x, ENNReal.ofReal (rescale k 0 f x) =
      ENNReal.ofReal (k⁻¹ ^ 2) * (fun y => ENNReal.ofReal (f y)) (k⁻¹ • x) := fun x => by
    rw [rescale_apply, ENNReal.ofReal_mul (by positivity)]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Dilation.lintegral_inv_smul hk (fun y => ENNReal.ofReal (f y)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show k⁻¹ ^ 2 * k ^ 2 = 1 by field_simp,
    ENNReal.ofReal_one, one_mul]

theorem norm_sub_smul (hk : 0 < k) (x X : Plane) :
    ‖x - k • X‖ = k * ‖k⁻¹ • x - X‖ := by
  rw [show k⁻¹ • x - X = k⁻¹ • (x - k • X) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hk), ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

/-- Pole cells transported to new units by the dilation `x ↦ k x`. -/
def poleCellsRescale {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {W : ℕ → Plane → ℝ} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ} (hs : ∀ n l, 0 < s n l)
    {kk : ℕ → ℝ} (hk : ∀ n, 0 < kk n) (PC : PoleCells γ W npole X s) (W' : ℕ → Plane → ℝ)
    (hW' : ∀ n, W' n = rescale (kk n) 0 (W n)) :
    PoleCells γ W' npole (fun n l => kk n • X n l) (fun n l => s n l / kk n) where
  seed n l := rescale (kk n) 0 (PC.seed n l)
  add n l := rescale (kk n) 0 (PC.add n l)
  ρ := PC.ρ
  ρ_pos := PC.ρ_pos
  seed_measurable n l := rescale_measurable _ (PC.seed_measurable n l)
  add_measurable n l := rescale_measurable _ (PC.add_measurable n l)
  seed_nonneg n l := rescale_nonneg _ (PC.seed_nonneg n l)
  add_nonneg n l := rescale_nonneg _ (PC.add_nonneg n l)
  seed_memLp n l := Cells.memLp_rescale (hγ n) (hk n) 0 (PC.seed_measurable n l)
    (PC.seed_nonneg n l) (PC.seed_memLp n l)
  add_memLp n l := Cells.memLp_rescale (hγ n) (hk n) 0 (PC.add_measurable n l)
    (PC.add_nonneg n l) (PC.add_memLp n l)
  seed_integrable n l := Dilation.integrable_rescale (hk n) (PC.seed_integrable n l)
  add_integrable n l := Dilation.integrable_rescale (hk n) (PC.add_integrable n l)
  sum n := by
    rw [hW' n, PC.sum n, rescale_sum]
    exact Finset.sum_congr rfl fun l _ => rescale_add _ _ _
  seed_add_disjoint n l := disjoint_support_rescale (hk n) (PC.seed_add_disjoint n l)
  disjoint n l l' h := by
    have := disjoint_support_rescale (hk n) (PC.disjoint n h)
    rwa [rescale_add, rescale_add] at this
  seed_mass := by
    obtain ⟨c, C, hc, h⟩ := PC.seed_mass
    exact ⟨c, C, hc, h.mono fun n hn l => by rw [lintegral_ofReal_rescale (hk n)]; exact hn l⟩
  seed_price := by
    obtain ⟨C, h⟩ := PC.seed_price
    exact ⟨C, h.mono fun n hn l => by
      rw [rescale_rescale (hk n) (hs n l)]; exact hn l⟩
  seed_support := by
    obtain ⟨C, h⟩ := PC.seed_support
    refine ⟨C, h.mono fun n hn l x hx => ?_⟩
    have h1 := hn l _ ((support_rescale (hk n) _ x).1 hx)
    rwa [norm_sub_smul (hk n), ← mul_assoc, div_mul_cancel₀ _ (hk n).ne']
  seed_pair ε hε := by
    filter_upwards [PC.seed_pair ε hε] with n hn l
    have hkn := hk n
    have e : ∀ x y, ENNReal.ofReal (rescale (kk n) 0 (PC.seed n l) x *
        rescale (kk n) 0 (PC.seed n l) y * Real.log (s n l / kk n * ‖x - y‖ / PC.ρ n l) ^ 2) =
        ENNReal.ofReal ((kk n)⁻¹ ^ 2 * (kk n)⁻¹ ^ 2) *
          (fun a b => ENNReal.ofReal (PC.seed n l a * PC.seed n l b *
            Real.log (s n l * ‖a - b‖ / PC.ρ n l) ^ 2)) ((kk n)⁻¹ • x) ((kk n)⁻¹ • y) := by
      intro x y
      rw [← ENNReal.ofReal_mul (by positivity), rescale_apply, rescale_apply]
      congr 1
      rw [show ‖x - y‖ = kk n * ‖(kk n)⁻¹ • x - (kk n)⁻¹ • y‖ by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hkn), ← mul_assoc,
          mul_inv_cancel₀ hkn.ne', one_mul]]
      rw [show s n l / kk n * (kk n * ‖(kk n)⁻¹ • x - (kk n)⁻¹ • y‖) =
        s n l * ‖(kk n)⁻¹ • x - (kk n)⁻¹ • y‖ by field_simp]
      ring
    have e2 : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale (kk n) 0 (PC.seed n l) x *
        rescale (kk n) 0 (PC.seed n l) y * Real.log (s n l / kk n * ‖x - y‖ / PC.ρ n l) ^ 2)) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (PC.seed n l x * PC.seed n l y *
          Real.log (s n l * ‖x - y‖ / PC.ρ n l) ^ 2) := by
      simp_rw [e]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_inv_smul₂ hkn (fun a b => ENNReal.ofReal (PC.seed n l a * PC.seed n l b *
        Real.log (s n l * ‖a - b‖ / PC.ρ n l) ^ 2)), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        show (kk n)⁻¹ ^ 2 * (kk n)⁻¹ ^ 2 * (kk n ^ 2 * kk n ^ 2) = 1 by field_simp,
        ENNReal.ofReal_one, one_mul]
    exact e2 ▸ hn l
  ρ_log := PC.ρ_log
  add_lp ε hε := by
    filter_upwards [PC.add_lp ε hε] with n hn l
    rw [rescale_rescale (hk n) (hs n l)]; exact hn l
  add_log ε hε := by
    filter_upwards [PC.add_log ε hε] with n hn l
    have hkn := hk n
    have e : ∀ x, ENNReal.ofReal (rescale (kk n) 0 (PC.add n l) x *
        (1 + γ n * Real.log (2 + s n l / kk n * ‖x - kk n • X n l‖)) ^ 2) =
        ENNReal.ofReal ((kk n)⁻¹ ^ 2) * (fun y => ENNReal.ofReal (PC.add n l y *
          (1 + γ n * Real.log (2 + s n l * ‖y - X n l‖)) ^ 2)) ((kk n)⁻¹ • x) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity), rescale_apply, norm_sub_smul hkn, ← mul_assoc,
        div_mul_cancel₀ _ hkn.ne']
      ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Dilation.lintegral_inv_smul hkn (fun y => ENNReal.ofReal (PC.add n l y *
        (1 + γ n * Real.log (2 + s n l * ‖y - X n l‖)) ^ 2)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), show (kk n)⁻¹ ^ 2 * kk n ^ 2 = 1 by field_simp,
      ENNReal.ofReal_one, one_mul]
    exact hn l

theorem unscale_closedBall_smul (hk : 0 < k) (c : Plane) (A : ℝ) :
    Cells.unscaleSet k 0 (closedBall (k • c) (k * A)) = closedBall c A := by
  ext y
  simp only [Cells.unscaleSet, Set.mem_ofPred_eq, sub_zero, mem_closedBall, dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem unscale_compl_Ω {Ω : Set Plane} (hk : 0 < k) :
    Cells.unscaleSet k 0 {x | k⁻¹ • x ∈ Ω} = Ω := by
  ext y
  simp only [Cells.unscaleSet, Set.mem_ofPred_eq, sub_zero, smul_smul, inv_mul_cancel₀ hk.ne',
    one_smul]

/-- Compact components transported to new units. -/
def cutComponentsRescale {γ : ℕ → ℝ} {W₀ : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ} {cell : ℕ → Fin npole → Plane → ℝ}
    {kk : ℕ → ℝ} (hk : ∀ n, 0 < kk n) (CC : CutComponents γ W₀ Ω npole X s cell)
    (W₀' : ℕ → Plane → ℝ) (hW₀' : ∀ n, W₀' n = rescale (kk n) 0 (W₀ n)) :
    CutComponents γ W₀' (fun n => {x | (kk n)⁻¹ • x ∈ Ω n}) npole
      (fun n l => kk n • X n l) (fun n l => s n l / kk n)
      (fun n l => rescale (kk n) 0 (cell n l)) where
  nc := CC.nc
  centre n c := kk n • CC.centre n c
  A n c := kk n * CC.A n c
  A_pos n c := mul_pos (hk n) (CC.A_pos n c)
  sC n c := CC.sC n c / kk n
  sC_pos n c := div_pos (CC.sC_pos n c) (hk n)
  comp := CC.comp
  sC_le n l := div_le_div_of_nonneg_right (CC.sC_le n l) (hk n).le
  sC_eq n c := by
    obtain ⟨l, hl, hs⟩ := CC.sC_eq n c
    exact ⟨l, hl, by rw [hs]⟩
  pole_in n l := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hk n)]
    exact mul_le_mul_of_nonneg_left (CC.pole_in n l) (hk n).le
  cut_sub n x hx := by
    have hx' : (kk n)⁻¹ • x ∈ (Ω n)ᶜ := hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (CC.cut_sub n hx')
    refine Set.mem_iUnion.2 ⟨c, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hc ⊢
    rw [norm_sub_smul (hk n)]
    exact mul_le_mul_of_nonneg_left hc (hk n).le
  disc_sub := by
    filter_upwards [CC.disc_sub] with n hn c x hx
    have hx' : (kk n)⁻¹ • x ∈ closedBall (CC.centre n c) (CC.A n c) := by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      rw [norm_sub_smul (hk n)] at hx
      exact le_of_mul_le_mul_left hx (hk n)
    exact hn c hx'
  sep c c' h := by
    refine (CC.sep c c' h).congr fun n => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hk n),
      ← mul_max_of_nonneg _ _ (hk n).le, mul_div_mul_left _ _ (hk n).ne']
  sA_large c := (CC.sA_large c).congr fun n => by have := hk n; field_simp
  wf c := by
    refine (CC.wf c).congr fun n => ?_
    congr 2
    rw [hW₀' n, Cells.indicator_rescale (hk n), unscale_closedBall_smul (hk n),
      show (kk n * CC.A n c)⁻¹ = (CC.A n c)⁻¹ / kk n by field_simp,
      rescale_rescale (hk n) (inv_pos.2 (CC.A_pos n c))]
  cell_in n l x hx := by
    have h := CC.cell_in n l _ ((support_rescale (hk n) _ x).1 hx)
    rw [norm_sub_smul (hk n)]
    exact mul_le_mul_of_nonneg_left h (hk n).le
  count c := by
    filter_upwards [CC.count c] with n hn
    have hkn := hk n
    rw [hW₀' n, Cells.indicator_rescale hkn, unscale_closedBall_smul hkn, Cells.kSq_rescale hkn,
      Cells.kSq_rescale hkn, hn.2, mul_zero]
    refine ⟨?_, rfl⟩
    calc ENNReal.ofReal ((CC.sC n c / kk n) ^ 2 / 4) =
        ENNReal.ofReal ((kk n)⁻¹ ^ 2) * ENNReal.ofReal (CC.sC n c ^ 2 / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := by gcongr; exact hn.1

/-! ### Native coordinates of a pole and the stability test -/

theorem lintegral_affine' (hk : 0 < k) (x₀ : Plane) (g : Plane → ℝ≥0∞) :
    ∫⁻ x, g (x₀ + k⁻¹ • x) = ENNReal.ofReal (k ^ 2) * ∫⁻ y, g y := by
  rw [Dilation.lintegral_inv_smul hk (fun z => g (x₀ + z)), lintegral_add_left_eq_self g x₀]

theorem lintegral_affine₂' (hk : 0 < k) (x₀ : Plane) (F : Plane → Plane → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, F (x₀ + k⁻¹ • x) (x₀ + k⁻¹ • y) =
      ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (k ^ 2) * ∫⁻ a, ∫⁻ b, F a b := by
  simp_rw [lintegral_affine' hk x₀ (F (x₀ + k⁻¹ • _))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine' hk x₀ (fun a => ∫⁻ b, F a b), mul_assoc]

theorem rescale_apply' (k : ℝ) (x₀ : Plane) (f : Plane → ℝ) (x : Plane) :
    rescale k x₀ f x = k⁻¹ ^ 2 * f (x₀ + k⁻¹ • x) := rfl

theorem lintegral_ofReal_rescale' (hk : 0 < k) (x₀ : Plane) {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x)
    (w : Plane → ℝ) :
    ∫⁻ x, ENNReal.ofReal (rescale k x₀ f x * w (x₀ + k⁻¹ • x)) =
      ∫⁻ y, ENNReal.ofReal (f y * w y) := by
  have e : ∀ x, ENNReal.ofReal (rescale k x₀ f x * w (x₀ + k⁻¹ • x)) =
      ENNReal.ofReal (k⁻¹ ^ 2) * (fun y => ENNReal.ofReal (f y * w y)) (x₀ + k⁻¹ • x) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), rescale_apply']; ring_nf
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine' hk x₀ (fun y => ENNReal.ofReal (f y * w y)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show k⁻¹ ^ 2 * k ^ 2 = 1 by field_simp,
    ENNReal.ofReal_one, one_mul]

theorem rescale_measurable' (k : ℝ) (x₀ : Plane) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (rescale k x₀ f) := by
  unfold rescale
  exact measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_nonneg' (k : ℝ) (x₀ : Plane) {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Plane) :
    0 ≤ rescale k x₀ f x := by
  unfold rescale; exact mul_nonneg (sq_nonneg _) (hf _)

theorem norm_affine (hk : 0 < k) (x₀ x : Plane) : k * ‖x₀ + k⁻¹ • x - x₀‖ = ‖x‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), ← mul_assoc,
    mul_inv_cancel₀ hk.ne', one_mul]

/-- The native Hilbert–Schmidt rank-one bound of a pole cell, from the stability test (applied
to data modified on a `𝔘`-null set, where the eventual bounds of the pole cells may fail). -/
theorem poleCells_hs {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {W : ℕ → Plane → ℝ} {npole : ℕ} {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
    (hs : ∀ n l, 0 < s n l) (PC : PoleCells γ W npole X s) (l : Fin npole) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale (s n l) (X n l) (PC.seed n l + PC.add n l) x *
        rescale (s n l) (X n l) (PC.seed n l + PC.add n l) y *
        (freeKernel u (x - y) - freeKernelAt u (PC.ρ n l)) ^ 2) ≤ ENNReal.ofReal ε := by
  classical
  set W₀ : ℕ → Plane → ℝ := fun n => rescale (s n l) (X n l) (PC.seed n l)
  set Z : ℕ → Plane → ℝ := fun n => rescale (s n l) (X n l) (PC.add n l)
  set w : ℕ → Plane → ℝ := fun n x => (1 + γ n * Real.log (2 + ‖x‖)) ^ 2
  have hW₀m : ∀ n, Measurable (W₀ n) := fun n => rescale_measurable' _ _ (PC.seed_measurable n l)
  have hZm : ∀ n, Measurable (Z n) := fun n => rescale_measurable' _ _ (PC.add_measurable n l)
  have hW₀0 : ∀ n x, 0 ≤ W₀ n x := fun n => rescale_nonneg' _ _ (PC.seed_nonneg n l)
  have hZ0 : ∀ n x, 0 ≤ Z n x := fun n => rescale_nonneg' _ _ (PC.add_nonneg n l)
  have hlog : ∀ n, ∫⁻ x, ENNReal.ofReal (Z n x * w n x) = ∫⁻ y, ENNReal.ofReal (PC.add n l y *
      (1 + γ n * Real.log (2 + s n l * ‖y - X n l‖)) ^ 2) := fun n => by
    have := lintegral_ofReal_rescale' (hs n l) (X n l) (PC.add_nonneg n l)
      (fun y => (1 + γ n * Real.log (2 + s n l * ‖y - X n l‖)) ^ 2)
    rw [← this]
    refine lintegral_congr fun x => ?_
    simp only [Z, w, norm_affine (hs n l)]
  have hlintW : ∀ n, ∫⁻ x, ENNReal.ofReal (W₀ n x) = ∫⁻ y, ENNReal.ofReal (PC.seed n l y) := by
    intro n
    have := lintegral_ofReal_rescale' (hs n l) (X n l) (PC.seed_nonneg n l) (fun _ => (1 : ℝ))
    simpa only [mul_one] using this
  obtain ⟨cm, Cm, hcm, hm⟩ := PC.seed_mass
  obtain ⟨Cs, hsp⟩ := PC.seed_support
  -- the good indices
  set good : ℕ → Prop := fun n =>
    (ENNReal.ofReal (cm * γ n) ≤ ∫⁻ y, ENNReal.ofReal (PC.seed n l y) ∧
      ∫⁻ y, ENNReal.ofReal (PC.seed n l y) ≤ ENNReal.ofReal (Cm * γ n)) ∧
    (∀ x, PC.seed n l x ≠ 0 → γ n * Real.log (2 + s n l * ‖x - X n l‖) ≤ Cs) ∧
    Integrable (fun x => Z n x * w n x) ∧ γ n ≤ 1
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), good n := by
    filter_upwards [hm, hsp, PC.add_log 1 one_pos, (tendsto_order.1 hγ0).2 1 one_pos]
      with n h1 h2 h3 h4
    refine ⟨h1 l, h2 l, ?_, h4.le⟩
    have hwm : Measurable (w n) := by simp only [w]; fun_prop
    refine (lintegral_ofReal_ne_top_iff_integrable (f := fun x => Z n x * w n x)
      ((hZm n).mul hwm).aestronglyMeasurable
      (Eventually.of_forall fun x => mul_nonneg (hZ0 n x) (sq_nonneg _))).1 ?_
    rw [hlog n]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h3 l)
  have hcC : cm ≤ Cm := by
    obtain ⟨n, hn⟩ := hgood.exists
    have h3 := hn.1.1.trans hn.1.2
    have hγn := hγ n
    rw [ENNReal.ofReal_le_ofReal_iff'] at h3
    rcases h3 with h3 | h3
    · exact le_of_mul_le_mul_right h3 hγn
    · nlinarith
  -- the modified data
  set W₀ref : Plane → ℝ := (ball (0 : Plane) 1).indicator fun _ => cm / Real.pi
  set γ' : ℕ → ℝ := fun n => if good n then γ n else 1
  set W₀' : ℕ → Plane → ℝ := fun n => if good n then W₀ n else W₀ref
  set Z' : ℕ → Plane → ℝ := fun n => if good n then Z n else 0
  have hγ' : ∀ n, 0 < γ' n := fun n => by
    by_cases h : good n
    · simp only [γ', if_pos h]; exact hγ n
    · simp only [γ', if_neg h]; exact one_pos
  have hγ'eq : ∀ᶠ n in (𝔘 : Filter ℕ), γ' n = γ n :=
    hgood.mono fun n hn => by simp only [γ', if_pos hn]
  have hW'eq : ∀ᶠ n in (𝔘 : Filter ℕ), W₀' n = W₀ n :=
    hgood.mono fun n hn => by simp only [W₀', if_pos hn]
  have hZ'eq : ∀ᶠ n in (𝔘 : Filter ℕ), Z' n = Z n :=
    hgood.mono fun n hn => by simp only [Z', if_pos hn]
  have hγ0' : Tendsto γ' (𝔘 : Filter ℕ) (𝓝 0) :=
    hγ0.congr' (hγ'eq.mono fun n hn => hn.symm)
  have href_mass : mass W₀ref Set.univ = cm := by
    rw [mass, Measure.restrict_univ, integral_indicator measurableSet_ball, integral_const,
      smul_eq_mul, measureReal_restrict_apply_univ, volume_real_ball_plane]
    field_simp
  have href_adm : Admissible 1 W₀ref := by
    refine ⟨measurable_const.indicator measurableSet_ball,
      fun x => Set.indicator_nonneg (fun _ _ => div_nonneg hcm.le Real.pi_pos.le) x,
      memLp_indicator_const _ (measurableSet_ball (x := (0 : Plane)) (ε := 1)).nullMeasurableSet _
        (Or.inr measure_ball_lt_top.ne), fun h0 => ?_⟩
    have : mass W₀ref Set.univ = 0 := by
      rw [mass, Measure.restrict_univ, integral_congr_ae h0]; simp
    rw [href_mass] at this
    exact hcm.ne' this
  have hW₀adm : ∀ n, Admissible (γ' n) (W₀' n) := by
    intro n
    by_cases h : good n
    · simp only [γ', W₀', if_pos h]
      refine ⟨hW₀m n, hW₀0 n, Cells.memLp_rescale (hγ n) (hs n l) _ (PC.seed_measurable n l)
        (PC.seed_nonneg n l) (PC.seed_memLp n l), fun h0 => ?_⟩
      have hz : ∫⁻ x, ENNReal.ofReal (W₀ n x) = 0 := by
        rw [lintegral_congr_ae (h0.mono fun x hx => by rw [hx])]; simp
      rw [hlintW] at hz
      have := h.1.1
      rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      nlinarith [hγ n]
    · simp only [γ', W₀', if_neg h]; exact href_adm
  have hmass' : ∃ c C : ℝ, 0 < c ∧ ∀ n, c * γ' n ≤ mass (W₀' n) Set.univ ∧
      mass (W₀' n) Set.univ ≤ C * γ' n := by
    refine ⟨cm, Cm, hcm, fun n => ?_⟩
    by_cases h : good n
    · simp only [γ', W₀', if_pos h]
      have hfin : ∫⁻ y, ENNReal.ofReal (PC.seed n l y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.1.2
      have hmw : mass (W₀ n) Set.univ = (∫⁻ y, ENNReal.ofReal (PC.seed n l y)).toReal := by
        rw [mass, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (hW₀0 n)) (hW₀m n).aestronglyMeasurable, hlintW]
      rw [hmw]
      exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).1 h.1.1,
        ENNReal.toReal_le_of_le_ofReal (by nlinarith [hγ n]) h.1.2⟩
    · simp only [γ', W₀', if_neg h, href_mass, mul_one]
      exact ⟨le_rfl, hcC⟩
  have hsupp : ∃ C : ℝ, ∀ n, ∀ x, W₀' n x ≠ 0 → γ' n * Real.log (2 + ‖x‖) ≤ C := by
    refine ⟨max Cs (Real.log 3), fun n x hx => ?_⟩
    by_cases h : good n
    · simp only [γ', W₀', if_pos h] at hx ⊢
      have hx' : PC.seed n l (X n l + (s n l)⁻¹ • x) ≠ 0 := by
        intro h0; apply hx; simp only [W₀, rescale_apply', h0, mul_zero]
      have := h.2.1 _ hx'
      rw [norm_affine (hs n l)] at this
      exact this.trans (le_max_left _ _)
    · simp only [γ', W₀', if_neg h, one_mul] at hx ⊢
      have hxb : x ∈ ball (0 : Plane) 1 := by
        by_contra hb; exact hx (Set.indicator_of_notMem hb _)
      rw [mem_ball, dist_zero_right] at hxb
      exact (Real.log_le_log (by positivity) (by linarith)).trans (le_max_right _ _)
  have hpair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀' n x * W₀' n y * Real.log (‖x - y‖ / PC.ρ n l) ^ 2) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [PC.seed_pair ε hε, hW'eq] with n hn heq
    rw [heq]
    have hsn := hs n l
    have e : ∀ x y, ENNReal.ofReal (W₀ n x * W₀ n y * Real.log (‖x - y‖ / PC.ρ n l) ^ 2) =
        ENNReal.ofReal ((s n l)⁻¹ ^ 2 * (s n l)⁻¹ ^ 2) *
          (fun a b => ENNReal.ofReal (PC.seed n l a * PC.seed n l b *
            Real.log (s n l * ‖a - b‖ / PC.ρ n l) ^ 2)) (X n l + (s n l)⁻¹ • x)
              (X n l + (s n l)⁻¹ • y) := by
      intro x y
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [W₀, rescale_apply']
      rw [show X n l + (s n l)⁻¹ • x - (X n l + (s n l)⁻¹ • y) = (s n l)⁻¹ • (x - y) by
        rw [add_sub_add_left_eq_sub, smul_sub], norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hsn), show s n l * ((s n l)⁻¹ * ‖x - y‖) = ‖x - y‖ by field_simp]
      ring
    simp_rw [e]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_affine₂' hsn (X n l) (fun a b => ENNReal.ofReal (PC.seed n l a * PC.seed n l b *
        Real.log (s n l * ‖a - b‖ / PC.ρ n l) ^ 2)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (s n l)⁻¹ ^ 2 * (s n l)⁻¹ ^ 2 * (s n l ^ 2 * s n l ^ 2) = 1 by field_simp,
      ENNReal.ofReal_one, one_mul]
    exact hn l
  have hρC : IsBdd fun n => γ' n * Real.log (PC.ρ n l) := by
    obtain ⟨C, h⟩ := PC.ρ_log
    exact ⟨C, by
      filter_upwards [h, hγ'eq] with n hn heq
      rw [heq, abs_mul, abs_of_pos (hγ n)]; exact hn l⟩
  have hZmem : ∀ n, MemLp (Z' n) (ENNReal.ofReal (1 + γ' n)) ∧ ∀ x, 0 ≤ Z' n x := by
    intro n
    by_cases h : good n
    · simp only [γ', Z', if_pos h]
      exact ⟨Cells.memLp_rescale (hγ n) (hs n l) _ (PC.add_measurable n l) (PC.add_nonneg n l)
        (PC.add_memLp n l), hZ0 n⟩
    · simp only [Z', if_neg h]
      exact ⟨MemLp.zero, fun _ => le_rfl⟩
  have hlpnn : ∀ n, 0 ≤ lpNorm (γ' n) (Z' n) := fun n =>
    Real.rpow_nonneg (OneScaleAux.potInt_nonneg (hZmem n).2 _) _
  have hZp : IsO1 fun n => lpNorm (γ' n) (Z' n) / γ' n := by
    rw [IsO1, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (div_nonneg (hlpnn n) (hγ' n).le), fun a ha => ?_⟩
    filter_upwards [PC.add_lp (a / 2) (by positivity), hZ'eq, hγ'eq] with n hn heq hγe
    rw [heq, hγe, div_lt_iff₀ (hγ n)]
    have := hn l
    have := hγ n
    simp only [Z]
    nlinarith
  have hZint : ∀ n, Integrable (fun x => Z' n x * (1 + γ' n * Real.log (2 + ‖x‖)) ^ 2) := by
    intro n
    by_cases h : good n
    · simp only [γ', Z', if_pos h]; exact h.2.2.1
    · simp only [Z', if_neg h, Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _
  have hZlog : IsO1 fun n => (∫ x, Z' n x * (1 + γ' n * Real.log (2 + ‖x‖)) ^ 2) / γ' n := by
    have hnn : ∀ n, 0 ≤ ∫ x, Z' n x * (1 + γ' n * Real.log (2 + ‖x‖)) ^ 2 := fun n =>
      integral_nonneg fun x => mul_nonneg ((hZmem n).2 x) (sq_nonneg _)
    rw [IsO1, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (div_nonneg (hnn n) (hγ' n).le), fun a ha => ?_⟩
    filter_upwards [PC.add_log (a / 2) (by positivity), hZ'eq, hγ'eq, hgood] with n hn heq hγe hg
    rw [heq, hγe, div_lt_iff₀ (hγ n)]
    have h1 : ∫ x, Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2 =
        (∫⁻ x, ENNReal.ofReal (Z n x * w n x)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
        mul_nonneg (hZ0 n x) (sq_nonneg _)) hg.2.2.1.aestronglyMeasurable
    rw [h1, hlog n]
    have h2 := ENNReal.toReal_le_of_le_ofReal (by have := hγ n; positivity) (hn l)
    have := hγ n
    nlinarith
  intro ε hε
  have hst := stability_test_lintegral γ' hγ' hγ0' (fun n => PC.ρ n l) (fun n => PC.ρ_pos n l) hρC
    W₀' Z' hW₀adm hZmem hmass' hsupp hpair hZp hZint hZlog ε hε
  filter_upwards [hst, hZ'eq, hW'eq] with n hn heq hweq u hu
  have h := hn u hu
  rw [heq, hweq] at h
  have hsum : rescale (s n l) (X n l) (PC.seed n l + PC.add n l) = fun x => W₀ n x + Z n x := by
    ext x; simp only [W₀, Z, rescale, Pi.add_apply]; ring
  rw [hsum]
  exact h

theorem freeKernel_smul' {a : ℝ} (ha : 0 < a) (u : ℝ) (z : Plane) :
    freeKernel u (a • z) = freeKernel (u * a) z := by
  simp only [freeKernel, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_assoc]

theorem freeKernelAt_div' {a : ℝ} (ha : 0 < a) (u ρ : ℝ) :
    freeKernelAt u ρ = freeKernelAt (u * a) (ρ / a) := by
  simp only [freeKernelAt]; congr 2; field_simp

/-- Dilation law of the Hilbert–Schmidt kernel integral, without measurability. -/
theorem hs_affine {a : ℝ} (ha : 0 < a) (x₀ : Plane) (g : Plane → ℝ) (u ρ : ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale a x₀ g x * rescale a x₀ g y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x * g y *
      (freeKernel (u * a) (x - y) - freeKernelAt (u * a) (ρ / a)) ^ 2) := by
  have e : ∀ x y, ENNReal.ofReal (rescale a x₀ g x * rescale a x₀ g y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) =
      ENNReal.ofReal (a⁻¹ ^ 2 * a⁻¹ ^ 2) * (fun p q => ENNReal.ofReal (g p * g q *
        (freeKernel (u * a) (p - q) - freeKernelAt (u * a) (ρ / a)) ^ 2))
          (x₀ + a⁻¹ • x) (x₀ + a⁻¹ • y) := by
    intro x y
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hxy : x - y = a • ((x₀ + a⁻¹ • x) - (x₀ + a⁻¹ • y)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    simp only [rescale_apply']
    rw [hxy, freeKernel_smul' ha, freeKernelAt_div' ha u ρ]
    ring
  simp_rw [e]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_affine₂' ha x₀ (fun p q => ENNReal.ofReal (g p * g q *
      (freeKernel (u * a) (p - q) - freeKernelAt (u * a) (ρ / a)) ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show a⁻¹ ^ 2 * a⁻¹ ^ 2 * (a ^ 2 * a ^ 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- The rank-one bound of the cells in new units `x ↦ k x`, with reference radii `ρ/(s/k)`. -/
theorem rank_one_rescale {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {W : ℕ → Plane → ℝ} {npole : ℕ} {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
    (hs : ∀ n l, 0 < s n l) (PC : PoleCells γ W npole X s) {kk : ℕ → ℝ} (hk : ∀ n, 0 < kk n)
    (l : Fin npole) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale (kk n) 0 (PC.seed n l + PC.add n l) x *
        rescale (kk n) 0 (PC.seed n l + PC.add n l) y *
        (freeKernel u (x - y) - freeKernelAt u (PC.ρ n l / (s n l / kk n))) ^ 2) ≤
          ENNReal.ofReal ε := by
  intro ε hε
  filter_upwards [poleCells_hs hγ hγ0 hs PC l ε hε] with n hn u hu
  have hkn := hk n
  have hsk : 0 < s n l / kk n := div_pos (hs n l) hkn
  have h := hn (u / (s n l / kk n)) (div_pos hu hsk)
  rw [← rescale_rescale hkn (hs n l), hs_affine hsk, div_mul_cancel₀ _ hsk.ne'] at h
  exact h

end PoleCellsRescale

/-! ### The shallow seeds in final units -/

section SeedsFinal

variable {j : ℕ} {T : OptSeq j} (P : PreFinal T)

/-- Seed sets in final units. -/
def seedSet' (n : ℕ) (i : Fin (j - P.a + 1)) : Set Plane := {x | (T.k n P.a)⁻¹ • x ∈ P.seedSet n i}

theorem unscale_seedSet' (n : ℕ) (i : Fin (j - P.a + 1)) :
    Cells.unscaleSet (T.k n P.a) 0 (seedSet' P n i) = P.seedSet n i :=
  unscale_compl_Ω (ka_pos P n)

theorem measurableSet_seedSet' (n : ℕ) (i : Fin (j - P.a + 1)) : MeasurableSet (seedSet' P n i) :=
  (measurable_const_smul _) (P.seed_meas n i)

theorem integral_rescale' {k : ℝ} (hk : 0 < k) (V : Plane → ℝ) :
    ∫ x, rescale k 0 V x = ∫ y, V y := by
  have := Cells.integral_mul_rescale hk 0 (fun _ => 1) V
  simpa using this

theorem mass_rescale_set {k : ℝ} (hk : 0 < k) (V : Plane → ℝ) {A : Set Plane} (hA : MeasurableSet A) :
    mass (rescale k 0 V) A = mass V (Cells.unscaleSet k 0 A) := by
  have hU : MeasurableSet (Cells.unscaleSet k 0 A) := ((measurable_id.sub_const 0).const_smul k) hA
  rw [mass, mass, ← integral_indicator hA, Cells.indicator_rescale hk, integral_rescale' hk,
    integral_indicator hU]

theorem price_rescale_set' {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) {A : Set Plane} (hA : MeasurableSet A) :
    price γ (rescale k 0 V) A = k ^ (-Exps.r γ) * price γ V (Cells.unscaleSet k 0 A) := by
  have hU : MeasurableSet (Cells.unscaleSet k 0 A) := ((measurable_id.sub_const 0).const_smul k) hA
  have h1 : ∀ (W : Plane → ℝ) (B : Set Plane), MeasurableSet B →
      price γ (B.indicator W) Set.univ = price γ W B := fun W B hB => by
    rw [price, price, Cells.potInt_indicator' hγ Set.univ hB, Set.univ_inter]
  rw [← h1 _ _ hA, Cells.indicator_rescale hk,
    Cells.price_rescale hk _ (fun x => Set.indicator_nonneg (fun y _ => hV0 y) x), h1 _ _ hU]

theorem seed_radius_final : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    seedSet' P n i ⊆ closedBall (T.k n P.a • P.seed n i) (Real.exp (-(1 / 2 - ε) / T.γ n)) := by
  intro ε hε
  filter_upwards [P.seed_radius ε hε] with n hn i x hx
  have hka := ka_pos P n
  have h := hn i hx
  rw [mem_closedBall, dist_eq_norm] at h ⊢
  rw [norm_sub_smul hka]
  rw [le_div_iff₀ hka] at h
  linarith

theorem seed_mass_final (i : Fin (j - P.a + 1)) :
    IsO1 fun n => mass (V' P n) (seedSet' P n i) / (4 * Real.pi * T.γ n) - 1 := by
  refine (P.seed_mass i).congr fun n => ?_
  rw [V', mass_rescale_set (ka_pos P n) _ (measurableSet_seedSet' P n i), unscale_seedSet']

theorem seed_hs_final : ∃ ρ : ℕ → Fin (j - P.a + 1) → ℝ,
    (∃ C : ℝ, ∀ n i, Real.exp (-(C / T.γ n)) ≤ ρ n i) ∧
    ∀ i, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedSet' P n i).indicator (V' P n) x *
        (seedSet' P n i).indicator (V' P n) y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal δ := by
  obtain ⟨ρ, ⟨C, hC⟩, hhs⟩ := P.seed_hs
  refine ⟨fun n i => T.k n P.a * ρ n i, ⟨C, hC⟩, fun i δ hδ => ?_⟩
  filter_upwards [hhs i δ hδ] with n hn u hu
  have hka := ka_pos P n
  rw [V', Cells.indicator_rescale hka, unscale_seedSet', hs_affine hka,
    mul_div_cancel_left₀ _ hka.ne']
  exact hn _ (mul_pos hu hka)

theorem seed_residual_final :
    IsO1 fun n => price (T.γ n) (V' P n) (Ω' P n \ ⋃ i, seedSet' P n i) := by
  rw [IsO1, tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha
    (OneScaleAux.price_nonneg' (fun x => rescale_nonneg _ (T.opt n).admissible.2.1 x) _),
    fun a ha => ?_⟩
  filter_upwards [P.seed_residual (a / 2) (by positivity)] with n hn
  have hka := ka_pos P n
  have hγ := T.γ_pos n
  have hA : MeasurableSet (Ω' P n \ ⋃ i, seedSet' P n i) :=
    (measurableSet_Ω' P n).diff (MeasurableSet.iUnion fun i => measurableSet_seedSet' P n i)
  have hun : Cells.unscaleSet (T.k n P.a) 0 (Ω' P n \ ⋃ i, seedSet' P n i) =
      P.Ω n \ ⋃ i, P.seedSet n i := by
    rw [← unscale_Ω' P n]
    ext y
    simp only [Cells.unscaleSet, seedSet', Ω', Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion,
      sub_zero, smul_smul, inv_mul_cancel₀ hka.ne', one_smul]
  rw [V', price_rescale_set' hγ hka (V := T.V n) (T.opt n).admissible.2.1 hA, hun]
  have hkr : 0 < T.k n P.a ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hka _
  rw [Real.rpow_neg hka.le, inv_mul_lt_iff₀ hkr]
  nlinarith

theorem seed_sep_final : ∀ i i' : Fin (j - P.a + 1), i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.exp (-(ε / T.γ n)) ≤
      T.k n j / T.k n P.a * ‖T.k n P.a • P.seed n i - T.k n P.a • P.seed n i'‖ := by
  intro i i' h ε hε
  filter_upwards [P.seed_sep i i' h ε hε] with n hn
  have hka := ka_pos P n
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hka,
    show T.k n j / T.k n P.a * (T.k n P.a * ‖P.seed n i - P.seed n i'‖) =
      T.k n j * ‖P.seed n i - P.seed n i'‖ by field_simp]
  exact hn

theorem pole_alt_final (l : Fin P.npole) :
    (Tendsto (fun n => T.γ n * Real.log (P.s n l / T.k n P.a)) (𝔘 : Filter ℕ) atTop) ∨
      ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
        Real.exp (-(ε / T.γ n)) ≤ ‖T.k n P.a • P.seed n i - T.k n P.a • P.X n l‖ := by
  rcases P.pole_alt l with h | h
  · exact Or.inl h
  · refine Or.inr fun i ε hε => ?_
    filter_upwards [h i ε hε] with n hn
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (ka_pos P n)]
    exact hn

end SeedsFinal

end FinalUnits

end LTFixedRank
