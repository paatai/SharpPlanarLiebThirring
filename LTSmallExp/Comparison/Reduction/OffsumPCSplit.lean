import LTSmallExp.Comparison.Reduction.OffsumPCProf

/-!
# Section 10: (offsum), the slow receivers of a configuration: the split of a receiver

(paper, lines 1737–1775.) For the receiver `j`, `μ_j = C_j/m_j + σ_j/m_j`, `m_j = ∫ Y_j`, and
`∫ μ_j Γ_j` splits into three parts:
* the core points with `V^g ≤ C₁ p_j^r`, where `Γ_j ≤ ε_c s_j`;
* the other core points, where `Γ_j ≤ B V^g`; there `C_j ≤ Y_j`, and the large well bound
  `L₁ ∫_{V^g > C₁ p_j^r} Y_j V^g ≤ C' X_j` with `L₁ m_j ≥ c_L` gives `B C' X_j / c_L`;
* the tail `∫ (σ_j/m_j) Γ_j ≤ ε_t s_j`.
The weight `Γ_j` is measurable, nonnegative and bounded by `Σ_i p_i^r`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (r)

namespace OffsumPC

variable {ι : Type*} [Fintype ι]

theorem recvWeight_nonneg {g d : ℝ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → Plane) (j : ι)
    (y : Plane) : 0 ≤ OffsumP.recvWeight g d p x j y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (sq_nonneg _)

theorem recvWeight_le {g d : ℝ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → Plane) (j : ι)
    (y : Plane) : OffsumP.recvWeight g d p x j y ≤ ∑ i, p i ^ r g := by
  unfold OffsumP.recvWeight
  have h1 : ∀ i, p i ^ r g * Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) *
      dist y (x i)) ^ 2 ≤ p i ^ r g := fun i => by
    have hq : 0 ≤ max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i) :=
      mul_nonneg ((mul_nonneg (Real.exp_pos _).le (hp i)).trans (le_max_left _ _)) dist_nonneg
    have hL : Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) * dist y (x i)) ^ 2 ≤
        1 := (Lfun_sq_le_exp_neg hq).trans (Real.exp_le_one_iff.2 (by linarith))
    calc p i ^ r g * Lfun (max (Real.exp (-(3 * d)) * p i) (Real.exp d * p j) *
          dist y (x i)) ^ 2 ≤ p i ^ r g * 1 :=
          mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg (hp i) _)
      _ = p i ^ r g := mul_one _
  calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => p j < p i), p i ^ r g :=
        Finset.sum_le_sum fun i _ => h1 i
    _ ≤ ∑ i, p i ^ r g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => Real.rpow_nonneg (hp i) _

theorem measurable_recvWeight (g d : ℝ) (p : ι → ℝ) (x : ι → Plane) (j : ι) :
    Measurable (OffsumP.recvWeight g d p x j) := by
  unfold OffsumP.recvWeight
  refine Finset.measurable_sum _ fun i _ => ?_
  unfold Lfun
  fun_prop

theorem recvShare_nonneg {g d : ℝ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → Plane)
    {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) (j : ι) : 0 ≤ OffsumP.recvShare g d p x e j := by
  unfold OffsumP.recvShare
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg (hp j) _) (he j))
    (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp j) _) (sq_nonneg _))

/-- The sum over the receivers: if `T_j ≤ ε_c s_j + ε_t s_j + B C' X_j / c`, `Σ s_j ≤ G`,
`Σ X_j ≤ D` with `s_j, X_j ≥ 0`, and the coefficients `B₀(ε_c + ε_t)`, `B₀ B C'/c` are at most
`E`, then `B₀ Σ T_j ≤ E (G + D)`. -/
theorem sum_le_of_receivers (T s X : ι → ℝ) {εc εt Bp C' cm B₀ G D E : ℝ}
    (hj : ∀ j, T j ≤ εc * s j + εt * s j + Bp * (C' * X j) / cm) (hs : ∑ j, s j ≤ G)
    (hX : ∑ j, X j ≤ D) (hs0 : ∀ j, 0 ≤ s j) (hX0 : ∀ j, 0 ≤ X j) (hεc : 0 ≤ εc)
    (hεt : 0 ≤ εt) (hBp : 0 ≤ Bp) (hC' : 0 ≤ C') (hcm : 0 < cm) (hB₀ : 0 ≤ B₀)
    (hA : B₀ * (εc + εt) ≤ E) (hB : B₀ * (Bp * C' / cm) ≤ E) :
    B₀ * ∑ j, T j ≤ E * (G + D) := by
  have h1 : ∑ j, T j ≤ (εc + εt) * G + Bp * C' / cm * D := by
    calc ∑ j, T j ≤ ∑ j, (εc * s j + εt * s j + Bp * (C' * X j) / cm) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = (εc + εt) * ∑ j, s j + Bp * C' / cm * ∑ j, X j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (εc + εt) * G + Bp * C' / cm * D :=
          add_le_add (mul_le_mul_of_nonneg_left hs (add_nonneg hεc hεt))
            (mul_le_mul_of_nonneg_left hX (div_nonneg (mul_nonneg hBp hC') hcm.le))
  have hG : 0 ≤ G := (Finset.sum_nonneg fun j _ => hs0 j).trans hs
  have hD : 0 ≤ D := (Finset.sum_nonneg fun j _ => hX0 j).trans hX
  have h2 := mul_le_mul_of_nonneg_left h1 hB₀
  have h3 := mul_le_mul_of_nonneg_right hA hG
  have h4 := mul_le_mul_of_nonneg_right hB hD
  nlinarith [h2, h3, h4]

end OffsumPC

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- **The split of a receiver** (lines 1737–1775): if `Γ_j ≤ ε_c s` at the core points with
`V^g ≤ C₁ p_j^r`, `Γ_j ≤ B V^g` at all core points, `∫ (σ_j/m_j) Γ_j ≤ ε_t s`,
`L₁ ∫_{V^g > C₁ p_j^r} Y_j V^g ≤ C' X` and `c_L ≤ L₁ m_j`, then
`∫ μ_j Γ_j ≤ ε_c s + ε_t s + B C' X / c_L`. -/
theorem integral_dens_mul_recvWeight_le (hb : cfg.Basic g) (hg : 0 < g) (j : ι)
    (hp : ∀ i, 0 ≤ cfg.pl g i) (hm : 0 < mass (cfg.Y g j)) {εc εt Bp C₁ C' cL X s : ℝ}
    (hεc : 0 ≤ εc) (hs : 0 ≤ s) (hBp : 0 ≤ Bp) (hcL : 0 < cL)
    (hmL : cL ≤ L1 g * mass (cfg.Y g j))
    (hmod : ∀ y, cfg.C g j y ≠ 0 → cfg.V y ^ g ≤ C₁ * cfg.pl g j ^ r g →
      OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤ εc * s)
    (hlarge : ∀ y, cfg.C g j y ≠ 0 →
      OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤ Bp * cfg.V y ^ g)
    (htail : ∫ y, cfg.tail g j y / mass (cfg.Y g j) *
      OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤ εt * s)
    (hwell : L1 g * ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g},
      cfg.Y g j y * cfg.V y ^ g ≤ C' * X) :
    ∫ y, dens (cfg.Y g j) y * OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤
      εc * s + εt * s + Bp * (C' * X) / cL := by
  set Γ := OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j with hΓ
  have hV0 := hb.V_nonneg
  have hΓ0 : ∀ y, 0 ≤ Γ y := OffsumPC.recvWeight_nonneg hp cfg.x j
  have hΓm : Measurable Γ := OffsumPC.measurable_recvWeight _ _ _ _ j
  have hΓb : ∀ᵐ y, ‖Γ y‖ ≤ ∑ i, cfg.pl g i ^ r g := Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (hΓ0 y)]
    exact OffsumPC.recvWeight_le hp cfg.x j y
  have hVg : Measurable fun y => cfg.V y ^ g := hb.V_meas.pow_const g
  have hVg0 : ∀ y, 0 ≤ cfg.V y ^ g := fun y => Real.rpow_nonneg (hV0 y) g
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have hVb : ∀ᵐ y, ‖cfg.V y ^ g‖ ≤ MV ^ g := Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (hVg0 y)]
    exact Real.rpow_le_rpow (hV0 y) (hMV ⟨y, rfl⟩) hg.le
  have hA : MeasurableSet {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g} :=
    measurableSet_lt measurable_const hVg
  have hiC := cfg.integrable_C hb j
  have hiT := cfg.integrable_tail hb j
  have hiY : Integrable (cfg.Y g j) := hiC.add hiT
  have hiYV : Integrable fun y => cfg.Y g j y * cfg.V y ^ g :=
    hiY.mul_bdd hVg.aestronglyMeasurable hVb
  have e1 : (fun y => dens (cfg.Y g j) y * Γ y) = fun y =>
      cfg.C g j y / mass (cfg.Y g j) * Γ y + cfg.tail g j y / mass (cfg.Y g j) * Γ y := by
    funext y
    simp only [dens, Config.Y, Pi.add_apply]
    ring
  have hi1 : Integrable fun y => cfg.C g j y / mass (cfg.Y g j) * Γ y :=
    (hiC.div_const _).mul_bdd hΓm.aestronglyMeasurable hΓb
  have hi2 : Integrable fun y => cfg.tail g j y / mass (cfg.Y g j) * Γ y :=
    (hiT.div_const _).mul_bdd hΓm.aestronglyMeasurable hΓb
  rw [e1, integral_add hi1 hi2]
  have hL1 : 0 < L1 g := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hm.le
    linarith
  have hint0 : 0 ≤ ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g},
      cfg.Y g j y * cfg.V y ^ g :=
    setIntegral_nonneg hA fun y _ => mul_nonneg (cfg.Y_nonneg g hV0 j y) (hVg0 y)
  have hX : 0 ≤ C' * X := le_trans (mul_nonneg hL1.le hint0) hwell
  have hset : ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}, cfg.Y g j y * cfg.V y ^ g ≤
      C' * X / L1 g := by
    rw [le_div_iff₀ hL1]
    linarith
  have hcore : ∫ y, cfg.C g j y / mass (cfg.Y g j) * Γ y ≤ εc * s + Bp * (C' * X) / cL := by
    have hpt : ∀ y, cfg.C g j y / mass (cfg.Y g j) * Γ y ≤
        εc * s * (cfg.C g j y / mass (cfg.Y g j)) + Bp / mass (cfg.Y g j) *
          {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}.indicator
            (fun y => cfg.Y g j y * cfg.V y ^ g) y := by
      intro y
      have hC0 : 0 ≤ cfg.C g j y / mass (cfg.Y g j) := div_nonneg (cfg.C_nonneg g j y) hm.le
      have hT1 : 0 ≤ εc * s * (cfg.C g j y / mass (cfg.Y g j)) :=
        mul_nonneg (mul_nonneg hεc hs) hC0
      have hT2 : 0 ≤ Bp / mass (cfg.Y g j) * {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}.indicator
          (fun y => cfg.Y g j y * cfg.V y ^ g) y :=
        mul_nonneg (div_nonneg hBp hm.le) (Set.indicator_nonneg (fun y _ =>
          mul_nonneg (cfg.Y_nonneg g hV0 j y) (hVg0 y)) y)
      by_cases hy : cfg.C g j y = 0
      · simp only [hy, zero_div, zero_mul, mul_zero, zero_add]
        exact hT2
      by_cases hmd : cfg.V y ^ g ≤ C₁ * cfg.pl g j ^ r g
      · calc cfg.C g j y / mass (cfg.Y g j) * Γ y
            ≤ cfg.C g j y / mass (cfg.Y g j) * (εc * s) :=
              mul_le_mul_of_nonneg_left (hmod y hy hmd) hC0
          _ = εc * s * (cfg.C g j y / mass (cfg.Y g j)) := by ring
          _ ≤ _ := le_add_of_nonneg_right hT2
      · have hyA : y ∈ {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g} := not_le.1 hmd
        rw [Set.indicator_of_mem hyA]
        have hCY : cfg.C g j y ≤ cfg.Y g j y :=
          le_add_of_nonneg_right (cfg.tail_nonneg g hV0 j y)
        calc cfg.C g j y / mass (cfg.Y g j) * Γ y
            ≤ cfg.C g j y / mass (cfg.Y g j) * (Bp * cfg.V y ^ g) :=
              mul_le_mul_of_nonneg_left (hlarge y hy) hC0
          _ = Bp / mass (cfg.Y g j) * (cfg.C g j y * cfg.V y ^ g) := by ring
          _ ≤ Bp / mass (cfg.Y g j) * (cfg.Y g j y * cfg.V y ^ g) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCY (hVg0 y))
                (div_nonneg hBp hm.le)
          _ ≤ _ := le_add_of_nonneg_left hT1
    have hiR1 : Integrable fun y => εc * s * (cfg.C g j y / mass (cfg.Y g j)) :=
      (hiC.div_const _).const_mul _
    have hiR2 : Integrable fun y => Bp / mass (cfg.Y g j) *
        {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}.indicator
          (fun y => cfg.Y g j y * cfg.V y ^ g) y :=
      (hiYV.indicator hA).const_mul _
    have hmC : (∫ y, cfg.C g j y) / mass (cfg.Y g j) ≤ 1 :=
      (div_le_one₀ hm).2 (cfg.mass_C_le_mass_Y hb j)
    have h3 : Bp * (C' * X) / (L1 g * mass (cfg.Y g j)) ≤ Bp * (C' * X) / cL :=
      div_le_div_of_nonneg_left (mul_nonneg hBp hX) hcL hmL
    calc ∫ y, cfg.C g j y / mass (cfg.Y g j) * Γ y
        ≤ ∫ y, (εc * s * (cfg.C g j y / mass (cfg.Y g j)) + Bp / mass (cfg.Y g j) *
            {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}.indicator
              (fun y => cfg.Y g j y * cfg.V y ^ g) y) :=
          integral_mono hi1 (hiR1.add hiR2) hpt
      _ = εc * s * ((∫ y, cfg.C g j y) / mass (cfg.Y g j)) + Bp / mass (cfg.Y g j) *
            ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}, cfg.Y g j y * cfg.V y ^ g := by
          rw [integral_add hiR1 hiR2, integral_const_mul, integral_const_mul, integral_div,
            integral_indicator hA]
      _ ≤ εc * s * 1 + Bp / mass (cfg.Y g j) * (C' * X / L1 g) := by
          gcongr
      _ = εc * s + Bp * (C' * X) / (L1 g * mass (cfg.Y g j)) := by
          rw [mul_one, div_mul_div_comm, mul_comm (mass (cfg.Y g j)) (L1 g)]
      _ ≤ εc * s + Bp * (C' * X) / cL := by linarith
  linarith

end Config

end LTSmallExp.Comparison
