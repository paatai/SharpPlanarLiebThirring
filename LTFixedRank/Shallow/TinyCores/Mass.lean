import LTFixedRank.Shallow.TinyCores
import LTFixedRank.Shallow.AbsorbedScreen

/-!
# The masses of the tiny cores (paper, Section 5.2, l.522)

`FinalStage.Ycore_mass`: for `0 < ε < 1/2` every tiny core `Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}` has mass
`(4π + o(1))γ`. On the seed (eventually inside `B(x_i, 2s) ∩ Ω`) the core is `V' - Z`, and
`‖Z‖₁ = o(γ)` (`absorbed_Z_small`); off the seed it lives in `Ω \ ⋃ seeds`, of price `o(1)`, so
its mass is `o(γ)` by Hölder on the ball.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

namespace CoreMass

/-- Eventually `1` lies in the shallow window. -/
theorem eventually_one_mem_window : ∀ᶠ n in (𝔘 : Filter ℕ), (1 : ℝ) ∈ shallowWindow (T.γ n) (F.h n) := by
  have hflat : ∀ᶠ n in (𝔘 : Filter ℕ), 1 / 2 < F.h n ^ Exps.r (T.γ n) :=
    F.shallow_flat.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hflat] with n hn
  have hγ := T.γ_pos n
  have hh0 : 0 < F.h n := by
    rcases (F.h_nonneg n).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by unfold Exps.r; linarith)] at hn; norm_num at hn
    · exact h0
  have hh1 := F.h_le_one n
  set a := T.γ n ^ (-(1 / 2 : ℝ))
  have ha : 0 ≤ a := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : F.h n ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
    have : F.h n ^ 2 * Real.exp (-a) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h2 h1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    linarith
  · have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
    have h2 : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hh0, hh1⟩
    nlinarith

/-- `∫ Z ≤ (4/c²) γ²` eventually. -/
theorem eventually_lintegral_Z_le : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∫⁻ x, ENNReal.ofReal (F.Z n x) ≤ ENNReal.ofReal (K * T.γ n ^ 2) := by
  obtain ⟨c, hc, hZ⟩ := absorbed_Z_small F
  refine ⟨4 / c ^ 2, by positivity, ?_⟩
  filter_upwards [hZ, eventually_one_mem_window F] with n hn h1
  obtain ⟨M, -, hM⟩ := hn 1 h1
  refine (le_trans le_self_add hM).trans (ENNReal.ofReal_le_ofReal ?_)
  have hγ := T.γ_pos n
  have hx : 0 < c / (2 * T.γ n) := by positivity
  have hsq : (c / (2 * T.γ n)) ^ 2 ≤ Real.exp (c / T.γ n) := by
    have e : Real.exp (c / T.γ n) = Real.exp (c / (2 * T.γ n)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
    rw [e]
    have := Real.add_one_le_exp (c / (2 * T.γ n))
    exact pow_le_pow_left₀ hx.le (by linarith) 2
  calc Real.exp (-Real.exp (c / T.γ n)) ≤ (Real.exp (c / T.γ n))⁻¹ :=
        (exp_neg_le_inv (Real.exp_pos _)).trans_eq (one_div _)
    _ ≤ ((c / (2 * T.γ n)) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 4 / c ^ 2 * T.γ n ^ 2 := by field_simp; ring

end CoreMass

/-- The tiny cores have masses `(4π + o(1))γ`. -/
theorem Ycore_mass {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (i : Fin F.q) :
    IsO1 fun n => mass (F.Ycore ε n i) Set.univ / (4 * Real.pi * T.γ n) - 1 := by
  obtain ⟨KZ, hKZ, hZev⟩ := CoreMass.eventually_lintegral_Z_le F
  obtain ⟨c₁, hc₁, hL1⟩ := L1_lower
  set V2 : ℝ := (volume (closedBall (0 : Plane) 2)).toReal with hV2
  set Vb : ℝ := max V2 1 with hVb
  have hVb1 : 1 ≤ Vb := le_max_right _ _
  clear_value V2 Vb
  have hγ0 : Tendsto T.γ (𝔘 : Filter ℕ) (𝓝 0) := T.γ_lim
  -- the defect `d n = (mass Y - mass(V', seed)) / (4πγ)` tends to zero
  set d : ℕ → ℝ := fun n =>
    (mass (F.Ycore ε n i) Set.univ - mass (F.V' n) (F.seedSet n i)) / (4 * Real.pi * T.γ n)
    with hd
  have hdlim : IsO1 d := by
    rw [IsO1, Metric.tendsto_nhds]
    intro δ hδ
    set η : ℝ := min 1 (δ * Real.pi / (Real.exp 1 * Vb)) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    set τ : ℝ := c₁ * η ^ 2 with hτ
    have hτ0 : 0 < τ := by positivity
    set ε' : ℝ := (1 / 2 - ε) / 2 with hε'
    have hε'0 : 0 < ε' := by rw [hε']; linarith
    have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := hγ0.eventually (ge_mem_nhds one_pos)
    have hγs : ∀ᶠ n in (𝔘 : Filter ℕ), KZ * T.γ n < δ * Real.pi :=
      hγ0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ * Real.pi / KZ)) |>.mono
        fun n hn => by rwa [lt_div_iff₀ hKZ, mul_comm] at hn
    have hres : ∀ᶠ n in (𝔘 : Filter ℕ),
        price (T.γ n) (F.V' n) (F.Ω n \ ⋃ i, F.seedSet n i) < τ :=
      F.seed_residual.eventually (gt_mem_nhds hτ0)
    filter_upwards [hγ1, hγs, hres, hZev, F.seed_radius ε' hε'0, F.Ycore_disjoint hε]
      with n hn1 hns hnres hnZ hnrad hndisj
    have hγ := T.γ_pos n
    have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith
    set Y := F.Ycore ε n i with hY
    set B := closedBall (F.seed n i) (2 * tinyRad (T := T) ε n) with hB
    set S := (F.seedSet n i).indicator (F.V' n) with hS
    set A := (F.seedSet n i)ᶜ.indicator Y with hA
    have hYm : Measurable Y := F.Ycore_measurable ε n i
    have hY0 : ∀ x, 0 ≤ Y x := F.Ycore_nonneg ε n i
    have hseedm := F.seed_meas n i
    have hAm : Measurable A := hYm.indicator hseedm.compl
    have hSm : Measurable S := (F.measurable_V' n).indicator hseedm
    have hA0 : ∀ x, 0 ≤ A x := fun x => Set.indicator_nonneg (fun x _ => hY0 x) x
    have hS0 : ∀ x, 0 ≤ S x := fun x => Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x
    have hYB : ∀ x, x ∉ B → Y x = 0 := fun x hx => F.Ycore_eq_zero ε n i hx
    have hAB : ∀ x, x ∉ B → A x = 0 := fun x hx => by
      simp only [hA, Set.indicator]; split_ifs <;> simp [hYB x hx]
    have hseedB : ∀ i', F.seedSet n i' ⊆ closedBall (F.seed n i') (2 * tinyRad (T := T) ε n) := by
      intro i' x hx
      have h1 := hnrad i' hx
      rw [mem_closedBall] at h1 ⊢
      refine h1.trans ?_
      unfold tinyRad
      have : Real.exp (-(1 / 2 - ε') / T.γ n) ≤ Real.exp (-(ε / T.γ n)) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hγ, hε']; linarith
      linarith [Real.exp_pos (-(ε / T.γ n))]
    -- on the seed, `Y = V' - Z`
    have hYseed : ∀ x ∈ F.seedSet n i, Y x = F.V' n x - F.Z n x := by
      intro x hx
      have hxΩ := F.seed_in_Ω n i hx
      have hxB : x ∈ B := hseedB i hx
      simp only [hY, Ycore, cell, U, U₀]
      rw [Set.indicator_of_mem (show x ∈ closedBall (F.seed n i) (2 * tinyRad (T := T) ε n) ∩
        F.Ω n from ⟨hxB, hxΩ⟩), Pi.sub_apply, Set.indicator_of_mem hxΩ]
    have hSYZ : ∀ x, S x ≤ Y x + F.Z n x := by
      intro x
      by_cases hx : x ∈ F.seedSet n i
      · rw [hS, Set.indicator_of_mem hx, hYseed x hx]; linarith
      · rw [hS, Set.indicator_of_notMem hx]; linarith [hY0 x, F.Z_nonneg n x]
    have hYSA : ∀ x, Y x ≤ S x + A x := by
      intro x
      by_cases hx : x ∈ F.seedSet n i
      · rw [hS, hA, Set.indicator_of_mem hx, Set.indicator_of_notMem (by simpa using hx),
          add_zero]
        exact F.Ycore_le_V' ε n i x
      · rw [hS, hA, Set.indicator_of_notMem hx, Set.indicator_of_mem (by simpa using hx),
          zero_add]
    -- `A ≤ V' 𝟙_{Ω \ ⋃ seeds}`
    set E := F.Ω n \ ⋃ i, F.seedSet n i with hE
    have hEm : MeasurableSet E :=
      (F.Ω_meas n).diff (MeasurableSet.iUnion fun i => F.seed_meas n i)
    have hAE : ∀ x, A x ≤ E.indicator (F.V' n) x := by
      intro x
      by_cases hAx : A x = 0
      · rw [hAx]; exact Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x
      have hxs : x ∉ F.seedSet n i := fun h => hAx (by simp [hA, h])
      have hYx : A x = Y x := by simp [hA, hxs]
      have hxB : x ∈ B := by by_contra h; exact hAx (hAB x h)
      have hxΩ : x ∈ F.Ω n := by
        by_contra h
        apply hAx
        rw [hYx]
        have h1 := F.Ycore_le ε n i x
        rw [Set.indicator_of_notMem h] at h1
        exact le_antisymm h1 (hY0 x)
      have hxE : x ∈ E := by
        refine ⟨hxΩ, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        intro i' hi'
        by_cases hii : i' = i
        · exact hxs (hii ▸ hi')
        · exact (Set.disjoint_left.1 (hndisj hii) (hseedB i' hi')) hxB
      rw [Set.indicator_of_mem hxE, hYx]
      exact F.Ycore_le_V' ε n i x
    have hpotE : potInt (T.γ n) (F.V' n) E ≤ η ^ 2 * T.γ n := by
      have hL : c₁ / T.γ n ≤ L1 (T.γ n) := hL1 _ hγ hn1
      have hP0 : 0 ≤ potInt (T.γ n) (F.V' n) E :=
        setIntegral_nonneg hEm fun x _ => Real.rpow_nonneg (F.V'_nonneg n x) _
      have h1 : c₁ / T.γ n * potInt (T.γ n) (F.V' n) E ≤ τ :=
        (mul_le_mul_of_nonneg_right hL hP0).trans hnres.le
      rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
      nlinarith
    have hNA : ∫⁻ x, ENNReal.ofReal (A x) ^ Exps.p (T.γ n) ≤ ENNReal.ofReal (η ^ 2 * T.γ n) :=
      (F.lintegral_rpow_le_potInt n hEm hA0 hAE).trans (ENNReal.ofReal_le_ofReal hpotE)
    have hNA' := ennreal_rpow_inv_p_le hγ (by positivity) hNA
    have hNAr : (η ^ 2 * T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ η * (Real.exp 1 * T.γ n) := by
      have := mul_rpow_inv_p_le (sq_nonneg η)
        (pow_le_one₀ hη0.le (by rw [hη]; exact min_le_left _ _)) hγ hn1
      rwa [Real.sqrt_sq hη0.le] at this
    have hvolB : volume B ^ (1 / Exps.Q (T.γ n)) ≤ ENNReal.ofReal Vb := by
      have hQ0 := Exps.Q_pos hγ
      have hQ1 : 1 / Exps.Q (T.γ n) ≤ 1 := by rw [div_le_one hQ0]; exact (Exps.one_lt_Q hγ).le
      have h2s : 2 * tinyRad (T := T) ε n ≤ 2 := by
        unfold tinyRad
        have : Real.exp (-(ε / T.γ n)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := div_pos hε hγ; linarith)
        linarith
      have hfin : volume (closedBall (0 : Plane) 2) ≠ ⊤ := measure_closedBall_lt_top.ne
      have h1 : volume B ≤ ENNReal.ofReal Vb := by
        calc volume B ≤ volume (closedBall (F.seed n i) 2) :=
              measure_mono (closedBall_subset_closedBall h2s)
          _ = volume (closedBall (0 : Plane) 2) := Measure.addHaar_closedBall_center _ _ _
          _ = ENNReal.ofReal V2 := by rw [hV2]; exact (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal Vb := ENNReal.ofReal_le_ofReal (by rw [hVb]; exact le_max_left _ _)
      calc volume B ^ (1 / Exps.Q (T.γ n)) ≤ ENNReal.ofReal Vb ^ (1 / Exps.Q (T.γ n)) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ENNReal.ofReal (Vb ^ (1 / Exps.Q (T.γ n))) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
        _ ≤ ENNReal.ofReal Vb := ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hVb1 hQ1)
    have hmA : ∫⁻ x, ENNReal.ofReal (A x) ≤ ENNReal.ofReal (η * (Real.exp 1 * T.γ n) * Vb) := by
      refine (lintegral_le_of_support hγ hAm measurableSet_closedBall hAB).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (hNA'.trans (ENNReal.ofReal_le_ofReal hNAr)) hvolB
    -- real integrals
    have hYi : Integrable Y := F.Ycore_integrable ε n i
    have hZm := F.measurable_Z n
    have hZi : Integrable (F.Z n) := by
      refine ⟨hZm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (F.Z_nonneg n))]
      exact hnZ.trans_lt ENNReal.ofReal_lt_top
    have hAi : Integrable A := hYi.mono' hAm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hA0 x)]
        simp only [hA, Set.indicator]; split_ifs <;> simp [hY0 x])
    have hSi : Integrable S := (hYi.add hZi).mono' hSm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hS0 x)]; exact hSYZ x)
    have hIZ : ∫ x, F.Z n x ≤ KZ * T.γ n ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (F.Z_nonneg n))
        hZm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hnZ
    have hIA : ∫ x, A x ≤ η * (Real.exp 1 * T.γ n) * Vb := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hA0) hAm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmA
    have hmY : mass Y Set.univ = ∫ x, Y x := by rw [mass, Measure.restrict_univ]
    have hmS : mass (F.V' n) (F.seedSet n i) = ∫ x, S x := by
      rw [mass, hS, integral_indicator hseedm]
    have h1 : ∫ x, S x ≤ (∫ x, Y x) + ∫ x, F.Z n x := by
      have := integral_mono hSi (hYi.add hZi) hSYZ
      rwa [integral_add' hYi hZi] at this
    have h2 : ∫ x, Y x ≤ (∫ x, S x) + ∫ x, A x := by
      have := integral_mono hYi (hSi.add hAi) hYSA
      rwa [integral_add' hSi hAi] at this
    have hηle : η * Real.exp 1 * Vb ≤ δ * Real.pi := by
      have hη2 : η ≤ δ * Real.pi / (Real.exp 1 * Vb) := by rw [hη]; exact min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hη2; linarith
    have hden : 0 < 4 * Real.pi * T.γ n := by positivity
    rw [Real.dist_eq, sub_zero, hd]
    simp only
    rw [hmY, hmS, abs_div, abs_of_pos hden, div_lt_iff₀ hden, abs_lt]
    have hZγ : KZ * T.γ n ^ 2 < δ * (4 * Real.pi * T.γ n) := by
      have : KZ * T.γ n ^ 2 = (KZ * T.γ n) * T.γ n := by ring
      rw [this]; nlinarith [Real.pi_pos]
    have hAγ : η * (Real.exp 1 * T.γ n) * Vb < δ * (4 * Real.pi * T.γ n) := by
      have : η * (Real.exp 1 * T.γ n) * Vb = (η * Real.exp 1 * Vb) * T.γ n := by ring
      rw [this]; nlinarith [Real.pi_pos]
    constructor <;> linarith
  have e : (fun n => mass (F.Ycore ε n i) Set.univ / (4 * Real.pi * T.γ n) - 1) =
      fun n => (mass (F.V' n) (F.seedSet n i) / (4 * Real.pi * T.γ n) - 1) + d n := by
    funext n; simp only [hd]; ring
  rw [IsO1, e]
  simpa using (show Tendsto _ _ _ from F.seed_mass i).add (show Tendsto d _ _ from hdlim)

end FinalStage

end LTFixedRank
