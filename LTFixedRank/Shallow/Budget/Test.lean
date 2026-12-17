import LTFixedRank.Shallow.Budget.Young
import LTFixedRank.Basic.Price

/-!
# The disjoint test `𝒴` and its cut `X` (Section 5.3)

For disjoint cells `E_i` with nonnegative profiles `ψ_i`, momenta `P_i > 0` and energies
`ν_i > 0`, the disjoint test is `𝒴 = Σ_i P_i^r ψ_i² 𝟙_{E_i} / (L ν_i)` and `X` is the pointwise
cut of `Budget.cut`. If `ν_i² ≤ ∫_{E_i} V ψ_i²` and `∫_{E_i} ψ_i^{2Q} ≤ (L₁/P_i^r)^{1/γ} ν_i^Q`,
then (`test_bound`)
`Σ_i P_i^r (p ν_i - γ α) ≤ L ∫ (V^p - (V - X)^p)`, `α = (L₁/L)^{1/γ}`,
and for every `D ≥ 0`, `∫ X D ≤ Σ_i p P_i^r / (L ν_i) ∫_{E_i} V^{1-γ} D ψ_i²` (`lintegral_cut_mul_le`).
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Budget

variable {γ : ℝ} {ι : Type*} [Fintype ι]

/-- The disjoint test `𝒴 = Σ_i 𝟙_{E_i} P_i^r ψ_i² / (L ν_i)`. -/
def testY (γ Lr : ℝ) (E : ι → Set Plane) (ψ : ι → Plane → ℝ) (P ν : ι → ℝ) (x : Plane) : ℝ :=
  ∑ i, (E i).indicator (fun x => P i ^ Exps.r γ / (Lr * ν i) * ψ i x ^ 2) x

/-- The cut of the disjoint test. -/
def testX (γ Lr : ℝ) (V : Plane → ℝ) (E : ι → Set Plane) (ψ : ι → Plane → ℝ) (P ν : ι → ℝ)
    (x : Plane) : ℝ :=
  cut γ (V x) (testY γ Lr E ψ P ν x)

variable {Lr : ℝ} {V : Plane → ℝ} {E : ι → Set Plane} {ψ : ι → Plane → ℝ} {P ν : ι → ℝ}

theorem testY_nonneg (hLr : 0 < Lr) (hP : ∀ i, 0 < P i) (hν : ∀ i, 0 < ν i) (x : Plane) :
    0 ≤ testY γ Lr E ψ P ν x := by
  unfold testY
  refine Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun x _ => ?_) x
  have := rpow_pos_of_pos (hP i) (Exps.r γ)
  have := hν i
  positivity

theorem measurable_testY (hE : ∀ i, MeasurableSet (E i)) (hψ : ∀ i, Measurable (ψ i)) :
    Measurable (testY γ Lr E ψ P ν) := by
  unfold testY
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_const.mul ((hψ i).pow_const 2)).indicator (hE i)

/-- On disjoint cells, `𝒴^Q = Σ_i 𝟙_{E_i} (P_i^r ψ_i² / (L ν_i))^Q`. -/
theorem testY_rpow (hγ : 0 < γ) (hdisj : Pairwise fun i i' => Disjoint (E i) (E i')) (x : Plane) :
    testY γ Lr E ψ P ν x ^ Exps.Q γ =
      ∑ i, (E i).indicator (fun x => (P i ^ Exps.r γ / (Lr * ν i) * ψ i x ^ 2) ^ Exps.Q γ) x := by
  classical
  have hQ := Exps.Q_pos hγ
  by_cases hx : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := hx
    have hother : ∀ i', i' ≠ i → x ∉ E i' := fun i' hne hx' =>
      Set.disjoint_left.1 (hdisj hne) hx' hi
    unfold testY
    rw [Finset.sum_eq_single i (fun i' _ hne => Set.indicator_of_notMem (hother i' hne) _)
        (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun i' _ hne => Set.indicator_of_notMem (hother i' hne) _)
        (fun h => absurd (Finset.mem_univ i) h),
      Set.indicator_of_mem hi, Set.indicator_of_mem hi]
  · push Not at hx
    unfold testY
    simp only [Set.indicator_of_notMem (hx _), Finset.sum_const_zero]
    exact zero_rpow hQ.ne'

theorem testX_nonneg (hγ : 0 < γ) (hLr : 0 < Lr) (hP : ∀ i, 0 < P i) (hν : ∀ i, 0 < ν i)
    (x : Plane) : 0 ≤ testX γ Lr V E ψ P ν x :=
  cut_nonneg hγ (testY_nonneg hLr hP hν x)

theorem testX_le (hγ : 0 < γ) (hLr : 0 < Lr) (hP : ∀ i, 0 < P i) (hν : ∀ i, 0 < ν i)
    (hV : ∀ x, 0 ≤ V x) (x : Plane) : testX γ Lr V E ψ P ν x ≤ V x :=
  cut_le hγ (hV x) (testY_nonneg hLr hP hν x)

theorem testX_eq_zero (hγ : 0 < γ) (x : Plane) (hx : ∀ i, x ∉ E i) : testX γ Lr V E ψ P ν x = 0 := by
  unfold testX
  have : testY γ Lr E ψ P ν x = 0 := by
    unfold testY; simp [Set.indicator_of_notMem (hx _)]
  rw [this]
  unfold cut budgetF
  split_ifs with hV
  · simp [zero_rpow (Exps.Q_pos hγ).ne']
  · rfl

theorem measurable_testX (hV : Measurable V) (hE : ∀ i, MeasurableSet (E i))
    (hψ : ∀ i, Measurable (ψ i)) : Measurable (testX γ Lr V E ψ P ν) :=
  measurable_cut hV (measurable_testY hE hψ)

/-- `∫ X D ≤ Σ_i p P_i^r / (L ν_i) ∫_{E_i} V^{1-γ} D ψ_i²`. -/
theorem lintegral_cut_mul_le (hγ : 0 < γ) (hLr : 0 < Lr) (hP : ∀ i, 0 < P i)
    (hν : ∀ i, 0 < ν i) (hV : ∀ x, 0 ≤ V x) (hVm : Measurable V) (hE : ∀ i, MeasurableSet (E i))
    (hψ : ∀ i, Measurable (ψ i)) {Dd : Plane → ℝ} (hD : ∀ x, 0 ≤ Dd x) (hDm : Measurable Dd) :
    ∫⁻ x, ENNReal.ofReal (testX γ Lr V E ψ P ν x * Dd x) ≤
      ∑ i, ENNReal.ofReal (Exps.p γ * P i ^ Exps.r γ / (Lr * ν i)) *
        ∫⁻ x in E i, ENNReal.ofReal (V x ^ (1 - γ) * Dd x) * ENNReal.ofReal (ψ i x ^ 2) := by
  have hp := Exps.p_pos hγ
  have hpt : ∀ x, testX γ Lr V E ψ P ν x * Dd x ≤
      ∑ i, (E i).indicator (fun x => Exps.p γ * P i ^ Exps.r γ / (Lr * ν i) *
        (V x ^ (1 - γ) * Dd x * ψ i x ^ 2)) x := by
    intro x
    have h1 := cut_le_mul hγ (hV x) (testY_nonneg (γ := γ) (E := E) (ψ := ψ) hLr hP hν x)
    calc testX γ Lr V E ψ P ν x * Dd x
        ≤ Exps.p γ * V x ^ (1 - γ) * testY γ Lr E ψ P ν x * Dd x :=
          mul_le_mul_of_nonneg_right h1 (hD x)
      _ = ∑ i, (E i).indicator (fun x => Exps.p γ * P i ^ Exps.r γ / (Lr * ν i) *
            (V x ^ (1 - γ) * Dd x * ψ i x ^ 2)) x := by
          unfold testY
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hx : x ∈ E i
          · simp only [Set.indicator_of_mem hx]; ring
          · simp [Set.indicator_of_notMem hx]
  calc ∫⁻ x, ENNReal.ofReal (testX γ Lr V E ψ P ν x * Dd x)
      ≤ ∫⁻ x, ∑ i, ENNReal.ofReal ((E i).indicator (fun x => Exps.p γ * P i ^ Exps.r γ /
          (Lr * ν i) * (V x ^ (1 - γ) * Dd x * ψ i x ^ 2)) x) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · exact ENNReal.ofReal_le_ofReal (hpt x)
        · intro i _
          refine Set.indicator_nonneg (fun x _ => ?_) x
          have := rpow_pos_of_pos (hP i) (Exps.r γ)
          have := hν i
          have := rpow_nonneg (hV x) (1 - γ)
          have := hD x
          positivity
    _ = ∑ i, ∫⁻ x, ENNReal.ofReal ((E i).indicator (fun x => Exps.p γ * P i ^ Exps.r γ /
          (Lr * ν i) * (V x ^ (1 - γ) * Dd x * ψ i x ^ 2)) x) := by
        rw [lintegral_finsetSum]
        intro i _
        exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
          (((hVm.pow_const _).mul hDm).mul ((hψ i).pow_const 2))).indicator (hE i))
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : 0 ≤ Exps.p γ * P i ^ Exps.r γ / (Lr * ν i) := by
          have := rpow_pos_of_pos (hP i) (Exps.r γ)
          have := hν i
          positivity
        have hind : ∀ (g : Plane → ℝ) x, ENNReal.ofReal ((E i).indicator g x) =
            (E i).indicator (fun x => ENNReal.ofReal (g x)) x := by
          intro g x; by_cases hx : x ∈ E i <;> simp [hx]
        simp_rw [hind]
        rw [lintegral_indicator (hE i), ← lintegral_const_mul]
        · refine setLIntegral_congr_fun (hE i) fun x _ => ?_
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (by
            have := rpow_nonneg (hV x) (1 - γ); have := hD x; positivity)]
        · exact (ENNReal.measurable_ofReal.comp ((hVm.pow_const _).mul hDm)).mul
            (ENNReal.measurable_ofReal.comp ((hψ i).pow_const 2))

/-- `c^Q (L₁/P^r)^{1/γ} ν^Q = P^r L₁^{1/γ} / L^Q` for `c = P^r / (L ν)`. -/
theorem coeff_rpow_identity (hγ : 0 < γ) {Lr L1v P ν : ℝ} (hLr : 0 < Lr) (hL1 : 0 ≤ L1v)
    (hP : 0 < P) (hν : 0 < ν) :
    (P ^ Exps.r γ / (Lr * ν)) ^ Exps.Q γ * ((L1v / P ^ Exps.r γ) ^ (1 / γ) * ν ^ Exps.Q γ) =
      P ^ Exps.r γ * (L1v / Lr) ^ (1 / γ) / Lr := by
  have hPr : 0 < P ^ Exps.r γ := rpow_pos_of_pos hP _
  have hQ1 : Exps.Q γ = 1 / γ + 1 := by have := Exps.Q_sub_one hγ; linarith
  rw [div_rpow hPr.le (by positivity), mul_rpow hLr.le hν.le, div_rpow hL1 hPr.le,
    div_rpow hL1 hLr.le]
  have hνQ : 0 < ν ^ Exps.Q γ := rpow_pos_of_pos hν _
  have h1 : (P ^ Exps.r γ) ^ Exps.Q γ = P ^ Exps.r γ * (P ^ Exps.r γ) ^ (1 / γ) := by
    rw [hQ1, rpow_add hPr, rpow_one, mul_comm]
  have h2 : Lr ^ Exps.Q γ = Lr ^ (1 / γ) * Lr := by rw [hQ1, rpow_add hLr, rpow_one]
  rw [h1, h2]
  have : 0 < (P ^ Exps.r γ) ^ (1 / γ) := rpow_pos_of_pos hPr _
  have : 0 < Lr ^ (1 / γ) := rpow_pos_of_pos hLr _
  field_simp

/-- The integrated disjoint-test inequality:
`Σ_i P_i^r (p ν_i - γ α) ≤ L ∫ (V^p - (V - X)^p)`, `α = (L₁/L)^{1/γ}`. -/
theorem test_bound (hγ : 0 < γ) (hLr : 0 < Lr) {L1v : ℝ} (hL1 : 0 ≤ L1v) (hP : ∀ i, 0 < P i)
    (hν : ∀ i, 0 < ν i) (hV : ∀ x, 0 ≤ V x) (hVm : Measurable V)
    (hVp : Integrable fun x => V x ^ Exps.p γ) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise fun i i' => Disjoint (E i) (E i')) (hψ : ∀ i, Measurable (ψ i))
    (h1 : ∀ i, ENNReal.ofReal (ν i ^ 2) ≤ ∫⁻ x in E i, ENNReal.ofReal (V x * ψ i x ^ 2))
    (h2 : ∀ i, ∫⁻ x in E i, ENNReal.ofReal ((ψ i x ^ 2) ^ Exps.Q γ) ≤
      ENNReal.ofReal ((L1v / P i ^ Exps.r γ) ^ (1 / γ) * ν i ^ Exps.Q γ)) :
    Integrable (fun x => V x ^ Exps.p γ - (V x - testX γ Lr V E ψ P ν x) ^ Exps.p γ) ∧
      ∑ i, P i ^ Exps.r γ * (Exps.p γ * ν i - γ * (L1v / Lr) ^ (1 / γ)) ≤
        Lr * ∫ x, (V x ^ Exps.p γ - (V x - testX γ Lr V E ψ P ν x) ^ Exps.p γ) := by
  set X := testX γ Lr V E ψ P ν with hXdef
  set Y := testY γ Lr E ψ P ν with hYdef
  have hp := Exps.p_pos hγ
  have hQ := Exps.Q_pos hγ
  have hX0 := testX_nonneg (V := V) (E := E) (ψ := ψ) hγ hLr hP hν
  have hXV := testX_le (E := E) (ψ := ψ) hγ hLr hP hν hV
  have hY0 := testY_nonneg (γ := γ) (E := E) (ψ := ψ) hLr hP hν
  have hXm : Measurable X := measurable_testX hVm hE hψ
  have hYm : Measurable Y := measurable_testY hE hψ
  set c : ι → ℝ := fun i => P i ^ Exps.r γ / (Lr * ν i) with hc
  have hc0 : ∀ i, 0 < c i := fun i => by
    have := rpow_pos_of_pos (hP i) (Exps.r γ); have := hν i; simp only [hc]; positivity
  -- integrability of the difference
  have hsub0 : ∀ x, 0 ≤ V x - X x := fun x => by linarith [hXV x]
  have hGle : ∀ x, (V x - X x) ^ Exps.p γ ≤ V x ^ Exps.p γ := fun x =>
    rpow_le_rpow (hsub0 x) (by linarith [hX0 x]) hp.le
  have hint2 : Integrable fun x => (V x - X x) ^ Exps.p γ := by
    refine hVp.mono' ((hVm.sub hXm).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hsub0 x) _)]
    exact hGle x
  have hint : Integrable fun x => V x ^ Exps.p γ - (V x - X x) ^ Exps.p γ := hVp.sub hint2
  refine ⟨hint, ?_⟩
  set I := ∫ x, (V x ^ Exps.p γ - (V x - X x) ^ Exps.p γ) with hI
  have hG0 : ∀ x, 0 ≤ V x ^ Exps.p γ - (V x - X x) ^ Exps.p γ := fun x => by linarith [hGle x]
  have hI0 : 0 ≤ I := integral_nonneg hG0
  -- pointwise inequality, integrated
  have hpt : ∀ x, ENNReal.ofReal (Exps.p γ * V x * Y x) ≤
      ENNReal.ofReal (V x ^ Exps.p γ - (V x - X x) ^ Exps.p γ) +
        ENNReal.ofReal (γ * Y x ^ Exps.Q γ) := fun x => by
    rw [← ENNReal.ofReal_add (hG0 x) (mul_nonneg hγ.le (rpow_nonneg (hY0 x) _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_sub_rpow hγ (hV x) (hY0 x))
  have hlint := lintegral_mono (μ := (volume : Measure Plane)) hpt
  have hGm : Measurable fun x => ENNReal.ofReal (V x ^ Exps.p γ - (V x - X x) ^ Exps.p γ) :=
    ENNReal.measurable_ofReal.comp ((hVm.pow_const _).sub ((hVm.sub hXm).pow_const _))
  rw [lintegral_add_left hGm, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hG0)] at hlint
  have hind : ∀ (i : ι) (g : Plane → ℝ) x, ENNReal.ofReal ((E i).indicator g x) =
      (E i).indicator (fun x => ENNReal.ofReal (g x)) x := by
    intro i g x; by_cases hx : x ∈ E i <;> simp [hx]
  -- the left side
  have hA : ENNReal.ofReal (∑ i, Exps.p γ * P i ^ Exps.r γ * ν i / Lr) ≤
      ∫⁻ x, ENNReal.ofReal (Exps.p γ * V x * Y x) := by
    have heq : ∀ x, Exps.p γ * V x * Y x =
        ∑ i, (E i).indicator (fun x => Exps.p γ * c i * (V x * ψ i x ^ 2)) x := fun x => by
      simp only [hYdef, testY, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ E i
      · simp only [Set.indicator_of_mem hx, hc]; ring
      · simp [Set.indicator_of_notMem hx]
    simp_rw [heq]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := rpow_pos_of_pos (hP i) (Exps.r γ); have := hν i; positivity)]
    have hnn : ∀ i x, 0 ≤ (E i).indicator (fun x => Exps.p γ * c i * (V x * ψ i x ^ 2)) x :=
      fun i x => Set.indicator_nonneg (fun x _ => by
        have := hc0 i; have := hV x; positivity) x
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i _)]
    rw [lintegral_finsetSum Finset.univ (f := fun i x => ENNReal.ofReal ((E i).indicator
      (fun x => Exps.p γ * c i * (V x * ψ i x ^ 2)) x)) fun i _ => ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (hVm.mul ((hψ i).pow_const 2))).indicator (hE i))]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [hind i]
    rw [lintegral_indicator (hE i)]
    have hpc : 0 ≤ Exps.p γ * c i := by have := hc0 i; positivity
    simp_rw [ENNReal.ofReal_mul' (mul_nonneg (hV _) (sq_nonneg _))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have : Exps.p γ * P i ^ Exps.r γ * ν i / Lr = Exps.p γ * c i * ν i ^ 2 := by
      simp only [hc]; field_simp [(hν i).ne']
    rw [this, ENNReal.ofReal_mul hpc]
    gcongr
    exact h1 i
  -- the `Y^Q` term
  have hB : ∫⁻ x, ENNReal.ofReal (γ * Y x ^ Exps.Q γ) ≤
      ENNReal.ofReal (∑ i, γ * (P i ^ Exps.r γ * (L1v / Lr) ^ (1 / γ) / Lr)) := by
    have heq : ∀ x, γ * Y x ^ Exps.Q γ =
        ∑ i, (E i).indicator (fun x => γ * c i ^ Exps.Q γ * (ψ i x ^ 2) ^ Exps.Q γ) x :=
      fun x => by
      rw [hYdef, testY_rpow hγ hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ E i
      · simp only [Set.indicator_of_mem hx, hc]
        rw [mul_rpow (by have := rpow_pos_of_pos (hP i) (Exps.r γ); have := hν i; positivity)
          (sq_nonneg _)]
        ring
      · simp [Set.indicator_of_notMem hx]
    simp_rw [heq]
    have hnn : ∀ i x, 0 ≤ (E i).indicator
        (fun x => γ * c i ^ Exps.Q γ * (ψ i x ^ 2) ^ Exps.Q γ) x :=
      fun i x => Set.indicator_nonneg (fun x _ => by
        have := rpow_nonneg (hc0 i).le (Exps.Q γ)
        have := rpow_nonneg (sq_nonneg (ψ i x)) (Exps.Q γ)
        positivity) x
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i _)]
    rw [lintegral_finsetSum Finset.univ (f := fun i x => ENNReal.ofReal ((E i).indicator
      (fun x => γ * c i ^ Exps.Q γ * (ψ i x ^ 2) ^ Exps.Q γ) x)) fun i _ =>
      ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (((hψ i).pow_const 2).pow_const _)).indicator (hE i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        have := rpow_pos_of_pos (hP i) (Exps.r γ)
        have := rpow_nonneg hL1 (1 / γ)
        positivity)]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [hind i]
    rw [lintegral_indicator (hE i)]
    have hk : 0 ≤ γ * c i ^ Exps.Q γ := mul_nonneg hγ.le (rpow_nonneg (hc0 i).le _)
    simp_rw [ENNReal.ofReal_mul hk]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (γ * c i ^ Exps.Q γ) * ∫⁻ x in E i, ENNReal.ofReal ((ψ i x ^ 2) ^ Exps.Q γ)
        ≤ ENNReal.ofReal (γ * c i ^ Exps.Q γ) *
            ENNReal.ofReal ((L1v / P i ^ Exps.r γ) ^ (1 / γ) * ν i ^ Exps.Q γ) :=
          by gcongr; exact h2 i
      _ = _ := by
        rw [← ENNReal.ofReal_mul hk, mul_assoc, coeff_rpow_identity hγ hLr hL1 (hP i) (hν i)]
  -- combine
  have htot := hA.trans (hlint.trans (add_le_add le_rfl hB))
  rw [← ENNReal.ofReal_add hI0 (Finset.sum_nonneg fun i _ => by
      have := rpow_pos_of_pos (hP i) (Exps.r γ)
      have := rpow_nonneg hL1 (1 / γ)
      positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hI0 (Finset.sum_nonneg fun i _ => by
      have := rpow_pos_of_pos (hP i) (Exps.r γ)
      have := rpow_nonneg hL1 (1 / γ)
      positivity))] at htot
  have : ∑ i, P i ^ Exps.r γ * (Exps.p γ * ν i - γ * (L1v / Lr) ^ (1 / γ)) =
      Lr * (∑ i, Exps.p γ * P i ^ Exps.r γ * ν i / Lr -
        ∑ i, γ * (P i ^ Exps.r γ * (L1v / Lr) ^ (1 / γ) / Lr)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) hLr.le

end Budget

end LTFixedRank
