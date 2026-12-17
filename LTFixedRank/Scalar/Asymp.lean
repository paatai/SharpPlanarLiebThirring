import LTFixedRank.Scalar.LowerBound
import LTFixedRank.Scalar.UpperBound

/-!
# The asymptotics `L₁^{1/p} ∼ Q/(4πe)` as `γ → 0⁺`

Upper half: `L1_asymp_upper` (from `L₁^{1/p} ≤ ‖G₁‖_Q`). Lower half: the test functions
`A g_ε(-log(|x|² + e^{-4A})/(2A))`, `A = Q/2`, with the profile
`g_ε(t) = ∫₀ᵗ θ(s/ε) θ((1-s)/ε) ds` (slope `≤ 1`, plateau value `≥ 1 - 2ε`), have form energy
`≤ πQ + C` and `‖f‖²_{2Q} ≥ (Q/2)² (1-2ε)² e^{-1}`.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

namespace LowerBound

/-! ### The slope-one profile -/

/-- `ψ_ε(s) = θ(s/ε) θ((1-s)/ε)`. -/
def psi (ε s : ℝ) : ℝ := smoothTransition (s / ε) * smoothTransition ((1 - s) / ε)

variable {ε : ℝ}

lemma contDiff_psi : ContDiff ℝ (⊤ : ℕ∞) (psi ε) :=
  (smoothTransition.contDiff.comp (contDiff_id.div_const ε)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

lemma continuous_psi : Continuous (psi ε) := contDiff_psi.continuous

lemma psi_nonneg (s : ℝ) : 0 ≤ psi ε s :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma psi_le_one (s : ℝ) : psi ε s ≤ 1 :=
  (mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _) (smoothTransition.nonneg _)
    zero_le_one).trans_eq (one_mul 1)

lemma psi_eq_zero (hε : 0 < ε) {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : psi ε s = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hs
  unfold psi
  rcases hs with h | h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hε.le), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := (1 - s) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

lemma psi_eq_zero_of_nonpos (hε : 0 < ε) {s : ℝ} (hs : s ≤ 0) : psi ε s = 0 := by
  unfold psi
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le), zero_mul]

lemma psi_eq_zero_of_one_le (hε : 0 < ε) {s : ℝ} (hs : 1 ≤ s) : psi ε s = 0 := by
  unfold psi
  rw [smoothTransition.zero_of_nonpos (x := (1 - s) / ε)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

lemma psi_eq_one (hε : 0 < ε) {s : ℝ} (h1 : ε ≤ s) (h2 : s ≤ 1 - ε) : psi ε s = 1 := by
  unfold psi
  rw [smoothTransition.one_of_one_le ((one_le_div hε).2 h1),
    smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)), mul_one]

/-- `g_ε(t) = ∫₀ᵗ ψ_ε`. -/
def gEps (ε t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, psi ε s

lemma hasDerivAt_gEps (t : ℝ) : HasDerivAt (gEps ε) (psi ε t) t :=
  (continuous_psi.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma deriv_gEps : deriv (gEps ε) = psi ε := funext fun t => (hasDerivAt_gEps t).deriv

lemma contDiff_gEps : ContDiff ℝ (⊤ : ℕ∞) (gEps ε) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hasDerivAt_gEps t).differentiableAt, deriv_gEps (ε := ε) ▸ contDiff_psi⟩

lemma gEps_eq_zero (hε : 0 < ε) {t : ℝ} (ht : t ≤ 0) : gEps ε t = 0 := by
  unfold gEps
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_)]
  · simp
  · rw [uIcc_of_ge ht] at hs
    exact psi_eq_zero_of_nonpos hε hs.2

lemma gEps_eq_one (hε : 0 < ε) {t : ℝ} (ht : 1 ≤ t) : gEps ε t = gEps ε 1 := by
  unfold gEps
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (continuous_psi.intervalIntegrable _ _) (continuous_psi.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (a := 1) (b := t) (g := fun _ => (0 : ℝ)) (fun s hs => ?_)]
  · simp
  · rw [uIcc_of_le ht] at hs
    exact psi_eq_zero_of_one_le hε hs.1

lemma gEps_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ gEps ε t := by
  rcases le_total t 0 with ht | ht
  · rw [gEps_eq_zero hε ht]
  · exact intervalIntegral.integral_nonneg ht fun s _ => psi_nonneg s

lemma gEps_one_ge (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 1 - 2 * ε ≤ gEps ε 1 := by
  unfold gEps
  calc 1 - 2 * ε = ∫ s in ε..(1 - ε), (1 : ℝ) := by simp; ring
    _ = ∫ s in ε..(1 - ε), psi ε s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith)] at hs
        exact (psi_eq_one hε hs.1 hs.2).symm
    _ ≤ ∫ s in (0 : ℝ)..1, psi ε s :=
        intervalIntegral.integral_mono_interval hε.le (by linarith) (by linarith)
          (Eventually.of_forall fun s => psi_nonneg s) (continuous_psi.intervalIntegrable _ _)

/-- The slope-one profile `g_ε`. -/
def epsProfile (ε : ℝ) (hε : 0 < ε) : Profile where
  g := gEps ε
  M := 1
  contDiff := contDiff_gEps
  zero_of_nonpos _ h := gEps_eq_zero hε h
  eq_of_one_le _ h := gEps_eq_one hε h
  nonneg := gEps_nonneg hε
  deriv_le t := by
    rw [deriv_gEps, abs_of_nonneg (psi_nonneg t)]; exact psi_le_one t
  deriv_eq_zero t h := by rw [deriv_gEps]; exact psi_eq_zero hε h

/-! ### Estimates for a general profile at `A = Q/2` -/

variable {P : Profile} {A : ℝ}

lemma massSq_testFn_le (hA : 0 < A) :
    massSq (testFn P A) ≤ P.M ^ 2 * ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2 := by
  obtain ⟨Cl, -, hCl⟩ := integral_logPlus_rpow_le
  obtain ⟨hKint, -⟩ := hCl 2 (by norm_num)
  simp only [rpow_two] at hKint
  unfold massSq
  rw [← integral_const_mul]
  have hae : ∀ᵐ x : Plane, x ≠ 0 := by
    rw [ae_iff]; simp
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hKint.const_mul _) ?_
  filter_upwards [hae] with x hx
  have h := testFn_le_logPlus (P := P) hA hx
  have h0 := testFn_nonneg (P := P) hA x
  calc testFn P A x ^ 2 ≤ (P.M * max 0 (log ‖x‖⁻¹)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = P.M ^ 2 * max 0 (log ‖x‖⁻¹) ^ 2 := by ring

lemma rpow_integral_testFn_ge {Q : ℝ} (hQ : 2 ≤ Q) :
    (Q / 2 * P.g 1) ^ 2 / exp 1 ≤ (∫ x, |testFn P (Q / 2) x| ^ (2 * Q)) ^ (1 / Q) := by
  set A := Q / 2
  have hA : 1 ≤ A := by simp only [A]; linarith
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hg1 := P.nonneg 1
  have hfmem := testFn_mem (P := P) hA0
  have hball : ∀ x ∈ ball (0 : Plane) (rho A), |testFn P A x| ^ (2 * Q) = (A * P.g 1) ^ (2 * Q) := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [testFn_eq_A (P := P) hA hx, abs_of_nonneg (by positivity)]
  have hint := integrable_abs_rpow hfmem (show 0 < 2 * Q by linarith)
  have hN : (A * P.g 1) ^ (2 * Q) * (π * rho A ^ 2) ≤ ∫ x, |testFn P A x| ^ (2 * Q) := by
    calc (A * P.g 1) ^ (2 * Q) * (π * rho A ^ 2)
        = ∫ x in ball (0 : Plane) (rho A), (A * P.g 1) ^ (2 * Q) := by
          rw [setIntegral_const, volume_real_ball_plane' 0 rho_pos, smul_eq_mul, mul_comm]
      _ = ∫ x in ball (0 : Plane) (rho A), |testFn P A x| ^ (2 * Q) :=
          (setIntegral_congr_fun measurableSet_ball fun x hx => (hball x hx).symm)
      _ ≤ ∫ x, |testFn P A x| ^ (2 * Q) :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity)
  refine le_trans ?_ (rpow_le_rpow (by positivity) hN (by positivity))
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    show 2 * Q * (1 / Q) = (2 : ℝ) by field_simp, rpow_two, rho_sq]
  have hpr : π * (exp (-(2 * A)) / 2) = (π / 2) * exp (-Q) := by
    simp only [A]; ring_nf
  rw [hpr, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul,
    show -Q * (1 / Q) = -1 by field_simp]
  have h1 : 1 ≤ (π / 2) ^ (1 / Q) := one_le_rpow (by linarith [pi_gt_three]) (by positivity)
  rw [exp_neg, div_eq_mul_inv]
  have : 0 ≤ (A * P.g 1) ^ 2 * (exp 1)⁻¹ := by positivity
  calc (A * P.g 1) ^ 2 * (exp 1)⁻¹ = (A * P.g 1) ^ 2 * (1 * (exp 1)⁻¹) := by ring
    _ ≤ (A * P.g 1) ^ 2 * ((π / 2) ^ (1 / Q) * (exp 1)⁻¹) := by gcongr

end LowerBound

open LowerBound

/-- Quantitative lower bound: for `0 < ε ≤ 1/2` and `0 < γ ≤ 1`,
`L₁^{1/p} / (Q/(4πe)) ≥ (1-2ε)² · πQ / (πQ + C)` with `C = π log 2 + ∫ log₊²(1/|x|)`. -/
theorem L1_ratio_ge {ε γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (1 - 2 * ε) ^ 2 * (π * Exps.Q γ /
        (π * Exps.Q γ + (π * log 2 + ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2))) ≤
      L1 γ ^ (1 / Exps.p γ) / (Exps.Q γ / (4 * π * exp 1)) := by
  set Q := Exps.Q γ
  set K := ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2
  have hK0 : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hQ2 : 2 ≤ Q := by
    have := Exps.Q_sub_one hγ
    have : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    linarith
  have hQ0 : 0 < Q := by linarith
  set P := epsProfile ε hε
  set A := Q / 2
  have hA : 1 ≤ A := by simp only [A]; linarith
  have hA0 : 0 < A := by linarith
  have hg1 : 1 - 2 * ε ≤ P.g 1 := gEps_one_ge hε hε2
  have hg10 : 0 ≤ 1 - 2 * ε := by linarith
  -- energy
  have hgrad : gradSq (testFn P A) ≤ 2 * π * 1 ^ 2 * (A + log 2 / 2) :=
    gradSq_testFn_le' (P := P) hA
  have hmass : massSq (testFn P A) ≤ 1 ^ 2 * K := massSq_testFn_le (P := P) hA0
  set C := π * log 2 + K
  have hC : 0 ≤ C := by have := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hE : gradSq (testFn P A) + massSq (testFn P A) ≤ π * Q + C := by
    simp only [A, C] at hgrad hmass ⊢; nlinarith
  have hEpos : 0 < π * Q + C := by positivity
  -- `N^{1/Q}` and `(scalar)` at one
  have hN := rpow_integral_testFn_ge (P := P) hQ2
  have hgn := scalar_gn_one hγ (testFn_mem (P := P) hA0)
  have hL0 : 0 ≤ L1 γ ^ (1 / Exps.p γ) := rpow_nonneg ENNReal.toReal_nonneg _
  have hkey : (Q / 2 * (1 - 2 * ε)) ^ 2 / exp 1 ≤ L1 γ ^ (1 / Exps.p γ) * (π * Q + C) := by
    calc (Q / 2 * (1 - 2 * ε)) ^ 2 / exp 1 ≤ (Q / 2 * P.g 1) ^ 2 / exp 1 := by gcongr
      _ ≤ _ := hN
      _ ≤ _ := hgn
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hL0
  rw [le_div_iff₀ (by positivity)]
  have e : (1 - 2 * ε) ^ 2 * (π * Q / (π * Q + C)) * (Q / (4 * π * exp 1)) * (π * Q + C) =
      (Q / 2 * (1 - 2 * ε)) ^ 2 / exp 1 := by
    field_simp; ring
  have : (1 - 2 * ε) ^ 2 * (π * Q / (π * Q + C)) * (Q / (4 * π * exp 1)) * (π * Q + C) ≤
      L1 γ ^ (1 / Exps.p γ) * (π * Q + C) := e ▸ hkey
  exact le_of_mul_le_mul_right this hEpos

/-- **`L₁^{1/p} ∼ Q/(4πe)`** as `γ → 0⁺`. -/
theorem L1_asymp_proof :
    Tendsto (fun γ => L1 γ ^ (1 / Exps.p γ) / (Exps.Q γ / (4 * π * exp 1))) (𝓝[>] 0) (𝓝 1) := by
  set K := ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2
  set C := π * log 2 + K
  have hK0 : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := by have := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower half
    rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hγ : 0 < γ := hγ
      refine lt_of_lt_of_le ha0 (div_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) ?_)
      exact div_nonneg (Exps.Q_pos hγ).le (by positivity)
    set t := (1 + a) / 2
    have ht1 : t < 1 := by simp only [t]; linarith
    have hat : a < t := by simp only [t]; linarith
    have ht0 : 0 < t := by simp only [t]; linarith
    set ε := (1 - √t) / 2
    have hst : √t < 1 := by rw [sqrt_lt' one_pos]; linarith
    have hε : 0 < ε := by simp only [ε]; linarith
    have hε2 : ε ≤ 1 / 2 := by simp only [ε]; linarith [sqrt_nonneg t]
    have h12 : (1 - 2 * ε) ^ 2 = t := by
      simp only [ε]; rw [show 1 - 2 * ((1 - √t) / 2) = √t by ring, sq_sqrt ht0.le]
    -- `πQ/(πQ+C) → 1`
    have hlim : Tendsto (fun γ => π * Exps.Q γ / (π * Exps.Q γ + C)) (𝓝[>] 0) (𝓝 1) := by
      have hQ := tendsto_Q_nhdsGT
      have h1 : Tendsto (fun γ => C / (π * Exps.Q γ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hQ.const_mul_atTop pi_pos)
      have h2 : Tendsto (fun γ => 1 / (1 + C / (π * Exps.Q γ))) (𝓝[>] 0) (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
      rw [add_zero, div_one] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hQ0 : 0 < Exps.Q γ := Exps.Q_pos hγ
      field_simp
    have hev := hlim.eventually (Ioi_mem_nhds (show a / t < 1 by rw [div_lt_one ht0]; exact hat))
    filter_upwards [hev, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with γ hγ hγ0 hγ1
    have hγ0 : 0 < γ := hγ0
    have hr := L1_ratio_ge hε hε2 hγ0 hγ1.2.le
    rw [h12] at hr
    have : a < t * (π * Exps.Q γ / (π * Exps.Q γ + C)) := by
      have := (div_lt_iff₀' ht0).1 hγ
      linarith
    exact lt_of_lt_of_le this hr
  · -- upper half
    filter_upwards [L1_asymp_upper ((b - 1) / 2) (by linarith)] with γ hγ
    linarith

end LTFixedRank
