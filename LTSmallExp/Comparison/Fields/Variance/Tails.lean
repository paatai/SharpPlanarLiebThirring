import LTSmallExp.Comparison.Fields.Variance.Groups
import LTSmallExp.Comparison.Fields.Variance.Density
import LTSmallExp.Selection.Asymp

/-!
# The tail estimate (tails) for fast sites

Proof of `tails_sites` (paper, lines 1262–1265). Group the sites with `h = log 2`, so that
`R_j = e^{-(m_j+1)h}` satisfies `1/(2a_j) ≤ R_j < 1/a_j`, and split the plane around each site
into the annuli `A_{j,l} = {l ≤ a_j |y − x_j| < l + 1}`. On `A_{j,l}` the weight is at most
`4 e^{-1/g} a_j² e^{-10⁴ l}`, and `A_{j,l} ⊆ B(x_j, L R_j)` with `L = 2(l+1)`.

On `B(x_j, L R_j)` write `f = P_j f + r_j f`. The affine part stays within `2 L R_j |∇P_j f|` of
its core mean `∫ P_j f ρ_j = A_j f − ∫ r_j f ρ_j`, and the remainder is controlled by (A1) at
`L`; the core mean of the remainder by (A1) at `1` and Hölder against `ρ_j`, and `R_j² |∇P_j f|²`
by (A3). This gives, for every `l`,
`Σ_j ∫_{A_{j,l}} σ_j f² ≤ e^{-1/g} Γ g^{-C} e^{-9000 l} (Σ_j |A_j f|² + E_0 + E_l)`
with `E_l = ∫_{⋃_j B(x_j, 10(l+2)/a_j)} |∇f|²`, first for test functions and then on `H¹` by
density (`integral_mul_sq_le_of_test`). Summing over `l` and absorbing `3 Γ g^{-C}` into
`e^{-1/(2g)}` proves (tails) with `c = 1/2`.

## Main statements
* `integral_ball_sq_le`: the estimate on one disk `B(x, L R)`.
* `annulus`, `hasSum_integral_annulus`: the annuli around a site.
* `exists_annulus_test`: the bound for one annulus index, for test functions.
* `exists_annulus_H1`: the same bound on `H¹`.
* `tails_sites_proof`: (tails) for families of fast sites.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank AffineApprox

/-! ### One disk -/

/-- **One disk.** For a probability density `ρ` supported in `B(x, R)`, `L ≥ 1` and a test
function `f`, with `A = ∫ f ρ`, `A_r = ∫ r ρ` (`r` the affine remainder at scale `R`) and
`b = R |∇(φ_R * f)(x)|`:
`∫_{B(x, LR)} f² ≤ π (LR)² (6 (A² + A_r²) + 24 L² b² + 2 (⨍_{B(x, LR)} |r|^{2Q})^{1/Q})`. -/
theorem integral_ball_sq_le {g : ℝ} (hg : 0 < g) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L)
    {x : Plane} {ρ : Plane → ℝ} (hρ : IsProbDensity ρ (ball x R)) {f : Plane → ℝ}
    (hf : f ∈ LTFixedRank.testFunctions) :
    ∫ y in ball x (L * R), f y ^ 2 ≤
      Real.pi * (L * R) ^ 2 *
        (6 * ((∫ y, f y * ρ y) ^ 2 + (∫ y, affineRem R x f y * ρ y) ^ 2) +
          24 * L ^ 2 * (R * ‖fderiv ℝ (smoothOp R f) x‖) ^ 2 +
          2 * (⨍ y in ball x (L * R), |affineRem R x f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹) := by
  set lam := fderiv ℝ (smoothOp R f) x with hlam
  set P : Plane → ℝ := affineApprox R x f with hP
  set r : Plane → ℝ := affineRem R x f with hr
  set A := ∫ y, f y * ρ y with hA
  set Ar := ∫ y, r y * ρ y with hAr
  set b := R * ‖lam‖ with hb
  set T := (⨍ y in ball x (L * R), |r y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ with hT
  have hLR : 0 < L * R := by positivity
  have hρL : IsProbDensity ρ (ball x (L * R)) :=
    ⟨hρ.measurable, hρ.nonneg, hρ.integral_eq_one,
      hρ.support_subset.trans (ball_subset_ball (by nlinarith))⟩
  have hrc : Continuous r := continuous_affineRem hf
  have hPc : Continuous P := by
    show Continuous fun y => smoothOp R f x + lam (y - x)
    exact continuous_const.add (lam.continuous.comp (continuous_id.sub continuous_const))
  have hfP : ∀ y, f y = P y + r y := fun y => by
    show f y = affineApprox R x f y + (f y - affineApprox R x f y)
    ring
  have hint : ∀ {F : Plane → ℝ}, Continuous F → Integrable fun y => F y * ρ y := fun hF => by
    obtain ⟨K, hK⟩ := exists_abs_le_on_ball hF x R
    exact hρ.integrable_mul hF.aestronglyMeasurable hK
  have intOn : ∀ {F : Plane → ℝ}, Continuous F → IntegrableOn F (ball x (L * R)) := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall x (L * R))).mono_set
      ball_subset_closedBall
  have hAP : ∫ y, P y * ρ y = A - Ar := by
    have e : A = ∫ y, (P y * ρ y + r y * ρ y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; rw [hfP y]; ring)
    rw [integral_add (hint hPc) (hint hrc)] at e
    linarith
  have hosc : ∀ y ∈ ball x (L * R), ∀ y' ∈ ball x (L * R), |P y - P y'| ≤ 2 * L * b := by
    intro y hy y' hy'
    have e : P y - P y' = lam (y - y') := by
      show smoothOp R f x + lam (y - x) - (smoothOp R f x + lam (y' - x)) = lam (y - y')
      rw [show y - y' = (y - x) - (y' - x) by abel, map_sub lam (y - x) (y' - x)]
      ring
    rw [e, ← Real.norm_eq_abs]
    have hd : ‖y - y'‖ ≤ 2 * (L * R) := by
      rw [← dist_eq_norm]
      have := dist_triangle_right y y' x
      rw [mem_ball] at hy hy'
      linarith
    calc ‖lam (y - y')‖ ≤ ‖lam‖ * ‖y - y'‖ := lam.le_opNorm _
      _ ≤ ‖lam‖ * (2 * (L * R)) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = 2 * L * b := by rw [hb]; ring
  have hb0 : 0 ≤ b := by positivity
  have hmono : ∫ y in ball x (L * R), f y ^ 2 ≤
      ∫ y in ball x (L * R), (6 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2) + 2 * r y ^ 2) := by
    refine setIntegral_mono_on (intOn (hf.1.continuous.pow 2))
      (intOn (continuous_const.add (continuous_const.mul (hrc.pow 2)))) measurableSet_ball
      fun y hy => ?_
    have h1 : |P y - ∫ y', P y' * ρ y'| ≤ 2 * L * b := hρL.abs_sub_integral_le (hint hPc) hosc hy
    rw [hAP] at h1
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    have h2 : |P y| ≤ |A| + |Ar| + 2 * L * b :=
      abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self Ar],
        by linarith [le_abs_self A, neg_abs_le Ar]⟩
    have h3 : P y ^ 2 ≤ 3 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2) := by
      have h4 : P y ^ 2 ≤ (|A| + |Ar| + 2 * L * b) ^ 2 := by
        rw [← sq_abs (P y)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [sq_abs A, sq_abs Ar, sq_nonneg (|A| - |Ar|), sq_nonneg (|A| - 2 * L * b),
        sq_nonneg (|Ar| - 2 * L * b)]
    rw [hfP y]
    nlinarith [sq_nonneg (P y - r y)]
  have hB : (volume (ball x (L * R))).toReal = Real.pi * (L * R) ^ 2 :=
    volume_ball_toReal x hLR.le
  have hcalc : ∫ y in ball x (L * R), (6 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2) + 2 * r y ^ 2) =
      Real.pi * (L * R) ^ 2 * (6 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2)) +
        2 * ∫ y in ball x (L * R), r y ^ 2 := by
    rw [integral_add (f := fun _ => 6 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2))
      (g := fun y => 2 * r y ^ 2) (intOn continuous_const)
      (intOn (continuous_const.mul (hrc.pow 2))),
      integral_const_mul (μ := volume.restrict (ball x (L * R))) (2 : ℝ) (fun y => r y ^ 2)]
    simp only [setIntegral_const, Measure.real, smul_eq_mul]
    rw [hB]
  have havg : ∫ y in ball x (L * R), r y ^ 2 ≤ Real.pi * (L * R) ^ 2 * T := by
    have h1 := setAverage_sq_le hg hrc x hLR
    rw [setAverage_ball_eq _ x hLR.le] at h1
    have hpos : 0 < Real.pi * (L * R) ^ 2 := by positivity
    rwa [inv_mul_le_iff₀ hpos] at h1
  calc ∫ y in ball x (L * R), f y ^ 2 ≤ _ := hmono
    _ = _ := hcalc
    _ ≤ Real.pi * (L * R) ^ 2 * (6 * (A ^ 2 + Ar ^ 2 + 4 * L ^ 2 * b ^ 2)) +
        2 * (Real.pi * (L * R) ^ 2 * T) := by linarith
    _ = _ := by ring

/-! ### Annuli around a site -/

/-- The annulus `{l ≤ a |y − c| < l + 1}`. -/
def annulus (c : Plane) (a : ℝ) (l : ℕ) : Set Plane :=
  {y | (l : ℝ) ≤ a * dist y c ∧ a * dist y c < l + 1}

theorem measurableSet_annulus (c : Plane) (a : ℝ) (l : ℕ) : MeasurableSet (annulus c a l) := by
  have hm : Measurable fun y : Plane => a * dist y c :=
    measurable_const.mul (measurable_id.dist measurable_const)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem pairwise_disjoint_annulus (c : Plane) (a : ℝ) :
    Pairwise (Disjoint on fun l : ℕ => annulus c a l) := by
  intro l l' hll'
  refine Set.disjoint_left.2 fun y hy hy' => hll' ?_
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨h1', h2'⟩ := hy'
  have e1 : l < l' + 1 := by exact_mod_cast h1.trans_lt h2'
  have e2 : l' < l + 1 := by exact_mod_cast h1'.trans_lt h2
  omega

theorem iUnion_annulus (c : Plane) {a : ℝ} (ha : 0 < a) : (⋃ l : ℕ, annulus c a l) = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.2 ⟨⌊a * dist y c⌋₊, ?_, ?_⟩
  · exact Nat.floor_le (by positivity)
  · exact Nat.lt_floor_add_one _

theorem hasSum_integral_annulus {F : Plane → ℝ} (hF : Integrable F) (c : Plane) {a : ℝ}
    (ha : 0 < a) : HasSum (fun l : ℕ => ∫ y in annulus c a l, F y) (∫ y, F y) := by
  have h := hasSum_integral_iUnion (measurableSet_annulus c a) (pairwise_disjoint_annulus c a)
    hF.integrableOn
  rwa [iUnion_annulus c ha, Measure.restrict_univ] at h

theorem annulus_subset_ball {c : Plane} {a : ℝ} (ha : 0 < a) (l : ℕ) :
    annulus c a l ⊆ ball c ((l + 1) / a) := by
  intro y hy
  rw [mem_ball, lt_div_iff₀ ha, mul_comm]
  exact hy.2

/-! ### Constants -/

/-- `e^{-10⁴ l} (2(l+1))^N ≤ K e^{-9000 l}` for all `l`. -/
theorem exists_exp_mul_rpow_le (N : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ,
    Real.exp (-(10 ^ 4 * l)) * (2 * (l + 1)) ^ N ≤ K * Real.exp (-(9000 * l)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N 1000 (by norm_num)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := ht.bddAbove_range
  refine ⟨2 ^ N * Real.exp 1000 * max K 1, by positivity, fun l => ?_⟩
  have h1 : ((l : ℝ) + 1) ^ N * Real.exp (-1000 * ((l : ℝ) + 1)) ≤ max K 1 :=
    (hK ⟨l, rfl⟩).trans (le_max_left _ _)
  have e : Real.exp (-(10 ^ 4 * (l : ℝ))) * (2 * ((l : ℝ) + 1)) ^ N =
      2 ^ N * Real.exp 1000 * (((l : ℝ) + 1) ^ N * Real.exp (-1000 * ((l : ℝ) + 1))) *
        Real.exp (-(9000 * l)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e' : Real.exp (-(10 ^ 4 * (l : ℝ))) =
        Real.exp 1000 * Real.exp (-1000 * ((l : ℝ) + 1)) * Real.exp (-(9000 * l)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e']; ring
  rw [e]
  have h2 : 0 ≤ 2 ^ N * Real.exp 1000 := by positivity
  have h3 : 0 ≤ Real.exp (-(9000 * (l : ℝ))) := (Real.exp_pos _).le
  calc 2 ^ N * Real.exp 1000 * (((l : ℝ) + 1) ^ N * Real.exp (-1000 * ((l : ℝ) + 1))) *
        Real.exp (-(9000 * l))
      ≤ 2 ^ N * Real.exp 1000 * max K 1 * Real.exp (-(9000 * l)) := by gcongr

theorem integrable_norm_fderiv_sq {f : Plane → ℝ} (hf : f ∈ LTFixedRank.testFunctions) :
    Integrable fun y => ‖fderiv ℝ f y‖ ^ 2 := by
  have hc : HasCompactSupport fun y => ‖fderiv ℝ f y‖ ^ 2 :=
    (hf.2.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact ((hf.1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport hc

theorem setIntegral_norm_fderiv_sq_mono {f : Plane → ℝ} (hf : f ∈ LTFixedRank.testFunctions)
    {S T : Set Plane} (hST : S ⊆ T) :
    ∫ y in S, ‖fderiv ℝ f y‖ ^ 2 ≤ ∫ y in T, ‖fderiv ℝ f y‖ ^ 2 :=
  setIntegral_mono_set (integrable_norm_fderiv_sq hf).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hST)

theorem setAverage_abs_rpow_nonneg (S : Set Plane) (F : Plane → ℝ) (q e : ℝ) :
    0 ≤ (⨍ y in S, |F y| ^ q) ^ e :=
  Real.rpow_nonneg (average_nonneg fun y => by positivity) _

/-! ### One annulus -/

/-- The radius `R = e^{-(m+1) log 2}` of the group `m = ⌊log a / log 2⌋` of a momentum `a`:
`1/(2a) ≤ R < 1/a`. -/
def siteRad (a : ℝ) : ℝ := groupRad (Real.log 2) (groupIdx (Real.log 2) a)

theorem siteRad_pos (a : ℝ) : 0 < siteRad a := groupRad_pos _ _

theorem mul_siteRad_lt {a : ℝ} (ha : 0 < a) : a * siteRad a < 1 :=
  mul_groupRad_groupIdx_lt (Real.log_pos one_lt_two) ha

theorem le_mul_siteRad {a : ℝ} (ha : 0 < a) : 1 / 2 ≤ a * siteRad a :=
  le_mul_groupRad_log_two ha

/-- **One annulus.** For a site `x` with momentum `a`, `1/(2a) ≤ R < 1/a`, a probability density
`ρ` supported in `B(x, R)` with `‖ρ‖_p ≤ C₁ R^{-2/Q}`, a weight
`0 ≤ σ ≤ 4 e^{-1/g} a² e^{-10⁴ a |y − x|}` and `L = 2(l+1)`:
`∫_{A_l} σ f² ≤ 4π e^{-1/g} e^{-10⁴ l} L² (6 A² + 24 C₁ T_1 + 24 L² b² + 2 T_L)`, with
`A = ∫ f ρ`, `b = R |∇(φ_R * f)(x)|` and `T_L = (⨍_{B(x, LR)} |r f|^{2Q})^{1/Q}`. -/
theorem integral_annulus_le {g C₁ : ℝ} (hg : 0 < g) (hC₁ : 0 ≤ C₁) {x : Plane} {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (haR : a * R < 1) (haR' : 1 / 2 ≤ a * R) {ρ σ : Plane → ℝ}
    (hρ : IsProbDensity ρ (ball x R))
    (hρp : eLpNorm ρ (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / Exps.Q g)))
    (hσm : Measurable σ) (hσ0 : ∀ y, 0 ≤ σ y)
    (hσle : ∀ y, σ y ≤ 4 * Real.exp (-(1 / g)) * a ^ 2 * Real.exp (-(10 ^ 4 * a * dist y x)))
    (l : ℕ) {f : Plane → ℝ} (hf : f ∈ LTFixedRank.testFunctions) :
    ∫ y in annulus x a l, σ y * f y ^ 2 ≤
      4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * l)) * (2 * ((l : ℝ) + 1)) ^ 2 *
        (6 * (∫ y, f y * ρ y) ^ 2 +
          24 * C₁ * (⨍ y in ball x R, |affineRem R x f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ +
          24 * (2 * ((l : ℝ) + 1)) ^ 2 * (R * ‖fderiv ℝ (smoothOp R f) x‖) ^ 2 +
          2 * (⨍ y in ball x (2 * ((l : ℝ) + 1) * R), |affineRem R x f y| ^ (2 * Exps.Q g)) ^
            (Exps.Q g)⁻¹) := by
  set L : ℝ := 2 * ((l : ℝ) + 1) with hL
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hL1 : 1 ≤ L := by linarith
  set c := 4 * Real.exp (-(1 / g)) * a ^ 2 * Real.exp (-(10 ^ 4 * (l : ℝ))) with hc
  have hc0 : 0 ≤ c := by positivity
  have hM : ∀ y, σ y ≤ 4 * Real.exp (-(1 / g)) * a ^ 2 := fun y => by
    have h1 : Real.exp (-(10 ^ 4 * a * dist y x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := dist_nonneg (x := y) (y := x); nlinarith)
    have h4 : 0 ≤ 4 * Real.exp (-(1 / g)) * a ^ 2 := by positivity
    exact (hσle y).trans (mul_le_of_le_one_right h4 h1)
  have hfm : MemLp f 2 volume := memLp_of_mem hf 2
  have hint1 : Integrable fun y => σ y * f y ^ 2 := integrable_mul_sq_of_bounded hσm hσ0 hM hfm
  have hint2 : Integrable fun y => c * f y ^ 2 := hfm.integrable_sq.const_mul c
  have step1 : ∫ y in annulus x a l, σ y * f y ^ 2 ≤ ∫ y in annulus x a l, c * f y ^ 2 := by
    refine setIntegral_mono_on hint1.integrableOn hint2.integrableOn (measurableSet_annulus x a l)
      fun y hy => mul_le_mul_of_nonneg_right ((hσle y).trans ?_) (sq_nonneg _)
    have h1 : Real.exp (-(10 ^ 4 * a * dist y x)) ≤ Real.exp (-(10 ^ 4 * (l : ℝ))) :=
      Real.exp_le_exp.2 (by have := hy.1; nlinarith)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have step2 : ∫ y in annulus x a l, c * f y ^ 2 ≤ ∫ y in ball x (L * R), c * f y ^ 2 := by
    refine setIntegral_mono_set hint2.integrableOn
      (Eventually.of_forall fun y => by positivity)
      (Eventually.of_forall ((annulus_subset_ball ha l).trans (ball_subset_ball ?_)))
    rw [div_le_iff₀ ha]
    nlinarith
  have step3 := integral_ball_sq_le hg hR hL1 hρ hf
  have hrc := continuous_affineRem (R := R) (x := x) hf
  obtain ⟨K, hK⟩ := exists_abs_le_on_ball hrc x R
  have hi1 : Integrable fun y => affineRem R x f y * ρ y :=
    hρ.integrable_mul hrc.aestronglyMeasurable hK
  have hi2 : Integrable fun y => affineRem R x f y ^ 2 * ρ y :=
    hρ.integrable_mul (hrc.pow 2).aestronglyMeasurable (K := K ^ 2) fun y hy => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK y hy) 2
  have hAr := (hρ.sq_integral_le hi1 hi2).trans (integral_sq_mul_le hg hR hC₁ hρ hρp hrc)
  have hT1 := setAverage_abs_rpow_nonneg (ball x R) (affineRem R x f) (2 * Exps.Q g)
    (Exps.Q g)⁻¹
  have hTL := setAverage_abs_rpow_nonneg (ball x (L * R)) (affineRem R x f) (2 * Exps.Q g)
    (Exps.Q g)⁻¹
  have hcπ : c * (Real.pi * (L * R) ^ 2) ≤
      4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) * L ^ 2 := by
    have h1 : (a * R) ^ 2 ≤ 1 := by nlinarith
    calc c * (Real.pi * (L * R) ^ 2) =
        4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) * L ^ 2 * (a * R) ^ 2 := by
          rw [hc]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
  calc ∫ y in annulus x a l, σ y * f y ^ 2 ≤ c * ∫ y in ball x (L * R), f y ^ 2 :=
        step1.trans (step2.trans_eq (integral_const_mul c fun y => f y ^ 2))
    _ ≤ c * (Real.pi * (L * R) ^ 2 *
        (6 * ((∫ y, f y * ρ y) ^ 2 + (∫ y, affineRem R x f y * ρ y) ^ 2) +
          24 * L ^ 2 * (R * ‖fderiv ℝ (smoothOp R f) x‖) ^ 2 +
          2 * (⨍ y in ball x (L * R), |affineRem R x f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹)) :=
        mul_le_mul_of_nonneg_left step3 hc0
    _ = (c * (Real.pi * (L * R) ^ 2)) *
        (6 * ((∫ y, f y * ρ y) ^ 2 + (∫ y, affineRem R x f y * ρ y) ^ 2) +
          24 * L ^ 2 * (R * ‖fderiv ℝ (smoothOp R f) x‖) ^ 2 +
          2 * (⨍ y in ball x (L * R), |affineRem R x f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹) := by
        ring
    _ ≤ _ := by
        refine mul_le_mul hcπ ?_ (by positivity) (by positivity)
        linarith

/-! ### One annulus index, for test functions -/

/-- **One annulus index.** There are `Γ, C > 0` such that for `0 < g ≤ 1` with
`e^{-β/g} ≤ 1/4`, every family of fast sites, weights
`0 ≤ σ_j ≤ 4 e^{-1/g} a_j² e^{-10⁴ a_j |y − x_j|}`, every `l` and every test function `f`:
`Σ_j ∫_{A_{j,l}} σ_j f² ≤ e^{-1/g} Γ g^{-C} e^{-9000 l} (Σ_j |A_j f|² + E_0 + E_l)` with
`E_l = ∫_{⋃_j B(x_j, 10(l+2)/a_j)} |∇f|²`. -/
theorem exists_annulus_test (β C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → Real.exp (-(β / g)) ≤ 1 / 4 →
    ∀ {ι : Type} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (ρ σ : ι → Plane → ℝ),
      FastSites s g β C₁ x a ρ → (∀ j ∈ s, Measurable (σ j)) → (∀ j ∈ s, ∀ y, 0 ≤ σ j y) →
      (∀ j ∈ s, ∀ y, σ j y ≤
        4 * Real.exp (-(1 / g)) * a j ^ 2 * Real.exp (-(10 ^ 4 * a j * dist y (x j)))) →
      ∀ (l : ℕ) (f : Plane → ℝ), f ∈ LTFixedRank.testFunctions →
        ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * f y ^ 2 ≤
          Real.exp (-(1 / g)) * (Γ * g ^ (-C)) * Real.exp (-(9000 * l)) *
            (∑ j ∈ s, (∫ y, f y * ρ j y) ^ 2 +
              (∫ y in siteDisks s x a 20, ‖fderiv ℝ f y‖ ^ 2) +
              ∫ y in siteDisks s x a (10 * (l + 2)), ‖fderiv ℝ f y‖ ^ 2) := by
  obtain ⟨CA, hCA, hA1⟩ := affine_A1
  obtain ⟨C3, hC3, hA3⟩ := affine_A3
  set N : ℝ := 4 + CA with hN
  obtain ⟨K₁, hK₁, hK₁l⟩ := exists_exp_mul_rpow_le N
  set K₀ : ℝ := 6 + 24 * C3 + 24 * C₁ * CA + 24 * C3 * (1 + C₁) + 2 * CA with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨4 * Real.pi * K₀ * K₁, by positivity, max CA C3, lt_max_of_lt_left hCA, ?_⟩
  intro g hg hg1 hβg ι s x a ρ σ hfs hσm hσ0 hσle l f hf
  have hh0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : ∀ j ∈ s, 0 < a j := hfs.a_pos
  set Q := Exps.Q g with hQ
  have hQ0 : 0 < Q := by have := Exps.one_lt_Q hg; linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set Ll : ℝ := 2 * ((l : ℝ) + 1) with hLl
  have hLl1 : 1 ≤ Ll := by linarith
  set G : ℝ := g ^ (-max CA C3) with hG
  have hG1 : 1 ≤ G :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith [le_max_left CA C3])
  have hGA : g ^ (-CA) ≤ G :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [le_max_left CA C3])
  have hG3 : g ^ (-C3) ≤ G :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [le_max_right CA C3])
  set 𝒜 : ℝ := ∑ j ∈ s, (∫ y, f y * ρ j y) ^ 2 with h𝒜
  set E0 : ℝ := ∫ y in siteDisks s x a 20, ‖fderiv ℝ f y‖ ^ 2 with hE0
  set El : ℝ := ∫ y in siteDisks s x a (10 * (l + 2)), ‖fderiv ℝ f y‖ ^ 2 with hEl
  have h𝒜0 : 0 ≤ 𝒜 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hE00 : 0 ≤ E0 := integral_nonneg fun y => sq_nonneg _
  have hEl0 : 0 ≤ El := integral_nonneg fun y => sq_nonneg _
  have hρB : ∀ j ∈ s, IsProbDensity (ρ j) (ball (x j) (siteRad (a j))) := fun j hj =>
    ⟨hfs.meas j hj, hfs.nonneg j hj, hfs.integral_eq_one j hj,
      (hfs.support_subset j hj).trans (closedBall_subset_ball (by
        rw [div_lt_iff₀ (ha j hj), mul_comm]; linarith [le_mul_siteRad (ha j hj)]))⟩
  have hρp : ∀ j ∈ s, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * siteRad (a j) ^ (-2 / Q)) := fun j hj => by
    refine (hfs.eLpNorm_le j hj).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have hR := siteRad_pos (a j)
    have h1 : a j ≤ (siteRad (a j))⁻¹ := by
      rw [← one_div, le_div_iff₀ hR]; exact (mul_siteRad_lt (ha j hj)).le
    rw [show (-2 / Q) = -(2 / Q) by ring, Real.rpow_neg hR.le, ← Real.inv_rpow hR.le]
    exact Real.rpow_le_rpow (ha j hj).le h1 (by positivity)
  have hsite : ∀ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * f y ^ 2 ≤
      4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) * Ll ^ 2 *
        (6 * (∫ y, f y * ρ j y) ^ 2 +
          24 * C₁ * (⨍ y in ball (x j) (siteRad (a j)),
            |affineRem (siteRad (a j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹ +
          24 * Ll ^ 2 * (siteRad (a j) * ‖fderiv ℝ (smoothOp (siteRad (a j)) f) (x j)‖) ^ 2 +
          2 * (⨍ y in ball (x j) (Ll * siteRad (a j)),
            |affineRem (siteRad (a j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹) := fun j hj =>
    integral_annulus_le hg hC₁ (ha j hj) (siteRad_pos _) (mul_siteRad_lt (ha j hj))
      (le_mul_siteRad (ha j hj)) (hρB j hj) (hρp j hj) (hσm j hj) (hσ0 j hj) (hσle j hj) l hf
  set ST1 : ℝ := ∑ j ∈ s, (⨍ y in ball (x j) (siteRad (a j)),
      |affineRem (siteRad (a j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹ with hST1
  set STL : ℝ := ∑ j ∈ s, (⨍ y in ball (x j) (Ll * siteRad (a j)),
      |affineRem (siteRad (a j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹ with hSTL
  set Sb : ℝ := ∑ j ∈ s,
      (siteRad (a j) * ‖fderiv ℝ (smoothOp (siteRad (a j)) f) (x j)‖) ^ 2 with hSb
  have hsum : ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * f y ^ 2 ≤
      4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) * Ll ^ 2 *
        (6 * 𝒜 + 24 * C₁ * ST1 + 24 * Ll ^ 2 * Sb + 2 * STL) := by
    refine (Finset.sum_le_sum hsite).trans (le_of_eq ?_)
    rw [h𝒜, hST1, hSb, hSTL]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsepG := groupSeparated_of_sep s hh0 x ha hfs.sep
  have hreg : ∀ L : ℝ, 0 ≤ L → ∀ L' : ℝ, L + 1 ≤ L' →
      ∫ y in siteRegion (Real.log 2) L (fun j : s => x j)
        (fun j : s => groupIdx (Real.log 2) (a j)), ‖fderiv ℝ f y‖ ^ 2 ≤
      ∫ y in siteDisks s x a L', ‖fderiv ℝ f y‖ ^ 2 := fun L hL L' hL' =>
    setIntegral_norm_fderiv_sq_mono hf
      ((siteRegion_subset_siteDisks s hh0 x ha hL).trans (siteDisks_mono s x ha hL'))
  have hT1 : ST1 ≤ CA * G * E0 := by
    have h1 := hA1 g hg hg1 (Real.log 2) le_rfl 1 le_rfl (fun j : s => x j)
      (fun j : s => groupIdx (Real.log 2) (a j)) hsepG f hf
    rw [hST1, ← Finset.sum_coe_sort s]
    refine le_trans (le_of_eq ?_) (h1.trans ?_)
    · simp only [one_mul]; rfl
    · rw [Real.one_rpow, mul_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hGA hCA.le) (hreg 1 zero_le_one 20 (by norm_num))
        (integral_nonneg fun y => sq_nonneg _) (by positivity)
  have hTL : STL ≤ CA * G * Ll ^ CA * El := by
    have h1 := hA1 g hg hg1 (Real.log 2) le_rfl Ll hLl1 (fun j : s => x j)
      (fun j : s => groupIdx (Real.log 2) (a j)) hsepG f hf
    rw [hSTL, ← Finset.sum_coe_sort s]
    refine le_trans (le_of_eq rfl) (h1.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGA hCA.le)
      (by positivity)) (hreg Ll (by linarith) (10 * (l + 2)) (by rw [hLl]; linarith))
      (integral_nonneg fun y => sq_nonneg _) (by positivity)
  have hb : Sb ≤ C3 * (1 + C₁) * G * E0 + C3 * 𝒜 := by
    have h3 := hA3 g hg hg1 (Real.log 2) le_rfl C₁ hC₁ (fun j : s => x j)
      (fun j : s => groupIdx (Real.log 2) (a j)) hsepG (fun j : s => ρ j)
      (fun j => hfs.meas j j.2) (fun j => hfs.nonneg j j.2) (fun j => hfs.integral_eq_one j j.2)
      (fun j => (hρB j j.2).support_subset) (fun j => hρp j j.2) f hf (fun _ => 0)
      measurable_const (fun _ => 0) (fun j y _ y' _ => by simp) (fun _ => 1) 1
      (fun _ => zero_le_one) (fun _ => le_rfl)
    rw [hSb, ← Finset.sum_coe_sort s]
    refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_mul, mul_pow]; rfl
    · rw [mul_one]
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hG3 (by positivity))
        (hreg 1 zero_le_one 20 (by norm_num)) (integral_nonneg fun y => sq_nonneg _)
        (by positivity)) (le_of_eq ?_)
      congr 1
      rw [h𝒜, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
  have hB : Ll ^ 2 * (6 * 𝒜 + 24 * C₁ * ST1 + 24 * Ll ^ 2 * Sb + 2 * STL) ≤
      Ll ^ N * G * K₀ * (𝒜 + E0 + El) := by
    have hX2 : Ll ^ 2 ≤ Ll ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hLl1 (by push_cast; linarith)
    have hX4 : Ll ^ 4 ≤ Ll ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hLl1 (by push_cast; linarith)
    have hX2C : Ll ^ 2 * Ll ^ CA ≤ Ll ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hLl1 (by push_cast; linarith)
    have hXN0 : 0 ≤ Ll ^ N := by positivity
    have hXC0 : 0 ≤ Ll ^ CA := by positivity
    have hB1 : 6 * 𝒜 + 24 * C₁ * ST1 + 24 * Ll ^ 2 * Sb + 2 * STL ≤
        6 * 𝒜 + 24 * C₁ * (CA * G * E0) + 24 * Ll ^ 2 * (C3 * (1 + C₁) * G * E0 + C3 * 𝒜) +
          2 * (CA * G * Ll ^ CA * El) := by
      have e1 := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ 24 * C₁)
      have e2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 24 * Ll ^ 2)
      have e3 := mul_le_mul_of_nonneg_left hTL (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h1 : 6 * 𝒜 * Ll ^ 2 ≤ 6 * 𝒜 * (Ll ^ N * G) :=
      mul_le_mul_of_nonneg_left (hX2.trans (le_mul_of_one_le_right hXN0 hG1)) (by positivity)
    have h2 : 24 * C₁ * CA * G * E0 * Ll ^ 2 ≤ 24 * C₁ * CA * G * E0 * Ll ^ N :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have h3 : 24 * C3 * (1 + C₁) * G * E0 * Ll ^ 4 ≤ 24 * C3 * (1 + C₁) * G * E0 * Ll ^ N :=
      mul_le_mul_of_nonneg_left hX4 (by positivity)
    have h4 : 24 * C3 * 𝒜 * Ll ^ 4 ≤ 24 * C3 * 𝒜 * (Ll ^ N * G) :=
      mul_le_mul_of_nonneg_left (hX4.trans (le_mul_of_one_le_right hXN0 hG1)) (by positivity)
    have h5 : 2 * CA * G * El * (Ll ^ 2 * Ll ^ CA) ≤ 2 * CA * G * El * Ll ^ N :=
      mul_le_mul_of_nonneg_left hX2C (by positivity)
    have hc : (6 + 24 * C3) * 𝒜 + (24 * C₁ * CA + 24 * C3 * (1 + C₁)) * E0 + 2 * CA * El ≤
        K₀ * (𝒜 + E0 + El) := by
      have k1 : 6 + 24 * C3 ≤ K₀ := by
        have : 0 ≤ 24 * C₁ * CA + 24 * C3 * (1 + C₁) + 2 * CA := by positivity
        rw [hK₀]; linarith
      have k2 : 24 * C₁ * CA + 24 * C3 * (1 + C₁) ≤ K₀ := by
        have : 0 ≤ 6 + 24 * C3 + 2 * CA := by positivity
        rw [hK₀]; linarith
      have k3 : 2 * CA ≤ K₀ := by
        have : 0 ≤ 6 + 24 * C3 + 24 * C₁ * CA + 24 * C3 * (1 + C₁) := by positivity
        rw [hK₀]; linarith
      have := mul_le_mul_of_nonneg_right k1 h𝒜0
      have := mul_le_mul_of_nonneg_right k2 hE00
      have := mul_le_mul_of_nonneg_right k3 hEl0
      linarith
    calc Ll ^ 2 * (6 * 𝒜 + 24 * C₁ * ST1 + 24 * Ll ^ 2 * Sb + 2 * STL)
        ≤ Ll ^ 2 * (6 * 𝒜 + 24 * C₁ * (CA * G * E0) +
            24 * Ll ^ 2 * (C3 * (1 + C₁) * G * E0 + C3 * 𝒜) + 2 * (CA * G * Ll ^ CA * El)) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ ≤ Ll ^ N * G * ((6 + 24 * C3) * 𝒜 + (24 * C₁ * CA + 24 * C3 * (1 + C₁)) * E0 +
            2 * CA * El) := by linarith
      _ ≤ Ll ^ N * G * (K₀ * (𝒜 + E0 + El)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Ll ^ N * G * K₀ * (𝒜 + E0 + El) := by ring
  have hXN : Real.exp (-(10 ^ 4 * (l : ℝ))) * Ll ^ N ≤ K₁ * Real.exp (-(9000 * (l : ℝ))) :=
    hK₁l l
  have hU0 : 0 ≤ 𝒜 + E0 + El := by positivity
  calc ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * f y ^ 2
      ≤ _ := hsum
    _ = 4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) *
          (Ll ^ 2 * (6 * 𝒜 + 24 * C₁ * ST1 + 24 * Ll ^ 2 * Sb + 2 * STL)) := by ring
    _ ≤ 4 * Real.pi * Real.exp (-(1 / g)) * Real.exp (-(10 ^ 4 * (l : ℝ))) *
          (Ll ^ N * G * K₀ * (𝒜 + E0 + El)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 4 * Real.pi * Real.exp (-(1 / g)) * (Real.exp (-(10 ^ 4 * (l : ℝ))) * Ll ^ N) *
          (G * K₀ * (𝒜 + E0 + El)) := by ring
    _ ≤ 4 * Real.pi * Real.exp (-(1 / g)) * (K₁ * Real.exp (-(9000 * (l : ℝ)))) *
          (G * K₀ * (𝒜 + E0 + El)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXN (by positivity))
          (by positivity)
    _ = _ := by ring

/-! ### One annulus index, on `H¹` -/

theorem sigma_le_of_tail {g a : ℝ} {x : Plane} {σ : Plane → ℝ}
    (hσle : ∀ y, σ y ≤ 4 * Real.exp (-(1 / g)) * a ^ 2 * Real.exp (-(10 ^ 4 * a * dist y x)))
    (ha : 0 < a) (y : Plane) : σ y ≤ 4 * Real.exp (-(1 / g)) * a ^ 2 := by
  have h1 : Real.exp (-(10 ^ 4 * a * dist y x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := dist_nonneg (x := y) (y := x); nlinarith)
  exact (hσle y).trans (mul_le_of_le_one_right (by positivity) h1)

/-- **One annulus index on `H¹`**: `exists_annulus_test` extended to `H¹` by density, with the
core means `A_j w = ∫ w ρ_j` and the local energies `∫_Ω |∇w|²`. -/
theorem exists_annulus_H1 (β C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → Real.exp (-(β / g)) ≤ 1 / 4 →
    ∀ {ι : Type} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ) (ρ σ : ι → Plane → ℝ),
      FastSites s g β C₁ x a ρ → (∀ j ∈ s, Measurable (σ j)) → (∀ j ∈ s, ∀ y, 0 ≤ σ j y) →
      (∀ j ∈ s, ∀ y, σ j y ≤
        4 * Real.exp (-(1 / g)) * a j ^ 2 * Real.exp (-(10 ^ 4 * a j * dist y (x j)))) →
      ∀ (l : ℕ) (w : H1),
        ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * toL2 w y ^ 2 ≤
          Real.exp (-(1 / g)) * (Γ * g ^ (-C)) * Real.exp (-(9000 * l)) *
            (∑ j ∈ s, coreMean (ρ j) w ^ 2 +
              (∫ y in siteDisks s x a 20, ‖(grad w : Plane → Plane) y‖ ^ 2) +
              ∫ y in siteDisks s x a (10 * (l + 2)), ‖(grad w : Plane → Plane) y‖ ^ 2) := by
  obtain ⟨Γ, hΓ, C, hC, htest⟩ := exists_annulus_test β C₁ hC₁
  refine ⟨Γ, hΓ, C, hC, fun g hg hg1 hβg ι s x a ρ σ hfs hσm hσ0 hσle l w => ?_⟩
  have hσM : ∀ j ∈ s, ∀ y, σ j y ≤ 4 * Real.exp (-(1 / g)) * a j ^ 2 := fun j hj =>
    sigma_le_of_tail (hσle j hj) (hfs.a_pos j hj)
  set W : Plane → ℝ := fun y => ∑ j ∈ s, (annulus (x j) (a j) l).indicator (σ j) y with hW
  have hWm : Measurable W := Finset.measurable_sum _ fun j hj =>
    (hσm j hj).indicator (measurableSet_annulus _ _ _)
  have hW0 : ∀ y, 0 ≤ W y := fun y => Finset.sum_nonneg fun j hj =>
    Set.indicator_nonneg (fun y _ => hσ0 j hj y) y
  have hWM : ∀ y, W y ≤ ∑ j ∈ s, 4 * Real.exp (-(1 / g)) * a j ^ 2 := fun y =>
    Finset.sum_le_sum fun j hj => by
      by_cases hy : y ∈ annulus (x j) (a j) l
      · rw [Set.indicator_of_mem hy]; exact hσM j hj y
      · rw [Set.indicator_of_notMem hy]; positivity
  have hWint : ∀ F : Plane → ℝ, MemLp F 2 volume → ∫ y, W y * F y ^ 2 =
      ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * F y ^ 2 := by
    intro F hF
    have e : ∀ y, W y * F y ^ 2 =
        ∑ j ∈ s, (annulus (x j) (a j) l).indicator (fun y => σ j y * F y ^ 2) y := fun y => by
      simp only [hW, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hy : y ∈ annulus (x j) (a j) l
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    rw [integral_congr_ae (Eventually.of_forall e), integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_indicator (measurableSet_annulus _ _ _)
    · intro j hj
      exact (integrable_mul_sq_of_bounded (hσm j hj) (hσ0 j hj) (hσM j hj) hF).indicator
        (measurableSet_annulus _ _ _)
  have hcm : ∀ j ∈ s, Continuous (coreMean (ρ j)) := fun j hj =>
    continuous_coreMean (hfs.meas j hj) hg (by
      have h := (hfs.eLpNorm_le j hj).trans_lt ENNReal.ofReal_lt_top
      exact memLp_iff.2 h)
      (hfs.support_subset j hj)
  set F : H1 → ℝ := fun v => Real.exp (-(1 / g)) * (Γ * g ^ (-C)) * Real.exp (-(9000 * l)) *
    (∑ j ∈ s, coreMean (ρ j) v ^ 2 +
      (∫ y in siteDisks s x a 20, ‖(grad v : Plane → Plane) y‖ ^ 2) +
      ∫ y in siteDisks s x a (10 * (l + 2)), ‖(grad v : Plane → Plane) y‖ ^ 2) with hF
  have hFc : Continuous F :=
    continuous_const.mul (((continuous_finsetSum _ fun j hj => (hcm j hj).pow 2).add
      (continuous_setIntegral_norm_sq_grad _)).add (continuous_setIntegral_norm_sq_grad _))
  have hF0 : ∀ v, 0 ≤ F v := fun v => by
    have h1 : 0 ≤ ∑ j ∈ s, coreMean (ρ j) v ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : 0 ≤ ∫ y in siteDisks s x a 20, ‖(grad v : Plane → Plane) y‖ ^ 2 :=
      integral_nonneg fun y => sq_nonneg _
    have h3 : 0 ≤ ∫ y in siteDisks s x a (10 * (l + 2)), ‖(grad v : Plane → Plane) y‖ ^ 2 :=
      integral_nonneg fun y => sq_nonneg _
    have : 0 ≤ Γ * g ^ (-C) := by positivity
    positivity
  have htest' : ∀ φ : LTFixedRank.testFunctions,
      ∫ y, W y * (φ : Plane → ℝ) y ^ 2 ≤ F (ofTest φ) := fun φ => by
    rw [hWint _ (memLp_of_mem φ.2 2), hF]
    simp only [coreMean_ofTest, setIntegral_grad_ofTest]
    exact htest g hg hg1 hβg s x a ρ σ hfs hσm hσ0 hσle l φ φ.2
  have h := integral_mul_sq_le_of_test hWm hW0 hWM hFc hF0 htest' w
  rwa [hWint _ (Lp.memLp _)] at h

/-! ### Summation over the annuli -/

theorem summable_exp_neg_mul : Summable fun l : ℕ => Real.exp (-(9000 * (l : ℝ))) := by
  have e : (fun l : ℕ => Real.exp (-(9000 * (l : ℝ)))) = fun l => Real.exp (-9000) ^ l :=
    funext fun l => by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

theorem tsum_exp_neg_mul_le : ∑' l : ℕ, Real.exp (-(9000 * (l : ℝ))) ≤ 2 := by
  have e : (fun l : ℕ => Real.exp (-(9000 * (l : ℝ)))) = fun l => Real.exp (-9000) ^ l :=
    funext fun l => by rw [← Real.exp_nat_mul]; congr 1; ring
  have hq : Real.exp (-9000) ≤ 1 / 2 :=
    (Real.exp_le_exp.2 (by norm_num : (-9000 : ℝ) ≤ -1)).trans Real.exp_neg_one_lt_half.le
  rw [e, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith), ← one_div,
    div_le_iff₀ (by linarith)]
  linarith

/-- **(tails)** for families of fast sites (paper, lines 1262–1265), with `c = 1/2`. -/
theorem tails_sites_proof : TailsSitesStatement := by
  intro β hβ C₁ hC₁
  obtain ⟨Γ, hΓ, C, hC, hH1⟩ := exists_annulus_H1 β C₁ hC₁
  refine ⟨1 / 2, by norm_num, ?_⟩
  have ev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hg using hg.2.le
  have ev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(β * g ^ (-1 : ℝ))) ≤ 1 / 4 * g ^ (0 : ℝ) :=
    Selection.eventually_exp_neg_le one_pos hβ (by norm_num)
  have ev3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(1 / 2 * g ^ (-1 : ℝ))) ≤ (3 * Γ)⁻¹ * g ^ C :=
    Selection.eventually_exp_neg_le one_pos (by norm_num) (by positivity)
  filter_upwards [ev1, ev2, ev3, self_mem_nhdsWithin] with g hg1 hg2 hg3 (hg : 0 < g)
  intro ι s x a ρ σ hfs hσm hσ0 hσle w
  have hinv : g ^ (-1 : ℝ) = g⁻¹ := Real.rpow_neg_one g
  have hβg : Real.exp (-(β / g)) ≤ 1 / 4 := by
    rw [hinv, Real.rpow_zero, mul_one, ← div_eq_mul_inv] at hg2
    exact hg2
  have hσM : ∀ j ∈ s, ∀ y, σ j y ≤ 4 * Real.exp (-(1 / g)) * a j ^ 2 := fun j hj =>
    sigma_le_of_tail (hσle j hj) (hfs.a_pos j hj)
  set G := g ^ (-C) with hG
  set c0 := Real.exp (-(1 / g)) * (Γ * G) with hc0
  set 𝒜 := ∑ j ∈ s, coreMean (ρ j) w ^ 2 with h𝒜
  set E : ℕ → ℝ := fun l =>
    ∫ y in siteDisks s x a (10 * ((l : ℝ) + 2)), ‖(grad w : Plane → Plane) y‖ ^ 2 with hE
  have hE0 : ∀ l, 0 ≤ E l := fun l => integral_nonneg fun y => sq_nonneg _
  have hgi : Integrable fun y => ‖(grad w : Plane → Plane) y‖ ^ 2 :=
    (Lp.memLp (grad w)).norm.integrable_sq
  have hEle : ∀ l, E l ≤ ∫ y, ‖(grad w : Plane → Plane) y‖ ^ 2 := fun l =>
    setIntegral_le_integral hgi (Eventually.of_forall fun y => sq_nonneg _)
  have hS : Summable fun l : ℕ => Real.exp (-(9000 * (l : ℝ))) * E l :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (Real.exp_pos _).le (hE0 l))
      (fun l => mul_le_mul_of_nonneg_left (hEle l) (Real.exp_pos _).le)
      (summable_exp_neg_mul.mul_right _)
  set S := ∑' l : ℕ, Real.exp (-(9000 * (l : ℝ))) * E l with hSdef
  have h𝒜0 : 0 ≤ 𝒜 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS0 : 0 ≤ S := tsum_nonneg fun l => mul_nonneg (Real.exp_pos _).le (hE0 l)
  have hE0S : E 0 ≤ S := by
    have h := hS.le_tsum 0 fun l _ => mul_nonneg (Real.exp_pos _).le (hE0 l)
    simpa using h
  have hc00 : 0 ≤ c0 := by positivity
  have hsite : ∀ j ∈ s, HasSum (fun l : ℕ => ∫ y in annulus (x j) (a j) l, σ j y * toL2 w y ^ 2)
      (∫ y, σ j y * toL2 w y ^ 2) := fun j hj =>
    hasSum_integral_annulus
      (integrable_mul_sq_of_bounded (hσm j hj) (hσ0 j hj) (hσM j hj) (Lp.memLp _)) (x j)
      (hfs.a_pos j hj)
  have hL := hasSum_sum hsite
  have hD : ∀ l : ℕ, ∑ j ∈ s, ∫ y in annulus (x j) (a j) l, σ j y * toL2 w y ^ 2 ≤
      c0 * (𝒜 + E 0) * Real.exp (-(9000 * (l : ℝ))) +
        c0 * (Real.exp (-(9000 * (l : ℝ))) * E l) := fun l => by
    have h := hH1 g hg hg1 hβg s x a ρ σ hfs hσm hσ0 hσle l w
    have e0 : E 0 = ∫ y in siteDisks s x a 20, ‖(grad w : Plane → Plane) y‖ ^ 2 := by
      simp only [hE]; norm_num
    refine h.trans (le_of_eq ?_)
    rw [e0]
    simp only [hc0, hE, h𝒜]
    ring
  have hDsum := (summable_exp_neg_mul.hasSum.mul_left (c0 * (𝒜 + E 0))).add (hS.hasSum.mul_left c0)
  have hmain := hasSum_le hD hL hDsum
  have h3 : 3 * c0 ≤ Real.exp (-(1 / 2 / g)) := by
    have hsplit : Real.exp (-(1 / g)) = Real.exp (-(1 / 2 / g)) * Real.exp (-(1 / 2 * g⁻¹)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [hinv] at hg3
    have hGg : G * g ^ C = 1 := by
      rw [hG, ← Real.rpow_add hg, neg_add_cancel, Real.rpow_zero]
    have hk : 3 * Γ * G * Real.exp (-(1 / 2 * g⁻¹)) ≤ 1 := by
      calc 3 * Γ * G * Real.exp (-(1 / 2 * g⁻¹)) ≤ 3 * Γ * G * ((3 * Γ)⁻¹ * g ^ C) :=
            mul_le_mul_of_nonneg_left hg3 (by positivity)
        _ = 1 := by field_simp; rw [hGg]
    calc 3 * c0 = Real.exp (-(1 / 2 / g)) * (3 * Γ * G * Real.exp (-(1 / 2 * g⁻¹))) := by
          rw [hc0, hsplit]; ring
      _ ≤ Real.exp (-(1 / 2 / g)) * 1 := mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = _ := mul_one _
  calc ∑ j ∈ s, ∫ y, σ j y * toL2 w y ^ 2
      ≤ c0 * (𝒜 + E 0) * ∑' l : ℕ, Real.exp (-(9000 * (l : ℝ))) + c0 * S := hmain
    _ ≤ c0 * (𝒜 + E 0) * 2 + c0 * S := by
        gcongr
        exact tsum_exp_neg_mul_le
    _ ≤ 3 * c0 * (𝒜 + S) := by nlinarith
    _ ≤ Real.exp (-(1 / 2 / g)) * (𝒜 + S) := mul_le_mul_of_nonneg_right h3 (by positivity)

end LTSmallExp.Comparison
