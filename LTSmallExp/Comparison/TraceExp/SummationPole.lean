import LTSmallExp.Comparison.Basic
import LTFixedRank.Scalar.LowerBound

/-!
# Section 10, summation over bands: positivity of the poles

(paper, lines 166 and 1119.) In two dimensions every admissible potential binds
(`BandPole.pole_pos_of_admissible`): if `X ≥ 0` is locally integrable and not a.e. zero, choose
`ρ` with `m = ∫_{B(0,ρ)} X > 0` and the logarithmic test function
`f(x) = A θ(−log(|cx|² + e^{−4A})/(2A))`, `c = ρ_A/ρ`, which equals `A` on `B(0, ρ)` and has
`∫ |∇f|² ≤ 2πM²(A + 1)`. Then `q_X(f) ≤ 2πM²(A + 1) − A² m < 0` once `Am > 4πM²`, so
`k₁(X)² ≥ −q_X(f)/‖f‖² > 0`.

The cores `C_i` are admissible since their rescalings are templates, hence the wells
`Y_i ≥ C_i` are admissible and the actual poles `p_i = k₁(Y_i)` are positive (`Config.pl_pos`).
In the compact case `V = Σ C_i` is a potential (`CompactConfig.isPot_V`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale testFunctions energy massSq gradSq)

namespace BandPole

/-- A nonnegative locally integrable function which is not a.e. zero has positive integral over
some ball about the origin. -/
theorem exists_integral_ball_pos {X : Plane → ℝ} (hX0 : ∀ x, 0 ≤ X x)
    (hloc : LocallyIntegrable X) (hne : ¬ X =ᵐ[volume] 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < ∫ x in ball (0 : Plane) ρ, X x := by
  by_contra h
  apply hne
  have hz : ∀ n : ℕ, X =ᵐ[volume.restrict (ball (0 : Plane) (n + 1))] 0 := by
    intro n
    have hint : IntegrableOn X (ball (0 : Plane) (n + 1)) :=
      (hloc.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
    have hle : ∫ x in ball (0 : Plane) (n + 1), X x ≤ 0 :=
      not_lt.1 fun hpos => h ⟨n + 1, by positivity, hpos⟩
    exact (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hX0) hint).1
      (le_antisymm hle (setIntegral_nonneg measurableSet_ball fun x _ => hX0 x))
  have hU : (⋃ n : ℕ, ball (0 : Plane) (n + 1)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by rw [mem_ball, dist_zero_right]; linarith⟩
  have h' := (ae_restrict_iUnion_iff (fun n : ℕ => ball (0 : Plane) (n + 1))
    fun x => X x = (0 : Plane → ℝ) x).2 hz
  rwa [hU, Measure.restrict_univ] at h'

/-- **Binding in two dimensions**: an admissible potential has a positive pole. -/
theorem pole_pos_of_admissible {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : Admissible γ X) :
    0 < pole X := by
  have hloc : LocallyIntegrable X := hX.2.2.1.locallyIntegrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨ρ, hρ, hm⟩ := exists_integral_ball_pos hX.2.1 hloc hX.2.2.2
  obtain ⟨M₁, -, hM₁⟩ := LTFixedRank.LowerBound.exists_deriv_smoothTransition_le
  obtain ⟨P, hP⟩ : ∃ P : LTFixedRank.LowerBound.Profile, P.g 1 = 1 :=
    ⟨LTFixedRank.LowerBound.thetaProfile M₁ hM₁, Real.smoothTransition.one⟩
  set m := ∫ x in ball (0 : Plane) ρ, X x with hm_def
  have hM0 : 0 ≤ P.M := P.M_nonneg
  set A : ℝ := 4 * Real.pi * P.M ^ 2 / m + 1 with hA_def
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 4 * Real.pi * P.M ^ 2 / m := by positivity
    linarith
  have hA0 : 0 < A := by linarith
  have hAm : 4 * Real.pi * P.M ^ 2 < A * m := by
    rw [hA_def, add_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  have hρA := LTFixedRank.LowerBound.rho_pos (A := A)
  set c : ℝ := LTFixedRank.LowerBound.rho A / ρ with hc_def
  have hc : 0 < c := div_pos hρA hρ
  set f : Plane → ℝ := fun x => LTFixedRank.LowerBound.testFn P A (c • x) with hf_def
  have hfmem : f ∈ testFunctions :=
    LTFixedRank.mem_testFunctions_comp_smul (LTFixedRank.LowerBound.testFn_mem hA0) hc.ne'
  have hfA : ∀ x ∈ ball (0 : Plane) ρ, f x = A := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have hcx : ‖c • x‖ < LTFixedRank.LowerBound.rho A := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hc_def, div_mul_eq_mul_div, div_lt_iff₀ hρ]
      exact mul_lt_mul_of_pos_left hx hρA
    simp only [hf_def]
    rw [LTFixedRank.LowerBound.testFn_eq_A hA1 hcx, hP, mul_one]
  have hint : Integrable fun x => X x * f x ^ 2 := by
    have h := hloc.integrable_smul_right_of_hasCompactSupport (g := fun x => f x ^ 2)
      (hfmem.1.continuous.pow 2) (hfmem.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
    simpa only [smul_eq_mul] using h
  have hpot : A ^ 2 * m ≤ ∫ x, X x * f x ^ 2 := by
    calc A ^ 2 * m = ∫ x in ball (0 : Plane) ρ, X x * f x ^ 2 := by
          rw [hm_def, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          simp only [hfA x hx]
          ring
      _ ≤ ∫ x, X x * f x ^ 2 := setIntegral_le_integral hint
          (Eventually.of_forall fun x => mul_nonneg (hX.2.1 x) (sq_nonneg _))
  have hgrad : gradSq f ≤ 2 * Real.pi * P.M ^ 2 * (A + 1) := by
    rw [hf_def, LTFixedRank.gradSq_comp_smul _ hc]
    exact LTFixedRank.LowerBound.gradSq_testFn_le hA1
  have hE : energy X f < 0 := by
    have e : energy X f = gradSq f - ∫ x, X x * f x ^ 2 := rfl
    have h1 : A * (4 * Real.pi * P.M ^ 2) < A * (A * m) := mul_lt_mul_of_pos_left hAm hA0
    have h2 : 0 ≤ (A - 1) * (2 * Real.pi * P.M ^ 2) := mul_nonneg (by linarith) (by positivity)
    rw [e]
    nlinarith
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 := hfA 0 (mem_ball_self hρ)
    rw [h, Pi.zero_apply] at h0
    linarith
  have hmass : 0 < massSq f := by
    have h := LTFixedRank.integral_abs_rpow_pos hfmem hf_ne (s := 2) two_pos
    have e : (fun x => |f x| ^ (2 : ℝ)) = fun x => f x ^ 2 := by
      funext x
      rw [Real.rpow_two, sq_abs]
    rw [e] at h
    exact h
  have hk : 0 < LTFixedRank.kSq X 1 :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (neg_pos.2 (div_neg_of_neg_of_pos hE hmass)))
      (LTFixedRank.ofReal_le_kSq_one hfmem hf_ne)
  have hk' : LTFixedRank.kSq X 1 ≠ ⊤ := kSq_ne_top' hγ hX le_rfl
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hk.ne' hk')

theorem rescale_inv_rescale {s : ℝ} (hs : s ≠ 0) (x₀ : Plane) (V : Plane → ℝ) :
    rescale s⁻¹ (-(s • x₀)) (rescale s x₀ V) = V := by
  funext x
  have e : x₀ + s⁻¹ • (-(s • x₀) + s • x) = x := by
    rw [smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, one_smul]
    abel
  simp only [rescale, inv_inv]
  rw [e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul]

/-- A potential whose rescaling satisfies template bounds is admissible. -/
theorem admissible_of_templateBounds {γ ν b P₀ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) {x : Plane}
    {V : Plane → ℝ} (h : TemplateBounds γ ν b P₀ (rescale t x V)) : Admissible γ V := by
  have h' := admissible_rescale hγ (inv_pos.2 ht) (-(t • x)) h.admissible
  rwa [rescale_inv_rescale ht.ne'] at h'

end BandPole

/-- The actual poles `p_i = k₁(Y_i)` are positive (paper, line 1119). -/
theorem Config.pl_pos {ι : Type*} [Fintype ι] {cfg : Config ι} {g c β ν c₀ : ℝ} (hg : 0 < g)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (i : ι) : 0 < cfg.pl g i := by
  have hC := BandPole.admissible_of_templateBounds hg (hb.t_pos i) (hh.template i)
  refine BandPole.pole_pos_of_admissible hg ((cfg.isPot_Y g hb i).admissible fun hY => hC.2.2.2 ?_)
  filter_upwards [hY] with y hy
  have e : cfg.Y g i y = cfg.C g i y + cfg.tail g i y := rfl
  simp only [Pi.zero_apply] at hy ⊢
  linarith [cfg.C_nonneg g i y, cfg.tail_nonneg g hb.V_nonneg i y]

/-- In the compact case `V = Σ C_i` is a potential (paper, lines 1144–1149). -/
theorem CompactConfig.isPot_V {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g β ν : ℝ}
    (hg : 0 < g) (hh : cc.Hyp g β ν) : IsPot g cc.V := by
  have hC : ∀ i, IsPot g (cc.C i) := fun i =>
    have h := BandPole.admissible_of_templateBounds hg (hh.t_pos i) (hh.template i)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have e : cc.V = ∑ i, cc.C i := by
    funext y
    simp only [CompactConfig.V, Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction _ (IsPot g) (fun _ _ h1 h2 => h1.add h2) isPot_zero fun i _ => hC i

end LTSmallExp.Comparison
