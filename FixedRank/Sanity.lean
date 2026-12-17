import LTFixedRank.Statement
import LTFixedRank.Analysis.RankOne

/-!
# Sanity checks for the definitions in `Challenge.lean`

Quick facts guarding against a vacuous or junk formalization of `main_theorem`:
* `sanity_L_one_le_L`, `L_mono`: `L_N` is nondecreasing in `N`, as stated in the paper.
* `sanity_kSq_antitone`: `k_{j+1}² ≤ k_j²`, i.e. the min–max values are ordered.
* `integrable_potTerm`, `integrable_gradTerm`, `sanity_massSq_pos`: for admissible `V` and nonzero
  test functions the integrals and the division in `kSq` are genuine, never junk values.
* `L_one_pos`: `0 < L_1`, so the test-function class is rich enough and the constants are not
  identically `0` (which would make `L_N = L_1` trivial).
* `L_1 < ∞` (the rank-one Lieb–Thirring / Gagliardo–Nirenberg inequality, also a conjunct of
  `main_theorem`): proved as `LTFixedRank.L_one_ne_top` in `LTFixedRank.Analysis.RankOne` and
  checked at the end of this file.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem momentSum_mono (γ : ℝ) (V : Plane → ℝ) : Monotone (fun N => momentSum N γ V) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem L_mono (γ : ℝ) : Monotone (fun N => L N γ) := fun _ _ h =>
  iSup₂_mono fun V _ => ENNReal.div_le_div_right (momentSum_mono γ V h) _

theorem sanity_L_one_le_L {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) : L 1 γ ≤ L N γ := L_mono γ hN

theorem sanity_kSq_antitone (V : Plane → ℝ) {j : ℕ} : kSq V (j + 1) ≤ kSq V j := by
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := F)
    (n := j) (by omega)
  set G : Submodule ℝ (Plane → ℝ) := Submodule.span ℝ (Set.range (F.subtype ∘ b))
  have hGF : G ≤ F := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  have hGrank : Module.finrank ℝ G = j := by
    rw [finrank_span_eq_card (hb.map' F.subtype (Submodule.ker_subtype F)), Fintype.card_fin]
  refine le_iSup_of_le G (le_iSup_of_le (hGF.trans hF) (le_iSup_of_le hGrank ?_))
  exact iInf_mono fun f => iInf_mono' fun hf => ⟨hGF hf, le_rfl⟩

/-! ### The Bochner integrals in `energy` and `massSq` are genuine (no junk `0`) -/

theorem integrable_potTerm {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) : Integrable (fun x => V x * f x ^ 2) := by
  have hloc := hV.2.2.1.locallyIntegrable (by simp; linarith)
  have h2 : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  simpa [smul_eq_mul] using
    hloc.integrable_smul_right_of_hasCompactSupport (hf.1.continuous.pow 2) h2

theorem integrable_gradTerm {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
  have hc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by decide)
  have h2 : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (hf.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport h2

theorem sanity_massSq_pos {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) : 0 < massSq f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  exact (hf.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) (fun _ => sq_nonneg _) (by simpa using hx)

/-! ### `0 < L_1` via an explicit potential and test function -/

section Positivity

/-- The bump function equal to `1` on the ball of radius `1/2`, supported in the unit ball. -/
def bump : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def bumpFn : Plane → ℝ := ⇑bump

theorem bumpFn_mem : bumpFn ∈ testFunctions :=
  ⟨bump.contDiff, bump.hasCompactSupport⟩

theorem bumpFn_zero : bumpFn 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])

theorem bumpFn_ne_zero : bumpFn ≠ 0 := fun h => by
  have := congrFun h 0
  rw [bumpFn_zero] at this
  simp at this

theorem massSq_bump_pos : 0 < massSq bumpFn := by
  have hc : Continuous fun x => bumpFn x ^ 2 := bump.continuous.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    (bump.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) (fun x => sq_nonneg _)
    (by simp [bumpFn_zero])

theorem sanity_massSq_smul (a : ℝ) (f : Plane → ℝ) : massSq (a • f) = a ^ 2 * massSq f := by
  simp only [massSq, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

theorem sanity_energy_smul (V : Plane → ℝ) (a : ℝ) {f : Plane → ℝ} (hf : Differentiable ℝ f) :
    energy V (a • f) = a ^ 2 * energy V f := by
  have h1 : ∀ x, ‖fderiv ℝ (a • f) x‖ ^ 2 = a ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := fun x => by
    rw [fderiv_const_smul (hf x), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ x, V x * (a • f) x ^ 2 = a ^ 2 * (V x * f x ^ 2) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [energy, h1, h2, integral_const_mul]
  ring

/-- The gradient energy of the bump function. -/
def gradBump : ℝ := ∫ x, ‖fderiv ℝ bumpFn x‖ ^ 2

/-- The coupling constant of the test potential. -/
def coupling : ℝ := gradBump / massSq bumpFn + 1

theorem gradBump_nonneg : 0 ≤ gradBump := integral_nonneg fun _ => sq_nonneg _

theorem coupling_pos : 0 < coupling :=
  add_pos_of_nonneg_of_pos (div_nonneg gradBump_nonneg massSq_bump_pos.le) one_pos

/-- The test potential `coupling · 𝟙_{B(0,1)}`. -/
def testPot : Plane → ℝ := (Metric.ball (0 : Plane) 1).indicator fun _ => coupling

theorem testPot_mul_bump (x : Plane) : testPot x * bumpFn x ^ 2 = coupling * bumpFn x ^ 2 := by
  by_cases hx : x ∈ Metric.ball (0 : Plane) 1
  · simp [testPot, hx]
  · have : bumpFn x = 0 := by
      have : x ∉ Function.support bumpFn := by
        rw [bumpFn, bump.support_eq]; simpa [bump] using hx
      simpa using this
    simp [this]

theorem potTerm_bump : ∫ x, testPot x * bumpFn x ^ 2 = coupling * massSq bumpFn := by
  simp only [testPot_mul_bump, integral_const_mul, massSq]

theorem energy_bump : energy testPot bumpFn = -massSq bumpFn := by
  have hS := massSq_bump_pos.ne'
  rw [energy, potTerm_bump, coupling, ← gradBump]
  field_simp
  ring

theorem testPot_admissible (γ : ℝ) : Admissible γ testPot := by
  refine ⟨measurable_const.indicator Metric.isOpen_ball.measurableSet, fun x => ?_, ?_, ?_⟩
  · unfold testPot
    exact Set.indicator_nonneg (fun _ _ => coupling_pos.le) x
  · exact memLp_indicator_const _ Metric.isOpen_ball.measurableSet.nullMeasurableSet _
      (Or.inr measure_ball_lt_top.ne)
  · intro h
    have h0 : ∫ x, testPot x * bumpFn x ^ 2 = 0 := by
      rw [integral_congr_ae (h.mono fun x hx => by simp [hx] : (fun x => testPot x * bumpFn x ^ 2)
        =ᵐ[volume] fun _ => (0 : ℝ))]
      simp
    rw [potTerm_bump] at h0
    exact (mul_pos coupling_pos massSq_bump_pos).ne' h0

theorem one_le_kSq_one : 1 ≤ kSq testPot 1 := by
  have hspan : (ℝ ∙ bumpFn) ≤ testFunctions := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact bumpFn_mem
  refine le_iSup_of_le (ℝ ∙ bumpFn) (le_iSup_of_le hspan
    (le_iSup_of_le (finrank_span_singleton bumpFn_ne_zero) ?_))
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hg0 => ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
  have ha : a ≠ 0 := by rintro rfl; simp at hg0
  have hd : Differentiable ℝ bumpFn := (bump.contDiff (n := 1)).differentiable one_ne_zero
  rw [sanity_energy_smul _ _ hd, sanity_massSq_smul, energy_bump]
  have hS := massSq_bump_pos.ne'
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1 : -(a ^ 2 * -massSq bumpFn / (a ^ 2 * massSq bumpFn)) = 1 := by
    rw [mul_neg, neg_div, neg_neg, div_self (mul_ne_zero ha2 hS)]
  rw [h1]
  simp

theorem potentialNorm_testPot_ne_top {γ : ℝ} (hγ : 0 < γ) : potentialNorm γ testPot ≠ ⊤ := by
  have hle : ∀ x, ENNReal.ofReal (testPot x ^ (1 + γ)) ≤
      (Metric.ball (0 : Plane) 1).indicator (fun _ => ENNReal.ofReal (coupling ^ (1 + γ))) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Plane) 1
    · simp [testPot, hx]
    · simp [testPot, hx, Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

theorem L_one_pos {γ : ℝ} (hγ : 0 < γ) : 0 < L 1 γ := by
  have hmom : 1 ≤ momentSum 1 γ testPot := by
    simp only [momentSum, Finset.sum_range_one, zero_add]
    exact ENNReal.one_le_rpow one_le_kSq_one hγ
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le testPot (testPot_admissible γ) le_rfl)
  exact ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le one_pos hmom))
    (potentialNorm_testPot_ne_top hγ)

end Positivity

/-- The rank-one Lieb–Thirring inequality `L_1 < ∞` (equivalently, the sharp
Gagliardo–Nirenberg inequality in `ℝ²`). -/
example {γ : ℝ} (hγ : 0 < γ) : L 1 γ ≠ ⊤ := L_one_ne_top hγ

end LTFixedRank
