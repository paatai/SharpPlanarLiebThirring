import LTSmallExp.Comparison.Setup
import LTFixedRank.Spectral.BSBackground

/-!
# The spectral comparison: elementary facts (paper, Section 7)

Elementary facts about the configurations of `LTSmallExp/Comparison/Setup.lean`, used for the
nonnegativity statements of `LTSmallExp/Comparison/Basic.lean` and for the exterior estimates.

* `isPot_of_bdd`: a bounded measurable nonnegative function with compact support is a potential;
* measurability of the derived objects `H_max`, `W`, `C_i`, `D_i`, `R`, `σ_i`, `Y_i`;
* `Config.Y_le_V`, `Config.R_le_V`, `Config.D_le_V`: the pieces lie below `V`;
* `surplus_pointwise`, `integral_le_surplus_aux`: the surplus identity (line 1123). If
  `V = Σ A_i + Σ B_i + R` with nonnegative terms, then
  `V^p - Σ A_i^p - Σ B_i^p - R^p = Σ_B B (V^γ - B^γ) ≥ R (V^γ - R^γ)` pointwise, so that
  `L₁ ∫ f ≤ 𝒫(V) - Σ 𝒫(A_i) - Σ 𝒫(B_i) - 𝒫(R)` for every `0 ≤ f ≤ R (V^γ - R^γ)`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-- A bounded measurable nonnegative function with compact support is a potential. -/
theorem isPot_of_bdd {g : ℝ} {X : Plane → ℝ} (hm : Measurable X) (h0 : ∀ y, 0 ≤ X y)
    (hb : BddAbove (Set.range X)) (hc : HasCompactSupport X) : IsPot g X := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨hm, h0, hc.memLp_of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun y => ?_)⟩
  rw [Real.norm_of_nonneg (h0 y)]
  exact hM ⟨y, rfl⟩

/-! ### The surplus identity -/

/-- If `v = Σ a_i + Σ b_i + c` with nonnegative terms, then
`c (v^γ - c^γ) ≤ v^p - Σ a_i^p - Σ b_i^p - c^p` (line 1123): indeed `v^p = v·v^γ` and
`a^p = a·a^γ ≤ a·v^γ` for every term `a ≤ v`. -/
theorem surplus_pointwise {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) {v c : ℝ} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) (hv : v = ∑ i, a i + ∑ i, b i + c) :
    c * (v ^ g - c ^ g) ≤ v ^ p g - ∑ i, a i ^ p g - ∑ i, b i ^ p g - c ^ p g := by
  have hA : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hpow : ∀ u : ℝ, 0 ≤ u → u ^ p g = u * u ^ g := fun u hu =>
    Real.rpow_one_add' hu (by linarith)
  have hai : ∀ i, a i ≤ v := fun i => by
    have := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    linarith
  have hbi : ∀ i, b i ≤ v := fun i => by
    have := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    linarith
  have h1 : ∑ i, a i ^ p g ≤ ∑ i, a i * v ^ g := Finset.sum_le_sum fun i _ => by
    rw [hpow _ (ha i)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha i) (hai i) hg.le) (ha i)
  have h2 : ∑ i, b i ^ p g ≤ ∑ i, b i * v ^ g := Finset.sum_le_sum fun i _ => by
    rw [hpow _ (hb i)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb i) (hbi i) hg.le) (hb i)
  have h3 : v * v ^ g = ∑ i, a i * v ^ g + ∑ i, b i * v ^ g + c * v ^ g := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul, ← hv]
  rw [hpow v hv0, hpow c hc]
  nlinarith

/-- **Surplus identity, integrated** (line 1123): if `V = Σ A_i + Σ B_i + R` with nonnegative
measurable terms and `V` is a potential, then `L₁ ∫ f ≤ 𝒫(V) - Σ 𝒫(A_i) - Σ 𝒫(B_i) - 𝒫(R)` for
every `f` with `0 ≤ f ≤ R (V^γ - R^γ)`. -/
theorem integral_le_surplus_aux {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) {V R f : Plane → ℝ}
    {A B : ι → Plane → ℝ} (hV : IsPot g V) (hAm : ∀ i, Measurable (A i))
    (hA0 : ∀ i y, 0 ≤ A i y) (hBm : ∀ i, Measurable (B i)) (hB0 : ∀ i y, 0 ≤ B i y)
    (hRm : Measurable R) (hR0 : ∀ y, 0 ≤ R y) (hdec : ∀ y, V y = ∑ i, A i y + ∑ i, B i y + R y)
    (hf0 : ∀ y, 0 ≤ f y) (hf : ∀ y, f y ≤ R y * (V y ^ g - R y ^ g)) :
    L1 g * ∫ y, f y ≤ price g V - ∑ i, price g (A i) - ∑ i, price g (B i) - price g R := by
  have hAV : ∀ i y, A i y ≤ V y := fun i y => by
    have h1 := Finset.single_le_sum (fun j _ => hA0 j y) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, B j y := Finset.sum_nonneg fun j _ => hB0 j y
    linarith [hdec y, hR0 y]
  have hBV : ∀ i y, B i y ≤ V y := fun i y => by
    have h1 := Finset.single_le_sum (fun j _ => hB0 j y) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, A j y := Finset.sum_nonneg fun j _ => hA0 j y
    linarith [hdec y, hR0 y]
  have hRV : ∀ y, R y ≤ V y := fun y => by
    have h1 : 0 ≤ ∑ j, A j y := Finset.sum_nonneg fun j _ => hA0 j y
    have h2 : 0 ≤ ∑ j, B j y := Finset.sum_nonneg fun j _ => hB0 j y
    linarith [hdec y]
  have hAp : ∀ i, IsPot g (A i) := fun i => hV.of_le (hAm i) (hA0 i) (hAV i)
  have hBp : ∀ i, IsPot g (B i) := fun i => hV.of_le (hBm i) (hB0 i) (hBV i)
  have hRp : IsPot g R := hV.of_le hRm hR0 hRV
  have iV := integrable_rpow_p hg hV.nonneg hV.memLp
  have iA : ∀ i, Integrable fun y => A i y ^ p g := fun i =>
    integrable_rpow_p hg (hAp i).nonneg (hAp i).memLp
  have iB : ∀ i, Integrable fun y => B i y ^ p g := fun i =>
    integrable_rpow_p hg (hBp i).nonneg (hBp i).memLp
  have iR := integrable_rpow_p hg hRp.nonneg hRp.memLp
  have iSA : Integrable fun y => ∑ i, A i y ^ p g := integrable_finsetSum _ fun i _ => iA i
  have iSB : Integrable fun y => ∑ i, B i y ^ p g := integrable_finsetSum _ fun i _ => iB i
  have i1 : Integrable fun y => V y ^ p g - ∑ i, A i y ^ p g := iV.sub iSA
  have i2 : Integrable fun y => V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g := i1.sub iSB
  have i3 : Integrable fun y =>
      V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g - R y ^ p g := i2.sub iR
  have key : (∫ y, V y ^ p g) - ∑ i, (∫ y, A i y ^ p g) - ∑ i, (∫ y, B i y ^ p g) -
      ∫ y, R y ^ p g = ∫ y, (V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g - R y ^ p g) := by
    rw [integral_sub i2 iR, integral_sub i1 iSB, integral_sub iV iSA,
      integral_finsetSum _ fun i _ => iA i, integral_finsetSum _ fun i _ => iB i]
  simp only [price_eq]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub, ← mul_sub, key]
  refine mul_le_mul_of_nonneg_left ?_ (LTSmallExp.L1_nonneg g)
  refine integral_mono_of_nonneg (Eventually.of_forall hf0) i3
    (Eventually.of_forall fun y => (hf y).trans ?_)
  exact surplus_pointwise hg (fun i => hA0 i y) (fun i => hB0 i y) (hR0 y) (hdec y)

/-! ### Measurability and comparison with `V` -/

namespace Config

variable {ι : Type*} (cfg : Config ι) (g : ℝ)

theorem measurable_profile (t : ℝ) (x : Plane) : Measurable (profile g t x) := by
  unfold profile
  exact (by fun_prop : Continuous fun y : Plane =>
    Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))).measurable

private theorem W_nonneg_aux (y : Plane) : 0 ≤ cfg.W g y := le_max_right _ _

private theorem W_le_V_aux (hV : ∀ y, 0 ≤ cfg.V y) (y : Plane) : cfg.W g y ≤ cfg.V y := by
  have : 0 ≤ cfg.Hmax g y := Real.iSup_nonneg fun _ => by unfold profile; positivity
  unfold W
  exact max_le (by linarith) (hV y)

theorem R_le_V (hV : ∀ y, 0 ≤ cfg.V y) (y : Plane) : cfg.R g y ≤ cfg.V y :=
  (Set.indicator_le_self' (fun y _ => cfg.W_nonneg_aux g y) y).trans (cfg.W_le_V_aux g hV y)

theorem D_le_V (hV : ∀ y, 0 ≤ cfg.V y) (i : ι) (y : Plane) : cfg.D g i y ≤ cfg.V y :=
  (Set.indicator_le_self' (fun y _ => cfg.W_nonneg_aux g y) y).trans (cfg.W_le_V_aux g hV y)

/-- `Y_i = C_i + σ_i ≤ W + (V - W) = V`. -/
theorem Y_le_V (hV : ∀ y, 0 ≤ cfg.V y) (i : ι) (y : Plane) : cfg.Y g i y ≤ cfg.V y := by
  have h1 : cfg.C g i y ≤ cfg.W g y :=
    Set.indicator_le_self' (fun y _ => cfg.W_nonneg_aux g y) y
  have h2 : cfg.tail g i y ≤ cfg.V y - cfg.W g y :=
    Set.indicator_le_self' (fun y _ => sub_nonneg.2 (cfg.W_le_V_aux g hV y)) y
  simp only [Y, Pi.add_apply]
  linarith

theorem isPot_V (hb : cfg.Basic g) : IsPot g cfg.V :=
  isPot_of_bdd hb.V_meas hb.V_nonneg hb.V_bdd hb.V_compact

variable [Fintype ι]

theorem measurable_Hmax : Measurable (cfg.Hmax g) :=
  Measurable.iSup fun _ => measurable_profile g _ _

theorem measurable_W (hb : cfg.Basic g) : Measurable (cfg.W g) :=
  (hb.V_meas.sub (cfg.measurable_Hmax g)).max measurable_const

theorem measurable_C (hb : cfg.Basic g) (i : ι) : Measurable (cfg.C g i) :=
  (cfg.measurable_W g hb).indicator (hb.core_meas i)

theorem measurable_D (hb : cfg.Basic g) (i : ι) : Measurable (cfg.D g i) :=
  (cfg.measurable_W g hb).indicator (hb.inner_meas i)

theorem measurable_R (hb : cfg.Basic g) : Measurable (cfg.R g) :=
  (cfg.measurable_W g hb).indicator
    (MeasurableSet.iUnion fun i => (hb.core_meas i).union (hb.inner_meas i)).compl

theorem measurable_tail (hb : cfg.Basic g) (i : ι) : Measurable (cfg.tail g i) :=
  (hb.V_meas.sub (cfg.measurable_W g hb)).indicator (hb.assign_meas i)

theorem measurable_Y (hb : cfg.Basic g) (i : ι) : Measurable (cfg.Y g i) :=
  (cfg.measurable_C g hb i).add (cfg.measurable_tail g hb i)

theorem isPot_Y (hb : cfg.Basic g) (i : ι) : IsPot g (cfg.Y g i) :=
  (cfg.isPot_V g hb).of_le (cfg.measurable_Y g hb i)
    (fun y => add_nonneg (Set.indicator_nonneg (fun y _ => cfg.W_nonneg_aux g y) y)
      (Set.indicator_nonneg (fun y _ => sub_nonneg.2 (cfg.W_le_V_aux g hb.V_nonneg y)) y))
    (cfg.Y_le_V g hb.V_nonneg i)

theorem isPot_D (hb : cfg.Basic g) (i : ι) : IsPot g (cfg.D g i) :=
  (cfg.isPot_V g hb).of_le (cfg.measurable_D g hb i)
    (Set.indicator_nonneg fun y _ => cfg.W_nonneg_aux g y) (cfg.D_le_V g hb.V_nonneg i)

theorem isPot_R (hb : cfg.Basic g) : IsPot g (cfg.R g) :=
  (cfg.isPot_V g hb).of_le (cfg.measurable_R g hb)
    (Set.indicator_nonneg fun y _ => cfg.W_nonneg_aux g y) (cfg.R_le_V g hb.V_nonneg)

end Config

end LTSmallExp.Comparison
