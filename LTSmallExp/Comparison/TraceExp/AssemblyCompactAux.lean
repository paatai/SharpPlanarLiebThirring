import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 10: lemmas for the summation over the bands, compact case

(paper, lines 1145–1148, 1712, 1849.) The separation of the centers of a compact configuration
(the centers lie in the closed supports, where (pack) persists), the active sites and bands of a
compact configuration, the enlargement of a polynomial loss `C g^{−C}`, and the multiplication by
`√0`.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Comparison

namespace AssemblyCompact

/-- (pack) at the centers: `A/2 ≤ max(t_i, t_j)|x_i − x_j|`, since the centers lie in the closed
supports and the inequality is a closed condition. -/
theorem half_A_le_of_hyp {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g β ν : ℝ}
    (h : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) :
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
  have h1 : ∀ y', cc.C j y' ≠ 0 →
      Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) y' := by
    intro y' hy'
    have hcl : IsClosed {y : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y'} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_id.dist continuous_const))
    exact closure_minimal (s := Function.support (cc.C i))
      (fun y hy => (h.pack i j hij y y' hy hy').1) hcl (h.center_mem i)
  have hcl : IsClosed {y' : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) y'} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.dist continuous_id))
  exact closure_minimal (s := Function.support (cc.C j)) (fun y' hy' => h1 y' hy') hcl
    (h.center_mem j)

/-- The separation `e^{−1}K ≤ max(t_i, t_j)|x_i − x_j|` of the centers of a compact configuration
for `0 < g < 1`: `e^{−1}K ≤ K/2 < A/2`. -/
theorem sep_of_hyp {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g β ν : ℝ}
    (h : cc.Hyp g β ν) (hg : 0 < g) (hg1 : g < 1) {i j : ι} (hij : i ≠ j) :
    Real.exp (-1) * Scales.K g ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
  refine le_trans ?_ (half_A_le_of_hyp h hij)
  have he : Real.exp (-1) * 2 ≤ 1 := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-1) * 2 ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hKA := (Scales.K_lt_J hg hg1).trans (Scales.J_lt_A hg hg1)
  have h3 : Real.exp (-1) * 2 * Scales.K g ≤ 1 * Scales.K g :=
    mul_le_mul_of_nonneg_right he (Scales.K_pos hg).le
  linarith

/-- The active sites of the band `n` of a compact configuration: `log(t_i/e^{dn}) = log t_i − dn`. -/
theorem mem_active_iff {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g : ℝ}
    (ht : ∀ i, 0 < cc.t i) (n : ℤ) (i : ι) :
    i ∈ cc.active g (bandMom g n) ↔
      |Real.log (cc.t i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g := by
  rw [CompactConfig.active, Finset.mem_filter, bandMom,
    Real.log_div (ht i).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [Finset.mem_univ, true_and]

/-- A band of a compact configuration with an active site is an active band:
`|log t_i − dn| ≤ 2d` gives `⌈(log t_i − 2d)/d⌉ ≤ n ≤ ⌊(log t_i + 2d)/d⌋`. -/
theorem mem_activeBands {ι : Type} [Fintype ι] {cc : CompactConfig ι} {g : ℝ} (hg : 0 < g)
    (ht : ∀ i, 0 < cc.t i) {n : ℤ} {i : ι} (hi : i ∈ cc.active g (bandMom g n)) :
    n ∈ cc.activeBands g := by
  have hd := Scales.d₀'_pos hg
  obtain ⟨h1, h2⟩ := abs_le.1 ((mem_active_iff ht n i).1 hi)
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩⟩
  · rw [div_le_iff₀ hd]
    linarith [mul_comm (Scales.d₀' g) (n : ℝ)]
  · rw [le_div_iff₀ hd]
    linarith [mul_comm (Scales.d₀' g) (n : ℝ)]

/-- A polynomial loss `C g^{−C}` in an upper bound of a nonnegative quantity may be enlarged to
`C' g^{−C'}` for `C ≤ C'` and `0 < g ≤ 1`; the bounded factor is nonnegative by the bound. -/
theorem le_rpow_of_le {S C C' g X : ℝ} (hS : 0 ≤ S) (hC : 0 < C) (hCC : C ≤ C') (hg : 0 < g)
    (hg1 : g ≤ 1) (h : S ≤ C * g ^ (-C) * X) : S ≤ C' * g ^ (-C') * X := by
  have hgC : 0 < C * g ^ (-C) := mul_pos hC (Real.rpow_pos_of_pos hg _)
  have hX : 0 ≤ X := by
    by_contra hX
    exact absurd (hS.trans h) (not_le.2 (mul_neg_of_pos_of_neg hgC (not_le.1 hX)))
  have hmono : C * g ^ (-C) ≤ C' * g ^ (-C') :=
    mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith))
      (Real.rpow_pos_of_pos hg _).le (hC.le.trans hCC)
  exact h.trans (mul_le_mul_of_nonneg_right hmono hX)

/-- Multiplication by `√0 = 0` is the zero operator. -/
theorem sqrtMulC_zero : sqrtMulC (0 : Plane → ℝ) = 0 := by
  have h := norm_mulL2C_le (m := fun y => ((Real.sqrt ((0 : Plane → ℝ) y) : ℝ) : ℂ)) (b := 0)
    (by simp) (fun ξ => by simp)
  exact norm_le_zero_iff.1 h

end AssemblyCompact

end LTSmallExp.Comparison
