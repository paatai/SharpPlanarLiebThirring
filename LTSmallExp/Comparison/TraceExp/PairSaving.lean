import LTSmallExp.Comparison.TraceExp.Summation
import LTSmallExp.Comparison.TraceExp.PairSavingKernel

/-!
# Section 10, summation: the pair terms summed over the bands

(paper, lines 1784–1789 and 1869–1874; blueprint §6.7.) In the band `n` (momentum `κ = e^{dn}`,
band variable `x = y − dn` for the physical log-momentum `y`) the trace expansion produces the
pair terms `(w Q_ij²)[z_i, z_j]` at the marks `z_i = log p_i − dn`, with the band weight
`w(x) = e^{rx} χ₀(x/d)` and divided differences with derivative at coincidence. Since `Q_ij`
depends only on `y`, `κ^r w(x) Q_ij(y)² = e^{ry} Q_ij(y)² χ₀(y/d − n)`, and as
`Σ_n χ₀(· − n) = 1` the band sum of the pair terms is the divided difference at
`log p_i, log p_j` of the physical `e^{ry} Q_ij(y)²` (`hasSum_divDiff_band`); only finitely many
bands contribute (`finite_support_divDiff_band`). At coincidence this differentiates the locally
finite sum `Σ_n e^{ry} Q(y)² χ₀(y/d − n)`. The divided difference of the physical coupling is
then bounded by the pair saving (`pairSaving_exact_min`, `pairSaving_perturbed_min`).
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace PairSaving

theorem divDiff_const_mul (u : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    divDiff (fun x => u * f x) a b = u * divDiff f a b := by
  unfold divDiff
  split_ifs
  · exact congrFun (deriv_const_mul_field' u) a
  · ring

theorem divDiff_comp_const_add (f : ℝ → ℝ) (c a b : ℝ) :
    divDiff (fun x => f (c + x)) (a - c) (b - c) = divDiff f a b := by
  unfold divDiff
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, deriv_comp_const_add, add_sub_cancel]
  · rw [ite_eq_right (fun h' => h (by linarith)), ite_eq_right h]
    beta_reduce
    rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right]

/-- The band term: `κ^r (w · F(dn + ·))[a − dn, b − dn] = (e^{ry} F(y) χ₀(y/d − n))[a, b]`. -/
theorem divDiff_band_term (r : ℝ) {d : ℝ} (hd : 0 < d) (F : ℝ → ℝ) (a b : ℝ) (n : ℤ) :
    Real.exp (r * (d * n)) *
      divDiff (fun x => bandWeight r d x * F (d * n + x)) (a - d * n) (b - d * n) =
    divDiff (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) a b := by
  rw [← divDiff_const_mul, ← divDiff_comp_const_add
    (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) (d * n)]
  refine congrArg (fun f => divDiff f (a - d * n) (b - d * n)) (funext fun x => ?_)
  show Real.exp (r * (d * n)) * (bandWeight r d x * F (d * n + x)) =
    Real.exp (r * (d * n + x)) * F (d * n + x) * bandBump ((d * n + x) / d - n)
  have e1 : (d * n + x) / d - n = x / d := by
    rw [add_div, mul_div_cancel_left₀ _ hd.ne']
    ring
  rw [e1, bandWeight, mul_add, Real.exp_add]
  ring

/-- `χ₀(y/d − n) = 0` for `|y − a| < d/4` unless `|n − ⌊a/d⌋| ≤ 2`. -/
theorem bandBump_div_sub_eq_zero {d a y : ℝ} (hd : 0 < d) (hy : |y - a| < d / 4) {n : ℤ}
    (hn : n ∉ Finset.Icc (⌊a / d⌋ - 2) (⌊a / d⌋ + 2)) : bandBump (y / d - n) = 0 := by
  by_contra hne
  have hsupp := support_bandBump hne
  have hm1 : (⌊a / d⌋ : ℝ) ≤ a / d := Int.floor_le _
  have hm2 : a / d < ⌊a / d⌋ + 1 := Int.lt_floor_add_one _
  have hyd : |y / d - a / d| < 1 / 4 := by
    rw [← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    linarith
  have h1 := abs_lt.1 hyd
  have h3 : ((⌊a / d⌋ : ℝ) - 1) < n := by linarith [hsupp.1, hsupp.2]
  have h4 : (n : ℝ) < ⌊a / d⌋ + 2 := by linarith [hsupp.1, hsupp.2]
  have h3' : ⌊a / d⌋ - 1 < n := by exact_mod_cast h3
  have h4' : n < ⌊a / d⌋ + 2 := by exact_mod_cast h4
  exact hn (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

theorem deriv_band_piece_eq_zero (r : ℝ) {d : ℝ} (hd : 0 < d) (F : ℝ → ℝ) (a : ℝ) {n : ℤ}
    (hn : n ∉ Finset.Icc (⌊a / d⌋ - 2) (⌊a / d⌋ + 2)) :
    deriv (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) a = 0 := by
  have h : (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds a (by positivity : 0 < d / 4)] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [bandBump_div_sub_eq_zero hd hy hn, mul_zero]
  rw [h.deriv_eq, deriv_const]

end PairSaving

open PairSaving

/-- **Band sum of the pair terms** (paper, lines 1869–1872: "normalization depends only on
physical momentum, so the divided differences sum to that of the physical squared coupling times
the exponential weight"; blueprint §6.7). For `d > 0` and `F` a function of the physical
log-momentum `y = dn + x`, the divided differences `κ^r (w · F(dn + ·))[a − dn, b − dn]` of the
band weight `w = bandWeight r d` times `F`, with `κ^r = e^{rdn}`, sum over the bands `n ∈ ℤ` to the
divided difference `(e^{ry} F(y))[a, b]`. At coincidence `a = b` the divided differences are
derivatives, and `F` is assumed differentiable at `a`. -/
theorem hasSum_divDiff_band {r d : ℝ} (hd : 0 < d) {F : ℝ → ℝ} {a b : ℝ}
    (hF : a = b → DifferentiableAt ℝ F a) :
    HasSum (fun n : ℤ => Real.exp (r * (d * n)) *
      divDiff (fun x => bandWeight r d x * F (d * n + x)) (a - d * n) (b - d * n))
      (divDiff (fun y => Real.exp (r * y) * F y) a b) := by
  rw [show (fun n : ℤ => Real.exp (r * (d * n)) *
      divDiff (fun x => bandWeight r d x * F (d * n + x)) (a - d * n) (b - d * n)) =
      fun n : ℤ => divDiff (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) a b from
    funext (divDiff_band_term r hd F a b)]
  by_cases hab : a = b
  · subst hab
    have hFa := hF rfl
    have e : ∀ f : ℝ → ℝ, divDiff f a a = deriv f a := fun f => by
      unfold divDiff
      rw [ite_eq_left rfl]
    simp only [e]
    have hχ : Differentiable ℝ bandBump := (contDiff_bandBump 1).differentiable (by simp)
    have hdiff : ∀ n : ℤ,
        DifferentiableAt ℝ (fun y => Real.exp (r * y) * F y * bandBump (y / d - n)) a := by
      intro n
      have h1 : DifferentiableAt ℝ (fun y => Real.exp (r * y)) a := by fun_prop
      have h2 : DifferentiableAt ℝ (fun y => bandBump (y / d - n)) a :=
        (hχ _).comp a (by fun_prop)
      exact (h1.mul hFa).mul h2
    have hG : (fun y => Real.exp (r * y) * F y) =ᶠ[𝓝 a] fun y =>
        ∑ n ∈ Finset.Icc (⌊a / d⌋ - 2) (⌊a / d⌋ + 2),
          Real.exp (r * y) * F y * bandBump (y / d - n) := by
      filter_upwards [Metric.ball_mem_nhds a (by positivity : 0 < d / 4)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [← Finset.mul_sum]
      have h1 : HasSum (fun n : ℤ => bandBump (y / d - n))
          (∑ n ∈ Finset.Icc (⌊a / d⌋ - 2) (⌊a / d⌋ + 2), bandBump (y / d - n)) :=
        hasSum_sum_of_ne_finset_zero fun n hn => bandBump_div_sub_eq_zero hd hy hn
      rw [h1.unique (hasSum_bandBump (y / d)), mul_one]
    rw [hG.deriv_eq, deriv_fun_sum fun n _ => hdiff n]
    exact hasSum_sum_of_ne_finset_zero fun n hn => deriv_band_piece_eq_zero r hd F a hn
  · have e : ∀ f : ℝ → ℝ, divDiff f a b = (f a - f b) / (a - b) := fun f => by
      unfold divDiff
      rw [ite_eq_right hab]
    simp only [e]
    have h := (((hasSum_bandBump (a / d)).mul_left (Real.exp (r * a) * F a)).sub
      ((hasSum_bandBump (b / d)).mul_left (Real.exp (r * b) * F b))).div_const (a - b)
    simp only [mul_one] at h
    exact h

/-- Only finitely many bands contribute to the band sum of the pair terms: those with
`|n − ⌊a/d⌋| ≤ 2` or `|n − ⌊b/d⌋| ≤ 2`. -/
theorem finite_support_divDiff_band (r : ℝ) {d : ℝ} (hd : 0 < d) (F : ℝ → ℝ) (a b : ℝ) :
    (Function.support fun n : ℤ => Real.exp (r * (d * n)) *
      divDiff (fun x => bandWeight r d x * F (d * n + x)) (a - d * n) (b - d * n)).Finite := by
  refine (Finset.Icc (⌊a / d⌋ - 2) (⌊a / d⌋ + 2) ∪
    Finset.Icc (⌊b / d⌋ - 2) (⌊b / d⌋ + 2)).finite_toSet.subset fun n hn => ?_
  simp only [Function.mem_support] at hn
  rw [divDiff_band_term r hd F a b n] at hn
  by_contra hnot
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hnot
  apply hn
  unfold divDiff
  split_ifs with hab
  · subst hab
    exact deriv_band_piece_eq_zero r hd F a hnot.1
  · have h0 : ∀ y : ℝ, |y - y| < d / 4 := fun y => by
      rw [sub_self, abs_zero]
      positivity
    beta_reduce
    rw [bandBump_div_sub_eq_zero hd (h0 a) hnot.1, bandBump_div_sub_eq_zero hd (h0 b) hnot.2]
    simp

end LTSmallExp.Comparison
