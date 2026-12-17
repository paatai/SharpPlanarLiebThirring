import Mathlib

/-!
# Section 10, summation over bands: the partition of unity

(paper, line 1201.) Let `φ` be a bump on `ℝ` about `0` (a `ContDiffBump`) with `1/2 ≤ rIn` and
`rOut ≤ 1`. The periodization `S(x) = Σ_{n∈ℤ} φ(x − n)` has at most three nonzero terms near
every point, so it is smooth; it is `1`-periodic, and `S ≥ 1` since `φ(x − n) = 1` for the
nearest integer `n`. Hence `χ₀ = φ/S` is smooth, nonnegative, vanishes where `φ` does, and
`Σ_n χ₀(· − n) = 1` (`BandBump.hasSum_div`).

For a smooth `χ₀` supported in `(−11/20, 11/20)` the weights `w(x) = e^{rx} χ₀(x/d)` satisfy
`d^k |w^{(k)}| ≤ W₀` for `k ≤ 7` and `0 ≤ rd ≤ 1` (`BandBump.iteratedDeriv_le`): by the Leibniz
rule `d^k |w^{(k)}(x)| ≤ Σ_j C(k,j) (rd)^j e^{rx} |χ₀^{(k−j)}(x/d)|`, and `e^{rx} ≤ e^{11/20}`
where `χ₀^{(k−j)}(x/d) ≠ 0`.
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace BandBump

section Periodize

variable (f : ContDiffBump (0 : ℝ))

theorem abs_lt_of_ne_zero {x : ℝ} (hx : f x ≠ 0) : |x| < f.rOut := by
  have h : x ∈ Function.support f := hx
  rwa [f.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h

theorem eq_one_of_abs_le (hin : 1 / 2 ≤ f.rIn) {x : ℝ} (hx : |x| ≤ 1 / 2) : f x = 1 :=
  f.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith)

/-- Only `n ∈ [⌊x⌋ − 1, ⌊x⌋ + 1]` contribute to `S(x)`. -/
theorem eq_zero_of_notMem (hout : f.rOut ≤ 1) (x : ℝ) (n : ℤ)
    (hn : n ∉ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1)) : f (x - n) = 0 := by
  by_contra h
  apply hn
  have h1 := abs_lt.1 ((abs_lt_of_ne_zero f h).trans_le hout)
  have h2 := Int.floor_le x
  have h3 := Int.lt_floor_add_one x
  have ha : (n : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hb : ((⌊x⌋ - 2 : ℤ) : ℝ) < n := by push_cast; linarith
  have ha' := Int.cast_lt.1 ha
  have hb' := Int.cast_lt.1 hb
  rw [Finset.mem_Icc]
  constructor <;> omega

theorem hasSum_tsum (hout : f.rOut ≤ 1) (x : ℝ) :
    HasSum (fun n : ℤ => f (x - n)) (∑' n : ℤ, f (x - n)) :=
  (summable_of_ne_finset_zero (s := Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1))
    fun n hn => eq_zero_of_notMem f hout x n hn).hasSum

theorem tsum_nonneg' (x : ℝ) : 0 ≤ ∑' n : ℤ, f (x - n) :=
  tsum_nonneg fun _ => f.nonneg

/-- `S ≥ 1`: the nearest integer `n` has `|x − n| ≤ 1/2`. -/
theorem one_le_tsum (hin : 1 / 2 ≤ f.rIn) (hout : f.rOut ≤ 1) (x : ℝ) :
    1 ≤ ∑' n : ℤ, f (x - n) :=
  calc (1 : ℝ) = f (x - round x) := (eq_one_of_abs_le f hin (abs_sub_round x)).symm
    _ ≤ ∑' n : ℤ, f (x - n) :=
        (hasSum_tsum f hout x).summable.le_tsum (round x) fun _ _ => f.nonneg

/-- `S` is `1`-periodic. -/
theorem tsum_sub_intCast (x : ℝ) (m : ℤ) : ∑' n : ℤ, f (x - m - n) = ∑' n : ℤ, f (x - n) := by
  rw [← (Equiv.addLeft m).tsum_eq (fun n : ℤ => f (x - n))]
  congr 1
  funext n
  simp only [Equiv.coe_addLeft, Int.cast_add]
  ring_nf

/-- `S` is smooth: near `x₀` it is the finite sum over `n ∈ [⌊x₀⌋ − 2, ⌊x₀⌋ + 2]`. -/
theorem contDiff_tsum (hout : f.rOut ≤ 1) (m : ℕ) :
    ContDiff ℝ m fun x => ∑' n : ℤ, f (x - n) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hloc : (fun x => ∑' n : ℤ, f (x - n)) =ᶠ[𝓝 x₀]
      fun x => ∑ n ∈ Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 2), f (x - n) := by
    filter_upwards [Ioo_mem_nhds (show x₀ - 1 < x₀ by linarith)
      (show x₀ < x₀ + 1 by linarith)] with x hx
    refine tsum_eq_sum fun n hn => ?_
    by_contra h
    apply hn
    have h1 := abs_lt.1 ((abs_lt_of_ne_zero f h).trans_le hout)
    have h2 := Int.floor_le x₀
    have h3 := Int.lt_floor_add_one x₀
    have ha : (n : ℝ) < ((⌊x₀⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith [hx.2]
    have hb : ((⌊x₀⌋ - 3 : ℤ) : ℝ) < n := by push_cast; linarith [hx.1]
    have ha' := Int.cast_lt.1 ha
    have hb' := Int.cast_lt.1 hb
    rw [Finset.mem_Icc]
    constructor <;> omega
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
  exact (ContDiff.sum fun n _ => f.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt

/-- `Σ_n φ(x − n)/S(x − n) = 1`. -/
theorem hasSum_div (hin : 1 / 2 ≤ f.rIn) (hout : f.rOut ≤ 1) (x : ℝ) :
    HasSum (fun n : ℤ => f (x - n) / ∑' m : ℤ, f (x - n - m)) 1 := by
  have hS := one_le_tsum f hin hout x
  have e : (fun n : ℤ => f (x - n) / ∑' m : ℤ, f (x - n - m)) =
      fun n : ℤ => f (x - n) / ∑' m : ℤ, f (x - m) := by
    funext n
    rw [tsum_sub_intCast]
  rw [e]
  have h := (hasSum_tsum f hout x).div_const (∑' m : ℤ, f (x - m))
  rwa [div_self (by linarith)] at h

end Periodize

section Weight

variable {χ : ℝ → ℝ}

theorem tsupport_subset (hs : Function.support χ ⊆ Ioo (-(11 / 20)) (11 / 20)) :
    tsupport χ ⊆ Icc (-(11 / 20)) (11 / 20) :=
  closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc

theorem mem_of_iteratedDeriv_ne_zero (hs : Function.support χ ⊆ Ioo (-(11 / 20)) (11 / 20))
    {j : ℕ} {y : ℝ} (hy : iteratedDeriv j χ y ≠ 0) : y ∈ Icc (-(11 / 20)) (11 / 20) := by
  refine tsupport_subset hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j ?_)
  intro h
  apply hy
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, norm_zero]

theorem exists_bound (hχ : ∀ m : ℕ, ContDiff ℝ m χ)
    (hs : Function.support χ ⊆ Ioo (-(11 / 20)) (11 / 20)) (j : ℕ) :
    ∃ B : ℝ, ∀ y, |iteratedDeriv j χ y| ≤ B := by
  have hc : Continuous (iteratedDeriv j χ) := (hχ j).continuous_iteratedDeriv j le_rfl
  have hcs : HasCompactSupport (iteratedDeriv j χ) := HasCompactSupport.intro isCompact_Icc
    fun y hy => by
      by_contra h
      exact hy (mem_of_iteratedDeriv_ne_zero hs h)
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨B, fun y => by simpa [Real.norm_eq_abs] using hB y⟩

/-- The scale invariant derivative bounds of `w(x) = e^{rx} χ₀(x/d)`. -/
theorem iteratedDeriv_le (hχ : ∀ m : ℕ, ContDiff ℝ m χ)
    (hs : Function.support χ ⊆ Ioo (-(11 / 20)) (11 / 20)) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ r d : ℝ, 0 ≤ r → 0 < d → r * d ≤ 1 →
      ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k (fun x => Real.exp (r * x) * χ (x / d)) x| ≤ W₀ := by
  choose B hB using exists_bound hχ hs
  set B₀ := ∑ j ∈ Finset.range 8, |B j| with hB₀
  have hB₀0 : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hBle : ∀ j < 8, ∀ y, |iteratedDeriv j χ y| ≤ B₀ := fun j hj y =>
    (hB j y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_range.2 hj)))
  refine ⟨256 * B₀ + 1, by positivity, fun r d hr hd hrd k hk x => ?_⟩
  have hE : ContDiff ℝ k fun x => Real.exp (r * x) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hGd : (fun x => χ (x / d)) = fun x => χ (d⁻¹ * x) := by
    funext x
    rw [div_eq_inv_mul]
  have hG : ContDiff ℝ k fun x => χ (x / d) := by
    rw [hGd]
    exact (hχ k).comp (contDiff_const.mul contDiff_id)
  have hL := norm_iteratedFDeriv_mul_le hE hG x (n := k) le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hL
  have hterm : ∀ i ∈ Finset.range (k + 1), d ^ k * ((k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun x => Real.exp (r * x)) x‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun x => χ (x / d)) x‖) ≤ (k.choose i : ℝ) * (2 * B₀) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_exp_const_mul, hGd, iteratedDeriv_comp_const_mul (hχ _), Real.norm_eq_abs,
      Real.norm_eq_abs]
    beta_reduce
    have hC : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
    by_cases hz : iteratedDeriv (k - i) χ (d⁻¹ * x) = 0
    · rw [hz, mul_zero, abs_zero, mul_zero, mul_zero]
      positivity
    have hmem := mem_of_iteratedDeriv_ne_zero hs hz
    have hxd : |d⁻¹ * x| ≤ 11 / 20 := abs_le.2 hmem
    have hx : |x| ≤ 11 / 20 * d := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hd), inv_mul_le_iff₀ hd] at hxd
      linarith
    have hrx : r * x ≤ 11 / 20 := by
      calc r * x ≤ r * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hr
        _ ≤ r * (11 / 20 * d) := mul_le_mul_of_nonneg_left hx hr
        _ = 11 / 20 * (r * d) := by ring
        _ ≤ 11 / 20 := by nlinarith
    have hexp : Real.exp (r * x) ≤ 2 := by
      have h1 : Real.exp (r * x) ≤ Real.exp (11 / 20) := Real.exp_le_exp.2 hrx
      have h2 : Real.exp (11 / 20) ≤ 2 := by
        have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h4 : Real.exp (11 / 20) ^ 2 = Real.exp (11 / 10) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h5 : Real.exp (11 / 10) ≤ Real.exp 1 * Real.exp (1 / 10) := by
          rw [← Real.exp_add]; norm_num
        have h6 : Real.exp (1 / 10) ≤ 1 / (1 - 1 / 10) :=
          Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num) |>.le
        nlinarith [Real.exp_pos (11 / 20), Real.exp_pos (1 / 10), Real.exp_pos 1]
      linarith
    have hBk : |iteratedDeriv (k - i) χ (d⁻¹ * x)| ≤ B₀ := hBle (k - i) (by omega) _
    have hrd : (r * d) ^ i ≤ 1 := pow_le_one₀ (mul_nonneg hr hd.le) hrd
    have hdk : d ^ k = d ^ i * d ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
    have e : d ^ k * ((k.choose i : ℝ) * |r ^ i * Real.exp (r * x)| *
        |d⁻¹ ^ (k - i) * iteratedDeriv (k - i) χ (d⁻¹ * x)|) =
        (k.choose i : ℝ) * ((r * d) ^ i * (Real.exp (r * x) *
          |iteratedDeriv (k - i) χ (d⁻¹ * x)|)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr i), abs_of_pos (Real.exp_pos _),
        abs_of_pos (pow_pos (inv_pos.2 hd) _), hdk, mul_pow, inv_pow]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc (r * d) ^ i * (Real.exp (r * x) * |iteratedDeriv (k - i) χ (d⁻¹ * x)|)
        ≤ 1 * (2 * B₀) := mul_le_mul hrd (mul_le_mul hexp hBk (abs_nonneg _) (by norm_num))
          (by positivity) zero_le_one
      _ = 2 * B₀ := one_mul _
  calc d ^ k * |iteratedDeriv k (fun x => Real.exp (r * x) * χ (x / d)) x|
      ≤ d ^ k * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x => Real.exp (r * x)) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun x => χ (x / d)) x‖ :=
        mul_le_mul_of_nonneg_left hL (pow_nonneg hd.le k)
    _ = ∑ i ∈ Finset.range (k + 1), d ^ k * ((k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x => Real.exp (r * x)) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun x => χ (x / d)) x‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * B₀) := Finset.sum_le_sum hterm
    _ = 2 ^ k * (2 * B₀) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ 7 * (2 * B₀) := by
        gcongr
        · norm_num
    _ ≤ 256 * B₀ + 1 := by linarith

end Weight

end BandBump

end LTSmallExp.Comparison
