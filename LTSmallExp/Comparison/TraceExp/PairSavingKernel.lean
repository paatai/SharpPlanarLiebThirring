import LTSmallExp.Comparison.Setup
import LTSmallExp.Comparison.TraceExp.Defs
import LTFixedRank.Bessel.Bounds

/-!
# Section 10, summation: the pair saving of the coupling

(paper, lines 1869–1874 and 1722–1725; blueprint §6.7.) Summed over the bands, the pair terms
`(w Q_ij²)[z_i, z_j]` become the divided difference at `a = log p_i`, `b = log p_j` of
`Φ(y) = e^{ry} Q_ij(y)²` in the physical log-momentum `y` (`hasSum_divDiff_band`).

For the exact kernel `Q(y) = K₀(e^y D)` put `t = e^y D`. Then
`Φ'/Φ = r − 2tK₁(t)/K₀(t) ≤ r − 2t ≤ −t` for `r ≤ 1 ≤ t`, since `K₀ ≤ K₁`. Hence
`Φ(a) ≤ e^{−v(a−b)} Φ(b)` with `v = e^b D`, and for `s = a − b > 0`
`Φ[a, b] ≤ −Φ(b)(1 − e^{−vs})/s ≤ −Φ(b) min(v, 1/s)/2`, while `Φ'(a) ≤ −vΦ(a)` at `s = 0`.
With `K₀(v) ≥ e^{−2} L(v)/3` this is the saving `c e^{rb} L(v)² min(v, 1/s)`
(`pairSaving_exact`; symmetric forms `pairSaving_exact_of_le`, `pairSaving_exact_min`). For
`a = log p_i`, `b = log p_j` and `D = |x_i − x_j|` it reads
`c min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)`.

On the real segment between the marks the actual entries satisfy `Q = (1 + O(ε)) K₀(e^y D)` and
`Q' = −(1 + O(ε)) e^y D K₁(e^y D)` (lines 1722–1725). The divided difference then moves by at
most `C ε e^{ra} K₀(e^b D)² min(1 + e^a D, 1/s)` (`divDiff_perturb`: mean value inequality and
`K₁/K₀ ≤ C(1 + 1/t)`), which the exact saving absorbs for `vs < 1` (then `s ≤ 1`) and small `ε`.
For `vs ≥ 1` the decay `Φ(a) ≤ e^{−1} Φ(b)` and the pointwise bounds on `Q` suffice. Hence the
saving persists for all `s` (`pairSaving_perturbed`, `pairSaving_perturbed_min`).
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 ell)

namespace PairSaving

theorem divDiff_comm (f : ℝ → ℝ) (a b : ℝ) : divDiff f a b = divDiff f b a := by
  unfold divDiff
  by_cases h : a = b
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_div_neg_eq, neg_sub, neg_sub]

theorem minInv_nonneg {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ minInv v s := by
  unfold minInv
  split_ifs
  · exact hv
  · exact le_min hv (by positivity)

theorem minInv_mono {v w s : ℝ} (hvw : v ≤ w) : minInv v s ≤ minInv w s := by
  unfold minInv
  split_ifs
  · exact hvw
  · exact min_le_min_right _ hvw

theorem minInv_mul_le {v s c : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) :
    minInv (c * v) s ≤ c * minInv v s := by
  unfold minInv
  split_ifs
  · exact le_rfl
  · rw [mul_min_of_nonneg _ _ (by linarith)]
    refine min_le_min_left _ ?_
    have : 0 ≤ 1 / s := by positivity
    nlinarith

/-- `1 − e^{−u} ≥ u/(1 + u) ≥ min(u, 1)/2` for `u ≥ 0`. -/
theorem min_div_two_le_one_sub_exp {u : ℝ} (hu : 0 ≤ u) : min u 1 / 2 ≤ 1 - Real.exp (-u) := by
  have hu1 : 0 < 1 + u := by linarith
  have h1 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu1 (by linarith [Real.add_one_le_exp u])
  have h2 : min u 1 / 2 ≤ u / (1 + u) := by
    rw [div_le_div_iff₀ (by norm_num) hu1]
    rcases le_total u 1 with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  have h3 : u / (1 + u) + 1 / (1 + u) = 1 := by
    rw [← add_div, add_comm u 1, div_self hu1.ne']
  linarith

/-- `K₀(v) ≥ e^{−2} L(v)/3`. -/
theorem mul_Lfun_le_besselK0 {v : ℝ} (hv : 0 < v) : Real.exp (-2) / 3 * Lfun v ≤ besselK0 v := by
  refine le_trans ?_ (LTFixedRank.exp_ell_le_besselK0 hv)
  unfold Lfun
  have hs : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have he : Real.exp (-v) ≤ Real.exp (-v) * ell v :=
    le_mul_of_one_le_right (Real.exp_pos _).le (LTFixedRank.ell_ge_one v)
  gcongr

/-- `K₀(v) ≤ 12 L(v)` for `v ≥ 1`. -/
theorem besselK0_le_Lfun {v : ℝ} (hv : 1 ≤ v) : besselK0 v ≤ 12 * Lfun v := by
  have h := LTFixedRank.besselK0_le_exp_ell (by linarith : 0 < v)
  rwa [LTFixedRank.ell_of_one_le hv, mul_one] at h

/-- `d/dy [e^{ry} K₀(e^y D)²] = e^{ry} K₀(t) (r K₀(t) − 2t K₁(t))`, `t = e^y D`. -/
theorem hasDerivAt_kernelSq {D : ℝ} (hD : 0 < D) (r y : ℝ) :
    HasDerivAt (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2)
      (Real.exp (r * y) * besselK0 (Real.exp y * D) *
        (r * besselK0 (Real.exp y * D) -
          2 * (Real.exp y * D * besselK1 (Real.exp y * D)))) y := by
  have ht : 0 < Real.exp y * D := mul_pos (Real.exp_pos y) hD
  have h1 : HasDerivAt (fun y => Real.exp y * D) (Real.exp y * D) y :=
    (Real.hasDerivAt_exp y).mul_const D
  have h2 : HasDerivAt (fun y => besselK0 (Real.exp y * D))
      (-besselK1 (Real.exp y * D) * (Real.exp y * D)) y := by
    have h := (LTFixedRank.hasDerivAt_besselK0 ht).comp y h1
    exact h
  have h3 : HasDerivAt (fun y => besselK0 (Real.exp y * D) ^ 2)
      (2 * besselK0 (Real.exp y * D) * (-besselK1 (Real.exp y * D) * (Real.exp y * D))) y := by
    convert h2.pow 2 using 1
    ring
  have h4 : HasDerivAt (fun y => Real.exp (r * y)) (Real.exp (r * y) * r) y := by
    simpa using ((hasDerivAt_id y).const_mul r).exp
  convert h4.mul h3 using 1
  ring

/-- **Pair saving of the exact kernel at coincidence**: `Φ'(a) ≤ −vΦ(a)` for `v = e^a D ≥ 1`. -/
theorem deriv_kernelSq_le {r D a : ℝ} (hr : r ≤ 1) (hv : 1 ≤ Real.exp a * D) :
    deriv (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a ≤
      -(Real.exp a * D * (Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2)) := by
  have hD : 0 < D := by
    by_contra h
    nlinarith [Real.exp_pos a, not_lt.1 h]
  rw [(hasDerivAt_kernelSq hD r a).deriv]
  set t := Real.exp a * D
  have ht : 0 < t := by linarith
  have hK := LTFixedRank.besselK0_pos ht
  have hK1 := LTFixedRank.besselK0_le_besselK1 ht
  have hE := Real.exp_pos (r * a)
  have h1 : r * besselK0 t - 2 * (t * besselK1 t) ≤ -(t * besselK0 t) := by nlinarith
  calc Real.exp (r * a) * besselK0 t * (r * besselK0 t - 2 * (t * besselK1 t))
      ≤ Real.exp (r * a) * besselK0 t * (-(t * besselK0 t)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = -(t * (Real.exp (r * a) * besselK0 t ^ 2)) := by ring

/-- `Φ(a) ≤ e^{−v(a−b)} Φ(b)` for `b ≤ a`, `r ≤ 1` and `v = e^b D ≥ 1`. -/
theorem kernelSq_le_exp_mul {r D a b : ℝ} (hr : r ≤ 1) (hba : b ≤ a) (hv : 1 ≤ Real.exp b * D) :
    Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2 ≤
      Real.exp (-(Real.exp b * D * (a - b))) *
        (Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2) := by
  have hD : 0 < D := by
    by_contra h
    nlinarith [Real.exp_pos b, not_lt.1 h]
  set v := Real.exp b * D with hv_def
  set Φ : ℝ → ℝ := fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2 with hΦ
  set Φ' : ℝ → ℝ := fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) *
    (r * besselK0 (Real.exp y * D) - 2 * (Real.exp y * D * besselK1 (Real.exp y * D))) with hΦ'
  have hΨ : ∀ y, HasDerivAt (fun y => Real.exp (v * y) * Φ y)
      (Real.exp (v * y) * v * Φ y + Real.exp (v * y) * Φ' y) y := by
    intro y
    have h4 : HasDerivAt (fun y => Real.exp (v * y)) (Real.exp (v * y) * v) y := by
      simpa using ((hasDerivAt_id y).const_mul v).exp
    exact h4.mul (hasDerivAt_kernelSq hD r y)
  have hanti : AntitoneOn (fun y => Real.exp (v * y) * Φ y) (Icc b a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc b a)
      (fun y _ => (hΨ y).continuousAt.continuousWithinAt)
      (fun y _ => (hΨ y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hΨ y).deriv]
    set t := Real.exp y * D
    have htv : v ≤ t := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.1.le) hD.le
    have ht : 0 < t := by linarith
    have hK := LTFixedRank.besselK0_pos ht
    have hK1 := LTFixedRank.besselK0_le_besselK1 ht
    have hE := Real.exp_pos (r * y)
    have hEv := Real.exp_pos (v * y)
    have h1 : v * besselK0 t + (r * besselK0 t - 2 * (t * besselK1 t)) ≤ 0 := by nlinarith
    have e : Real.exp (v * y) * v * Φ y + Real.exp (v * y) * Φ' y =
        Real.exp (v * y) * (Real.exp (r * y) * besselK0 t) *
          (v * besselK0 t + (r * besselK0 t - 2 * (t * besselK1 t))) := by
      simp only [hΦ, hΦ']
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  have h := hanti (left_mem_Icc.2 hba) (right_mem_Icc.2 hba) hba
  simp only at h
  have e1 : Φ a = Real.exp (-(v * a)) * (Real.exp (v * a) * Φ a) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have e2 : Real.exp (-(v * a)) * (Real.exp (v * b) * Φ b) = Real.exp (-(v * (a - b))) * Φ b := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  calc Φ a = Real.exp (-(v * a)) * (Real.exp (v * a) * Φ a) := e1
    _ ≤ Real.exp (-(v * a)) * (Real.exp (v * b) * Φ b) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp (-(v * (a - b))) * Φ b := e2

/-- `Φ[a, b] ≤ −Φ(b) min(v, 1/(a − b))/2` for `b < a`, `r ≤ 1` and `v = e^b D ≥ 1`. -/
theorem divDiff_kernelSq_le_of_lt {r D a b : ℝ} (hr : r ≤ 1) (hba : b < a)
    (hv : 1 ≤ Real.exp b * D) :
    divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b ≤
      -(Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2 *
        min (Real.exp b * D) (1 / (a - b)) / 2) := by
  have hs : 0 < a - b := sub_pos.2 hba
  have h := kernelSq_le_exp_mul hr hba.le hv
  set v := Real.exp b * D
  set Φa := Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2
  set Φb := Real.exp (r * b) * besselK0 v ^ 2
  have hΦb : 0 ≤ Φb := by positivity
  have hu := min_div_two_le_one_sub_exp (mul_nonneg (by linarith : 0 ≤ v) hs.le)
  have hmin : min v (1 / (a - b)) * (a - b) = min (v * (a - b)) 1 := by
    rw [min_mul_of_nonneg _ _ hs.le, one_div_mul_cancel hs.ne']
  unfold divDiff
  rw [ite_eq_right hba.ne', div_le_iff₀ hs]
  have e : -(Φb * min v (1 / (a - b)) / 2) * (a - b) = -(Φb * (min (v * (a - b)) 1 / 2)) := by
    rw [← hmin]
    ring
  rw [e]
  have h1 : Φb * (min (v * (a - b)) 1 / 2) ≤ Φb * (1 - Real.exp (-(v * (a - b)))) :=
    mul_le_mul_of_nonneg_left hu hΦb
  nlinarith

/-- `K₀(v)² ≥ e^{−4} L(v)²/9`. -/
theorem sq_Lfun_le_besselK0_sq {v : ℝ} (hv : 0 < v) :
    Real.exp (-4) / 9 * Lfun v ^ 2 ≤ besselK0 v ^ 2 := by
  have hL0 : 0 ≤ Lfun v := by unfold Lfun; positivity
  have h2 : (Real.exp (-2) / 3 * Lfun v) ^ 2 ≤ besselK0 v ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_Lfun_le_besselK0 hv) 2
  have e : (Real.exp (-2) / 3 * Lfun v) ^ 2 = Real.exp (-4) / 9 * Lfun v ^ 2 := by
    rw [mul_pow, div_pow, ← Real.exp_nat_mul]
    norm_num
  linarith

/-- The pair saving of the exact kernel with the constant `c = e^{−4}/18`. -/
theorem divDiff_kernelSq_le {r D a b : ℝ} (hr : r ≤ 1) (hba : b ≤ a) (hv : 1 ≤ Real.exp b * D) :
    divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b ≤
      -(Real.exp (-4) / 18 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
        minInv (Real.exp b * D) (a - b)) := by
  set v := Real.exp b * D with hv_def
  have hv0 : 0 < v := by linarith
  have hsq := sq_Lfun_le_besselK0_sq hv0
  have hL0 : 0 ≤ Lfun v := by unfold Lfun; positivity
  have hE := Real.exp_pos (r * b)
  rcases eq_or_lt_of_le hba with h | h
  · subst h
    have hd := deriv_kernelSq_le hr hv
    unfold divDiff minInv
    rw [ite_eq_left rfl, sub_self, ite_eq_left rfl]
    have h3 : Real.exp (-4) / 18 * Real.exp (r * b) * Lfun v ^ 2 * v ≤
        v * (Real.exp (r * b) * besselK0 v ^ 2) := by
      have : Real.exp (-4) / 18 * Lfun v ^ 2 ≤ besselK0 v ^ 2 := by
        have : 0 ≤ Real.exp (-4) * Lfun v ^ 2 := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_left this (mul_nonneg hv0.le hE.le)
      linarith
    linarith
  · have hd := divDiff_kernelSq_le_of_lt hr h hv
    have hs : a - b ≠ 0 := sub_ne_zero.2 h.ne'
    have hm0 : 0 ≤ min v (1 / (a - b)) := le_min hv0.le (by
      have := sub_pos.2 h
      positivity)
    unfold minInv
    rw [ite_eq_right hs]
    have h3 : Real.exp (-4) / 18 * Real.exp (r * b) * Lfun v ^ 2 * min v (1 / (a - b)) ≤
        Real.exp (r * b) * besselK0 v ^ 2 * min v (1 / (a - b)) / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hE.le hm0)
      nlinarith
    linarith

theorem minInv_le_self (v s : ℝ) : minInv v s ≤ v := by
  unfold minInv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `|q² − k²| ≤ 3εk²` if `|q − k| ≤ εk`, `ε ≤ 1`. -/
theorem abs_sq_sub_sq_le {q k ε : ℝ} (hk : 0 ≤ k) (hε1 : ε ≤ 1) (hq : |q - k| ≤ ε * k) :
    |q ^ 2 - k ^ 2| ≤ 3 * ε * k ^ 2 := by
  have h1 := abs_le.1 hq
  have hqk : |q + k| ≤ 3 * k := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hε1) hk]
  rw [show q ^ 2 - k ^ 2 = (q - k) * (q + k) by ring, abs_mul]
  calc |q - k| * |q + k| ≤ (ε * k) * (3 * k) :=
        mul_le_mul hq hqk (abs_nonneg _) (le_trans (abs_nonneg _) hq)
    _ = 3 * ε * k ^ 2 := by ring

/-- `|qq' + kp| ≤ ε(2k² + 3kp)` if `|q − k| ≤ εk`, `|q' + p| ≤ ε(k + p)`, `ε ≤ 1`. -/
theorem abs_mul_add_mul_le {q q' k p ε : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hε1 : ε ≤ 1)
    (hq : |q - k| ≤ ε * k) (hq' : |q' + p| ≤ ε * (k + p)) :
    |q * q' + k * p| ≤ ε * (2 * k ^ 2 + 3 * k * p) := by
  have h1 := abs_le.1 hq
  have hq2 : |q| ≤ 2 * k := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hε1) hk]
  have hX : |q * (q' + p)| ≤ 2 * k * (ε * (k + p)) := by
    rw [abs_mul]
    exact mul_le_mul hq2 hq' (abs_nonneg _) (by linarith)
  have hY : |p * (q - k)| ≤ p * (ε * k) := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hq hp
  rw [show q * q' + k * p = q * (q' + p) - p * (q - k) by ring, abs_le]
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  constructor <;> nlinarith

/-- `|r(q² − k²) + 2(qq' + kp)| ≤ ε(7k² + 6kp)` for `0 ≤ r ≤ 1`. -/
theorem abs_deriv_perturb_le {q q' k p r ε : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hε1 : ε ≤ 1) (hq : |q - k| ≤ ε * k) (hq' : |q' + p| ≤ ε * (k + p)) :
    |r * (q ^ 2 - k ^ 2) + 2 * (q * q' + k * p)| ≤ ε * (7 * k ^ 2 + 6 * k * p) := by
  have hA := abs_sq_sub_sq_le hk hε1 hq
  have hB := abs_mul_add_mul_le hk hp hε1 hq hq'
  have hrA : |r * (q ^ 2 - k ^ 2)| ≤ 3 * ε * k ^ 2 := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc r * |q ^ 2 - k ^ 2| ≤ 1 * |q ^ 2 - k ^ 2| :=
          mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ ≤ 3 * ε * k ^ 2 := by rw [one_mul]; exact hA
  calc |r * (q ^ 2 - k ^ 2) + 2 * (q * q' + k * p)|
      ≤ |r * (q ^ 2 - k ^ 2)| + |2 * (q * q' + k * p)| := abs_add_le _ _
    _ = |r * (q ^ 2 - k ^ 2)| + 2 * |q * q' + k * p| := by rw [abs_mul 2, abs_two]
    _ ≤ 3 * ε * k ^ 2 + 2 * (ε * (2 * k ^ 2 + 3 * k * p)) := by linarith
    _ = ε * (7 * k ^ 2 + 6 * k * p) := by ring

/-- `t K₁(t) ≤ C₁ (1 + t) K₀(t)`, from `K₁/K₀ ≤ C(1 + 1/t)`. -/
theorem exists_besselP_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 < t →
    t * besselK1 t ≤ C₁ * (1 + t) * besselK0 t := by
  obtain ⟨C, hC, h⟩ := LTFixedRank.besselK1_div_besselK0_le
  refine ⟨C, hC, fun t ht => ?_⟩
  have h1 := (div_le_iff₀ (LTFixedRank.besselK0_pos ht)).1 (h t ht)
  have e : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  calc t * besselK1 t ≤ t * (C * (1 + 1 / t) * besselK0 t) :=
        mul_le_mul_of_nonneg_left h1 ht.le
    _ = C * (1 + t) * besselK0 t := by linear_combination C * besselK0 t * e

/-- On `[b, a]` the derivative of `e^{ry}(Q² − K₀(e^y D)²)` is at most
`(7 + 6C₁) ε e^{ra} K₀(e^b D)² (1 + e^a D)` in absolute value. -/
theorem abs_deriv_diff_le {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hP : ∀ t : ℝ, 0 < t → t * besselK1 t ≤ C₁ * (1 + t) * besselK0 t)
    {r D ε a b y q q' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hD : 0 < D) (hε1 : ε ≤ 1)
    (hy : y ∈ Icc b a)
    (hq : |q - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D))
    (hq' : |q' + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) :
    |Real.exp (r * y) * r * q ^ 2 + Real.exp (r * y) * (2 * q * q') -
        Real.exp (r * y) * besselK0 (Real.exp y * D) *
          (r * besselK0 (Real.exp y * D) - 2 * (Real.exp y * D * besselK1 (Real.exp y * D)))| ≤
      (7 + 6 * C₁) * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
        (1 + Real.exp a * D) := by
  have hb0 : 0 < Real.exp b * D := mul_pos (Real.exp_pos b) hD
  have hty : Real.exp y * D ≤ Real.exp a * D :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.2) hD.le
  have hkb : besselK0 (Real.exp y * D) ≤ besselK0 (Real.exp b * D) :=
    LTFixedRank.besselK0_antitoneOn hb0 (mul_pos (Real.exp_pos y) hD)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.1) hD.le)
  have hEy : Real.exp (r * y) ≤ Real.exp (r * a) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 hr0)
  have ht : 0 < Real.exp y * D := mul_pos (Real.exp_pos y) hD
  set t := Real.exp y * D with ht_def
  set k := besselK0 t with hk_def
  set p := t * besselK1 t with hp_def
  have hk : 0 < k := LTFixedRank.besselK0_pos ht
  have hp : 0 ≤ p := mul_nonneg ht.le (LTFixedRank.besselK1_pos ht).le
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hq) hk
  have e : Real.exp (r * y) * r * q ^ 2 + Real.exp (r * y) * (2 * q * q') -
      Real.exp (r * y) * k * (r * k - 2 * p) =
      Real.exp (r * y) * (r * (q ^ 2 - k ^ 2) + 2 * (q * q' + k * p)) := by ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_deriv_perturb_le hk.le hp hr0 hr1 hε1 hq hq'
  have h2 : 7 * k ^ 2 + 6 * k * p ≤ (7 + 6 * C₁) * (1 + t) * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hP t ht) hk.le
    nlinarith [mul_nonneg ht.le (sq_nonneg k)]
  have h3 : (7 + 6 * C₁) * (1 + t) * k ^ 2 ≤
      (7 + 6 * C₁) * (1 + Real.exp a * D) * besselK0 (Real.exp b * D) ^ 2 := by
    have hC : 0 ≤ 7 + 6 * C₁ := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC)
      (pow_le_pow_left₀ hk.le hkb 2) (sq_nonneg _) (by positivity)
  calc Real.exp (r * y) * |r * (q ^ 2 - k ^ 2) + 2 * (q * q' + k * p)|
      ≤ Real.exp (r * y) * (ε * ((7 + 6 * C₁) * (1 + t) * k ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hε))
          (Real.exp_pos _).le
    _ ≤ Real.exp (r * a) *
          (ε * ((7 + 6 * C₁) * (1 + Real.exp a * D) * besselK0 (Real.exp b * D) ^ 2)) :=
        mul_le_mul hEy (mul_le_mul_of_nonneg_left h3 hε) (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

/-- The perturbation bound with the constant `7 + 6C₁`. -/
theorem divDiff_perturb_le {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hP : ∀ t : ℝ, 0 < t → t * besselK1 t ≤ C₁ * (1 + t) * besselK0 t)
    {r D ε a b : ℝ} {Q Q' : ℝ → ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hD : 0 < D) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hba : b ≤ a) (hQd : ∀ y ∈ Icc b a, HasDerivAt Q (Q' y) y)
    (hQ : ∀ y ∈ Icc b a, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D))
    (hQ' : ∀ y ∈ Icc b a, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) :
    |divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b -
        divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b| ≤
      (7 + 6 * C₁) * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
        minInv (1 + Real.exp a * D) (a - b) := by
  have hE : ∀ y, HasDerivAt (fun y => Real.exp (r * y)) (Real.exp (r * y) * r) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul r).exp
  have hΦQ : ∀ y ∈ Icc b a, HasDerivAt (fun y => Real.exp (r * y) * Q y ^ 2)
      (Real.exp (r * y) * r * Q y ^ 2 + Real.exp (r * y) * (2 * Q y * Q' y)) y := by
    intro y hy
    have h : HasDerivAt (fun y => Q y ^ 2) (2 * Q y * Q' y) y := by
      convert (hQd y hy).pow 2 using 1
      ring
    exact (hE y).mul h
  obtain ⟨M, hM⟩ : ∃ M, M = (7 + 6 * C₁) * ε * Real.exp (r * a) *
      besselK0 (Real.exp b * D) ^ 2 := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hbound : ∀ y ∈ Icc b a,
      |Real.exp (r * y) * r * Q y ^ 2 + Real.exp (r * y) * (2 * Q y * Q' y) -
        Real.exp (r * y) * besselK0 (Real.exp y * D) *
          (r * besselK0 (Real.exp y * D) - 2 * (Real.exp y * D * besselK1 (Real.exp y * D)))| ≤
        M * (1 + Real.exp a * D) := fun y hy => by
    rw [hM]
    exact abs_deriv_diff_le hC₁ hP hr0 hr1 hD hε1 hy (hQ y hy) (hQ' y hy)
  have hcrude : ∀ y ∈ Icc b a,
      |Real.exp (r * y) * Q y ^ 2 - Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2| ≤
        3 * (ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2) := fun y hy => by
    have ht : 0 < Real.exp y * D := mul_pos (Real.exp_pos y) hD
    have hk := LTFixedRank.besselK0_pos ht
    have hkb : besselK0 (Real.exp y * D) ≤ besselK0 (Real.exp b * D) :=
      LTFixedRank.besselK0_antitoneOn (mul_pos (Real.exp_pos b) hD) ht
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.1) hD.le)
    have hEy : Real.exp (r * y) ≤ Real.exp (r * a) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 hr0)
    have h1 := abs_sq_sub_sq_le hk.le hε1 (hQ y hy)
    have h2 : 3 * ε * besselK0 (Real.exp y * D) ^ 2 ≤ 3 * ε * besselK0 (Real.exp b * D) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hkb 2) (by linarith)
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (r * y) * |Q y ^ 2 - besselK0 (Real.exp y * D) ^ 2|
        ≤ Real.exp (r * a) * (3 * ε * besselK0 (Real.exp b * D) ^ 2) :=
          mul_le_mul hEy (h1.trans h2) (abs_nonneg _) (Real.exp_pos _).le
      _ = 3 * (ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2) := by ring
  rcases eq_or_lt_of_le hba with h | h
  · subst h
    unfold divDiff minInv
    rw [ite_eq_left rfl, ite_eq_left rfl, sub_self, ite_eq_left rfl,
      (hΦQ b ⟨le_rfl, le_rfl⟩).deriv, (hasDerivAt_kernelSq hD r b).deriv]
    exact hbound b ⟨le_rfl, le_rfl⟩
  · have hs : 0 < a - b := sub_pos.2 h
    have hma : a ∈ Icc b a := right_mem_Icc.2 hba
    have hmb : b ∈ Icc b a := left_mem_Icc.2 hba
    have hmvt := (convex_Icc b a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => Real.exp (r * y) * Q y ^ 2 - Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2)
      (fun y hy => ((hΦQ y hy).sub (hasDerivAt_kernelSq hD r y)).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hbound y hy) hmb hma
    simp only [Real.norm_eq_abs] at hmvt
    rw [abs_of_pos hs] at hmvt
    have h1 := hcrude a hma
    have h2 := hcrude b hmb
    have h3 : 6 * (ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2) ≤ M := by
      rw [hM]
      have : 0 ≤ ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 := by positivity
      nlinarith
    unfold divDiff minInv
    rw [ite_eq_right h.ne', ite_eq_right h.ne', ite_eq_right hs.ne', ← sub_div, abs_div,
      abs_of_pos hs, div_le_iff₀ hs, mul_min_of_nonneg _ _ hM0, min_mul_of_nonneg _ _ hs.le,
      mul_assoc M (1 / (a - b)), one_div_mul_cancel hs.ne', mul_one]
    have e : Real.exp (r * a) * Q a ^ 2 - Real.exp (r * b) * Q b ^ 2 -
        (Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2 -
          Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2) =
        (Real.exp (r * a) * Q a ^ 2 - Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2) -
          (Real.exp (r * b) * Q b ^ 2 - Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2) := by
      ring
    rw [e]
    refine le_min hmvt ?_
    calc _ ≤ |Real.exp (r * a) * Q a ^ 2 - Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2| +
          |Real.exp (r * b) * Q b ^ 2 - Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2| :=
          abs_sub _ _
      _ ≤ M := by linarith

end PairSaving

open PairSaving

/-- **Pair saving of the exact kernel** (paper, lines 1869–1874; blueprint §6.7): there is an
absolute `c > 0` such that for `r ≤ 1`, `b ≤ a` and `v = e^b D ≥ 1`,
`Φ[a, b] ≤ −c e^{rb} L(v)² min(v, 1/(a − b))` for `Φ(y) = e^{ry} K₀(e^y D)²`, where
`min(v, 1/0) = v`. -/
theorem pairSaving_exact : ∃ c : ℝ, 0 < c ∧ ∀ r D a b : ℝ, r ≤ 1 → b ≤ a →
    1 ≤ Real.exp b * D →
    divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b ≤
      -(c * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 * minInv (Real.exp b * D) (a - b)) :=
  ⟨Real.exp (-4) / 18, by positivity, fun _ _ _ _ hr hba hv => divDiff_kernelSq_le hr hba hv⟩

/-- The pair saving of the exact kernel with the roles of the endpoints exchanged (`a ≤ b`,
`v = e^a D ≥ 1`; `p_i ↔ p_j`), by the symmetry of divided differences. -/
theorem pairSaving_exact_of_le : ∃ c : ℝ, 0 < c ∧ ∀ r D a b : ℝ, r ≤ 1 → a ≤ b →
    1 ≤ Real.exp a * D →
    divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b ≤
      -(c * Real.exp (r * a) * Lfun (Real.exp a * D) ^ 2 * minInv (Real.exp a * D) (b - a)) := by
  obtain ⟨c, hc, h⟩ := pairSaving_exact
  exact ⟨c, hc, fun r D a b hr hab hv => (divDiff_comm _ a b).trans_le (h r D b a hr hab hv)⟩

/-- The pair saving of the exact kernel in symmetric form: with `v = e^{min(a,b)} D ≥ 1`,
`Φ[a, b] ≤ −c e^{r min(a,b)} L(v)² min(v, 1/|a − b|)`. For `a = log p_i`, `b = log p_j`,
`D = |x_i − x_j|` this is `−c min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)`. -/
theorem pairSaving_exact_min : ∃ c : ℝ, 0 < c ∧ ∀ r D a b : ℝ, r ≤ 1 →
    1 ≤ Real.exp (min a b) * D →
    divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b ≤
      -(c * Real.exp (r * min a b) * Lfun (Real.exp (min a b) * D) ^ 2 *
        minInv (Real.exp (min a b) * D) |a - b|) := by
  obtain ⟨c, hc, h⟩ := pairSaving_exact
  refine ⟨c, hc, fun r D a b hr hv => ?_⟩
  rcases le_total b a with hba | hab
  · rw [min_eq_right hba] at hv ⊢
    rw [abs_of_nonneg (sub_nonneg.2 hba)]
    exact h r D a b hr hba hv
  · rw [min_eq_left hab] at hv ⊢
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), divDiff_comm]
    exact h r D b a hr hab hv

/-- **Perturbation of the pair terms** (paper, lines 1722–1725; blueprint §6.5): if on the real
segment `[b, a]` between the marks `|Q − K₀(e^y D)| ≤ ε K₀(e^y D)` and
`|Q' + e^y D K₁(e^y D)| ≤ ε (K₀(e^y D) + e^y D K₁(e^y D))`, then the divided differences of
`e^{ry} Q²` and `e^{ry} K₀(e^y D)²` differ by at most
`C ε e^{ra} K₀(e^b D)² min(1 + e^a D, 1/(a − b))`. -/
theorem divDiff_perturb : ∃ C : ℝ, 0 < C ∧ ∀ (r D ε a b : ℝ) (Q Q' : ℝ → ℝ), 0 ≤ r → r ≤ 1 →
    0 < D → 0 ≤ ε → ε ≤ 1 → b ≤ a → (∀ y ∈ Icc b a, HasDerivAt Q (Q' y) y) →
    (∀ y ∈ Icc b a, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D)) →
    (∀ y ∈ Icc b a, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) →
    |divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b -
        divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b| ≤
      C * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
        minInv (1 + Real.exp a * D) (a - b) := by
  obtain ⟨C₁, hC₁, hP⟩ := exists_besselP_le
  exact ⟨7 + 6 * C₁, by linarith, fun r D ε a b Q Q' hr0 hr1 hD hε0 hε1 hba hQd hQ hQ' =>
    divDiff_perturb_le hC₁ hP hr0 hr1 hD hε0 hε1 hba hQd hQ hQ'⟩

/-- The perturbation bound for entries `Q = (1 + η) K₀(e^y D)` with `|η|, |η'| ≤ ε` on `[b, a]`:
`|(e^{ry} Q²)[a, b] − (e^{ry} K₀(e^y D)²)[a, b]| ≤ C ε (1 + e^a D) e^{ra} K₀(e^b D)²`. -/
theorem divDiff_perturb_eta : ∃ C : ℝ, 0 < C ∧ ∀ (r D ε a b : ℝ) (η η' : ℝ → ℝ), 0 ≤ r →
    r ≤ 1 → 0 < D → 0 ≤ ε → ε ≤ 1 → b ≤ a → (∀ y ∈ Icc b a, HasDerivAt η (η' y) y) →
    (∀ y ∈ Icc b a, |η y| ≤ ε) → (∀ y ∈ Icc b a, |η' y| ≤ ε) →
    |divDiff (fun y => Real.exp (r * y) * ((1 + η y) * besselK0 (Real.exp y * D)) ^ 2) a b -
        divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b| ≤
      C * ε * (1 + Real.exp a * D) * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 := by
  obtain ⟨C, hC, h⟩ := divDiff_perturb
  refine ⟨C, hC, fun r D ε a b η η' hr0 hr1 hD hε0 hε1 hba hηd hη hη' => ?_⟩
  have hK : ∀ y, HasDerivAt (fun y => besselK0 (Real.exp y * D))
      (-(Real.exp y * D * besselK1 (Real.exp y * D))) y := fun y => by
    have h2 : HasDerivAt (fun y => besselK0 (Real.exp y * D))
        (-besselK1 (Real.exp y * D) * (Real.exp y * D)) y := by
      have h := (LTFixedRank.hasDerivAt_besselK0 (mul_pos (Real.exp_pos y) hD)).comp y
        ((Real.hasDerivAt_exp y).mul_const D)
      exact h
    convert h2 using 1
    ring
  have hQd : ∀ y ∈ Icc b a, HasDerivAt (fun y => (1 + η y) * besselK0 (Real.exp y * D))
      (η' y * besselK0 (Real.exp y * D) +
        (1 + η y) * -(Real.exp y * D * besselK1 (Real.exp y * D))) y := fun y hy => by
    exact ((hηd y hy).const_add 1).mul (hK y)
  have hmain := h r D ε a b _ _ hr0 hr1 hD hε0 hε1 hba hQd (fun y hy => by
      have hk := (LTFixedRank.besselK0_pos (mul_pos (Real.exp_pos y) hD)).le
      rw [show (1 + η y) * besselK0 (Real.exp y * D) - besselK0 (Real.exp y * D) =
        η y * besselK0 (Real.exp y * D) by ring, abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (hη y hy) hk) (fun y hy => by
      have ht := mul_pos (Real.exp_pos y) hD
      have hk := (LTFixedRank.besselK0_pos ht).le
      have hp := (mul_pos ht (LTFixedRank.besselK1_pos ht)).le
      rw [show η' y * besselK0 (Real.exp y * D) +
          (1 + η y) * -(Real.exp y * D * besselK1 (Real.exp y * D)) +
          Real.exp y * D * besselK1 (Real.exp y * D) =
        η' y * besselK0 (Real.exp y * D) - η y * (Real.exp y * D * besselK1 (Real.exp y * D))
        by ring]
      calc _ ≤ |η' y * besselK0 (Real.exp y * D)| +
            |η y * (Real.exp y * D * besselK1 (Real.exp y * D))| := abs_sub _ _
        _ = |η' y| * besselK0 (Real.exp y * D) +
            |η y| * (Real.exp y * D * besselK1 (Real.exp y * D)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hp]
        _ ≤ ε * besselK0 (Real.exp y * D) +
            ε * (Real.exp y * D * besselK1 (Real.exp y * D)) :=
          add_le_add (mul_le_mul_of_nonneg_right (hη' y hy) hk)
            (mul_le_mul_of_nonneg_right (hη y hy) hp)
        _ = _ := by ring)
  refine hmain.trans ?_
  have h0 : 0 ≤ C * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 := by positivity
  calc C * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
        minInv (1 + Real.exp a * D) (a - b)
      ≤ C * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 * (1 + Real.exp a * D) :=
        mul_le_mul_of_nonneg_left (minInv_le_self _ _) h0
    _ = _ := by ring

namespace PairSaving

/-- The far regime `v(a − b) ≥ 1` of the perturbed pair saving: here only the pointwise bounds
on `Q` at the endpoints and the decay of the exact kernel enter. -/
theorem divDiff_perturbed_far {r D ε a b : ℝ} {Q : ℝ → ℝ} (hr1 : r ≤ 1) (hε1 : ε ≤ 1 / 20) (hba : b ≤ a) (hv : 1 ≤ Real.exp b * D)
    (hvs : 1 ≤ Real.exp b * D * (a - b))
    (hQa : |Q a - besselK0 (Real.exp a * D)| ≤ ε * besselK0 (Real.exp a * D))
    (hQb : |Q b - besselK0 (Real.exp b * D)| ≤ ε * besselK0 (Real.exp b * D)) :
    divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
      -(Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
        minInv (Real.exp b * D) (a - b)) := by
  have hv0 : 0 < Real.exp b * D := by linarith
  have hD : 0 < D := by
    by_contra h
    nlinarith [Real.exp_pos b, not_lt.1 h]
  have hs : 0 < a - b := by
    by_contra h
    nlinarith [mul_nonneg hv0.le (neg_nonneg.2 (not_lt.1 h))]
  have hsq := sq_Lfun_le_besselK0_sq hv0
  have hL0 : 0 ≤ Lfun (Real.exp b * D) := by unfold Lfun; positivity
  have hEb := Real.exp_pos (r * b)
  have hka := (LTFixedRank.besselK0_pos (mul_pos (Real.exp_pos a) hD)).le
  have hkb := (LTFixedRank.besselK0_pos hv0).le
  have hQa2 : Q a ^ 2 ≤ (1 + ε) ^ 2 * besselK0 (Real.exp a * D) ^ 2 := by
    have h := abs_le.1 hQa
    rw [← mul_pow]
    exact sq_le_sq' (by linarith) (by linarith)
  have hQb2 : (1 - ε) ^ 2 * besselK0 (Real.exp b * D) ^ 2 ≤ Q b ^ 2 := by
    have h := abs_le.1 hQb
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hkb) (by linarith) 2
  have hexp : Real.exp (-(Real.exp b * D * (a - b))) ≤ 1 / 2 := by
    have h1 : Real.exp (-(Real.exp b * D * (a - b))) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (r * b) * besselK0 (Real.exp b * D) ^ 2 := ⟨_, rfl⟩
  have hdec := kernelSq_le_exp_mul hr1 hba hv
  rw [← hX] at hdec
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hYa : Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2 ≤ X / 2 := by
    calc _ ≤ Real.exp (-(Real.exp b * D * (a - b))) * X := hdec
      _ ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hexp hX0
      _ = X / 2 := by ring
  have h1 : Real.exp (r * a) * Q a ^ 2 ≤ (1 + ε) ^ 2 * (X / 2) := by
    calc Real.exp (r * a) * Q a ^ 2
        ≤ Real.exp (r * a) * ((1 + ε) ^ 2 * besselK0 (Real.exp a * D) ^ 2) :=
          mul_le_mul_of_nonneg_left hQa2 (Real.exp_pos _).le
      _ = (1 + ε) ^ 2 * (Real.exp (r * a) * besselK0 (Real.exp a * D) ^ 2) := by ring
      _ ≤ (1 + ε) ^ 2 * (X / 2) := mul_le_mul_of_nonneg_left hYa (sq_nonneg _)
  have h2 : (1 - ε) ^ 2 * X ≤ Real.exp (r * b) * Q b ^ 2 := by
    calc (1 - ε) ^ 2 * X
        = Real.exp (r * b) * ((1 - ε) ^ 2 * besselK0 (Real.exp b * D) ^ 2) := by
          rw [hX]; ring
      _ ≤ Real.exp (r * b) * Q b ^ 2 := mul_le_mul_of_nonneg_left hQb2 hEb.le
  have h3 : (1 + ε) ^ 2 * (X / 2) - (1 - ε) ^ 2 * X ≤ -(X / 4) := by
    have : 0 ≤ -(1 / 4) - ((1 + ε) ^ 2 / 2 - (1 - ε) ^ 2) := by nlinarith [sq_nonneg ε]
    linarith [mul_nonneg hX0 this]
  have h4 : Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 ≤ X / 4 := by
    have := mul_le_mul_of_nonneg_left hsq hEb.le
    rw [hX]
    linarith
  have hmin : minInv (Real.exp b * D) (a - b) * (a - b) ≤ 1 := by
    unfold minInv
    rw [ite_eq_right hs.ne']
    calc min (Real.exp b * D) (1 / (a - b)) * (a - b) ≤ 1 / (a - b) * (a - b) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
      _ = 1 := one_div_mul_cancel hs.ne'
  have h5 : -(Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2) ≤
      -(Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
        minInv (Real.exp b * D) (a - b)) * (a - b) := by
    have hc0 : 0 ≤ Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 := by
      positivity
    have := mul_le_mul_of_nonneg_left hmin hc0
    linarith
  unfold divDiff
  rw [ite_eq_right (sub_pos.1 hs).ne', div_le_iff₀ hs]
  linarith

/-- The near regime `v(a − b) < 1` of the perturbed pair saving: here `a − b ≤ 1`, and the
exact saving absorbs the perturbation bound. -/
theorem divDiff_perturbed_near {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hP : ∀ t : ℝ, 0 < t → t * besselK1 t ≤ C₁ * (1 + t) * besselK0 t)
    {r D ε a b : ℝ} {Q Q' : ℝ → ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε2 : 1728 * (7 + 6 * C₁) * ε ≤ Real.exp (-4) / 36) (hba : b ≤ a)
    (hv : 1 ≤ Real.exp b * D) (hvs : Real.exp b * D * (a - b) < 1)
    (hQd : ∀ y ∈ Icc b a, HasDerivAt Q (Q' y) y)
    (hQ : ∀ y ∈ Icc b a, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D))
    (hQ' : ∀ y ∈ Icc b a, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) :
    divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
      -(Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
        minInv (Real.exp b * D) (a - b)) := by
  have hv0 : 0 < Real.exp b * D := by linarith
  have hD : 0 < D := by
    by_contra h
    nlinarith [Real.exp_pos b, not_lt.1 h]
  have hL0 : 0 ≤ Lfun (Real.exp b * D) := by unfold Lfun; positivity
  have hEb := Real.exp_pos (r * b)
  have hs0 : 0 ≤ a - b := sub_nonneg.2 hba
  have hm0 : 0 ≤ minInv (Real.exp b * D) (a - b) := minInv_nonneg hv0.le hs0
  have hs1 : a - b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hv) hs0]
  have hK := divDiff_kernelSq_le hr1 hba hv
  have hpert := divDiff_perturb_le hC₁ hP hr0 hr1 hD hε0 hε1 hba hQd hQ hQ'
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hEa : Real.exp (r * a) ≤ 3 * Real.exp (r * b) := by
    have hrs : r * (a - b) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hr1 hs0]
    have h1 : Real.exp (r * a) = Real.exp (r * (a - b)) * Real.exp (r * b) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hrs).trans he3) hEb.le
  have hKv : besselK0 (Real.exp b * D) ^ 2 ≤ 144 * Lfun (Real.exp b * D) ^ 2 := by
    have h := pow_le_pow_left₀ (LTFixedRank.besselK0_pos hv0).le (besselK0_le_Lfun hv) 2
    rw [mul_pow] at h
    linarith
  have hW : minInv (1 + Real.exp a * D) (a - b) ≤ 4 * minInv (Real.exp b * D) (a - b) := by
    have h1 : Real.exp a * D = Real.exp (a - b) * (Real.exp b * D) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have h2 : Real.exp (a - b) ≤ 3 := (Real.exp_le_exp.2 hs1).trans he3
    have h3 : 1 + Real.exp a * D ≤ 4 * (Real.exp b * D) := by
      rw [h1]
      linarith [mul_le_mul_of_nonneg_right h2 hv0.le]
    exact (minInv_mono h3).trans (minInv_mul_le (by norm_num) hs0)
  have hW0 : 0 ≤ minInv (1 + Real.exp a * D) (a - b) := minInv_nonneg (by positivity) hs0
  have hprod : Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
      minInv (1 + Real.exp a * D) (a - b) ≤
      3 * Real.exp (r * b) * (144 * Lfun (Real.exp b * D) ^ 2) *
        (4 * minInv (Real.exp b * D) (a - b)) :=
    mul_le_mul (mul_le_mul hEa hKv (sq_nonneg _) (by positivity)) hW hW0 (by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
      minInv (Real.exp b * D) (a - b) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact mul_nonneg (by positivity) hm0
  have herr : (7 + 6 * C₁) * ε * Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
      minInv (1 + Real.exp a * D) (a - b) ≤ Real.exp (-4) / 36 * Z := by
    calc _ = (7 + 6 * C₁) * ε * (Real.exp (r * a) * besselK0 (Real.exp b * D) ^ 2 *
          minInv (1 + Real.exp a * D) (a - b)) := by ring
      _ ≤ (7 + 6 * C₁) * ε * (3 * Real.exp (r * b) * (144 * Lfun (Real.exp b * D) ^ 2) *
          (4 * minInv (Real.exp b * D) (a - b))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1728 * (7 + 6 * C₁) * ε * Z := by rw [hZ]; ring
      _ ≤ Real.exp (-4) / 36 * Z := mul_le_mul_of_nonneg_right hε2 hZ0
  have habs := le_abs_self (divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b -
      divDiff (fun y => Real.exp (r * y) * besselK0 (Real.exp y * D) ^ 2) a b)
  have hKZ : Real.exp (-4) / 18 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
      minInv (Real.exp b * D) (a - b) = Real.exp (-4) / 18 * Z := by rw [hZ]; ring
  have hgoal : Real.exp (-4) / 36 * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 *
      minInv (Real.exp b * D) (a - b) = Real.exp (-4) / 36 * Z := by rw [hZ]; ring
  rw [hgoal]
  rw [hKZ] at hK
  linarith

end PairSaving

/-- **Pair saving for the perturbed entries** (paper, lines 1869–1874 with lines 1722–1725):
there are absolute `c, ε₀ > 0` such that if `0 ≤ r ≤ 1`, `b ≤ a`, `v = e^b D ≥ 1`, `ε ≤ ε₀`, and
on the segment `[b, a]` `|Q − K₀(e^y D)| ≤ ε K₀(e^y D)` and
`|Q' + e^y D K₁(e^y D)| ≤ ε (K₀(e^y D) + e^y D K₁(e^y D))`, then
`(e^{ry} Q²)[a, b] ≤ −c e^{rb} L(v)² min(v, 1/(a − b))`. For `v(a − b) ≥ 1` this follows from the
decay `Φ(a) ≤ e^{−v(a−b)} Φ(b)` of the exact kernel and the pointwise bounds on `Q`; for
`v(a − b) < 1` from the exact saving and the perturbation bound `divDiff_perturb`. -/
theorem pairSaving_perturbed : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (r D ε a b : ℝ) (Q Q' : ℝ → ℝ),
    0 ≤ r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → b ≤ a → 1 ≤ Real.exp b * D →
    (∀ y ∈ Icc b a, HasDerivAt Q (Q' y) y) →
    (∀ y ∈ Icc b a, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D)) →
    (∀ y ∈ Icc b a, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) →
    divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
      -(c * Real.exp (r * b) * Lfun (Real.exp b * D) ^ 2 * minInv (Real.exp b * D) (a - b)) := by
  obtain ⟨C₁, hC₁, hP⟩ := exists_besselP_le
  have hC₃ : 0 < 7 + 6 * C₁ := by linarith
  refine ⟨Real.exp (-4) / 36, min (1 / 20) (Real.exp (-4) / 18 / (3456 * (7 + 6 * C₁))),
    by positivity, by positivity, fun r D ε a b Q Q' hr0 hr1 hε0 hε hba hv hQd hQ hQ' => ?_⟩
  have hε1 : ε ≤ 1 / 20 := hε.trans (min_le_left _ _)
  by_cases hvs : 1 ≤ Real.exp b * D * (a - b)
  · exact divDiff_perturbed_far hr1 hε1 hba hv hvs (hQ a (right_mem_Icc.2 hba))
      (hQ b (left_mem_Icc.2 hba))
  · have hε2 : 1728 * (7 + 6 * C₁) * ε ≤ Real.exp (-4) / 36 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3456 * (7 + 6 * C₁))).1
        (hε.trans (min_le_right _ _))
      linarith
    exact divDiff_perturbed_near hC₁ hP hr0 hr1 hε0 (by linarith) hε2 hba hv (not_le.1 hvs)
      hQd hQ hQ'

/-- The pair saving for the perturbed entries in symmetric form: with `v = e^{min(a,b)} D ≥ 1`
and the hypotheses on the segment between `a` and `b`,
`(e^{ry} Q²)[a, b] ≤ −c e^{r min(a,b)} L(v)² min(v, 1/|a − b|)`. -/
theorem pairSaving_perturbed_min : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ (r D ε a b : ℝ) (Q Q' : ℝ → ℝ), 0 ≤ r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
    1 ≤ Real.exp (min a b) * D →
    (∀ y ∈ uIcc a b, HasDerivAt Q (Q' y) y) →
    (∀ y ∈ uIcc a b, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D)) →
    (∀ y ∈ uIcc a b, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
      ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) →
    divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
      -(c * Real.exp (r * min a b) * Lfun (Real.exp (min a b) * D) ^ 2 *
        minInv (Real.exp (min a b) * D) |a - b|) := by
  obtain ⟨c, ε₀, hc, hε₀, h⟩ := pairSaving_perturbed
  refine ⟨c, ε₀, hc, hε₀, fun r D ε a b Q Q' hr0 hr1 hε0 hε hv hQd hQ hQ' => ?_⟩
  rcases le_total b a with hba | hab
  · rw [uIcc_of_ge hba] at hQd hQ hQ'
    rw [min_eq_right hba] at hv ⊢
    rw [abs_of_nonneg (sub_nonneg.2 hba)]
    exact h r D ε a b Q Q' hr0 hr1 hε0 hε hba hv hQd hQ hQ'
  · rw [uIcc_of_le hab] at hQd hQ hQ'
    rw [min_eq_left hab] at hv ⊢
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), divDiff_comm]
    exact h r D ε b a Q Q' hr0 hr1 hε0 hε hab hv hQd hQ hQ'

end LTSmallExp.Comparison
