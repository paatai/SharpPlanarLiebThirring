import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.Reduction.Squares.Final

/-!
# Section 10: (offsum), the slow receivers: tools for the bound at a receiving point

Elementary and numerical lemmas for `OffsumP.eventually_recvWeight_le`:

* `L(u)² ≤ C L(v)²` for `u ≥ e^d (v − 1)`, and for `u ≥ 11T/12`, `v ≤ T/3 + 1`;
* packing of separated centers with the weight `e^{−λ|y − x_i|/2}` (`packHalf`);
* the absorption of the constants of the four classes of senders by `F = e^{−dA/48}`, and the
  conditions `RecvNum` on `g`, which hold for small `g`;
* the log of gaps `s_ij` of two sites with `t_j < t_i`.
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace OffsumP

variable {ι : Type*}

/-! ### Elementary bounds -/

/-- `L(v)² = e^{−2v}/(1 + v)` for `v ≥ 0`. -/
theorem Lfun_sq_eq_exp_div {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 = Real.exp (-(2 * v)) / (1 + v) := by
  rw [Lfun, div_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * -v = -(2 * v) by push_cast; ring]

/-- `L(v)² ≤ e^{−2v}` for `v ≥ 0`. -/
theorem Lfun_sq_le_exp_neg {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 ≤ Real.exp (-(2 * v)) := by
  rw [Lfun_sq_eq_exp_div hv]
  exact div_le_self (Real.exp_pos _).le (by linarith)

/-- `(1 + v) e^{−dv/2} ≤ 2/d` for `0 < d ≤ 1`. -/
theorem one_add_mul_exp_neg_le {d v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (1 + v) * Real.exp (-(d * v / 2)) ≤ 2 / d := by
  have h1 := Real.add_one_le_exp (d * v / 2)
  have h2 : Real.exp (-(d * v / 2)) * Real.exp (d * v / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : (1 + v) * d ≤ 2 * Real.exp (d * v / 2) := by nlinarith
  rw [le_div_iff₀ hd]
  calc (1 + v) * Real.exp (-(d * v / 2)) * d = (1 + v) * d * Real.exp (-(d * v / 2)) := by ring
    _ ≤ 2 * Real.exp (d * v / 2) * Real.exp (-(d * v / 2)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, mul_comm (Real.exp _), h2, mul_one]

/-- For `u ≥ e^d (v − 1)`: `L(u)² ≤ e^{2e^d} (1 + v) e^{−2dv} L(v)²`. -/
theorem Lfun_sq_le_of_exp_mul_le {d u v : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (huv : Real.exp d * (v - 1) ≤ u) :
    Lfun u ^ 2 ≤ Real.exp (2 * Real.exp d) * ((1 + v) * Real.exp (-(2 * d * v))) * Lfun v ^ 2 := by
  have h1 : (1 + d) * v ≤ Real.exp d * v :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp d]) hv
  have h2 : Real.exp (-(2 * u)) ≤
      Real.exp (2 * Real.exp d) * Real.exp (-(2 * d * v)) * Real.exp (-(2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc Lfun u ^ 2 ≤ Real.exp (-(2 * u)) := Lfun_sq_le_exp_neg hu
    _ ≤ Real.exp (2 * Real.exp d) * Real.exp (-(2 * d * v)) * Real.exp (-(2 * v)) := h2
    _ = Real.exp (2 * Real.exp d) * ((1 + v) * Real.exp (-(2 * d * v))) *
          (Real.exp (-(2 * v)) / (1 + v)) := by
        field_simp
    _ = _ := by rw [Lfun_sq_eq_exp_div hv]

/-- For `u ≥ 11T/12`, `v ≤ w + 1` and `3w ≤ T`: `L(u)² ≤ 2e² e^{−2T/3} L(v)²`. -/
theorem Lfun_sq_le_of_far {T u v w : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hu : 11 / 12 * T ≤ u) (hvw : v ≤ w + 1) (hwT : 3 * w ≤ T) :
    Lfun u ^ 2 ≤ 2 * Real.exp 2 * Real.exp (-(2 / 3 * T)) * Lfun v ^ 2 := by
  have hT : 0 ≤ T := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hL : Real.exp (-(2 * (w + 1))) / (1 + (w + 1)) ≤ Lfun v ^ 2 := by
    rw [← Lfun_sq_eq_exp_div (by linarith)]
    exact pow_le_pow_left₀ (Lfun_nonneg _) (Lfun_le_of_le hv hvw) 2
  have h1 : Real.exp (-(2 / 3 * T) - 2) / (2 + T) ≤
      Real.exp (-(2 * (w + 1))) / (1 + (w + 1)) :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by linarith) (by linarith)
  have h2 : 2 + T ≤ 2 * Real.exp (T / 2) := by linarith [Real.add_one_le_exp (T / 2)]
  have key : Real.exp (-(11 / 6 * T)) * (2 + T) ≤
      2 * Real.exp 2 * Real.exp (-(2 / 3 * T)) * Real.exp (-(2 / 3 * T) - 2) := by
    have e1 : 2 * Real.exp 2 * Real.exp (-(2 / 3 * T)) * Real.exp (-(2 / 3 * T) - 2) =
        Real.exp (-(11 / 6 * T)) * (2 * Real.exp (T / 2)) := by
      have e2 : (2 : ℝ) * Real.exp 2 * Real.exp (-(2 / 3 * T)) * Real.exp (-(2 / 3 * T) - 2) =
          2 * Real.exp (2 + -(2 / 3 * T) + (-(2 / 3 * T) - 2)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [e2, show 2 + -(2 / 3 * T) + (-(2 / 3 * T) - 2) = -(11 / 6 * T) + T / 2 by ring,
        Real.exp_add]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  calc Lfun u ^ 2 ≤ Real.exp (-(2 * u)) := Lfun_sq_le_exp_neg hu0
    _ ≤ Real.exp (-(11 / 6 * T)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 * Real.exp 2 * Real.exp (-(2 / 3 * T)) * (Real.exp (-(2 / 3 * T) - 2) / (2 + T)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
        exact key
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans hL) (by positivity)

/-- The constant `32 e^{1/8} · 4/(1 − e^{−3/8})` of `sum_exp_le_of_sep` with `b = 1/2`. -/
def packHalf : ℝ := 32 * Real.exp (1 / 2 / 4) / (1 / 2) ^ 2 / (1 - Real.exp (-(3 * (1 / 2) / 4)))

theorem packHalf_pos : 0 < packHalf := by
  have : Real.exp (-(3 * (1 / 2) / 4) : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have : 0 < 1 - Real.exp (-(3 * (1 / 2) / 4) : ℝ) := by linarith
  unfold packHalf
  positivity

/-- Packing with the weight `e^{−λ|y − x_i|/2}`: for `σ/λ`-separated points with `σ ≥ 1` the
sum is at most `9 packHalf`. -/
theorem sum_exp_half_le_of_sep (S : Finset ι) (x : ι → Plane) (y : Plane)
    {lam σ : ℝ} (hlam : 0 < lam) (hσ : 1 ≤ σ)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → σ / lam ≤ dist (x i) (x i')) :
    ∑ i ∈ S, Real.exp (-(lam * dist y (x i) / 2)) ≤ 9 * packHalf := by
  have h := sum_exp_le_of_sep S x y hlam (by linarith : (0 : ℝ) < σ)
    (by norm_num : (0 : ℝ) < 1 / 2) hsep
  have h9 : (1 + 2 / σ) ^ 2 ≤ 9 := by
    have h1 : 2 / σ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 0 ≤ 2 / σ := by positivity
    nlinarith
  calc ∑ i ∈ S, Real.exp (-(lam * dist y (x i) / 2))
      = ∑ i ∈ S, Real.exp (-(1 / 2 * (lam * dist y (x i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring_nf
    _ ≤ _ := h
    _ = (1 + 2 / σ) ^ 2 * packHalf := by unfold packHalf; ring
    _ ≤ 9 * packHalf := mul_le_mul_of_nonneg_right h9 packHalf_pos.le

/-! ### Numerical absorptions

With `F = e^{−y/48}`, `y = dA`, the condition `K F ≤ g⁵` absorbs the polynomial factors. -/

/-- `e^{−ky/48} = (e^{−y/48})^k`. -/
theorem exp_neg_div_eq_pow (y : ℝ) (k : ℕ) (hk : 0 < k) :
    Real.exp (-(y / (48 / k))) = Real.exp (-(y / 48)) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- The constant of the senders with `s_ij ≤ 4d`. -/
theorem absorb_close {g d y K : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgd : g ≤ d) (hy : 0 ≤ y)
    (hK : 2 * Real.exp 7 ≤ K) (hs : K * Real.exp (-(y / 48)) ≤ g ^ 5) :
    Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6)) * Real.exp (-(y / 12))) ≤
      Real.exp (-(y / 16)) := by
  have hd : 0 < d := hg.trans_le hgd
  have e6 : Real.exp (-(y / 6)) = Real.exp (-(y / 48)) ^ 8 := by
    rw [← exp_neg_div_eq_pow y 8 (by norm_num)]; norm_num
  have e12 : Real.exp (-(y / 12)) = Real.exp (-(y / 48)) ^ 4 := by
    rw [← exp_neg_div_eq_pow y 4 (by norm_num)]; norm_num
  have e16 : Real.exp (-(y / 16)) = Real.exp (-(y / 48)) ^ 3 := by
    rw [← exp_neg_div_eq_pow y 3 (by norm_num)]; norm_num
  have e7 : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(y / 48)) := ⟨_, rfl⟩
  rw [e6, e12, e16, ← hF]
  rw [← hF] at hs
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  have hF1 : F ≤ 1 := hF ▸ Real.exp_le_one_iff.2 (by linarith)
  have hg5 : g ^ 5 ≤ d := (pow_le_of_le_one hg.le hg1 (by norm_num)).trans hgd
  have hc : 2 * Real.exp 7 * F ≤ d :=
    ((mul_le_mul_of_nonneg_right hK hF0.le).trans hs).trans hg5
  have hF9 : F ^ 9 ≤ F := pow_le_of_le_one hF0.le hF1 (by norm_num)
  calc Real.exp 1 * (2 * Real.exp 6 / d * F ^ 8 * F ^ 4)
      = 2 * Real.exp 7 * F ^ 9 / d * F ^ 3 := by rw [e7]; ring
    _ ≤ 2 * Real.exp 7 * F / d * F ^ 3 := by gcongr
    _ ≤ 1 * F ^ 3 := by
        gcongr
        rw [div_le_one hd]; exact hc
    _ = F ^ 3 := one_mul _

/-- The constant of the senders with `4d < s_ij ≤ log 3`. -/
theorem absorb_comparable {g cw d y K : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hcw : 0 < cw) (hgd : g ≤ d)
    (hy : 0 ≤ y) (hK : 108 * Real.exp 7 * (packHalf / cw) ≤ K)
    (hs : K * Real.exp (-(y / 48)) ≤ g ^ 5) :
    Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6))) * (2 / g / cw) * (9 * packHalf) ≤
      Real.exp (-(y / 16)) / 3 := by
  have hd : 0 < d := hg.trans_le hgd
  have hP := packHalf_pos
  have e6 : Real.exp (-(y / 6)) = Real.exp (-(y / 48)) ^ 8 := by
    rw [← exp_neg_div_eq_pow y 8 (by norm_num)]; norm_num
  have e16 : Real.exp (-(y / 16)) = Real.exp (-(y / 48)) ^ 3 := by
    rw [← exp_neg_div_eq_pow y 3 (by norm_num)]; norm_num
  have e7 : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(y / 48)) := ⟨_, rfl⟩
  rw [e6, e16, ← hF]
  rw [← hF] at hs
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  have hF1 : F ≤ 1 := hF ▸ Real.exp_le_one_iff.2 (by linarith)
  have hdg : g ^ 5 ≤ d * g := by
    calc g ^ 5 ≤ g ^ 2 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
      _ = g * g := sq g
      _ ≤ d * g := mul_le_mul_of_nonneg_right hgd hg.le
  have hc : 108 * Real.exp 7 * (packHalf / cw) * F ≤ d * g :=
    ((mul_le_mul_of_nonneg_right hK hF0.le).trans hs).trans hdg
  have hF5 : F ^ 5 ≤ F := pow_le_of_le_one hF0.le hF1 (by norm_num)
  calc Real.exp 1 * (2 * Real.exp 6 / d * F ^ 8) * (2 / g / cw) * (9 * packHalf)
      = 36 * Real.exp 7 * (packHalf / cw) * F ^ 5 / (d * g) * F ^ 3 := by rw [e7]; ring
    _ ≤ 36 * Real.exp 7 * (packHalf / cw) * F / (d * g) * F ^ 3 := by gcongr
    _ ≤ 1 / 3 * F ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = F ^ 3 / 3 := by ring

/-- The constant of the senders with `log 3 < s_ij ≤ 2J/g`, using
`e^{4J} e^{−A/12} ≤ e^{−dA/12}`. -/
theorem absorb_moderate {g cw d A J K : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hcw : 0 < cw)
    (hd1 : d ≤ 1 / 2) (hJ1 : 1 ≤ J) (hJg : J * g ≤ 1) (hJA : 96 * J ≤ A)
    (hK : 486 * Real.exp 2 * (packHalf / cw) ≤ K) (hs : K * Real.exp (-(d * A / 48)) ≤ g ^ 5) :
    Real.exp (4 * J) * (2 * Real.exp 2 * Real.exp (-(A / 12))) * (3 * J / g / cw) *
      ((2 * J / g + 1) * (9 * packHalf)) ≤ Real.exp (-(d * A / 16)) / 3 := by
  have hA : 0 ≤ A := by linarith
  have hP := packHalf_pos
  have e12 : Real.exp (-(d * A / 12)) = Real.exp (-(d * A / 48)) ^ 4 := by
    rw [← exp_neg_div_eq_pow (d * A) 4 (by norm_num)]; norm_num
  have e16 : Real.exp (-(d * A / 16)) = Real.exp (-(d * A / 48)) ^ 3 := by
    rw [← exp_neg_div_eq_pow (d * A) 3 (by norm_num)]; norm_num
  have hEA : Real.exp (4 * J) * Real.exp (-(A / 12)) ≤ Real.exp (-(d * A / 12)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(d * A / 48)) := ⟨_, rfl⟩
  rw [e12, ← hF] at hEA
  rw [e16, ← hF]
  rw [← hF] at hs
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  have hg2 : 0 < g ^ 2 := by positivity
  have hJ3 : 3 * J / g ≤ 3 / g ^ 2 := by
    rw [div_le_div_iff₀ hg hg2]; nlinarith
  have hJ2 : 2 * J / g + 1 ≤ 3 / g ^ 2 := by
    have h1 : 2 * J / g ≤ 2 / g ^ 2 := by rw [div_le_div_iff₀ hg hg2]; nlinarith
    have h2 : 1 ≤ 1 / g ^ 2 := by
      rw [le_div_iff₀ hg2, one_mul]; nlinarith
    calc 2 * J / g + 1 ≤ 2 / g ^ 2 + 1 / g ^ 2 := add_le_add h1 h2
      _ = 3 / g ^ 2 := by ring
  have hg54 : g ^ 5 ≤ g ^ 4 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have hc : 486 * Real.exp 2 * (packHalf / cw) * F ≤ g ^ 4 :=
    ((mul_le_mul_of_nonneg_right hK hF0.le).trans hs).trans hg54
  calc Real.exp (4 * J) * (2 * Real.exp 2 * Real.exp (-(A / 12))) * (3 * J / g / cw) *
        ((2 * J / g + 1) * (9 * packHalf))
      = 2 * Real.exp 2 * (Real.exp (4 * J) * Real.exp (-(A / 12))) * (3 * J / g) *
          (2 * J / g + 1) * (9 * packHalf / cw) := by ring
    _ ≤ 2 * Real.exp 2 * F ^ 4 * (3 / g ^ 2) * (3 / g ^ 2) * (9 * packHalf / cw) := by
        gcongr
    _ = 162 * Real.exp 2 * (packHalf / cw) * F / g ^ 4 * F ^ 3 := by
        field_simp
        ring
    _ ≤ 1 / 3 * F ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = F ^ 3 / 3 := by ring

/-- The senders with `s_ij > 2J/g`: the ratio `q = e^{2 − A/12} ≤ 1/2` of the classes and the
constant of their sum. -/
theorem absorb_large {g cw d A K : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hcw : 0 < cw) (hd1 : d ≤ 1)
    (hA : 36 ≤ A) (hK : 108 * Real.exp 4 * (packHalf / cw) ≤ K)
    (hs : K * Real.exp (-(d * A / 48)) ≤ g ^ 5) :
    Real.exp (2 - A / 12) ≤ 1 / 2 ∧
      2 * (2 * Real.exp 2 / g / cw * (9 * packHalf) * Real.exp (2 - A / 12)) ≤
        Real.exp (-(d * A / 16)) / 3 := by
  have hP := packHalf_pos
  constructor
  · calc Real.exp (2 - A / 12) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, inv_eq_one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have e12 : Real.exp (-(d * A / 12)) = Real.exp (-(d * A / 48)) ^ 4 := by
    rw [← exp_neg_div_eq_pow (d * A) 4 (by norm_num)]; norm_num
  have e16 : Real.exp (-(d * A / 16)) = Real.exp (-(d * A / 48)) ^ 3 := by
    rw [← exp_neg_div_eq_pow (d * A) 3 (by norm_num)]; norm_num
  have hq : Real.exp (2 - A / 12) ≤ Real.exp 2 * Real.exp (-(d * A / 12)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(d * A / 48)) := ⟨_, rfl⟩
  rw [e12, ← hF] at hq
  rw [e16, ← hF]
  rw [← hF] at hs
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  have hg5 : g ^ 5 ≤ g := pow_le_of_le_one hg.le hg1 (by norm_num)
  have hc : 108 * Real.exp 4 * (packHalf / cw) * F ≤ g :=
    ((mul_le_mul_of_nonneg_right hK hF0.le).trans hs).trans hg5
  calc 2 * (2 * Real.exp 2 / g / cw * (9 * packHalf) * Real.exp (2 - A / 12))
      ≤ 2 * (2 * Real.exp 2 / g / cw * (9 * packHalf) * (Real.exp 2 * F ^ 4)) := by gcongr
    _ = 36 * Real.exp 4 * (packHalf / cw) * F / g * F ^ 3 := by rw [e4]; ring
    _ ≤ 1 / 3 * F ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hg]
        linarith
    _ = F ^ 3 / 3 := by ring

/-- The constants above are at most `500 e⁷ (1 + packHalf/cw)`. -/
theorem le_recvConst {cw c m : ℝ} (hcw : 0 < cw) (hc : c ≤ 500) (hm : m ≤ 7) :
    c * Real.exp m * (packHalf / cw) ≤ 500 * Real.exp 7 * (1 + packHalf / cw) := by
  have hP : 0 ≤ packHalf / cw := div_nonneg packHalf_pos.le hcw.le
  have h1 : c * Real.exp m ≤ 500 * Real.exp 7 :=
    mul_le_mul hc (Real.exp_le_exp.2 hm) (Real.exp_pos _).le (by norm_num)
  calc c * Real.exp m * (packHalf / cw) ≤ 500 * Real.exp 7 * (packHalf / cw) :=
        mul_le_mul_of_nonneg_right h1 hP
    _ ≤ 500 * Real.exp 7 * (1 + packHalf / cw) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Two sites with `t_j < t_i` -/

theorem sgap_swap (t : ι → ℝ) (i j : ι) : sgap t j i = sgap t i j := by
  rw [sgap, sgap, ← inv_div, Real.log_inv, abs_neg]

theorem sgap_nonneg (t : ι → ℝ) (i j : ι) : 0 ≤ sgap t i j := abs_nonneg _

theorem vdist_swap (t : ι → ℝ) (x : ι → Plane) (i j : ι) : vdist t x j i = vdist t x i j := by
  rw [vdist, vdist, min_comm, dist_comm]

theorem vdist_of_lt {t : ι → ℝ} (x : ι → Plane) {i j : ι} (hij : t j < t i) :
    vdist t x i j = t j * dist (x i) (x j) := by
  rw [vdist, min_eq_right hij.le]

/-- `t_i = e^{s_ij} t_j` for `0 < t_j < t_i`. -/
theorem eq_exp_sgap_mul {t : ι → ℝ} {i j : ι} (hj : 0 < t j) (hij : t j < t i) :
    t i = Real.exp (sgap t i j) * t j := by
  have h : sgap t i j = Real.log (t i / t j) := abs_of_pos (Real.log_pos ((one_lt_div hj).2 hij))
  rw [h, Real.exp_log (div_pos (hj.trans hij) hj), div_mul_cancel₀ _ hj.ne']

theorem rpow_eq_exp_sgap_mul {t : ι → ℝ} {i j : ι} (hj : 0 < t j) (hij : t j < t i) (ρ : ℝ) :
    t i ^ ρ = Real.exp (ρ * sgap t i j) * t j ^ ρ := by
  conv_lhs => rw [eq_exp_sgap_mul hj hij]
  rw [Real.mul_rpow (Real.exp_pos _).le hj.le, ← Real.exp_mul, mul_comm (sgap t i j)]

/-- `t_i ≤ c t_j` when `s_ij ≤ log c`. -/
theorem le_mul_of_sgap_le {t : ι → ℝ} {i j : ι} (hj : 0 < t j) (hij : t j < t i) {c : ℝ}
    (hc : 0 < c) (hs : sgap t i j ≤ Real.log c) : t i ≤ c * t j := by
  rw [eq_exp_sgap_mul hj hij]
  refine mul_le_mul_of_nonneg_right ?_ hj.le
  calc Real.exp (sgap t i j) ≤ Real.exp (Real.log c) := Real.exp_le_exp.2 hs
    _ = c := Real.exp_log hc

/-- `c t_j < t_i` when `log c < s_ij`. -/
theorem mul_lt_of_lt_sgap {t : ι → ℝ} {i j : ι} (hj : 0 < t j) (hij : t j < t i) {c : ℝ}
    (hc : 0 < c) (hs : Real.log c < sgap t i j) : c * t j < t i := by
  rw [eq_exp_sgap_mul hj hij]
  refine mul_lt_mul_of_pos_right ?_ hj
  calc c = Real.exp (Real.log c) := (Real.exp_log hc).symm
    _ < Real.exp (sgap t i j) := Real.exp_lt_exp.2 hs

/-- `e^a t_j ≤ t_i` when `a ≤ s_ij`. -/
theorem exp_mul_le_of_le_sgap {t : ι → ℝ} {i j : ι} (hj : 0 < t j) (hij : t j < t i) {a : ℝ}
    (ha : a ≤ sgap t i j) : Real.exp a * t j ≤ t i := by
  rw [eq_exp_sgap_mul hj hij]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) hj.le

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_three_le_two : Real.log 3 ≤ 2 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- The numerical conditions on `g` used at a receiving point (`d = d₀'`). -/
structure RecvNum (g cw : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1 / 4
  g_le_d : g ≤ Scales.d₀' g
  d_le : Scales.d₀' g ≤ 1 / 100
  one_le_J : 1 ≤ Scales.J g
  J_mul_le : Scales.J g * g ≤ 1
  J_le_A : 96 * Scales.J g ≤ Scales.A g
  dA_ge : 6 ≤ Scales.d₀' g * Scales.A g
  small : 500 * Real.exp 7 * (1 + packHalf / cw) * Real.exp (-(Scales.d₀' g * Scales.A g / 48)) ≤
    g ^ 5

theorem RecvNum.d_pos {g cw : ℝ} (hn : RecvNum g cw) : 0 < Scales.d₀' g :=
  hn.g_pos.trans_le hn.g_le_d

theorem RecvNum.A_ge {g cw : ℝ} (hn : RecvNum g cw) : 96 ≤ Scales.A g := by
  linarith [hn.J_le_A, hn.one_le_J]

/-- The conditions `RecvNum` hold for small `g`. -/
theorem eventually_recvNum {cw : ℝ} (hcw : 0 < cw) : ∀ᶠ g in 𝓝[>] 0, RecvNum g cw := by
  have hK : 0 < 500 * Real.exp 7 * (1 + packHalf / cw) := by have := packHalf_pos; positivity
  have hd0 : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      g ∈ Ioo 0 (min (1 / 4) (1 / (500 * Real.exp 7 * (1 + packHalf / cw)))) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (by positivity))
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (30 / 1000 : ℝ) ≤ 1 / 100 :=
    hd0.eventually (eventually_le_nhds (by norm_num))
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 1 ≤ Scales.J g := Scales.tendsto_J.eventually_ge_atTop 1
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 96 ≤ g ^ (-(1 / 1000 : ℝ)) :=
    (Scales.tendsto_rpow_neg_atTop (by norm_num)).eventually_ge_atTop 96
  have h5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 6 ≤ g ^ (-(21 / 1000 : ℝ)) :=
    (Scales.tendsto_rpow_neg_atTop (by norm_num)).eventually_ge_atTop 6
  have h6 := Squares.eventually_exp_neg_rpow_le (t := 1 / 48) (p := 21 / 1000) (q := 0) 0 6
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h1, h2, h3, h4, h5, h6] with g hg hd hJ hAJ hdA hexp
  obtain ⟨hg0, hg1⟩ := hg
  have hg14 : g ≤ 1 / 4 := hg1.le.trans (min_le_left _ _)
  have hgK : g * (500 * Real.exp 7 * (1 + packHalf / cw)) ≤ 1 := by
    have := hg1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hK] at this
    linarith
  have edA : Scales.d₀' g * Scales.A g = g ^ (-(21 / 1000 : ℝ)) := by
    rw [Scales.d₀', Scales.A, ← Real.rpow_add hg0]
    norm_num
  have eAJ : Scales.A g = g ^ (-(1 / 1000 : ℝ)) * Scales.J g := by
    rw [Scales.A, Scales.J, ← Real.rpow_add hg0]
    norm_num
  have hgd : g ≤ Scales.d₀' g := by
    calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
      _ ≤ g ^ (30 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg0 (by linarith) (by norm_num)
  have hJg : Scales.J g * g ≤ 1 := by
    rw [Scales.J, ← Real.rpow_add_one hg0.ne']
    exact Real.rpow_le_one hg0.le (by linarith) (by norm_num)
  refine ⟨hg0, hg14, hgd, hd, hJ, hJg, ?_, ?_, ?_⟩
  · rw [eAJ]
    nlinarith [Scales.J_pos hg0]
  · rw [edA]; exact hdA
  · rw [edA]
    have h7 : Real.exp (-(g ^ (-(21 / 1000 : ℝ)) / 48)) ≤ g ^ 6 := by
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hexp
      calc Real.exp (-(g ^ (-(21 / 1000 : ℝ)) / 48))
          = Real.exp (-(1 / 48 * g ^ (-(21 / 1000 : ℝ)))) := by ring_nf
        _ ≤ g ^ 6 := hexp
    calc 500 * Real.exp 7 * (1 + packHalf / cw) * Real.exp (-(g ^ (-(21 / 1000 : ℝ)) / 48))
        ≤ 500 * Real.exp 7 * (1 + packHalf / cw) * g ^ 6 := by gcongr
      _ = g * (500 * Real.exp 7 * (1 + packHalf / cw)) * g ^ 5 := by ring
      _ ≤ 1 * g ^ 5 := by gcongr
      _ = g ^ 5 := one_mul _

end OffsumP

end LTSmallExp.Comparison
