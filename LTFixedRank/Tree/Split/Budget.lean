import Mathlib

/-!
# The telescoping split budget: the arithmetic

Paper, Section 6.3, last paragraph. At one stage `n`, with marks `b_i`, parent separate roots
`p_i`, child separate roots `p_i^G` and shifts `d_G`:

* `rpow_sub_rpow_le_shift`: a positive logarithmic shift `log(p^G / b) ≤ d` costs at most `2 r d`
  when `b^r ≤ 5/4` and `r d ≤ 1/4`;
* `half_gain_le_sep_change`: the edges `(p_i)^r - b_i^r ≥ Σ_f g_{if}` and the payment
  `r Σ_G |G| d_G ≤ ¼ Σ g` give `Σ_i [(p_i)^r - (p_i^G)^r] ≥ ½ Σ g`;
* `sum_Icc_eq_sum_offset`: the parent ranks `1, …, Σ_c n_c` are tiled by the consecutive blocks
  `offset c + 1, …, offset c + n_c`.
-/

open Finset

namespace LTFixedRank

/-- A positive logarithmic shift costs at most `2 r d`. -/
theorem rpow_sub_rpow_le_shift {b p r d : ℝ} (hb : 0 < b) (hbp : b ≤ p) (hd : Real.log (p / b) ≤ d)
    (hr : 0 ≤ r) (hbr : b ^ r ≤ 5 / 4) (hrd : r * d ≤ 1 / 4) :
    p ^ r - b ^ r ≤ 2 * r * d := by
  have hp : 0 < p := hb.trans_le hbp
  have hlog0 : 0 ≤ Real.log (p / b) := Real.log_nonneg ((one_le_div hb).2 hbp)
  have hd0 : 0 ≤ d := hlog0.trans hd
  have hx0 : 0 ≤ r * d := mul_nonneg hr hd0
  have hsplit : p ^ r = b ^ r * Real.exp (r * Real.log (p / b)) := by
    have hpb : p = p / b * b := by field_simp
    conv_lhs => rw [hpb]
    rw [Real.mul_rpow (div_pos hp hb).le hb.le, Real.rpow_def_of_pos (div_pos hp hb),
      mul_comm (Real.log _) r]
    ring
  have hexp : Real.exp (r * Real.log (p / b)) ≤ Real.exp (r * d) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hr)
  -- `e^x - 1 ≤ x e^x ≤ (4/3) x` for `0 ≤ x ≤ 1/4`
  have hx1 : Real.exp (r * d) * (1 - r * d) ≤ 1 := by
    have h := Real.add_one_le_exp (-(r * d))
    have h2 : Real.exp (r * d) * Real.exp (-(r * d)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (r * d)]
  have hE : Real.exp (r * d) ≤ 4 / 3 := by
    have : Real.exp (r * d) * (3 / 4) ≤ 1 := by
      nlinarith [Real.exp_pos (r * d)]
    linarith
  have hb0 : 0 ≤ b ^ r := (Real.rpow_pos_of_pos hb r).le
  rw [hsplit]
  have h1 : Real.exp (r * d) - 1 ≤ 4 / 3 * (r * d) := by nlinarith [Real.exp_pos (r * d)]
  calc b ^ r * Real.exp (r * Real.log (p / b)) - b ^ r
      ≤ b ^ r * Real.exp (r * d) - b ^ r := by nlinarith
    _ = b ^ r * (Real.exp (r * d) - 1) := by ring
    _ ≤ 5 / 4 * (4 / 3 * (r * d)) := by
        apply mul_le_mul hbr h1 _ (by norm_num)
        linarith [Real.add_one_le_exp (r * d)]
    _ ≤ 2 * r * d := by nlinarith

variable {ι : Type*} {k : ℕ}

/-- The edges and the payment of the shifts give half of the gains in the separate changes. -/
theorem half_gain_le_sep_change (G : Fin k → Finset ι) (fast : Fin k → Finset ι)
    (p b : ι → ℝ) (pG : Fin k → ι → ℝ) (d : Fin k → ℝ) (g : ι → ι → ℝ) (r : ℝ)
    (hedge : ∀ c, ∀ i ∈ G c, ∑ f ∈ fast c, g i f ≤ p i ^ r - b i ^ r)
    (hcost : ∀ c, ∀ i ∈ G c, pG c i ^ r - b i ^ r ≤ 2 * r * d c)
    (hpaid : r * ∑ c, ((G c).card : ℝ) * d c ≤ (∑ c, ∑ i ∈ G c, ∑ f ∈ fast c, g i f) / 4) :
    (∑ c, ∑ i ∈ G c, ∑ f ∈ fast c, g i f) / 2 ≤ ∑ c, ∑ i ∈ G c, (p i ^ r - pG c i ^ r) := by
  have hsite : ∀ c, ∀ i ∈ G c, ∑ f ∈ fast c, g i f - 2 * r * d c ≤ p i ^ r - pG c i ^ r :=
    fun c i hi => by linarith [hedge c i hi, hcost c i hi]
  have hsum : ∑ c, ∑ i ∈ G c, (∑ f ∈ fast c, g i f - 2 * r * d c) ≤
      ∑ c, ∑ i ∈ G c, (p i ^ r - pG c i ^ r) :=
    sum_le_sum fun c _ => sum_le_sum fun i hi => hsite c i hi
  have hcard : ∑ c, ∑ i ∈ G c, (∑ f ∈ fast c, g i f - 2 * r * d c) =
      (∑ c, ∑ i ∈ G c, ∑ f ∈ fast c, g i f) - 2 * (r * ∑ c, ((G c).card : ℝ) * d c) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    ring
  linarith

/-- The rank offset of block `c`: the total size of the earlier blocks. -/
def blockOffset (a : Fin k → ℕ) (c : Fin k) : ℕ := ∑ c' ∈ univ.filter (· < c), a c'

theorem sum_range_eq_sum_offset (a : Fin k → ℕ) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ x ∈ range (∑ c, a c), g x = ∑ c, ∑ x ∈ range (a c), g (blockOffset a c + x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_range_add, ih (fun c => a c.castSucc)]
    have hoff : ∀ c : Fin k, blockOffset a c.castSucc = blockOffset (fun c => a c.castSucc) c := by
      intro c
      simp only [blockOffset]
      rw [show univ.filter (· < c.castSucc) = (univ.filter (· < c)).map Fin.castSuccEmb from ?_,
        sum_map]
      · rfl
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hx
        have hx' : (x : ℕ) < k := lt_trans (Fin.lt_def.1 hx) c.isLt
        exact ⟨⟨x, hx'⟩, Fin.lt_def.2 (Fin.lt_def.1 hx), Fin.ext rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact Fin.castSucc_lt_castSucc_iff.2 hy
    have hlast : blockOffset a (Fin.last k) = ∑ c : Fin k, a c.castSucc := by
      simp only [blockOffset]
      rw [show univ.filter (· < Fin.last k) = univ.map Fin.castSuccEmb from ?_, sum_map]
      · rfl
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hx
        exact ⟨⟨x, Fin.lt_def.1 hx⟩, Fin.ext rfl⟩
      · rintro ⟨y, rfl⟩
        exact Fin.castSucc_lt_last y
    simp only [hoff, hlast]

/-- The parent ranks `1, …, Σ_c n_c` are tiled by the assigned blocks. -/
theorem sum_Icc_eq_sum_offset (a : Fin k → ℕ) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ x ∈ Icc 1 (∑ c, a c), g x = ∑ c, ∑ x ∈ Icc 1 (a c), g (blockOffset a c + x) := by
  have h : ∀ (φ : ℕ → M) (N : ℕ), ∑ x ∈ Icc 1 N, φ x = ∑ x ∈ range N, φ (x + 1) := by
    intro φ N
    rw [range_eq_Ico, sum_Ico_add' (f := φ) (c := 1)]
    rfl
  rw [h, sum_range_eq_sum_offset a (fun x => g (x + 1))]
  refine sum_congr rfl fun c _ => ?_
  rw [h (fun x => g (blockOffset a c + x))]
  simp only [add_assoc]

end LTFixedRank
