import LTSmallExp.Trace.Gap
import LTFixedRank.Bessel.Bounds

/-!
# Near pairs (paper, Section 4, lines 724–738)

For marks `s`, distinct points `x`, a clipping level `U > 0` and `H = Trace.traceGap U s x`:

* `pair_excess_main` (the statement `Local.pair_excess` of `Matrix/Outputs.lean`): for `i ≠ j`
  with `v = e^{s_i} |x_i - x_j|` and `ρ ≥ 0`,
  `∫_{s_i - 2}^{s_i + 2} e^{ρz} H(z) dz ≥ c e^{ρ(s_i - 2)} e^{-2v} / ((1 + v)² (1 + |s_i - s_j|))`;
* `pairs_main` (the statement `Local.pairs`): with `nn i` a nearest neighbour of `i`, the same
  bounds for the sites with `s_i ≥ a + 2` sum to at most `C ∫_a^∞ e^{ρz} H(z) dz`.

Proof (lines 724–738).
1. *Test matrices of a matching* (`sum_pair_le_traceGap`). Let `b = b(z)` be the clipped
   diagonal. For pairs `{k, π k}` with pairwise disjoint supports and vectors `(α_k, β_k)` with
   `α_k² + β_k² ≤ 1`, the matrix `Q = Σ_k w_k w_kᵀ + 1_{b > 0}`, with `w_k = α_k e_k + β_k e_{π k}`
   and the indicator taken on the sites outside the pairs, satisfies `0 ≤ Q ≤ 1`, so
   `tr(Q M^c(z)) ≤ tr(M^c(z))₊`. As `U > 0`, `b_m ≥ s_m - z` and `(b_m)₊ = (s_m - z)₊`; hence
   `H(z) ≥ Σ_k (α_k² (s_k - z) + β_k² (s_{π k} - z) + 2 α_k β_k K₀(e^z |x_k - x_{π k}|)
   - (s_k - z)₊ - (s_{π k} - z)₊)`, the sum of the excesses of the unclipped `2 × 2` blocks tested
   with `(α_k, β_k)` (no cross terms: disjoint supports).
2. *One pair* (`pair_test`). Let `σ = s_i`, `τ = s_j`, `D = |x_i - x_j|`, `v = e^σ D`,
   `b = (1 + v)⁻¹` and `Δ = |σ - τ|`. For `z ≤ σ + b`, `e^z D ≤ v e^b ≤ v/(1 - b) = 1 + v`, so
   `K₀(e^z D) ≥ K₀(1 + v) ≥ h = (e^{-3}/6) e^{-v}/√(1 + v)`; moreover `h ≤ b`.
   * If `Δ ≤ h`, the vector `(7/10, 7/10)` gives an excess `≥ h/5` on `[σ, σ + h/4]`.
   * If `Δ > h`, put the weight `1 - t²` on the upper mark and `t = h/(4Δ)` on the lower one:
     between the marks the excess is `≥ 2(1 - t²) t h - 2t²Δ ≥ h²/(4Δ)`. The test interval is
     the part of length `min(Δ, b)` of the segment between the marks that ends at `σ`.
   As `h² = (e^{-6}/36) e^{-2v}/(1 + v)`, in both cases the height times the length of the test
   interval is `≥ c e^{-2v}/((1 + v)² (1 + Δ))`; the test interval lies in `[σ - 1, σ + 1]`.
3. *Integration* (`sum_le_integral_of_matching`). At each `z`, step 1 with the pairs of a matching
   whose test interval contains `z` bounds `H(z)` below by the sum of their heights. Integrating,
   with `e^{ρz} ≥ e^{ρ(σ - 2)}` on the test interval, gives `pair_excess_main` (one pair).
4. *Many pairs.* A point is the nearest neighbour of at most `8` others (`card_nn_preimage_le`):
   two of them in the same closed octant around it (same signs of the coordinates, same larger
   coordinate) would be closer to each other than to it. Hence each edge `{i, nn i}` meets at
   most `1 + 8 + 8` others, and a greedy colouring with `18` colours (`exists_colouring`) makes
   the edges of one colour pairwise disjoint. Steps 2 and 3 for each colour (the test intervals
   lie in `(a, ∞)`) give `pairs_main` with `C = 18/c`; `e^{ρz} H(z)` is integrable on `(a, ∞)`
   since `H` is continuous and vanishes for large `z`.
-/

open MeasureTheory Set Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0)
open LTSmallExp.Trace

/-! ### Test matrices of a matching -/

section TestMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `a e_k + b e_l`. -/
def pairVec (k l : ι) (a b : ℝ) : ι → ℝ :=
  fun m => (if m = k then a else 0) + (if m = l then b else 0)

theorem pairVec_dotProduct (k l : ι) (a b : ℝ) (v : ι → ℝ) :
    pairVec k l a b ⬝ᵥ v = a * v k + b * v l := by
  simp [pairVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]

theorem dotProduct_pairVec (k l : ι) (a b : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ pairVec k l a b = a * v k + b * v l := by
  rw [dotProduct_comm, pairVec_dotProduct]

theorem pairVec_quad (A : Matrix ι ι ℝ) (k l : ι) (a b : ℝ) :
    pairVec k l a b ⬝ᵥ A *ᵥ pairVec k l a b =
      a ^ 2 * A k k + a * b * (A k l + A l k) + b ^ 2 * A l l := by
  rw [pairVec_dotProduct]
  simp only [mulVec, dotProduct_pairVec]
  ring

omit [DecidableEq ι] in
theorem quad_vecMulVec (u v : ι → ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] in
theorem trace_vecMulVec_mul (u : ι → ℝ) (A : Matrix ι ι ℝ) :
    (vecMulVec u u * A).trace = u ⬝ᵥ A *ᵥ u := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Splitting a sum over the sites of a matching `{k, π k}` (`k ∈ T`) and the remaining sites. -/
theorem sum_split_pairs (T : Finset ι) (π : ι → ι) (hπ : ∀ k ∈ T, ∀ l ∈ T, π k ≠ l)
    (hinj : ∀ k ∈ T, ∀ l ∈ T, π k = π l → k = l) (f : ι → ℝ) :
    ∑ m, f m = ∑ k ∈ T, f k + ∑ k ∈ T, f (π k) +
      ∑ m, if m ∉ T ∧ m ∉ T.image π then f m else 0 := by
  have hP : ∑ k ∈ T, f (π k) = ∑ m ∈ T.image π, f m :=
    (Finset.sum_image fun k hk l hl h => hinj k hk l hl h).symm
  rw [hP, ← Finset.sum_ite_mem_eq T, ← Finset.sum_ite_mem_eq (T.image π),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hT : m ∈ T
  · have hP' : m ∉ T.image π := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun k hk h => hπ k hk m hT h
    simp [hT, hP']
  · by_cases hP' : m ∈ T.image π
    · simp [hT, hP']
    · simp [hT, hP']

/-- **Test matrices of a matching** (Step 1 of the proof): for pairs `{k, π k}` (`k ∈ T`) with
pairwise disjoint supports and vectors `(α_k, β_k)` of norm `≤ 1`, the test matrix
`Q = Σ_k w_k w_kᵀ + 1_{b > 0}` on the remaining sites (`w_k = α_k e_k + β_k e_{π k}`) satisfies
`0 ≤ Q ≤ 1`; as `b_m ≥ s_m - z` and `(b_m)₊ = (s_m - z)₊`, `tr(Q M^c) - Σ_m (b_m)₊` bounds `H(z)`
from below by the sum of the excesses of the `2 × 2` blocks. -/
theorem sum_pair_le_traceGap {U : ℝ} (hU : 0 < U) (s : ι → ℝ) (x : ι → Plane) (z : ℝ)
    (T : Finset ι) (π : ι → ι) (hπ : ∀ k ∈ T, ∀ l ∈ T, π k ≠ l)
    (hinj : ∀ k ∈ T, ∀ l ∈ T, π k = π l → k = l) (α β : ι → ℝ)
    (hαβ : ∀ k ∈ T, α k ^ 2 + β k ^ 2 ≤ 1) :
    ∑ k ∈ T, (α k ^ 2 * (s k - z) + β k ^ 2 * (s (π k) - z) +
        2 * (α k * β k) * besselK0 (Real.exp z * ‖x k - x (π k)‖) -
        max (s k - z) 0 - max (s (π k) - z) 0) ≤ traceGap U s x z := by
  set b := clipDiag U s z with hb
  set M := clipMatrix U s x z with hM
  have hMh : M.IsHermitian := clipMatrix_isHermitian U s x z
  set w : ι → ι → ℝ := fun k => pairVec k (π k) (α k) (β k) with hw
  set d : ι → ℝ := fun m => if m ∉ T ∧ m ∉ T.image π ∧ 0 < b m then 1 else 0 with hd
  set Q := ∑ k ∈ T, vecMulVec (w k) (w k) + diagonal d with hQdef
  have hd0 : 0 ≤ d := fun m => by simp only [hd, Pi.zero_apply]; split_ifs <;> norm_num
  have hQ : Q.PosSemidef := by
    refine (posSemidef_sum T fun k _ => ?_).add (PosSemidef.diagonal hd0)
    simpa using posSemidef_vecMulVec_self_star (w k)
  have hquad : ∀ v : ι → ℝ, v ⬝ᵥ Q *ᵥ v = ∑ k ∈ T, (w k ⬝ᵥ v) ^ 2 + ∑ m, d m * v m ^ 2 := by
    intro v
    rw [hQdef, add_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => quad_vecMulVec _ _
    · simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun m _ => by ring
  have hQ1 : (1 - Q).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hQ.isHermitian) fun v => ?_
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, hquad]
    have h1 : ∀ k ∈ T, (w k ⬝ᵥ v) ^ 2 ≤ v k ^ 2 + v (π k) ^ 2 := by
      intro k hk
      simp only [hw, pairVec_dotProduct]
      nlinarith [hαβ k hk, sq_nonneg (α k * v (π k) - β k * v k), sq_nonneg (v k),
        sq_nonneg (v (π k))]
    have h2 : ∑ m, d m * v m ^ 2 ≤ ∑ m, if m ∉ T ∧ m ∉ T.image π then v m ^ 2 else 0 := by
      refine Finset.sum_le_sum fun m _ => ?_
      simp only [hd]
      by_cases h : m ∉ T ∧ m ∉ T.image π
      · rw [ite_eq_left h]
        split_ifs <;> nlinarith [sq_nonneg (v m)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), zero_mul]
    have h3 := sum_split_pairs T π hπ hinj (fun m => v m ^ 2)
    have h4 : v ⬝ᵥ v = ∑ m, v m ^ 2 := by simp [dotProduct, sq]
    calc ∑ k ∈ T, (w k ⬝ᵥ v) ^ 2 + ∑ m, d m * v m ^ 2
        ≤ ∑ k ∈ T, (v k ^ 2 + v (π k) ^ 2) +
            ∑ m, if m ∉ T ∧ m ∉ T.image π then v m ^ 2 else 0 :=
          add_le_add (Finset.sum_le_sum h1) h2
      _ = v ⬝ᵥ v := by rw [h4, h3, Finset.sum_add_distrib]
  have htr : (Q * M).trace = ∑ k ∈ T, (w k ⬝ᵥ M *ᵥ w k) + ∑ m, d m * b m := by
    rw [hQdef, Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => trace_vecMulVec_mul _ _
    · simp [trace, diagonal_mul, hM, clipMatrix, yukawaMatrix_apply_self, hb]
  have hle := trace_mul_le_posTrace hMh hQ hQ1
  have hwM : ∀ k ∈ T, w k ⬝ᵥ M *ᵥ w k = α k ^ 2 * b k + β k ^ 2 * b (π k) +
      2 * (α k * β k) * besselK0 (Real.exp z * ‖x k - x (π k)‖) := by
    intro k hk
    have hne : k ≠ π k := fun h => hπ k hk k hk h.symm
    simp only [hw, pairVec_quad, hM, clipMatrix, yukawaMatrix_apply_self,
      yukawaMatrix_apply_of_ne _ _ _ hne, yukawaMatrix_apply_of_ne _ _ _ (Ne.symm hne),
      norm_sub_rev (x (π k)) (x k), hb]
    ring
  have hsplit := sum_split_pairs T π hπ hinj (fun m => max (b m) 0)
  have hrest : ∑ m, d m * b m = ∑ m, if m ∉ T ∧ m ∉ T.image π then max (b m) 0 else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hd]
    by_cases h1 : m ∉ T ∧ m ∉ T.image π
    · rw [ite_eq_left h1]
      by_cases h2 : 0 < b m
      · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, one_mul, max_eq_left h2.le]
      · rw [ite_eq_right (fun h => h2 h.2.2), zero_mul, max_eq_right (not_lt.1 h2)]
    · rw [ite_eq_right h1, ite_eq_right (fun h' => h1 ⟨h'.1, h'.2.1⟩), zero_mul]
  have hbk : ∀ m, s m - z ≤ b m := fun m => le_max_left _ _
  have hbmax : ∀ m, max (b m) 0 = max (s m - z) 0 := fun m => by
    simp only [hb, clipDiag]
    rw [max_assoc, max_eq_right (by linarith : -(2 * U) ≤ 0)]
  have hgap : traceGap U s x z = posTrace M - ∑ m, max (b m) 0 := rfl
  have key : ∑ k ∈ T, (α k ^ 2 * (s k - z) + β k ^ 2 * (s (π k) - z) +
        2 * (α k * β k) * besselK0 (Real.exp z * ‖x k - x (π k)‖) -
        max (s k - z) 0 - max (s (π k) - z) 0) ≤
      ∑ k ∈ T, w k ⬝ᵥ M *ᵥ w k - ∑ k ∈ T, max (b k) 0 - ∑ k ∈ T, max (b (π k)) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hwM k hk, hbmax k, hbmax (π k)]
    have := mul_le_mul_of_nonneg_left (hbk k) (sq_nonneg (α k))
    have := mul_le_mul_of_nonneg_left (hbk (π k)) (sq_nonneg (β k))
    linarith
  rw [hgap, hsplit]
  linarith [htr, hle, hrest]

end TestMatrix

/-! ### One pair -/

/-- Lower bound for the off-diagonal entry of a pair (Step 2): with `v = e^σ D` and
`z ≤ σ + 1/(1 + v)`, `e^z D ≤ v e^{1/(1+v)} ≤ 1 + v`, hence
`K₀(e^z D) ≥ K₀(1 + v) ≥ (e^{-3}/6) e^{-v}/√(1 + v)`. -/
theorem besselK0_pair_lower {σ D z : ℝ} (hD : 0 < D)
    (hz : z ≤ σ + 1 / (1 + Real.exp σ * D)) :
    Real.exp (-3) / 6 * Real.exp (-(Real.exp σ * D)) / √(1 + Real.exp σ * D) ≤
      besselK0 (Real.exp z * D) := by
  set v := Real.exp σ * D with hv
  have hv0 : 0 < v := mul_pos (Real.exp_pos σ) hD
  set b := 1 / (1 + v) with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b < 1 := by rw [hb, div_lt_one (by linarith)]; linarith
  have hexpb : Real.exp b ≤ 1 / (1 - b) := Real.exp_bound_div_one_sub_of_interval hb0 hb1
  have h1b : 1 / (1 - b) = (1 + v) / v := by
    rw [hb, div_eq_div_iff (by rw [sub_ne_zero]; exact hb1.ne') hv0.ne']
    field_simp
    ring
  have h1 : Real.exp z * D ≤ 1 + v := by
    have e1 : Real.exp z ≤ Real.exp σ * Real.exp b := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hz
    calc Real.exp z * D ≤ Real.exp σ * Real.exp b * D := by gcongr
      _ = Real.exp b * v := by rw [hv]; ring
      _ ≤ (1 + v) / v * v := by rw [← h1b]; gcongr
      _ = 1 + v := by field_simp
  have h2 : besselK0 (1 + v) ≤ besselK0 (Real.exp z * D) :=
    LTFixedRank.besselK0_antitoneOn (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) h1
  have h3 := LTFixedRank.exp_ell_le_besselK0 (z := 1 + v) (by positivity)
  have hs : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(1 + (1 + v)) ≤ 2 * √(1 + v) := by
    rw [show (2 : ℝ) * √(1 + v) = √(2 ^ 2 * (1 + v)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h4 : Real.exp (-2) / 3 * (Real.exp (-(1 + v)) * 1 / (2 * √(1 + v))) ≤
      Real.exp (-2) / 3 * (Real.exp (-(1 + v)) * LTFixedRank.ell (1 + v) / √(1 + (1 + v))) := by
    gcongr ?_ * (?_ * ?_ / ?_)
    · exact mul_nonneg (Real.exp_pos _).le (LTFixedRank.ell_pos _).le
    · exact LTFixedRank.ell_ge_one _
  have h5 : Real.exp (-2) / 3 * (Real.exp (-(1 + v)) * 1 / (2 * √(1 + v))) =
      Real.exp (-3) / 6 * Real.exp (-v) / √(1 + v) := by
    have e : Real.exp (-(1 + v)) = Real.exp (-1) * Real.exp (-v) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    field_simp
    rw [← e2]
    ring
  linarith

/-- The excess of a pair with close marks (Step 2, `|σ - τ| ≤ h`): with the vector
`(7/10, 7/10)`, for `σ ≤ z ≤ σ + h/4` and an off-diagonal entry `K ≥ h`. -/
theorem bracket_close {σ τ z h K : ℝ} (hh : 0 < h) (hΔ : |σ - τ| ≤ h) (hz1 : σ ≤ z)
    (hz2 : z ≤ σ + h / 4) (hK : h ≤ K) :
    h / 5 ≤ (7 / 10) ^ 2 * (σ - z) + (7 / 10) ^ 2 * (τ - z) + 2 * (7 / 10 * (7 / 10)) * K -
      max (σ - z) 0 - max (τ - z) 0 := by
  rw [abs_le] at hΔ
  rw [max_eq_right (by linarith : σ - z ≤ 0)]
  rcases le_total (τ - z) 0 with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; nlinarith

/-- The excess of a pair between its marks (Step 2, `h < Δ = u - l`): with the weight
`1 - t²` on the upper mark and `t = h/(4Δ)` on the lower one, for `l ≤ z ≤ u` and an
off-diagonal entry `K ≥ h`, the excess is `≥ 2(1 - t²) t h - 2t²Δ ≥ h²/(4Δ)`. -/
theorem bracket_between {u l z h K : ℝ} (hh : 0 < h) (hhΔ : h < u - l) (hlz : l ≤ z)
    (hzu : z ≤ u) (hK : h ≤ K) :
    h ^ 2 / (4 * (u - l)) ≤
      (1 - (h / (4 * (u - l))) ^ 2) ^ 2 * (u - z) + (h / (4 * (u - l))) ^ 2 * (l - z) +
        2 * ((1 - (h / (4 * (u - l))) ^ 2) * (h / (4 * (u - l)))) * K -
        max (u - z) 0 - max (l - z) 0 := by
  set Δ := u - l with hΔ
  have hΔ0 : 0 < Δ := by linarith
  set t := h / (4 * Δ) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    rw [ht, div_le_iff₀ (by positivity)]; linarith
  have htΔ : t * Δ = h / 4 := by rw [ht]; field_simp
  have hγ : h ^ 2 / (4 * Δ) = t * h := by rw [ht]; ring
  rw [hγ, max_eq_left (by linarith : 0 ≤ u - z), max_eq_right (by linarith : l - z ≤ 0)]
  have e1 : -(2 * t ^ 2) * (u - z) ≤ ((1 - t ^ 2) ^ 2 - 1) * (u - z) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith [pow_nonneg ht0.le 4]
  have e2 : 2 * t ^ 2 * (l - z) ≤ t ^ 2 * (l - z) := by
    nlinarith [sq_nonneg t]
  have e3 : 2 * ((1 - t ^ 2) * t) * h ≤ 2 * ((1 - t ^ 2) * t) * K := by
    apply mul_le_mul_of_nonneg_left hK
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have e4 : 2 * t ^ 2 * Δ = t * h / 2 := by
    rw [show 2 * t ^ 2 * Δ = 2 * t * (t * Δ) by ring, htΔ]; ring
  have e5 : t * h ≤ 2 * ((1 - t ^ 2) * t) * h - 2 * t ^ 2 * Δ := by
    rw [e4]
    have : t ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_pos ht0 hh]
  have e6 : (1 - t ^ 2) ^ 2 * (u - z) + t ^ 2 * (l - z) + 2 * ((1 - t ^ 2) * t) * K - (u - z) - 0 =
      ((1 - t ^ 2) ^ 2 - 1) * (u - z) + t ^ 2 * (l - z) + 2 * ((1 - t ^ 2) * t) * K := by ring
  rw [e6]
  have e7 : -(2 * t ^ 2) * (u - z) + 2 * t ^ 2 * (l - z) = -(2 * t ^ 2 * Δ) := by
    rw [hΔ]; ring
  linarith

/-- Height times length of the test interval for close marks (Step 2): if `w ≥ 1` and
`h² = (e^{-6}/36) E/w`, then `(h/5)(h/4) ≥ (e^{-6}/720) E/(w² (1 + Δ))`. -/
theorem size_close {E w Δ h : ℝ} (hE : 0 < E) (hw : 1 ≤ w) (hΔ : 0 ≤ Δ)
    (hh : h ^ 2 = Real.exp (-3) ^ 2 / 36 * E / w) :
    Real.exp (-3) ^ 2 / 720 * E / (w ^ 2 * (1 + Δ)) ≤ h / 5 * (h / 4) := by
  rw [show h / 5 * (h / 4) = h ^ 2 / 20 by ring, hh]
  have hc : 0 < Real.exp (-3) ^ 2 * E := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : w ≤ w ^ 2 * (1 + Δ) := by nlinarith
  have e : Real.exp (-3) ^ 2 / 36 * E / w * (w ^ 2 * (1 + Δ)) =
      Real.exp (-3) ^ 2 * E * (w * (1 + Δ)) / 36 := by
    field_simp
  rw [e]
  have h2 : 1 ≤ w * (1 + Δ) := by nlinarith
  nlinarith

/-- Height times length of the test interval between the marks (Step 2): if `w ≥ 1` and
`h² = (e^{-6}/36) E/w`, then `h²/(4Δ) · min(Δ, 1/w) ≥ (e^{-6}/720) E/(w² (1 + Δ))`. -/
theorem size_between {E w Δ h : ℝ} (hE : 0 < E) (hw : 1 ≤ w) (hΔ : 0 < Δ)
    (hh : h ^ 2 = Real.exp (-3) ^ 2 / 36 * E / w) :
    Real.exp (-3) ^ 2 / 720 * E / (w ^ 2 * (1 + Δ)) ≤ h ^ 2 / (4 * Δ) * min Δ (1 / w) := by
  have hw0 : 0 < w := by linarith
  have key : Δ ≤ w * (1 + Δ) * min Δ (1 / w) := by
    rcases le_total Δ (1 / w) with h1 | h1
    · rw [min_eq_left h1]
      have : 1 ≤ w * (1 + Δ) := by nlinarith
      nlinarith
    · rw [min_eq_right h1]
      rw [show w * (1 + Δ) * (1 / w) = 1 + Δ by field_simp]
      linarith
  have hm : 0 < min Δ (1 / w) := lt_min hΔ (by positivity)
  rw [hh]
  have hc : 0 < Real.exp (-3) ^ 2 * E := by positivity
  rw [div_le_iff₀ (by positivity)]
  have e : Real.exp (-3) ^ 2 / 36 * E / w / (4 * Δ) * min Δ (1 / w) * (w ^ 2 * (1 + Δ)) =
      Real.exp (-3) ^ 2 * E * (w * (1 + Δ) * min Δ (1 / w)) / (144 * Δ) := by
    field_simp
    norm_num
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-- **One pair** (Step 2 of the proof): for marks `σ, τ` and a distance `D > 0`, with
`v = e^σ D`, there are a test interval `[p, q] ⊂ [σ - 1, σ + 1]`, a height `γ ≥ 0` and a vector
`(α, β)` of norm `≤ 1` such that the excess of the `2 × 2` block with diagonal `σ - z, τ - z` and
off-diagonal entry `K₀(e^z D)` is at least `γ` on `[p, q]`, and
`γ (q - p) ≥ c e^{-2v}/((1 + v)² (1 + |σ - τ|))`. -/
theorem pair_test : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ σ τ D : ℝ, 0 < D → ∃ p q γ α β : ℝ,
    p ≤ q ∧ σ - 1 ≤ p ∧ q ≤ σ + 1 ∧ 0 ≤ γ ∧ α ^ 2 + β ^ 2 ≤ 1 ∧
    c₀ * Real.exp (-(2 * (Real.exp σ * D))) / ((1 + Real.exp σ * D) ^ 2 * (1 + |σ - τ|)) ≤
      γ * (q - p) ∧
    ∀ z ∈ Icc p q, γ ≤ α ^ 2 * (σ - z) + β ^ 2 * (τ - z) +
      2 * (α * β) * besselK0 (Real.exp z * D) - max (σ - z) 0 - max (τ - z) 0 := by
  refine ⟨Real.exp (-3) ^ 2 / 720, by positivity, fun σ τ D hD => ?_⟩
  set v := Real.exp σ * D with hv
  have hv0 : 0 < v := mul_pos (Real.exp_pos σ) hD
  set b := 1 / (1 + v) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by linarith)]; linarith
  set h := Real.exp (-3) / 6 * Real.exp (-v) / √(1 + v) with hhdef
  have hK : ∀ z, z ≤ σ + b → h ≤ besselK0 (Real.exp z * D) := fun z hz =>
    besselK0_pair_lower hD hz
  have hs1 : 1 ≤ √(1 + v) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hh0 : 0 < h := by positivity
  have hhb : h ≤ b := by
    have e1 : Real.exp (-3) / 6 ≤ 1 := by
      have : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    have e2 : Real.exp (-v) ≤ b := by
      rw [hb, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp v])
    calc h ≤ Real.exp (-3) / 6 * Real.exp (-v) := by
          rw [hhdef]; exact div_le_self (by positivity) hs1
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b
  have hh2 : h ^ 2 = Real.exp (-3) ^ 2 / 36 * Real.exp (-(2 * v)) / (1 + v) := by
    have e : Real.exp (-v) ^ 2 = Real.exp (-(2 * v)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hhdef, div_pow, mul_pow, div_pow, e, Real.sq_sqrt (by linarith)]
    ring
  have hw : 1 ≤ 1 + v := by linarith
  by_cases hcase : |σ - τ| ≤ h
  · refine ⟨σ, σ + h / 4, h / 5, 7 / 10, 7 / 10, by linarith, by linarith, by linarith,
      by positivity, by norm_num, ?_, ?_⟩
    · rw [show σ + h / 4 - σ = h / 4 by ring]
      exact size_close (Real.exp_pos _) hw (abs_nonneg _) hh2
    · intro z hz
      exact bracket_close hh0 hcase hz.1 hz.2 (hK z (by linarith [hz.2]))
  · rw [not_le] at hcase
    have hne : σ ≠ τ := by
      intro he; rw [he, sub_self, abs_zero] at hcase; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- the lower mark is `σ`
      have hΔ : |σ - τ| = τ - σ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
      rw [hΔ] at hcase ⊢
      set t := h / (4 * (τ - σ)) with ht
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 / 4 := by
        rw [ht, div_le_iff₀ (by linarith)]; linarith
      have hn : t ^ 2 + (1 - t ^ 2) ^ 2 ≤ 1 := by
        have h0 : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 h0)]
      refine ⟨σ, min τ (σ + b), h ^ 2 / (4 * (τ - σ)), t, 1 - t ^ 2,
        le_min hlt.le (by linarith), by linarith, by linarith [min_le_right τ (σ + b)],
        by positivity, hn, ?_, ?_⟩
      · have e : min τ (σ + b) - σ = min (τ - σ) (1 / (1 + v)) := by
          rw [← hb]
          rcases le_total τ (σ + b) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (by linarith)]
          · rw [min_eq_right h1, min_eq_right (by linarith)]; ring
        rw [e]
        exact size_between (Real.exp_pos _) hw (by linarith) hh2
      · intro z hz
        have hz1 : σ ≤ z := hz.1
        have hz2 : z ≤ τ := hz.2.trans (min_le_left _ _)
        have hz3 : z ≤ σ + b := hz.2.trans (min_le_right _ _)
        calc h ^ 2 / (4 * (τ - σ)) ≤ (1 - t ^ 2) ^ 2 * (τ - z) + t ^ 2 * (σ - z) +
              2 * ((1 - t ^ 2) * t) * besselK0 (Real.exp z * D) -
              max (τ - z) 0 - max (σ - z) 0 :=
            bracket_between hh0 hcase hz1 hz2 (hK z hz3)
          _ = _ := by ring
    · -- the upper mark is `σ`
      have hΔ : |σ - τ| = σ - τ := abs_of_pos (by linarith)
      rw [hΔ] at hcase ⊢
      set t := h / (4 * (σ - τ)) with ht
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 / 4 := by
        rw [ht, div_le_iff₀ (by linarith)]; linarith
      have hn : (1 - t ^ 2) ^ 2 + t ^ 2 ≤ 1 := by
        have h0 : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 h0)]
      refine ⟨max τ (σ - b), σ, h ^ 2 / (4 * (σ - τ)), 1 - t ^ 2, t,
        max_le hgt.le (by linarith), le_max_of_le_right (by linarith), by linarith,
        by positivity, hn, ?_, ?_⟩
      · have e : σ - max τ (σ - b) = min (σ - τ) (1 / (1 + v)) := by
          rw [← hb]
          rcases le_total τ (σ - b) with h1 | h1
          · rw [max_eq_right h1, min_eq_right (by linarith)]; ring
          · rw [max_eq_left h1, min_eq_left (by linarith)]
        rw [e]
        exact size_between (Real.exp_pos _) hw (by linarith) hh2
      · intro z hz
        have hz1 : τ ≤ z := (le_max_left _ _).trans hz.1
        exact bracket_between hh0 hcase hz1 hz.2 (hK z (by linarith [hz.2]))

/-! ### Integration over a matching -/

section Integral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integrated excess of a matching** (Step 3 of the proof). If for every pair `{k, π k}`
(`k ∈ T`) of a matching the excess of its block, tested with `(α_k, β_k)`, is at least `γ_k` on a
test interval `[p_k, q_k] ⊂ S`, then `Σ_k e^{ρ p_k} γ_k (q_k - p_k) ≤ ∫_S e^{ρz} H(z) dz` (at
each `z`, test `H(z)` with the pairs whose interval contains `z`). -/
theorem sum_le_integral_of_matching {U ρ : ℝ} (hU : 0 < U) (hρ : 0 ≤ ρ) (s : ι → ℝ)
    (x : ι → Plane) {S : Set ℝ} (hS : MeasurableSet S)
    (hint : IntegrableOn (fun z => Real.exp (ρ * z) * traceGap U s x z) S)
    (T : Finset ι) (π : ι → ι) (hπ : ∀ k ∈ T, ∀ l ∈ T, π k ≠ l)
    (hinj : ∀ k ∈ T, ∀ l ∈ T, π k = π l → k = l) (p q γ α β : ι → ℝ)
    (hpq : ∀ k ∈ T, p k ≤ q k) (hpS : ∀ k ∈ T, Icc (p k) (q k) ⊆ S) (hγ : ∀ k ∈ T, 0 ≤ γ k)
    (hαβ : ∀ k ∈ T, α k ^ 2 + β k ^ 2 ≤ 1)
    (hbr : ∀ k ∈ T, ∀ z ∈ Icc (p k) (q k), γ k ≤ α k ^ 2 * (s k - z) + β k ^ 2 * (s (π k) - z) +
      2 * (α k * β k) * besselK0 (Real.exp z * ‖x k - x (π k)‖) -
      max (s k - z) 0 - max (s (π k) - z) 0) :
    ∑ k ∈ T, Real.exp (ρ * p k) * γ k * (q k - p k) ≤
      ∫ z in S, Real.exp (ρ * z) * traceGap U s x z := by
  set g : ι → ℝ → ℝ := fun k => (Icc (p k) (q k)).indicator fun _ => Real.exp (ρ * p k) * γ k
    with hg
  have hgi : ∀ k ∈ T, Integrable (g k) (volume.restrict S) := fun k _ =>
    (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc).integrableOn
  have hgk : ∀ k ∈ T, ∫ z in S, g k z = Real.exp (ρ * p k) * γ k * (q k - p k) := by
    intro k hk
    rw [hg, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 (hpS k hk), setIntegral_const, Real.volume_real_Icc_of_le (hpq k hk),
      smul_eq_mul]
    ring
  have hpt : ∀ z, ∑ k ∈ T, g k z ≤ Real.exp (ρ * z) * traceGap U s x z := by
    intro z
    set T' := T.filter fun k => z ∈ Icc (p k) (q k) with hT'
    have hT'T : ∀ k ∈ T', k ∈ T := fun k hk => (Finset.mem_filter.1 hk).1
    have h1 : ∑ k ∈ T, g k z = ∑ k ∈ T', Real.exp (ρ * p k) * γ k := by
      rw [hT', Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg, Set.indicator_apply]
    have h2 : ∑ k ∈ T', Real.exp (ρ * p k) * γ k ≤ ∑ k ∈ T', Real.exp (ρ * z) * γ k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hz := (Finset.mem_filter.1 hk).2
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.1 hρ))
        (hγ k (hT'T k hk))
    have h3 : ∑ k ∈ T', γ k ≤ ∑ k ∈ T', (α k ^ 2 * (s k - z) + β k ^ 2 * (s (π k) - z) +
        2 * (α k * β k) * besselK0 (Real.exp z * ‖x k - x (π k)‖) -
        max (s k - z) 0 - max (s (π k) - z) 0) :=
      Finset.sum_le_sum fun k hk =>
        hbr k (hT'T k hk) z (Finset.mem_filter.1 hk).2
    have h4 := sum_pair_le_traceGap hU s x z T' π
      (fun k hk l hl => hπ k (hT'T k hk) l (hT'T l hl))
      (fun k hk l hl => hinj k (hT'T k hk) l (hT'T l hl)) α β fun k hk => hαβ k (hT'T k hk)
    rw [h1]
    refine h2.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h3.trans h4) (Real.exp_pos _).le
  calc ∑ k ∈ T, Real.exp (ρ * p k) * γ k * (q k - p k) = ∑ k ∈ T, ∫ z in S, g k z :=
        (Finset.sum_congr rfl hgk).symm
    _ = ∫ z in S, ∑ k ∈ T, g k z := (integral_finsetSum T hgi).symm
    _ ≤ ∫ z in S, Real.exp (ρ * z) * traceGap U s x z :=
        setIntegral_mono_on (integrable_finsetSum T hgi) hint hS fun z _ => hpt z

end Integral

/-- `z ↦ e^{ρz} H(z)` is continuous. -/
private theorem continuous_exp_mul_traceGap {ι : Type*} [Fintype ι] [DecidableEq ι] (U ρ : ℝ)
    (s : ι → ℝ) (x : ι → Plane) :
    Continuous fun z => Real.exp (ρ * z) * traceGap U s x z :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_traceGap U s x)

/-- **The excess of a near pair** (paper, lines 724–733): the statement `Local.pair_excess` of
`Matrix/Outputs.lean`. -/
theorem pair_excess_main : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane), Function.Injective x →
      ∀ (U ρ : ℝ) (i j : ι), i ≠ j → 0 < U → 0 ≤ ρ →
        c * Real.exp (ρ * (s i - 2)) * Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x j)))) /
            ((1 + Real.exp (s i) * dist (x i) (x j)) ^ 2 * (1 + |s i - s j|)) ≤
          ∫ z in Set.Icc (s i - 2) (s i + 2), Real.exp (ρ * z) * Trace.traceGap U s x z := by
  obtain ⟨c₀, hc₀, hpair⟩ := pair_test
  refine ⟨c₀, hc₀, fun {ι} _ _ s x hx U ρ i j hij hU hρ => ?_⟩
  rw [dist_eq_norm]
  have hD : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
  obtain ⟨p, q, γ, α, β, hpq, hp, hq, hγ, hαβ, hsize, hbr⟩ := hpair (s i) (s j) _ hD
  have hint : IntegrableOn (fun z => Real.exp (ρ * z) * traceGap U s x z)
      (Icc (s i - 2) (s i + 2)) := (continuous_exp_mul_traceGap U ρ s x).integrableOn_Icc
  have hmain := sum_le_integral_of_matching hU hρ s x measurableSet_Icc hint {i} (fun _ => j)
    (fun k hk l hl => by
      rw [Finset.mem_singleton] at hl; rw [hl]; exact Ne.symm hij)
    (fun k hk l hl _ => by rw [Finset.mem_singleton] at hk hl; rw [hk, hl])
    (fun _ => p) (fun _ => q) (fun _ => γ) (fun _ => α) (fun _ => β)
    (fun _ _ => hpq) (fun _ _ => Icc_subset_Icc (by linarith) (by linarith)) (fun _ _ => hγ)
    (fun _ _ => hαβ) (fun k hk => by rw [Finset.mem_singleton] at hk; rw [hk]; exact hbr)
  rw [Finset.sum_singleton] at hmain
  refine le_trans ?_ hmain
  have hE : Real.exp (ρ * (s i - 2)) ≤ Real.exp (ρ * p) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hρ)
  calc c₀ * Real.exp (ρ * (s i - 2)) * Real.exp (-(2 * (Real.exp (s i) * ‖x i - x j‖))) /
        ((1 + Real.exp (s i) * ‖x i - x j‖) ^ 2 * (1 + |s i - s j|)) =
        Real.exp (ρ * (s i - 2)) * (c₀ * Real.exp (-(2 * (Real.exp (s i) * ‖x i - x j‖))) /
          ((1 + Real.exp (s i) * ‖x i - x j‖) ^ 2 * (1 + |s i - s j|))) := by ring
    _ ≤ Real.exp (ρ * p) * (γ * (q - p)) :=
        mul_le_mul hE hsize (by positivity) (Real.exp_pos _).le
    _ = Real.exp (ρ * p) * γ * (q - p) := by ring

/-! ### Nearest neighbours -/

/-- Two nonzero vectors `a, b` of the plane in one closed octant (`a₀b₀ ≥ 0`, `a₁b₁ ≥ 0` and
`(a₀² - a₁²)(b₀² - b₁²) ≥ 0`) cannot satisfy `|a| ≤ |a - b|` and `|b| ≤ |a - b|`: with
`P = ⟨a, b⟩`, these give `0 ≤ 2P ≤ |a|², |b|²`, while `2P² - |a|²|b|² =
(a₀² - a₁²)(b₀² - b₁²) + 4 a₀b₀a₁b₁ ≥ 0`. -/
theorem octant_false {a0 a1 b0 b1 : ℝ} (ha : 0 < a0 ^ 2 + a1 ^ 2) (hb : 0 < b0 ^ 2 + b1 ^ 2)
    (h1 : 2 * (a0 * b0 + a1 * b1) ≤ a0 ^ 2 + a1 ^ 2)
    (h2 : 2 * (a0 * b0 + a1 * b1) ≤ b0 ^ 2 + b1 ^ 2) (s0 : 0 ≤ a0 * b0) (s1 : 0 ≤ a1 * b1)
    (s2 : 0 ≤ (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2)) : False := by
  set P := a0 * b0 + a1 * b1 with hP
  set A := a0 ^ 2 + a1 ^ 2 with hA
  set B := b0 ^ 2 + b1 ^ 2 with hB
  have hP0 : 0 ≤ P := by linarith
  have h3 : 4 * P ^ 2 ≤ A * B := by
    have := mul_le_mul h1 h2 (by linarith) ha.le
    nlinarith
  have h4 : A * B ≤ 2 * P ^ 2 := by
    have e : 2 * P ^ 2 - A * B =
        (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2) + 4 * (a0 * b0) * (a1 * b1) := by
      rw [hP, hA, hB]; ring
    nlinarith [mul_nonneg s0 s1]
  have h5 : P = 0 := by nlinarith
  rw [h5] at h4
  nlinarith [mul_pos ha hb]

/-- The octant of a vector of the plane: the signs of its coordinates and the larger one. -/
def octant (a : Plane) : Bool × Bool × Bool :=
  (decide (0 ≤ a 0), decide (0 ≤ a 1), decide (|a 1| ≤ |a 0|))

theorem octant_eq_imp {a b : Plane} (h : octant a = octant b) :
    0 ≤ a 0 * b 0 ∧ 0 ≤ a 1 * b 1 ∧ 0 ≤ (a 0 ^ 2 - a 1 ^ 2) * (b 0 ^ 2 - b 1 ^ 2) := by
  simp only [octant, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt 0 (a 0) with ha | ha
    · exact mul_nonneg ha (h0.1 ha)
    · have hb : b 0 < 0 := lt_of_not_ge fun hb => (not_le.2 ha) (h0.2 hb)
      nlinarith
  · rcases le_or_gt 0 (a 1) with ha | ha
    · exact mul_nonneg ha (h1.1 ha)
    · have hb : b 1 < 0 := lt_of_not_ge fun hb => (not_le.2 ha) (h1.2 hb)
      nlinarith
  · rcases le_or_gt (|a 1|) (|a 0|) with ha | ha
    · have hb := h2.1 ha
      exact mul_nonneg (sub_nonneg.2 (sq_le_sq.2 ha)) (sub_nonneg.2 (sq_le_sq.2 hb))
    · have hb : |b 0| < |b 1| := lt_of_not_ge fun hb => (not_le.2 ha) (h2.2 hb)
      have e1 := sq_lt_sq.2 ha
      have e2 := sq_lt_sq.2 hb
      nlinarith

/-- `|a|² = a₀² + a₁²`. -/
theorem norm_sq_plane (a : Plane) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

section Degree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **In-degree of the nearest-neighbour map** (Step 4 of the proof): a site is the nearest
neighbour of at most `8` others, since two of them in the same octant around it would be closer
to each other than to it. -/
theorem card_nn_preimage_le {x : ι → Plane} (hx : Function.Injective x) {nn : ι → ι}
    (hnn : ∀ i, nn i ≠ i) (hmin : ∀ i j, j ≠ i → dist (x i) (x (nn i)) ≤ dist (x i) (x j))
    (m : ι) : (Finset.univ.filter fun k => nn k = m).card ≤ 8 := by
  have hcard : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun k => octant (x k - x m))
    (fun k _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk₁ hk₂
  by_contra hne
  obtain ⟨s0, s1, s2⟩ := octant_eq_imp heq
  set a := x k₁ - x m with ha
  set b := x k₂ - x m with hb
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne (hk₁ ▸ (hnn k₁).symm)))
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne (hk₂ ▸ (hnn k₂).symm)))
  have hab : a - b = x k₁ - x k₂ := by rw [ha, hb]; abel
  have h1 : ‖a‖ ≤ ‖a - b‖ := by
    have := hmin k₁ k₂ (Ne.symm hne)
    rwa [hk₁, dist_eq_norm, dist_eq_norm, ← hab] at this
  have h2 : ‖b‖ ≤ ‖a - b‖ := by
    have := hmin k₂ k₁ hne
    rwa [hk₂, dist_eq_norm, dist_eq_norm, norm_sub_rev (x k₂) (x k₁), ← hab] at this
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have ha2 := pow_pos ha0 2
  have hb2 := pow_pos hb0 2
  simp only [norm_sq_plane, PiLp.sub_apply] at h1' h2' ha2 hb2
  exact octant_false ha2 hb2 (by nlinarith) (by nlinarith) s0 s1 s2

end Degree

/-! ### Greedy colouring -/

section Colouring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Greedy colouring**: a symmetric relation in which every element has at most `K`
neighbours admits a colouring with `K + 1` colours. -/
theorem exists_colouring (N : ι → Finset ι) (K : ℕ) (hN : ∀ i, (N i).card ≤ K)
    (hsymm : ∀ i j, j ∈ N i → i ∈ N j) :
    ∃ col : ι → Fin (K + 1), ∀ i, ∀ j ∈ N i, j ≠ i → col i ≠ col j := by
  suffices h : ∀ S : Finset ι, ∃ col : ι → Fin (K + 1),
      ∀ i ∈ S, ∀ j ∈ S, j ∈ N i → j ≠ i → col i ≠ col j by
    obtain ⟨col, hcol⟩ := h Finset.univ
    exact ⟨col, fun i j hj hji => hcol i (Finset.mem_univ _) j (Finset.mem_univ _) hj hji⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S haS ih =>
    obtain ⟨col, hcol⟩ := ih
    set used := ((N a).filter (· ∈ S)).image col with hused
    have hlt : used.card < (Finset.univ : Finset (Fin (K + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc used.card ≤ ((N a).filter (· ∈ S)).card := Finset.card_image_le
        _ ≤ (N a).card := Finset.card_filter_le _ _
        _ ≤ K := hN a
        _ < K + 1 := Nat.lt_succ_self K
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update col a c, fun i hi j hj hji hne => ?_⟩
    have hmem : ∀ l ∈ S, l ∈ N a → col l ∈ used := fun l hl hla =>
      Finset.mem_image_of_mem col (Finset.mem_filter.2 ⟨hla, hl⟩)
    rcases Finset.mem_insert.1 hi with hia | hiS
    · rcases Finset.mem_insert.1 hj with hja | hjS
      · exact absurd (hja.trans hia.symm) hne
      · have hja : j ≠ a := by rintro rfl; exact haS hjS
        rw [hia, Function.update_self, Function.update_of_ne hja]
        exact fun h => hc (h ▸ hmem j hjS (hia ▸ hji))
    · have hia : i ≠ a := by rintro rfl; exact haS hiS
      rcases Finset.mem_insert.1 hj with hja | hjS
      · rw [hja, Function.update_self, Function.update_of_ne hia]
        exact fun h => hc (h ▸ hmem i hiS (hsymm i a (hja ▸ hji)))
      · have hja : j ≠ a := by rintro rfl; exact haS hjS
        rw [Function.update_of_ne hia, Function.update_of_ne hja]
        exact hcol i hiS j hjS hji hne

end Colouring

/-- **(pairs)** (paper, lines 724–738): the statement `Local.pairs` of `Matrix/Outputs.lean`. -/
theorem pairs_main : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane), Function.Injective x →
      ∀ (nn : ι → ι) (U ρ a : ℝ), (∀ i, nn i ≠ i) →
        (∀ i j, j ≠ i → dist (x i) (x (nn i)) ≤ dist (x i) (x j)) → 0 < U → 0 ≤ ρ →
        ∑ i ∈ Finset.univ.filter (fun i => a + 2 ≤ s i),
            Real.exp (ρ * (s i - 2)) *
                Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x (nn i))))) /
              ((1 + Real.exp (s i) * dist (x i) (x (nn i))) ^ 2 * (1 + |s i - s (nn i)|)) ≤
          C * ∫ z in Set.Ioi a, Real.exp (ρ * z) * Trace.traceGap U s x z := by
  obtain ⟨c₀, hc₀, hpair⟩ := pair_test
  refine ⟨18 / c₀, by positivity, fun {ι} _ _ s x hx nn U ρ a hnn hmin hU hρ => ?_⟩
  set N : ι → Finset ι := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ (j = nn i ∨ nn j = i ∨ nn j = nn i) with hN
  have hmemN : ∀ i j, j ∈ N i ↔ j ≠ i ∧ (j = nn i ∨ nn j = i ∨ nn j = nn i) := fun i j => by
    simp [hN]
  have hNcard : ∀ i, (N i).card ≤ 17 := by
    intro i
    have hsub : N i ⊆ ({nn i} ∪ Finset.univ.filter fun k => nn k = i) ∪
        Finset.univ.filter fun k => nn k = nn i := by
      intro j hj
      rw [hmemN] at hj
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hj.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    calc (N i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ({nn i} ∪ Finset.univ.filter fun k => nn k = i).card +
          (Finset.univ.filter fun k => nn k = nn i).card := Finset.card_union_le _ _
      _ ≤ ({nn i} : Finset ι).card + (Finset.univ.filter fun k => nn k = i).card +
          (Finset.univ.filter fun k => nn k = nn i).card := by
        gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 8 + 8 := by
        gcongr
        · simp
        · exact card_nn_preimage_le hx hnn hmin i
        · exact card_nn_preimage_le hx hnn hmin (nn i)
  have hNsymm : ∀ i j, j ∈ N i → i ∈ N j := by
    intro i j hj
    rw [hmemN] at hj ⊢
    refine ⟨Ne.symm hj.1, ?_⟩
    rcases hj.2 with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
  obtain ⟨col, hcol⟩ := exists_colouring N 17 hNcard hNsymm
  have hD : ∀ k, 0 < ‖x k - x (nn k)‖ := fun k =>
    norm_pos_iff.2 (sub_ne_zero.2 (hx.ne (hnn k).symm))
  choose p q γ α β hpq hp hq hγ hαβ hsize hbr using
    fun k => hpair (s k) (s (nn k)) _ (hD k)
  have hint : IntegrableOn (fun z => Real.exp (ρ * z) * traceGap U s x z) (Ioi a) := by
    obtain ⟨Z, hZ⟩ := eventually_traceGap_eq_zero hx s hU
    have h1 : IntegrableOn (fun z => Real.exp (ρ * z) * traceGap U s x z) (Icc a (max a Z)) :=
      (continuous_exp_mul_traceGap U ρ s x).integrableOn_Icc
    have h2 : IntegrableOn (fun z => Real.exp (ρ * z) * traceGap U s x z) (Ioi (max a Z)) := by
      refine integrableOn_zero.congr_fun (fun z hz => ?_) measurableSet_Ioi
      rw [(hZ z ((le_max_right a Z).trans (le_of_lt hz))).1, mul_zero]
    refine (h1.union h2).mono_set fun z hz => ?_
    rcases le_or_gt z (max a Z) with h | h
    · exact Or.inl ⟨le_of_lt hz, h⟩
    · exact Or.inr h
  set F := Finset.univ.filter fun i => a + 2 ≤ s i with hF
  set I := ∫ z in Ioi a, Real.exp (ρ * z) * traceGap U s x z with hI
  have hclass : ∀ c : Fin 18,
      ∑ k ∈ F.filter (fun k => col k = c), Real.exp (ρ * p k) * γ k * (q k - p k) ≤ I := by
    intro c
    refine sum_le_integral_of_matching hU hρ s x measurableSet_Ioi hint _ nn ?_ ?_ p q γ α β
      (fun k _ => hpq k) ?_ (fun k _ => hγ k) (fun k _ => hαβ k) (fun k _ => hbr k)
    · intro k hk l hl hkl
      rw [Finset.mem_filter] at hk hl
      by_cases h : k = l
      · exact hnn k (hkl.trans h.symm)
      · exact hcol k l ((hmemN k l).2 ⟨Ne.symm h, Or.inl hkl.symm⟩) (Ne.symm h)
          (hk.2.trans hl.2.symm)
    · intro k hk l hl hkl
      by_contra h
      rw [Finset.mem_filter] at hk hl
      exact hcol k l ((hmemN k l).2 ⟨Ne.symm h, Or.inr (Or.inr hkl.symm)⟩) (Ne.symm h)
        (hk.2.trans hl.2.symm)
    · intro k hk z hz
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact lt_of_lt_of_le (by linarith [hp k, hk.1]) hz.1
  simp only [dist_eq_norm]
  have hterm : ∀ i ∈ F, Real.exp (ρ * (s i - 2)) *
        Real.exp (-(2 * (Real.exp (s i) * ‖x i - x (nn i)‖))) /
        ((1 + Real.exp (s i) * ‖x i - x (nn i)‖) ^ 2 * (1 + |s i - s (nn i)|)) ≤
      1 / c₀ * (Real.exp (ρ * p i) * γ i * (q i - p i)) := by
    intro i hi
    have hE : Real.exp (ρ * (s i - 2)) ≤ Real.exp (ρ * p i) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hp i]) hρ)
    have hs := hsize i
    calc Real.exp (ρ * (s i - 2)) * Real.exp (-(2 * (Real.exp (s i) * ‖x i - x (nn i)‖))) /
          ((1 + Real.exp (s i) * ‖x i - x (nn i)‖) ^ 2 * (1 + |s i - s (nn i)|)) =
          1 / c₀ * (Real.exp (ρ * (s i - 2)) *
            (c₀ * Real.exp (-(2 * (Real.exp (s i) * ‖x i - x (nn i)‖))) /
              ((1 + Real.exp (s i) * ‖x i - x (nn i)‖) ^ 2 * (1 + |s i - s (nn i)|)))) := by
          field_simp
      _ ≤ 1 / c₀ * (Real.exp (ρ * p i) * (γ i * (q i - p i))) := by
          gcongr
      _ = 1 / c₀ * (Real.exp (ρ * p i) * γ i * (q i - p i)) := by ring
  calc _ ≤ ∑ i ∈ F, 1 / c₀ * (Real.exp (ρ * p i) * γ i * (q i - p i)) := Finset.sum_le_sum hterm
    _ = 1 / c₀ * ∑ c : Fin 18,
          ∑ i ∈ F.filter (fun i => col i = c), Real.exp (ρ * p i) * γ i * (q i - p i) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ ≤ 1 / c₀ * ∑ _c : Fin 18, I := by
        gcongr with c
        exact hclass c
    _ = 18 / c₀ * I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end LTSmallExp.Local
