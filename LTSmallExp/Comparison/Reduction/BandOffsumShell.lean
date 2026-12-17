import LTSmallExp.Foundations.Schatten
import LTSmallExp.Local.Matrix.Schur.CoresAuxBasic

/-!
# Families with exponentially decaying blocks (paper, lines 1733–1736)

For (offsum): a family `F = (F_k)` in an `ℓ²` sum `⊕_j E`, indexed by two `1`-separated sets of
points `x_j, y_k` of the plane, with blocks `‖F_{jk}‖ ≤ M e^{−λ|x_j − y_k|}`, satisfies
`‖F‖³_{𝔖₃} ≤ C_λ M Σ_{j,k} e^{−λ|x_j − y_k|/4} ‖F_{jk}‖²`.
On the shells `m ≤ |x_j − y_k| < m + 1` the Schur test and packing bound the operator norm by
`C M e^{−λm/2}`; on each shell `‖·‖³_{𝔖₃} ≤ ‖·‖ ‖·‖²_{HS}`, and the shells are summed by the
weighted triangle inequality `famSchattenPow_sum_le`.

* `famSchattenPow_three_le`: `‖v‖³_{𝔖₃} ≤ σ₀(v) Σ_k ‖v_k‖²`.
* `famSingularValue_zero_le`: `σ₀(v) ≤ B` when `‖Σ c_k v_k‖ ≤ B ‖c‖` for all `c`.
* `famSingularValue_zero_le_of_rows`: the Schur test for the blocks of a family.
* `famSchattenPow_three_le_of_decay`: the shell estimate.
* `schattenPow_three_le_of_decay`: its form for matrices (the family of columns).
-/

open Finset

noncomputable section

namespace LTSmallExp.Comparison.OffsumShell

open LTSmallExp

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Elementary bounds for families -/

section Families

variable {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- `‖v‖³_{𝔖₃} ≤ σ₀(v) ‖v‖²_{𝔖₂} = σ₀(v) Σ_k ‖v_k‖²`. -/
theorem famSchattenPow_three_le (v : n → E) :
    famSchattenPow 𝕜 3 v ≤ famSingularValue 𝕜 v 0 * ∑ i, ‖v i‖ ^ 2 := by
  rw [← famSchattenPow_two (𝕜 := 𝕜) v, famSchattenPow, famSchattenPow, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h0 := famSingularValue_nonneg (𝕜 := 𝕜) v k
  have hk : famSingularValue 𝕜 v k ≤ famSingularValue 𝕜 v 0 :=
    famSingularValue_antitone v (Nat.zero_le k)
  have e3 : famSingularValue 𝕜 v k ^ (3 : ℝ) =
      famSingularValue 𝕜 v k * famSingularValue 𝕜 v k ^ (2 : ℝ) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add' h0 (by norm_num), Real.rpow_one]
  rw [e3]
  exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg h0 _)

/-- `σ₀(v) ≤ B` when `‖Σ_k c_k v_k‖ ≤ B (Σ_k |c_k|²)^{1/2}` for all `c`. -/
theorem famSingularValue_zero_le (v : n → E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : n → 𝕜, ‖∑ i, c i • v i‖ ≤ B * Real.sqrt (∑ i, ‖c i‖ ^ 2)) :
    famSingularValue 𝕜 v 0 ≤ B := by
  rw [famSingularValue_eq_sqrtEig]
  refine (isSqrtForm_gram v).sqrtEig_le ⊤ ?_ hB fun c _ => ?_
  · rw [finrank_top, finrank_euclideanSpace, add_zero]
  · rw [EuclideanSpace.norm_eq]
    exact h c.ofLp

end Families

/-- The Schur test for rectangular weights: `Σ_j (Σ_k e_{jk} u_k)² ≤ R² Σ_k u_k²` for `e ≥ 0`
with row and column sums at most `R`. -/
theorem sum_sq_le_of_rows {J K : Type*} [Fintype J] [Fintype K] (e : J → K → ℝ) (u : K → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (he : ∀ j k, 0 ≤ e j k) (hrow : ∀ j, ∑ k, e j k ≤ R)
    (hcol : ∀ k, ∑ j, e j k ≤ R) :
    ∑ j, (∑ k, e j k * u k) ^ 2 ≤ R ^ 2 * ∑ k, u k ^ 2 := by
  have h1 : ∀ j, (∑ k, e j k * u k) ^ 2 ≤ R * ∑ k, e j k * u k ^ 2 := by
    intro j
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun k => √(e j k)) (fun k => √(e j k) * u k)
    have e1 : ∑ k, √(e j k) * (√(e j k) * u k) = ∑ k, e j k * u k :=
      sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (he j k)]
    have e2 : ∑ k, √(e j k) ^ 2 = ∑ k, e j k :=
      sum_congr rfl fun k _ => Real.sq_sqrt (he j k)
    have e3 : ∑ k, (√(e j k) * u k) ^ 2 = ∑ k, e j k * u k ^ 2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (he j k)]
    rw [e1, e2, e3] at cs
    have h0 : 0 ≤ ∑ k, e j k * u k ^ 2 :=
      sum_nonneg fun k _ => mul_nonneg (he j k) (sq_nonneg _)
    exact cs.trans (mul_le_mul_of_nonneg_right (hrow j) h0)
  calc ∑ j, (∑ k, e j k * u k) ^ 2 ≤ ∑ j, R * ∑ k, e j k * u k ^ 2 :=
        sum_le_sum fun j _ => h1 j
    _ = R * ∑ k, (∑ j, e j k) * u k ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp_rw [sum_mul]
    _ ≤ R * ∑ k, R * u k ^ 2 := by
        gcongr with k
        exact hcol k
    _ = R ^ 2 * ∑ k, u k ^ 2 := by rw [← mul_sum]; ring

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Schur test for families**: if the blocks of `F_k = (F_{jk})_j` satisfy
`‖F_{jk}‖ ≤ e_{jk}` with row and column sums at most `R`, then `σ₀(F) ≤ R`. -/
theorem famSingularValue_zero_le_of_rows {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (F : K → PiLp 2 (fun _ : J => E)) (e : J → K → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ j k, ‖(F k).ofLp j‖ ≤ e j k) (hrow : ∀ j, ∑ k, e j k ≤ R)
    (hcol : ∀ k, ∑ j, e j k ≤ R) :
    famSingularValue 𝕜 F 0 ≤ R := by
  have he0 : ∀ j k, 0 ≤ e j k := fun j k => (norm_nonneg _).trans (he j k)
  refine famSingularValue_zero_le F hR fun c => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  calc ∑ j, ‖(∑ k, c k • F k).ofLp j‖ ^ 2 ≤ ∑ j, (∑ k, e j k * ‖c k‖) ^ 2 := by
        refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [show (∑ k, c k • F k).ofLp j = ∑ k, c k • (F k).ofLp j by simp]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (he j k) (norm_nonneg _)
    _ ≤ R ^ 2 * ∑ k, ‖c k‖ ^ 2 := sum_sq_le_of_rows e (fun k => ‖c k‖) hR he0 hrow hcol

/-- The constant of the shell estimate. -/
def shellConst (l : ℝ) : ℝ :=
  16 * (18 * (1 + 2 / l) ^ 3) * (40320 * (4 / l) ^ 8) * Real.exp l

theorem shellConst_pos {l : ℝ} (hl : 0 < l) : 0 < shellConst l := by
  unfold shellConst
  positivity

/-- `(s + 1)⁸ e^{−λs/2} ≤ 8! (4/λ)⁸ e^{λ/4} e^{−λs/4}`. -/
theorem pow_mul_exp_le {l : ℝ} (hl : 0 < l) (s : ℝ) (hs : 0 ≤ s) :
    (s + 1) ^ 8 * Real.exp (-(l / 2 * s)) ≤
      40320 * (4 / l) ^ 8 * Real.exp (l / 4) * Real.exp (-(l / 4 * s)) := by
  have h := Real.pow_div_factorial_le_exp (l / 4 * (s + 1)) (by positivity) 8
  have hf : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at h
  have e1 : (s + 1) ^ 8 = (4 / l) ^ 8 * (l / 4 * (s + 1)) ^ 8 := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : Real.exp (l / 4 * (s + 1)) * Real.exp (-(l / 2 * s)) =
      Real.exp (l / 4) * Real.exp (-(l / 4 * s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc (s + 1) ^ 8 * Real.exp (-(l / 2 * s))
      = (4 / l) ^ 8 * (l / 4 * (s + 1)) ^ 8 * Real.exp (-(l / 2 * s)) := by rw [e1]
    _ ≤ (4 / l) ^ 8 * (Real.exp (l / 4 * (s + 1)) * 40320) * Real.exp (-(l / 2 * s)) := by
        gcongr
    _ = 40320 * (4 / l) ^ 8 * (Real.exp (l / 4 * (s + 1)) * Real.exp (-(l / 2 * s))) := by ring
    _ = 40320 * (4 / l) ^ 8 * Real.exp (l / 4) * Real.exp (-(l / 4 * s)) := by rw [e2]; ring

/-- Packing in a shell: for a `1`-separated family, the weight `M e^{−λs}` summed over the
points in the shell `s ≤ |· − c| < s + 1` is at most `M (18 (1 + 2/λ)³) e^{λ/2} e^{−λs/2}`. -/
theorem sum_shell_le {ι : Type*} [Fintype ι] (z : ι → Plane) (c : Plane) {M l : ℝ}
    (hM : 0 ≤ M) (hl : 0 < l) (hz : ∀ i i', i ≠ i' → 1 ≤ dist (z i) (z i')) (s : ℕ) :
    ∑ i, (if ⌊dist (z i) c⌋₊ = s then M * Real.exp (-(l * s)) else 0) ≤
      M * (18 * (1 + 2 / l) ^ 3) * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) := by
  have hpack := Local.Schur.CoresAux.sum_exp_neg_dist_le univ z c one_pos (half_pos hl)
    (fun i _ i' _ hii' => hz i i' hii')
  rw [mul_one, one_div_div] at hpack
  have hterm : ∀ i, (if ⌊dist (z i) c⌋₊ = s then M * Real.exp (-(l * s)) else 0) ≤
      M * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * dist (z i) c)) := by
    intro i
    split_ifs with h
    · have hlt : dist (z i) c < s + 1 := by
        rw [← h]
        exact Nat.lt_floor_add_one _
      have he : Real.exp (-(l * s)) ≤
          Real.exp (l / 2) * Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * dist (z i) c)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc M * Real.exp (-(l * s))
          ≤ M * (Real.exp (l / 2) * Real.exp (-(l / 2 * s)) *
              Real.exp (-(l / 2 * dist (z i) c))) := mul_le_mul_of_nonneg_left he hM
        _ = _ := by ring
    · positivity
  calc ∑ i, (if ⌊dist (z i) c⌋₊ = s then M * Real.exp (-(l * s)) else 0)
      ≤ ∑ i, M * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) *
          Real.exp (-(l / 2 * dist (z i) c)) := sum_le_sum fun i _ => hterm i
    _ = M * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) *
          ∑ i, Real.exp (-(l / 2 * dist (z i) c)) := by rw [mul_sum]
    _ ≤ M * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) * (18 * (1 + 2 / l) ^ 3) :=
        mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = _ := by ring

/-- **The shell estimate** (paper, lines 1733–1736): for `1`-separated points `x_j, y_k` and a
family `F_k = (F_{jk})_j` with `‖F_{jk}‖ ≤ M e^{−λ|x_j − y_k|}`,
`‖F‖³_{𝔖₃} ≤ C_λ M Σ_{j,k} e^{−λ|x_j − y_k|/4} ‖F_{jk}‖²`. -/
theorem famSchattenPow_three_le_of_decay {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (x : J → Plane) (y : K → Plane) (F : K → PiLp 2 (fun _ : J => E)) {M l : ℝ} (hM : 0 ≤ M)
    (hl : 0 < l) (hx : ∀ j j', j ≠ j' → 1 ≤ dist (x j) (x j'))
    (hy : ∀ k k', k ≠ k' → 1 ≤ dist (y k) (y k'))
    (hF : ∀ j k, ‖(F k).ofLp j‖ ≤ M * Real.exp (-(l * dist (x j) (y k)))) :
    famSchattenPow 𝕜 3 F ≤ shellConst l * M *
      ∑ k, ∑ j, Real.exp (-(l / 4 * dist (x j) (y k))) * ‖(F k).ofLp j‖ ^ 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : J → K → ℕ, ∀ j k, m j k = ⌊dist (x j) (y k)⌋₊ :=
    ⟨fun j k => ⌊dist (x j) (y k)⌋₊, fun _ _ => rfl⟩
  obtain ⟨N, hmN⟩ : ∃ N : ℕ, ∀ j k, m j k ∈ range N :=
    ⟨(univ : Finset (J × K)).sup (fun p => m p.1 p.2) + 1, fun j k =>
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun p : J × K => m p.1 p.2) (mem_univ (j, k))))⟩
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℕ → K → PiLp 2 (fun _ : J => E),
      ∀ s k j, (Fs s k).ofLp j = if m j k = s then (F k).ofLp j else 0 :=
    ⟨fun s k => WithLp.toLp 2 (fun j => if m j k = s then (F k).ofLp j else 0),
      fun _ _ _ => rfl⟩
  have hsum : ∑ s ∈ range N, Fs s = F := by
    funext k
    refine PiLp.ext fun j => ?_
    rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [hFs]
    rw [sum_ite_eq (range N) (m j k) (fun _ => (F k).ofLp j), ite_eq_left (hmN j k)]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 18 * (1 + 2 / l) ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  -- the norm of each shell
  have hσ : ∀ s : ℕ, famSingularValue 𝕜 (Fs s) 0 ≤
      M * P * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) := by
    intro s
    refine famSingularValue_zero_le_of_rows (Fs s)
      (fun j k => if m j k = s then M * Real.exp (-(l * s)) else 0) (by positivity)
      (fun j k => ?_) (fun j => ?_) (fun k => ?_)
    · rw [hFs]
      split_ifs with h
      · refine (hF j k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM)
        have : (s : ℝ) ≤ dist (x j) (y k) := by
          rw [← h, hm]
          exact Nat.floor_le dist_nonneg
        nlinarith
      · rw [norm_zero]
    · have h := sum_shell_le y (x j) hM hl hy s
      rw [← hP] at h
      refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) h
      rw [hm, dist_comm]
    · have h := sum_shell_le x (y k) hM hl hx s
      rw [← hP] at h
      refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) h
      rw [hm]
  -- the squared norms of the shells
  have hnorm : ∀ s : ℕ, ∑ k, ‖Fs s k‖ ^ 2 =
      ∑ k, ∑ j, if m j k = s then ‖(F k).ofLp j‖ ^ 2 else 0 := by
    intro s
    refine sum_congr rfl fun k _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun j _ => ?_
    rw [hFs]
    split_ifs <;> simp
  -- one shell
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = M * P * (40320 * (4 / l) ^ 8) * Real.exp (3 * l / 4) :=
    ⟨_, rfl⟩
  have hone : ∀ s ∈ range N, ((s : ℝ) + 1) ^ 8 * famSchattenPow 𝕜 3 (Fs s) ≤
      A * (Real.exp (-(l / 4 * s)) *
        ∑ k, ∑ j, if m j k = s then ‖(F k).ofLp j‖ ^ 2 else 0) := by
    intro s _
    rw [← hnorm s]
    have h3 := famSchattenPow_three_le (𝕜 := 𝕜) (Fs s)
    have hS0 : 0 ≤ ∑ k, ‖Fs s k‖ ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have hpoly := pow_mul_exp_le hl (s : ℝ) (Nat.cast_nonneg s)
    calc ((s : ℝ) + 1) ^ 8 * famSchattenPow 𝕜 3 (Fs s)
        ≤ ((s : ℝ) + 1) ^ 8 * (M * P * Real.exp (l / 2) * Real.exp (-(l / 2 * s)) *
            ∑ k, ‖Fs s k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (hσ s) hS0))
            (by positivity)
      _ = M * P * Real.exp (l / 2) * (((s : ℝ) + 1) ^ 8 * Real.exp (-(l / 2 * s))) *
            ∑ k, ‖Fs s k‖ ^ 2 := by ring
      _ ≤ M * P * Real.exp (l / 2) *
            (40320 * (4 / l) ^ 8 * Real.exp (l / 4) * Real.exp (-(l / 4 * s))) *
            ∑ k, ‖Fs s k‖ ^ 2 := by gcongr
      _ = M * P * (40320 * (4 / l) ^ 8) * (Real.exp (l / 2) * Real.exp (l / 4)) *
            (Real.exp (-(l / 4 * s)) * ∑ k, ‖Fs s k‖ ^ 2) := by ring
      _ = A * (Real.exp (-(l / 4 * s)) * ∑ k, ‖Fs s k‖ ^ 2) := by
          rw [hA, ← Real.exp_add]
          ring_nf
  -- the sum over the shells
  have hshells : ∑ s ∈ range N, Real.exp (-(l / 4 * s)) *
      ∑ k, ∑ j, (if m j k = s then ‖(F k).ofLp j‖ ^ 2 else 0) =
      ∑ k, ∑ j, Real.exp (-(l / 4 * (m j k : ℝ))) * ‖(F k).ofLp j‖ ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq (range N) (m j k), ite_eq_left (hmN j k)]
  have hfloor : ∀ j k, Real.exp (-(l / 4 * (m j k : ℝ))) ≤
      Real.exp (l / 4) * Real.exp (-(l / 4 * dist (x j) (y k))) := by
    intro j k
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : dist (x j) (y k) < m j k + 1 := by
      rw [hm]
      exact Nat.lt_floor_add_one _
    nlinarith
  have hstep : famSchattenPow 𝕜 3 F ≤
      16 * ∑ s ∈ range N, ((s : ℝ) + 1) ^ 8 * famSchattenPow 𝕜 3 (Fs s) := by
    have h := famSchattenPow_sum_le (𝕜 := 𝕜) (p := 3) (by norm_num) (range N) Fs
    rw [hsum] at h
    have e16 : (2 : ℝ) ^ ((3 : ℝ) + 1) = 16 := by
      rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have e8 : ∀ s : ℕ, ((s : ℝ) + 1) ^ (2 * 3 + 2 : ℝ) = ((s : ℝ) + 1) ^ 8 := fun s => by
      rw [show (2 * 3 + 2 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e16] at h
    refine h.trans_eq (congrArg _ (sum_congr rfl fun s _ => ?_))
    rw [e8]
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hT : ∑ k, ∑ j, Real.exp (l / 4) * Real.exp (-(l / 4 * dist (x j) (y k))) *
      ‖(F k).ofLp j‖ ^ 2 = Real.exp (l / 4) *
        ∑ k, ∑ j, Real.exp (-(l / 4 * dist (x j) (y k))) * ‖(F k).ofLp j‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  calc famSchattenPow 𝕜 3 F
      ≤ 16 * ∑ s ∈ range N, ((s : ℝ) + 1) ^ 8 * famSchattenPow 𝕜 3 (Fs s) := hstep
    _ ≤ 16 * ∑ s ∈ range N, A * (Real.exp (-(l / 4 * s)) *
          ∑ k, ∑ j, if m j k = s then ‖(F k).ofLp j‖ ^ 2 else 0) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum hone) (by norm_num)
    _ = 16 * (A * ∑ s ∈ range N, Real.exp (-(l / 4 * s)) *
          ∑ k, ∑ j, (if m j k = s then ‖(F k).ofLp j‖ ^ 2 else 0)) := by
        rw [Finset.mul_sum (range N) _ A]
    _ = 16 * (A * ∑ k, ∑ j, Real.exp (-(l / 4 * (m j k : ℝ))) * ‖(F k).ofLp j‖ ^ 2) := by
        rw [hshells]
    _ ≤ 16 * (A * ∑ k, ∑ j, Real.exp (l / 4) * Real.exp (-(l / 4 * dist (x j) (y k))) *
            ‖(F k).ofLp j‖ ^ 2) := by
        gcongr with k _ j _
        exact hfloor j k
    _ = shellConst l * M *
          ∑ k, ∑ j, Real.exp (-(l / 4 * dist (x j) (y k))) * ‖(F k).ofLp j‖ ^ 2 := by
        rw [hT, shellConst, hA, hP]
        have : Real.exp l = Real.exp (3 * l / 4) * Real.exp (l / 4) := by
          rw [← Real.exp_add]
          ring_nf
        rw [this]
        ring

end Blocks

/-! ### Matrices -/

section Matrices

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `‖A‖³_{𝔖₃}` is the `𝔖₃` power of the family of columns of `A`. -/
theorem schattenPow_eq_famSchattenPow_columns (A : Matrix m m 𝕜) (s : ℝ) :
    schattenPow s A =
      famSchattenPow 𝕜 s (fun j => (WithLp.toLp 2 fun i => A i j : EuclideanSpace 𝕜 m)) := by
  unfold schattenPow famSchattenPow
  exact sum_congr rfl fun k _ => by rw [famSingularValue_columns]

/-- **The shell estimate for matrices**: for `1`-separated points `x_i` and
`|A_ij| ≤ M e^{−λ|x_i − x_j|}`, `‖A‖³_{𝔖₃} ≤ C_λ M Σ_{i,j} e^{−λ|x_i − x_j|/4} |A_ij|²`. -/
theorem schattenPow_three_le_of_decay (x : m → Plane) (A : Matrix m m 𝕜) {M l : ℝ}
    (hM : 0 ≤ M) (hl : 0 < l) (hx : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    (hA : ∀ i j, ‖A i j‖ ≤ M * Real.exp (-(l * dist (x i) (x j)))) :
    schattenPow 3 A ≤ shellConst l * M *
      ∑ j, ∑ i, Real.exp (-(l / 4 * dist (x i) (x j))) * ‖A i j‖ ^ 2 := by
  rw [schattenPow_eq_famSchattenPow_columns]
  exact famSchattenPow_three_le_of_decay x x _ hM hl hx hx fun i j => by
    simpa only [WithLp.ofLp_toLp] using hA i j

end Matrices

end LTSmallExp.Comparison.OffsumShell
