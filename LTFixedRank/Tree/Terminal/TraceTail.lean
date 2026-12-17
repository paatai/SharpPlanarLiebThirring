import LTFixedRank.Complex.LogDet

/-!
# Higher trace powers visiting a cluster

Paper §6.4, higher terms: on the contour around a cluster `a`, every closed product in
`tr X^ν - tr X_{ā}^ν` visits `a`, and the two factors entering and leaving `a` are small. We prove
this by entrywise induction: if `|X_ij| ≤ μ` and `|X_ij| ≤ α ≤ μ` whenever `i ∈ a` or `j ∈ a`,
and `Y` is `X` with the rows and columns of `a` removed, then
`|tr X^ν - tr Y^ν| ≤ ν n^ν α² μ^{ν-2}` for `ν ≥ 2`, and the tails of the log-det series differ by
at most `2 n³ α² μ` once `n μ ≤ 1/2`.
-/

open Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- `X` with the rows and columns indexed by `a` set to zero. -/
def offCluster (a : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∉ a ∧ j ∉ a then X i j else 0

lemma norm_mul_apply_le (U V : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖(U * V) i j‖ ≤ ∑ l, ‖U i l‖ * ‖V l j‖ := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp

lemma sum_le_card_mul {f : Fin n → ℝ} {b : ℝ} (h : ∀ l, f l ≤ b) : ∑ l, f l ≤ n * b := by
  calc ∑ l, f l ≤ ∑ _l : Fin n, b := Finset.sum_le_sum fun l _ => h l
    _ = n * b := by simp

lemma offCluster_pow_apply_of_mem {a : Finset (Fin n)} (X : Matrix (Fin n) (Fin n) ℂ) {m : ℕ}
    (hm : 1 ≤ m) {i j : Fin n} (hij : i ∈ a ∨ j ∈ a) : (offCluster a X ^ m) i j = 0 := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    simp only [pow_one, offCluster, of_apply]
    rcases hij with h | h <;> simp [h]
  | succ m hm ih =>
    rw [pow_succ, Matrix.mul_apply]
    rcases hij with hi | hj
    · exact Finset.sum_eq_zero fun l _ => by rw [ih (Or.inl hi), zero_mul]
    · refine Finset.sum_eq_zero fun l _ => ?_
      simp [offCluster, hj]

section Bounds

variable {a : Finset (Fin n)} {X : Matrix (Fin n) (Fin n) ℂ} {α μ : ℝ}

/-- Entry bounds for powers of `X`: general, one index in `a`, both indices in `a`. -/
lemma pow_apply_bounds (hα : 0 ≤ α) (hαμ : α ≤ μ) (hX : ∀ i j, ‖X i j‖ ≤ μ)
    (hXa : ∀ i j, i ∈ a ∨ j ∈ a → ‖X i j‖ ≤ α) (m : ℕ) (hm : 1 ≤ m) :
    (∀ i j, ‖(X ^ m) i j‖ ≤ n ^ (m - 1) * μ ^ m) ∧
    (∀ i j, i ∈ a ∨ j ∈ a → ‖(X ^ m) i j‖ ≤ n ^ (m - 1) * (α * μ ^ (m - 1))) ∧
    (2 ≤ m → ∀ i j, i ∈ a → j ∈ a → ‖(X ^ m) i j‖ ≤ n ^ (m - 1) * (α ^ 2 * μ ^ (m - 2))) := by
  have hμ : 0 ≤ μ := hα.trans hαμ
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul, mul_one]
    exact ⟨hX, hXa, fun h => by omega⟩
  | succ m hm ih =>
    obtain ⟨h1, h2, -⟩ := ih
    have hm' : m + 1 - 1 = m := by omega
    have hpow : n ^ m = (n : ℝ) * n ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    refine ⟨fun i j => ?_, fun i j hij => ?_, fun _ i j hi hj => ?_⟩
    · rw [pow_succ, hm']
      refine (norm_mul_apply_le _ _ i j).trans ((sum_le_card_mul fun l =>
        mul_le_mul (h1 i l) (hX l j) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
      rw [hpow, pow_succ]; ring
    · rw [pow_succ, hm']
      rcases hij with hi | hj
      · refine (norm_mul_apply_le _ _ i j).trans ((sum_le_card_mul fun l =>
          mul_le_mul (h2 i l (Or.inl hi)) (hX l j) (norm_nonneg _) (by positivity)).trans
          (le_of_eq ?_))
        rw [hpow]
        have : μ ^ m = μ ^ (m - 1) * μ := by rw [← pow_succ]; congr 1; omega
        rw [this]; ring
      · refine (norm_mul_apply_le _ _ i j).trans ((sum_le_card_mul fun l =>
          mul_le_mul (h1 i l) (hXa l j (Or.inr hj)) (norm_nonneg _) (by positivity)).trans
          (le_of_eq ?_))
        rw [hpow]; ring
    · rw [pow_succ, hm']
      refine (norm_mul_apply_le _ _ i j).trans ((sum_le_card_mul fun l =>
        mul_le_mul (h2 i l (Or.inl hi)) (hXa l j (Or.inr hj)) (norm_nonneg _)
          (by positivity)).trans (le_of_eq ?_))
      rw [hpow]
      have : m + 1 - 2 = m - 1 := by omega
      rw [this]; ring

/-- Entries of `X^m - Y^m` off the cluster: closed walks that visit `a`. -/
lemma pow_sub_offCluster_apply_le (hα : 0 ≤ α) (hαμ : α ≤ μ) (hX : ∀ i j, ‖X i j‖ ≤ μ)
    (hXa : ∀ i j, i ∈ a ∨ j ∈ a → ‖X i j‖ ≤ α) (m : ℕ) (hm : 1 ≤ m) :
    ∀ i j, i ∉ a → j ∉ a →
      ‖(X ^ m - offCluster a X ^ m) i j‖ ≤ (m - 1 : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 2)) := by
  have hμ : 0 ≤ μ := hα.trans hαμ
  induction m, hm using Nat.le_induction with
  | base =>
    intro i j hi hj
    simp [offCluster, hi, hj]
  | succ m hm ih =>
    intro i j hi hj
    have hsplit : X ^ (m + 1) - offCluster a X ^ (m + 1) =
        (X ^ m - offCluster a X ^ m) * X + offCluster a X ^ m * (X - offCluster a X) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hzero : (offCluster a X ^ m * (X - offCluster a X)) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ∈ a
      · rw [offCluster_pow_apply_of_mem X hm (Or.inr hl), zero_mul]
      · simp [offCluster, hl, hj]
    rw [hsplit, Matrix.add_apply, hzero, add_zero]
    obtain ⟨-, h2, -⟩ := pow_apply_bounds hα hαμ hX hXa m hm
    have hm1 : (0 : ℝ) ≤ m - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hbound : ∀ l, ‖(X ^ m - offCluster a X ^ m) i l‖ * ‖X l j‖ ≤
        (m : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by
      intro l
      by_cases hl : l ∈ a
      · have hY : (offCluster a X ^ m) i l = 0 := offCluster_pow_apply_of_mem X hm (Or.inr hl)
        rw [Matrix.sub_apply, hY, sub_zero]
        calc ‖(X ^ m) i l‖ * ‖X l j‖ ≤ (n ^ (m - 1) * (α * μ ^ (m - 1))) * α :=
              mul_le_mul (h2 i l (Or.inr hl)) (hXa l j (Or.inl hl)) (norm_nonneg _)
                (by positivity)
          _ = 1 * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by ring
          _ ≤ (m : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by
              gcongr; exact_mod_cast hm
      · calc ‖(X ^ m - offCluster a X ^ m) i l‖ * ‖X l j‖
            ≤ ((m - 1 : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 2))) * μ :=
              mul_le_mul (ih i l hi hl) (hX l j) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hm1 (by positivity)) (by positivity))
          _ ≤ (m : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by
              rcases Nat.lt_or_ge m 2 with h | h
              · have : m = 1 := by omega
                subst this; simp; positivity
              · have : μ ^ (m - 2) * μ = μ ^ (m - 1) := by
                  rw [← pow_succ]; congr 1; omega
                calc ((m - 1 : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 2))) * μ
                    = (m - 1 : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by
                      rw [← this]; ring
                  _ ≤ (m : ℝ) * n ^ (m - 1) * (α ^ 2 * μ ^ (m - 1)) := by
                      gcongr; linarith
    refine (norm_mul_apply_le _ _ i j).trans ((sum_le_card_mul hbound).trans (le_of_eq ?_))
    have h1 : m + 1 - 1 = m := by omega
    have h2' : m + 1 - 2 = m - 1 := by omega
    rw [h1, h2']
    have : (n : ℝ) ^ m = n * n ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast
    rw [this]; ring

/-- **Trace powers visiting a cluster.** -/
theorem norm_trace_pow_sub_offCluster_le (hα : 0 ≤ α) (hαμ : α ≤ μ) (hX : ∀ i j, ‖X i j‖ ≤ μ)
    (hXa : ∀ i j, i ∈ a ∨ j ∈ a → ‖X i j‖ ≤ α) {ν : ℕ} (hν : 2 ≤ ν) :
    ‖(X ^ ν).trace - (offCluster a X ^ ν).trace‖ ≤ ν * n ^ ν * (α ^ 2 * μ ^ (ν - 2)) := by
  have hμ : 0 ≤ μ := hα.trans hαμ
  obtain ⟨-, -, h3⟩ := pow_apply_bounds hα hαμ hX hXa ν (by omega)
  have h4 := pow_sub_offCluster_apply_le hα hαμ hX hXa ν (by omega)
  rw [← trace_sub, trace]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i, ‖(X ^ ν - offCluster a X ^ ν).diag i‖ ≤ ν * n ^ (ν - 1) * (α ^ 2 * μ ^ (ν - 2)) := by
    intro i
    rw [diag_apply]
    by_cases hi : i ∈ a
    · rw [Matrix.sub_apply, offCluster_pow_apply_of_mem X (by omega) (Or.inl hi), sub_zero]
      refine (h3 hν i i hi hi).trans ?_
      have : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
      nlinarith [show 0 ≤ (n : ℝ) ^ (ν - 1) * (α ^ 2 * μ ^ (ν - 2)) by positivity]
    · refine (h4 i i hi hi).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
  refine (sum_le_card_mul hb).trans (le_of_eq ?_)
  have : (n : ℝ) ^ ν = n * n ^ (ν - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this]; ring

/-- All trace powers are bounded by `(n μ)^ν`. -/
lemma norm_trace_pow_le (hμ : 0 ≤ μ) (hX : ∀ i j, ‖X i j‖ ≤ μ) {ν : ℕ} (hν : 1 ≤ ν) :
    ‖(X ^ ν).trace‖ ≤ (n * μ) ^ ν := by
  obtain ⟨h1, -, -⟩ := pow_apply_bounds (a := ∅) (α := μ) hμ le_rfl hX (by simp) ν hν
  rw [trace]
  refine (norm_sum_le _ _).trans ((sum_le_card_mul fun i => h1 i i).trans (le_of_eq ?_))
  have : (n : ℝ) ^ ν = n * n ^ (ν - 1) := by rw [← pow_succ']; congr 1; omega
  rw [mul_pow, this]; ring

lemma summable_trace_series (hμ : 0 ≤ μ) (hnμ : n * μ ≤ 1 / 2) (hX : ∀ i j, ‖X i j‖ ≤ μ) :
    Summable (fun ν : ℕ => (X ^ (ν + 1)).trace / (ν + 1)) := by
  have hg : Summable (fun ν : ℕ => ((n : ℝ) * μ) ^ (ν + 1)) :=
    ((summable_geometric_of_lt_one (r := (n : ℝ) * μ) (by positivity) (by linarith)).mul_left
      ((n : ℝ) * μ)).congr fun ν => by ring
  refine Summable.of_norm_bounded hg fun ν => ?_
  rw [norm_div]
  have h1 : (1 : ℝ) ≤ ‖((ν : ℂ) + 1)‖ := by
    rw [show ((ν : ℂ) + 1) = ((ν + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos ν
  exact (div_le_self (norm_nonneg _) h1).trans (norm_trace_pow_le hμ hX (Nat.succ_pos ν))

/-- The tail `Σ_{ν ≥ 3} tr X^ν / ν` of the log-det series. -/
def logDetTail (X : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑' ν : ℕ, (X ^ (ν + 3)).trace / (ν + 3)


lemma logDetSeries_eq_add_tail {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Summable (fun ν : ℕ => (X ^ (ν + 1)).trace / (ν + 1))) :
    LogDet.logDetSeries X = X.trace + (X ^ 2).trace / 2 + logDetTail X := by
  have h := hX.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [LogDet.logDetSeries, ← h, logDetTail]
  have e : ∀ ν : ℕ, (X ^ (ν + 2 + 1)).trace / ((↑(ν + 2) : ℂ) + 1) =
      (X ^ (ν + 3)).trace / (ν + 3) := by
    intro ν; push_cast; ring_nf
  simp only [e]
  have h0 : (X ^ (0 + 1)).trace / ((↑(0 : ℕ) : ℂ) + 1) = X.trace := by simp
  have h1 : (X ^ (1 + 1)).trace / ((↑(1 : ℕ) : ℂ) + 1) = (X ^ 2).trace / 2 := by norm_num
  rw [h0, h1]

lemma differentiableOn_pow_apply {Y : ℂ → Matrix (Fin n) (Fin n) ℂ} {V : Set ℂ}
    (hY : ∀ i j, DifferentiableOn ℂ (fun z => Y z i j) V) (m : ℕ) (i j : Fin n) :
    DifferentiableOn ℂ (fun z => (Y z ^ m) i j) V := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero]
    exact differentiableOn_const _
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ => (ih i l).mul (hY l j)

lemma differentiableOn_trace_pow {Y : ℂ → Matrix (Fin n) (Fin n) ℂ} {V : Set ℂ}
    (hY : ∀ i j, DifferentiableOn ℂ (fun z => Y z i j) V) (m : ℕ) :
    DifferentiableOn ℂ (fun z => (Y z ^ m).trace) V := by
  simp only [Matrix.trace, Matrix.diag]
  exact DifferentiableOn.fun_sum fun i _ => differentiableOn_pow_apply hY m i i

/-- **Analyticity of the tail** under entrywise bounds. -/
lemma differentiableOn_logDetTail {Y : ℂ → Matrix (Fin n) (Fin n) ℂ} {V : Set ℂ} {μ : ℝ}
    (hV : IsOpen V) (hY : ∀ i j, DifferentiableOn ℂ (fun z => Y z i j) V) (hμ : 0 ≤ μ)
    (hnμ : n * μ ≤ 1 / 2) (hYμ : ∀ z ∈ V, ∀ i j, ‖Y z i j‖ ≤ μ) :
    DifferentiableOn ℂ (fun z => logDetTail (Y z)) V := by
  have hg : Summable (fun ν : ℕ => ((n : ℝ) * μ) ^ (ν + 3)) :=
    ((summable_geometric_of_lt_one (r := (n : ℝ) * μ) (by positivity) (by linarith)).mul_left
      (((n : ℝ) * μ) ^ 3)).congr fun ν => by ring
  refine Complex.differentiableOn_tsum_of_summable_norm hg (fun ν => ?_) hV (fun ν z hz => ?_)
  · exact (differentiableOn_trace_pow hY (ν + 3)).div_const _
  · rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((ν : ℂ) + 3)‖ := by
      rw [show ((ν : ℂ) + 3) = ((ν + 3 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ ν + 3)
    exact (div_le_self (norm_nonneg _) h1).trans
      (norm_trace_pow_le hμ (hYμ z hz) (by omega : 1 ≤ ν + 3))

/-- **Tails of the log-det series.** With `ν ≥ 3` terms only, the series for `X` and for `X`
with the cluster removed differ by at most `2 n³ α² μ`. -/
theorem norm_logDetTail_sub_le (hα : 0 ≤ α) (hαμ : α ≤ μ) (hnμ : n * μ ≤ 1 / 2)
    (hX : ∀ i j, ‖X i j‖ ≤ μ) (hXa : ∀ i j, i ∈ a ∨ j ∈ a → ‖X i j‖ ≤ α) :
    ‖(LogDet.logDetSeries X - X.trace - (X ^ 2).trace / 2) -
        (LogDet.logDetSeries (offCluster a X) - (offCluster a X).trace -
          (offCluster a X ^ 2).trace / 2)‖ ≤ 2 * n ^ 3 * α ^ 2 * μ := by
  have hμ : 0 ≤ μ := hα.trans hαμ
  set Y := offCluster a X
  have hY : ∀ i j, ‖Y i j‖ ≤ μ := by
    intro i j; simp only [Y, offCluster, of_apply]; split_ifs
    · exact hX i j
    · simpa using hμ
  have sX := summable_trace_series hμ hnμ hX
  have sY := summable_trace_series hμ hnμ hY
  have tail : ∀ (Z : Matrix (Fin n) (Fin n) ℂ),
      Summable (fun ν : ℕ => (Z ^ (ν + 1)).trace / (ν + 1)) →
      LogDet.logDetSeries Z - Z.trace - (Z ^ 2).trace / 2 =
        ∑' ν : ℕ, (Z ^ (ν + 3)).trace / (ν + 3) := by
    intro Z hZ
    have h := hZ.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [LogDet.logDetSeries, ← h]
    have e : ∀ ν : ℕ, (Z ^ (ν + 2 + 1)).trace / ((↑(ν + 2) : ℂ) + 1) =
        (Z ^ (ν + 3)).trace / (ν + 3) := by
      intro ν; push_cast; ring_nf
    simp only [e]
    have h0 : (Z ^ (0 + 1)).trace / ((↑(0 : ℕ) : ℂ) + 1) = Z.trace := by simp
    have h1 : (Z ^ (1 + 1)).trace / ((↑(1 : ℕ) : ℂ) + 1) = (Z ^ 2).trace / 2 := by norm_num
    rw [h0, h1]
    ring
  rw [tail X sX, tail Y sY]
  have e : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (ν : ℕ),
      (Z ^ (ν + 2 + 1)).trace / ((↑(ν + 2) : ℂ) + 1) = (Z ^ (ν + 3)).trace / (ν + 3) :=
    fun Z ν => by push_cast; ring_nf
  have sX3 : Summable (fun ν : ℕ => (X ^ (ν + 3)).trace / (ν + 3)) :=
    (sX.comp_injective (add_left_injective 2)).congr fun ν => e X ν
  have sY3 : Summable (fun ν : ℕ => (Y ^ (ν + 3)).trace / (ν + 3)) :=
    (sY.comp_injective (add_left_injective 2)).congr fun ν => e Y ν
  rw [← sX3.tsum_sub sY3]
  have hbound : ∀ ν : ℕ, ‖(X ^ (ν + 3)).trace / (ν + 3) - (Y ^ (ν + 3)).trace / (ν + 3)‖ ≤
      n ^ 2 * α ^ 2 * (n * μ) * (n * μ) ^ ν := by
    intro ν
    rw [← sub_div, norm_div]
    have hν3 : ‖((ν : ℂ) + 3)‖ = (ν : ℝ) + 3 := by
      rw [show ((ν : ℂ) + 3) = ((ν + 3 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [hν3, div_le_iff₀ (by positivity)]
    refine (norm_trace_pow_sub_offCluster_le hα hαμ hX hXa (by omega : 2 ≤ ν + 3)).trans
      (le_of_eq ?_)
    have : ν + 3 - 2 = ν + 1 := by omega
    rw [this]; push_cast; ring
  have hgeo : Summable (fun ν : ℕ => n ^ 2 * α ^ 2 * (n * μ) * (n * μ) ^ ν) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  refine (norm_tsum_le_tsum_norm ((sX3.sub sY3).norm)).trans
    ((Summable.tsum_le_tsum hbound (sX3.sub sY3).norm hgeo).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have h2 : (1 - n * μ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc (n : ℝ) ^ 2 * α ^ 2 * (n * μ) * (1 - n * μ)⁻¹ ≤ n ^ 2 * α ^ 2 * (n * μ) * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * n ^ 3 * α ^ 2 * μ := by ring

/-- The tail bound stated for `logDetTail`. -/
theorem norm_logDetTail_sub_offCluster_le (hα : 0 ≤ α) (hαμ : α ≤ μ) (hnμ : n * μ ≤ 1 / 2)
    (hX : ∀ i j, ‖X i j‖ ≤ μ) (hXa : ∀ i j, i ∈ a ∨ j ∈ a → ‖X i j‖ ≤ α) :
    ‖logDetTail X - logDetTail (offCluster a X)‖ ≤ 2 * n ^ 3 * α ^ 2 * μ := by
  have hμ : 0 ≤ μ := hα.trans hαμ
  have hY : ∀ i j, ‖offCluster a X i j‖ ≤ μ := by
    intro i j; simp only [offCluster, Matrix.of_apply]; split_ifs
    · exact hX i j
    · simpa using hμ
  have h := norm_logDetTail_sub_le hα hαμ hnμ hX hXa
  rw [logDetSeries_eq_add_tail (summable_trace_series hμ hnμ hX),
    logDetSeries_eq_add_tail (summable_trace_series hμ hnμ hY)] at h
  convert h using 2
  ring

end Bounds

end LTFixedRank
