import LTFixedRank.Bessel.Bounds

/-!
# Positive definiteness of the Bessel ratio `K₀(a|x|)/K₀(b|x|)`

For distinct points `x_i` of a real inner product space and `0 < b ≤ a`, the matrix
`M_ij = K₀(a|x_i − x_j|)/K₀(b|x_i − x_j|)` (`M_ii = 1`) is positive semidefinite
(`kRatioMatrix_posSemidef`). This is the Schur multiplier of the paper's point-interaction
step (§6, bounded width), there obtained from the Laplace transform of a hitting time.

Proof (a matrix-valued maximum principle in the dilation variable). Put `c_ij = b|x_i − x_j|` and
`X(r)_ij = K₀(r c_ij)/K₀(c_ij)`, `X(r)_ii = 1`, for `r ≥ 1`. Each entry solves
`(r f')' = r c² f` (from `K₀' = −P/z`, `P' = −zK₀`), so `(r X')' = r Λ ⊙ X` with
`Λ_ij = c_ij²`. At the ends `X(1)` is the all-ones matrix and `X(r) → 1` as `r → ∞`. If `Y ≥ 0`
and `Y v = 0` then `vᵀ(Λ ⊙ Y)v = −2b² vᵀ(G ⊙ Y)v ≤ 0` (`G` the Gram matrix of the points), and
`Λ ⊙ X` only sees the off-diagonal part of `X` since `Λ_ii = 0`. With the strict supersolution
`ε(1 − 1/r)·1`, a negative minimum of `vᵀ(X(r) + ε(1 − 1/r))v` over `[1, R] × {|v| = 1}` would be
attained at an interior `r₀` where `ψ = vᵀ(⋯)v` has `rψ' = 0` and `(rψ')' < 0`, so `ψ` would
decrease just to the right of `r₀`.
-/

open Matrix Real Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace LTFixedRank

namespace KRatio

/-- `r ↦ K₀(r c)/K₀(c)`. -/
def ent (c r : ℝ) : ℝ := besselK0 (r * c) / besselK0 c

/-- `r ↦ r · ∂_r ent c r = −P(r c)/K₀(c)`. -/
def flux (c r : ℝ) : ℝ := -(besselP (r * c) / besselK0 c)

lemma hasDerivAt_ent {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (ent c) (flux c r / r) r := by
  have h1 : HasDerivAt (fun r => r * c) c r := by simpa using (hasDerivAt_id r).mul_const c
  have h2 := ((hasDerivAt_besselK0_P (mul_pos hr hc)).comp r h1).div_const (besselK0 c)
  convert h2 using 1
  · rfl
  · have := (besselK0_pos hc).ne'
    unfold flux; field_simp

lemma hasDerivAt_flux {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (flux c) (r * c ^ 2 * ent c r) r := by
  have h1 : HasDerivAt (fun r => r * c) c r := by simpa using (hasDerivAt_id r).mul_const c
  have h2 := (((hasDerivAt_besselP (mul_pos hr hc)).comp r h1).div_const (besselK0 c)).neg
  convert h2 using 1
  · rfl
  · unfold ent; ring

lemma ent_one {c : ℝ} (hc : 0 < c) : ent c 1 = 1 := by
  simp [ent, (besselK0_pos hc).ne']

lemma ent_nonneg {c r : ℝ} (hc : 0 < c) (hr : 0 < r) : 0 ≤ ent c r :=
  div_nonneg (besselK0_pos (mul_pos hr hc)).le (besselK0_pos hc).le

lemma ent_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) : ent c r ≤ 2 / (r * c * besselK0 c) := by
  have hK := besselK0_pos hc
  have h1 := besselK0_le_log (mul_pos hr hc)
  have h2 : Real.log (1 + 2 / (r * c)) ≤ 2 / (r * c) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / (r * c)); linarith
  rw [ent, div_le_div_iff₀ hK (by positivity)]
  calc besselK0 (r * c) * (r * c * besselK0 c) ≤ 2 / (r * c) * (r * c * besselK0 c) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = 2 * besselK0 c := by field_simp

/-! ### The key algebraic lemma -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If `Y ≥ 0` and `Y v = 0`, then `∑ v_i v_j |y_i − y_j|² Y_ij ≤ 0`. -/
lemma sum_sq_dist_mul_le_zero (y : ι → E) {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {v : ι → ℝ}
    (hYv : Y *ᵥ v = 0) : ∑ i, ∑ j, v i * v j * (‖y i - y j‖ ^ 2 * Y i j) ≤ 0 := by
  have hrow : ∀ i, ∑ j, Y i j * v j = 0 := fun i => by
    simpa [mulVec, dotProduct] using congrFun hYv i
  have hsym : ∀ i j, Y j i = Y i j := fun i j => by
    simpa using congrFun (congrFun hY.isHermitian.eq i) j
  have hB : 0 ≤ ∑ i, ∑ j, v i * v j * (inner ℝ (y i) (y j) * Y i j) := by
    have := ((posSemidef_gram ℝ y).hadamard hY).dotProduct_mulVec_nonneg v
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [hadamard_apply, gram, of_apply]; ring
  have hA : ∑ i, ∑ j, v i * v j * (‖y i‖ ^ 2 * Y i j) = 0 := by
    have : ∀ i, ∑ j, v i * v j * (‖y i‖ ^ 2 * Y i j) = v i * ‖y i‖ ^ 2 * ∑ j, Y i j * v j :=
      fun i => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [this, hrow]
  have hC : ∑ i, ∑ j, v i * v j * (‖y j‖ ^ 2 * Y i j) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, v i * v j * (‖y j‖ ^ 2 * Y i j) = v j * ‖y j‖ ^ 2 * ∑ i, Y j i * v i :=
      fun j => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hsym]; ring
    simp [this, hrow]
  have hsplit : ∑ i, ∑ j, v i * v j * (‖y i - y j‖ ^ 2 * Y i j) =
      ∑ i, ∑ j, v i * v j * (‖y i‖ ^ 2 * Y i j) + ∑ i, ∑ j, v i * v j * (‖y j‖ ^ 2 * Y i j)
        - 2 * ∑ i, ∑ j, v i * v j * (inner ℝ (y i) (y j) * Y i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_sq_real]; ring
  rw [hsplit, hA, hC]; linarith

/-! ### The dilation family -/

section Config

variable (x : ι → E) (b : ℝ)

/-- `c_ij = b |x_i − x_j|`. -/
def cc (i j : ι) : ℝ := b * ‖x i - x j‖

/-- The entries of `X(r)`. -/
def X (i j : ι) (r : ℝ) : ℝ := if i = j then 1 else ent (cc x b i j) r

/-- The entries of `r X'(r)`. -/
def F (i j : ι) (r : ℝ) : ℝ := if i = j then 0 else flux (cc x b i j) r

/-- The quadratic form of `X(r)`. -/
def q (v : ι → ℝ) (r : ℝ) : ℝ := ∑ i, ∑ j, v i * v j * X x b i j r

/-- The quadratic form of `X(r) + ε(1 − 1/r)·1`. -/
def qe (ε : ℝ) (v : ι → ℝ) (r : ℝ) : ℝ := q x b v r + ε * (1 - 1 / r) * ∑ i, v i ^ 2

/-- `r ∂_r qe`. -/
def He (ε : ℝ) (v : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * F x b i j r + ε * (∑ i, v i ^ 2) / r

variable {x b}

omit [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] in
lemma cc_pos (hx : Function.Injective x) (hb : 0 < b) {i j : ι} (h : i ≠ j) : 0 < cc x b i j :=
  mul_pos hb (norm_pos_iff.2 (sub_ne_zero.2 (hx.ne h)))

omit [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] in
lemma cc_self (i : ι) : cc x b i i = 0 := by simp [cc]

omit [InnerProductSpace ℝ E] [Fintype ι] in
lemma hasDerivAt_X (hx : Function.Injective x) (hb : 0 < b) (i j : ι) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (X x b i j) (F x b i j r / r) r := by
  by_cases h : i = j
  · have : X x b i j = fun _ => 1 := by funext r; simp [X, h]
    rw [this]; simpa [F, h] using hasDerivAt_const r (1 : ℝ)
  · have : X x b i j = ent (cc x b i j) := by funext r; simp [X, h]
    rw [this]; simpa only [F, h, ite_false] using hasDerivAt_ent (cc_pos hx hb h) hr

omit [InnerProductSpace ℝ E] [Fintype ι] in
lemma hasDerivAt_F (hx : Function.Injective x) (hb : 0 < b) (i j : ι) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (F x b i j) (r * cc x b i j ^ 2 * X x b i j r) r := by
  by_cases h : i = j
  · subst h
    have : F x b i i = fun _ => 0 := by funext r; simp [F]
    rw [this]; simpa [cc_self] using hasDerivAt_const r (0 : ℝ)
  · have : F x b i j = flux (cc x b i j) := by funext r; simp [F, h]
    rw [this]; simpa only [X, h, ite_false] using hasDerivAt_flux (cc_pos hx hb h) hr

lemma hasDerivAt_qe (hx : Function.Injective x) (hb : 0 < b) (ε : ℝ) (v : ι → ℝ) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (qe x b ε v) (He x b ε v r / r) r := by
  have h1 : HasDerivAt (q x b v) (∑ i, ∑ j, v i * v j * (F x b i j r / r)) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_X hx hb i j hr).const_mul _
  have h2 : HasDerivAt (fun r : ℝ => ε * (1 - 1 / r) * ∑ i, v i ^ 2)
      (ε * (-(-(r ^ 2)⁻¹)) * ∑ i, v i ^ 2) r := by
    have := ((hasDerivAt_inv hr.ne').const_sub 1).const_mul ε |>.mul_const (∑ i, v i ^ 2)
    simpa [one_div] using this
  convert h1.add h2 using 1
  · funext r; simp [qe, q]
  · rw [He, add_div]
    congr 1
    · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    · field_simp

lemma hasDerivAt_He (hx : Function.Injective x) (hb : 0 < b) (ε : ℝ) (v : ι → ℝ) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (He x b ε v)
      (r * ∑ i, ∑ j, v i * v j * (cc x b i j ^ 2 * X x b i j r) - ε * (∑ i, v i ^ 2) / r ^ 2) r := by
  have h1 : HasDerivAt (fun r => ∑ i, ∑ j, v i * v j * F x b i j r)
      (∑ i, ∑ j, v i * v j * (r * cc x b i j ^ 2 * X x b i j r)) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_F hx hb i j hr).const_mul _
  have h2 : HasDerivAt (fun r : ℝ => ε * (∑ i, v i ^ 2) / r) (-(ε * (∑ i, v i ^ 2)) / r ^ 2) r := by
    have := (hasDerivAt_inv hr.ne').const_mul (ε * ∑ i, v i ^ 2)
    convert this using 1
    · funext r; ring
    · ring
  convert h1.add h2 using 1
  · funext r; simp [He]
  · simp only [Finset.mul_sum]
    rw [sub_eq_add_neg, neg_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma X_one (hx : Function.Injective x) (hb : 0 < b) (i j : ι) : X x b i j 1 = 1 := by
  by_cases h : i = j
  · simp [X, h]
  · simp [X, h, ent_one (cc_pos hx hb h)]

lemma X_comm (i j : ι) (r : ℝ) : X x b i j r = X x b j i r := by
  by_cases h : i = j
  · subst h; rfl
  · simp [X, h, Ne.symm h, cc, norm_sub_rev]

lemma X_nonneg (hx : Function.Injective x) (hb : 0 < b) (i j : ι) {r : ℝ} (hr : 0 < r) :
    0 ≤ X x b i j r := by
  by_cases h : i = j
  · simp [X, h]
  · simp only [X, h, ite_false]; exact ent_nonneg (cc_pos hx hb h) hr

lemma q_one (hx : Function.Injective x) (hb : 0 < b) (v : ι → ℝ) :
    q x b v 1 = (∑ i, v i) ^ 2 := by
  simp [q, X_one hx hb, sq, Finset.sum_mul_sum]

lemma q_smul (t : ℝ) (v : ι → ℝ) (r : ℝ) : q x b (t • v) r = t ^ 2 * q x b v r := by
  simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sumsq_smul (t : ℝ) (v : ι → ℝ) : ∑ i, (t • v) i ^ 2 = t ^ 2 * ∑ i, v i ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma qe_smul (ε t : ℝ) (v : ι → ℝ) (r : ℝ) :
    qe x b ε (t • v) r = t ^ 2 * qe x b ε v r := by
  rw [qe, qe, q_smul, sumsq_smul]; ring

lemma eq_zero_of_sumsq {v : ι → ℝ} (h : ∑ i, v i ^ 2 = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).1 h i (mem_univ i)
  simpa using this

/-- Normalization to the unit sphere `∑ v_i² = 1`. -/
lemma exists_unit {v : ι → ℝ} (hv : ∑ i, v i ^ 2 ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, (t • v) i ^ 2 = 1 ∧ t ^ 2 * ∑ i, v i ^ 2 = 1 := by
  have hs : 0 < ∑ i, v i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) (Ne.symm hv)
  have h : (1 / √(∑ i, v i ^ 2)) ^ 2 * ∑ i, v i ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt hs.le]; field_simp
  exact ⟨1 / √(∑ i, v i ^ 2), by positivity, by rw [sumsq_smul]; exact h, h⟩

/-- For `r` large, `X(r)` is diagonally dominant. -/
lemma exists_far (hx : Function.Injective x) (hb : 0 < b) :
    ∃ R, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ v, 0 ≤ q x b v r := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set T : ι → ι → ℝ := fun i j =>
    if i = j then 0 else 2 * n / (cc x b i j * besselK0 (cc x b i j))
  have hT : ∀ i j, 0 ≤ T i j := fun i j => by
    by_cases h : i = j
    · simp [T, h]
    · simp only [T, h, ite_false]
      have := cc_pos hx hb h
      have := besselK0_pos this
      positivity
  refine ⟨1 + ∑ i, ∑ j, T i j, by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      hT i j], fun r hr v => ?_⟩
  have hTle : ∀ i j, T i j ≤ r := fun i j => by
    have h1 : T i j ≤ ∑ j, T i j := Finset.single_le_sum (fun j _ => hT i j) (mem_univ j)
    have h2 : ∑ j, T i j ≤ ∑ i, ∑ j, T i j :=
      Finset.single_le_sum (f := fun i => ∑ j, T i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hT i j) (mem_univ i)
    linarith
  have hr0 : 0 < r := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      hT i j]
  have hXle : ∀ i j, i ≠ j → X x b i j r ≤ 1 / n := fun i j h => by
    have hc := cc_pos hx hb h
    have hK := besselK0_pos hc
    have hn : 0 < n := by
      have : Nonempty ι := ⟨i⟩
      simp only [n]; exact_mod_cast Fintype.card_pos
    simp only [X, h, ite_false]
    refine (ent_le hc hr0).trans ?_
    have := hTle i j
    simp only [T, h, ite_false] at this
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have hterm : ∀ i j, (if i = j then v i ^ 2 else 0) - |v i| * |v j| / n ≤
      v i * v j * X x b i j r := fun i j => by
    by_cases h : i = j
    · subst h
      simp only [X, ite_true, mul_one]
      have : 0 ≤ |v i| * |v i| / n := by positivity
      nlinarith
    · simp only [h, ite_false, zero_sub]
      have h0 := X_nonneg hx hb i j hr0
      have h1 := hXle i j h
      have h2 : -(|v i| * |v j|) * X x b i j r ≤ v i * v j * X x b i j r := by
        apply mul_le_mul_of_nonneg_right _ h0
        rw [← abs_mul]; exact neg_abs_le _
      have h3 : |v i| * |v j| * X x b i j r ≤ |v i| * |v j| * (1 / n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have : |v i| * |v j| / n = |v i| * |v j| * (1 / n) := by ring
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    hterm i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  have hcs : (∑ i, |v i|) ^ 2 ≤ n * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
    simpa [sq_abs] using this
  have : ∑ i, ∑ j, |v i| * |v j| / n ≤ ∑ i, v i ^ 2 := by
    rw [show ∑ i, ∑ j, |v i| * |v j| / n = (∑ i, |v i|) ^ 2 / n by
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ n by positivity) with hn | hn
    · rw [← hn, div_zero]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · rw [div_le_iff₀ hn]; linarith
  unfold q; linarith

/-- The quadratic form of `X(r) + c·1` as a dot product. -/
lemma dotProduct_shift (r c : ℝ) (w : ι → ℝ) :
    star w ⬝ᵥ ((of fun i j => X x b i j r + if i = j then c else 0) *ᵥ w) =
      q x b w r + c * ∑ i, w i ^ 2 := by
  simp only [dotProduct, mulVec, star_trivial, of_apply, q, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- **The maximum principle step.** If `X(R) ≥ 0`, then the quadratic form of
`X(r) + ε(1 − 1/r)·1` is nonnegative on the unit sphere for `r ∈ [1, R]`. -/
lemma qe_nonneg (hx : Function.Injective x) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR1 : 1 ≤ R) (hR : ∀ v, 0 ≤ q x b v R) {r : ℝ} (hr : r ∈ Icc 1 R) {v : ι → ℝ}
    (hv : ∑ i, v i ^ 2 = 1) : 0 ≤ qe x b ε v r := by
  by_contra hneg
  push Not at hneg
  set U : Set (ι → ℝ) := {v | ∑ i, v i ^ 2 = 1}
  have hUc : IsCompact U := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun w hw => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hw' : ∑ j, w j ^ 2 = 1 := hw
      have : w i ^ 2 ≤ 1 :=
        hw' ▸ Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]; exact (sq_le_one_iff_abs_le_one _).1 this
  have hS : IsCompact (Icc 1 R ×ˢ U) := isCompact_Icc.prod hUc
  have hf : ContinuousOn (fun p : ℝ × (ι → ℝ) => qe x b ε p.2 p.1) (Icc 1 R ×ˢ U) := by
    intro p hp
    have hp1 : 0 < p.1 := lt_of_lt_of_le one_pos hp.1.1
    apply ContinuousAt.continuousWithinAt
    have hX : ∀ i j, ContinuousAt (fun p : ℝ × (ι → ℝ) => X x b i j p.1) p := fun i j =>
      (hasDerivAt_X hx hb i j hp1).continuousAt.comp continuousAt_fst
    have hinv : ContinuousAt (fun p : ℝ × (ι → ℝ) => 1 / p.1) p :=
      continuousAt_const.div continuousAt_fst hp1.ne'
    simp only [qe, q]
    fun_prop
  obtain ⟨⟨r0, v0⟩, hp0, hmin⟩ := hS.exists_isMinOn ⟨(r, v), hr, hv⟩ hf
  obtain ⟨m, hm_def⟩ : ∃ m, m = qe x b ε v0 r0 := ⟨_, rfl⟩
  have hmin' : ∀ y ∈ Icc 1 R, ∀ w ∈ U, m ≤ qe x b ε w y := fun y hy w hw => by
    rw [hm_def]; exact isMinOn_iff.1 hmin (y, w) ⟨hy, hw⟩
  have hm : m < 0 := (hmin' r hr v hv).trans_lt hneg
  have hv0 : ∑ i, v0 i ^ 2 = 1 := hp0.2
  -- the minimum is interior
  have hr01 : r0 ≠ 1 := by
    rintro rfl
    have : 0 ≤ qe x b ε v0 1 := by
      simp only [qe, q_one hx hb]; simp [sq_nonneg]
    linarith
  have hr0R : r0 ≠ R := by
    rintro rfl
    have h1 : 0 ≤ 1 - 1 / r0 := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hR1
    have : 0 ≤ qe x b ε v0 r0 := by
      simp only [qe, hv0, mul_one]; exact add_nonneg (hR v0) (mul_nonneg hε.le h1)
    linarith
  have hr0 : r0 ∈ Ioo 1 R := ⟨lt_of_le_of_ne hp0.1.1 (Ne.symm hr01), lt_of_le_of_ne hp0.1.2 hr0R⟩
  have hpos : 0 < r0 := one_pos.trans hr0.1
  -- `r ψ'(r₀) = 0`
  have hloc : IsLocalMin (qe x b ε v0) r0 :=
    Filter.mem_of_superset (Ioo_mem_nhds hr0.1 hr0.2) fun y hy => by
      show qe x b ε v0 r0 ≤ qe x b ε v0 y
      rw [← hm_def]; exact hmin' y (Ioo_subset_Icc_self hy) v0 hv0
  have hHe0 : He x b ε v0 r0 = 0 := by
    have := hloc.hasDerivAt_eq_zero (hasDerivAt_qe hx hb ε v0 hpos)
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hpos.ne'
  -- the shifted matrix is positive semidefinite with `v₀` in its kernel
  set c := ε * (1 - 1 / r0) - m
  set Y : Matrix ι ι ℝ := of fun i j => X x b i j r0 + if i = j then c else 0
  have hYq : ∀ w, star w ⬝ᵥ (Y *ᵥ w) = qe x b ε w r0 - m * ∑ i, w i ^ 2 := fun w => by
    rw [dotProduct_shift, qe]; ring
  have hY : Y.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · ext i j
      simp only [Y, conjTranspose_apply, of_apply, star_trivial, X_comm i j, eq_comm (a := i)]
    · rw [hYq, sub_nonneg]
      by_cases hw : ∑ i, w i ^ 2 = 0
      · rw [eq_zero_of_sumsq hw]; simp [qe, q]
      · obtain ⟨t, ht, htw, ht2⟩ := exists_unit hw
        have := hmin' r0 hp0.1 _ htw
        rw [qe_smul] at this
        have hs : 0 < ∑ i, w i ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (w i)) (Ne.symm hw)
        calc m * ∑ i, w i ^ 2 ≤ t ^ 2 * qe x b ε w r0 * ∑ i, w i ^ 2 :=
              mul_le_mul_of_nonneg_right this hs.le
          _ = qe x b ε w r0 := by rw [mul_right_comm, ht2, one_mul]
  have hYv : Y *ᵥ v0 = 0 := by
    refine hY.dotProduct_mulVec_zero_iff.1 ?_
    rw [hYq, hv0, hm_def]; ring
  -- `(r ψ')'(r₀) < 0`
  have hkey := sum_sq_dist_mul_le_zero x hY hYv
  have hΛ : ∑ i, ∑ j, v0 i * v0 j * (cc x b i j ^ 2 * X x b i j r0) =
      b ^ 2 * ∑ i, ∑ j, v0 i * v0 j * (‖x i - x j‖ ^ 2 * Y i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [cc]
    · simp only [Y, of_apply, h, ite_false, add_zero, cc]; ring
  set D := r0 * ∑ i, ∑ j, v0 i * v0 j * (cc x b i j ^ 2 * X x b i j r0) -
    ε * (∑ i, v0 i ^ 2) / r0 ^ 2
  have hD : D < 0 := by
    have h1 : r0 * ∑ i, ∑ j, v0 i * v0 j * (cc x b i j ^ 2 * X x b i j r0) ≤ 0 := by
      rw [hΛ]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hkey)
    have h2 : 0 < ε * (∑ i, v0 i ^ 2) / r0 ^ 2 := by rw [hv0]; positivity
    linarith
  -- so `r ψ'` is negative just to the right of `r₀`
  have hHe := hasDerivAt_He hx hb ε v0 hpos
  have hev : ∀ᶠ y in 𝓝[>] r0, He x b ε v0 y < 0 := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 hHe).mono_left
      (nhdsWithin_mono r0 (show Ioi r0 ⊆ {r0}ᶜ from fun y hy =>
        Set.mem_compl_singleton_iff.2 (ne_of_gt hy)))
    filter_upwards [ht.eventually (Iio_mem_nhds hD), self_mem_nhdsWithin] with y hy hy'
    rw [slope_def_field, hHe0, sub_zero] at hy
    have hy0 : 0 < y - r0 := sub_pos.2 hy'
    by_contra hc
    push Not at hc
    exact absurd hy (not_lt.2 (div_nonneg hc hy0.le))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set r1 := min ((r0 + u) / 2) R
  have hu' : r0 < u := hu
  have hr1 : r0 < r1 := lt_min (by linarith) hr0.2
  have hr1u : r1 < u := (min_le_left _ _).trans_lt (by linarith)
  have hanti : StrictAntiOn (qe x b ε v0) (Icc r0 r1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r0 r1) (fun y hy => ?_) fun y hy => ?_
    · exact (hasDerivAt_qe hx hb ε v0 (hpos.trans_le hy.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hy
      rw [(hasDerivAt_qe hx hb ε v0 (hpos.trans hy.1)).deriv]
      exact div_neg_of_neg_of_pos (hsub ⟨hy.1, hy.2.trans hr1u⟩) (hpos.trans hy.1)
  have h1 := hanti ⟨le_rfl, hr1.le⟩ ⟨hr1.le, le_rfl⟩ hr1
  have h2 := hmin' r1 ⟨hp0.1.1.trans hr1.le, min_le_right _ _⟩ v0 hv0
  linarith

/-- `X(r) ≥ 0` for every `r ≥ 1`. -/
theorem q_nonneg (hx : Function.Injective x) (hb : 0 < b) {r : ℝ} (hr : 1 ≤ r) (v : ι → ℝ) :
    0 ≤ q x b v r := by
  obtain ⟨R, hR1, hR⟩ := exists_far hx hb
  rcases le_or_gt R r with hRr | hRr
  · exact hR r hRr v
  by_cases hv : ∑ i, v i ^ 2 = 0
  · rw [eq_zero_of_sumsq hv]; simp [q]
  obtain ⟨t, ht, htv, ht2⟩ := exists_unit hv
  have hu : 0 ≤ q x b (t • v) r := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := qe_nonneg hx hb hε hR1 (hR R le_rfl) ⟨hr, hRr.le⟩ htv
    simp only [qe, htv, mul_one] at this
    have h1 : 1 - 1 / r ≤ 1 := by
      have : 0 ≤ 1 / r := by positivity
      linarith
    nlinarith
  rw [q_smul] at hu
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 hu

end Config

end KRatio

open KRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Bessel ratio matrix `M_ij = K₀(a|x_i − x_j|)/K₀(b|x_i − x_j|)`, `M_ii = 1`. -/
def kRatioMatrix (x : ι → E) (a b : ℝ) : Matrix ι ι ℝ :=
  of fun i j => if i = j then 1 else besselK0 (a * ‖x i - x j‖) / besselK0 (b * ‖x i - x j‖)

lemma kRatioMatrix_diag (x : ι → E) (a b : ℝ) (i : ι) : kRatioMatrix x a b i i = 1 := by
  simp [kRatioMatrix]

/-- **Positive definiteness of the Bessel ratio** (risk R1, B12). For distinct points and
`0 < b ≤ a`, the matrix `K₀(a|x_i − x_j|)/K₀(b|x_i − x_j|)` (diagonal `1`) is positive
semidefinite. -/
theorem kRatioMatrix_posSemidef {x : ι → E} (hx : Function.Injective x) {a b : ℝ} (hb : 0 < b)
    (hba : b ≤ a) : (kRatioMatrix x a b).PosSemidef := by
  have hM : kRatioMatrix x a b = of fun i j => X x b i j (a / b) := by
    ext i j
    by_cases h : i = j
    · simp [kRatioMatrix, X, h]
    · simp only [kRatioMatrix, X, of_apply, h, ite_false, ent, cc]
      rw [← mul_assoc, div_mul_cancel₀ a hb.ne']
  have hr : 1 ≤ a / b := (one_le_div hb).2 hba
  rw [hM]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial, X_comm i j]
  · have := dotProduct_shift (x := x) (b := b) (a / b) 0 w
    simp only [ite_self, add_zero, zero_mul] at this
    rw [this]
    exact q_nonneg hx hb hr w

end LTFixedRank
