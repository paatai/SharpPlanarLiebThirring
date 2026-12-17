import LTSmallExp.Foundations.Schatten
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalues, singular values and determinants

Tools for the size of the determinant ratio in `LTSmallExp.Local.Matrix.TraceLog` (paper,
lines 696–701). For a square complex matrix `X` with eigenvalues `μ` (the roots of the
characteristic polynomial, with multiplicity) and singular values `s_j`:
* `norm_det_eq_prod_singularValue`, `norm_det_smul_one_add_le`: `|det M| = Π_j s_j(M)`, and
  `|det(w + M)| ≤ Π_j (|w| + s_j(M))` since `s_j(w + M) ≤ |w| + s_j(M)` (Weyl);
* `log_norm_det_one_add_le_of_decay`: `log |det(1 + M)| ≤ 2e (1 + log a)²/b` if
  `s_j(M) ≤ a e^{−bj}`;
* `det_one_add_smul_eq_prod`: `det(1 + tX) = Π_μ (1 + tμ)`;
* `sum_posLog_roots_le` (Jensen's formula): `Σ_μ log⁺(R|μ|) ≤ Σ_j log(1 + R s_j)` for `R > 0`. The
  left side is the logarithmic Mahler measure of `Π_μ (z − Rμ) = R^N det(z/R − X)`, the circle
  average of `log |det(z − RX)|` over `|z| = 1`, and there `|det(z − RX)| ≤ Π_j (1 + R s_j)`;
* `sum_log_one_add_mul_exp_le`: `Σ_j log(1 + A e^{−bj}) ≤ 2e (1 + log A)²/b` for `A ≥ 1`,
  `0 < b ≤ 1`, from the pointwise bound `log(1 + A e^{−x}) ≤ e L e^{−x/L}`, `L = 1 + log A`;
* `sum_min_one_norm_roots_le`: if `s_j ≤ a e^{−bj}` then
  `Σ_μ min(1, |μ|) ≤ (96e³ + e)(1 + log a)²/b`, from
  `min(1, m) ≤ e² Σ_{k ≤ K} e^{−k} log⁺(e^k m) + e^{1−K}` and Jensen's formula with `R = e^k`;
* `abs_arg_one_add_le`: `|arg(1 + μ)| ≤ 2π min(1, |μ|)`.
-/

open Matrix Finset Polynomial

noncomputable section

namespace LTSmallExp.Local.TraceLog

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Singular values and determinants -/

theorem singularValue_neg (M : Matrix n n ℂ) (j : ℕ) :
    singularValue (-M) j = singularValue M j := by
  have h : ∀ v, ‖Matrix.toEuclideanLin (-M) v‖ = ‖Matrix.toEuclideanLin M v‖ := fun v => by
    rw [map_neg, LinearMap.neg_apply, norm_neg]
  exact le_antisymm (singularValue_le_of_norm_le _ _ (fun v => (h v).le) j)
    (singularValue_le_of_norm_le _ _ (fun v => (h v).ge) j)

/-- `s_j(w + M) ≤ |w| + s_j(M)`. -/
theorem singularValue_smul_one_add_le (w : ℂ) (M : Matrix n n ℂ) (j : ℕ) :
    singularValue (w • (1 : Matrix n n ℂ) + M) j ≤ ‖w‖ + singularValue M j := by
  have h0 : singularValue (w • (1 : Matrix n n ℂ)) 0 ≤ ‖w‖ := by
    refine singularValue_le _ ⊤ (by simp) (norm_nonneg w) fun v _ => ?_
    rw [map_smul, LinearMap.smul_apply, norm_smul]
    simp
  have h := singularValue_add_le (w • (1 : Matrix n n ℂ)) M 0 j
  rw [zero_add] at h
  linarith

/-- `|det M| = Π_j s_j(M)`: `|det M|² = det(MᴴM)` is the product of the eigenvalues `s_j²` of
`MᴴM`. -/
theorem norm_det_eq_prod_singularValue (M : Matrix n n ℂ) :
    ‖M.det‖ = ∏ j ∈ range (Fintype.card n), singularValue M j := by
  have hH := isHermitian_conjTranspose_mul_self M
  have h1 : (∏ j ∈ range (Fintype.card n), singularValue M j) ^ 2 =
      ∏ k : Fin (Fintype.card n), hH.eigenvalues₀ k := by
    rw [← Finset.prod_pow, Finset.prod_range (fun j => singularValue M j ^ 2)]
    exact Finset.prod_congr rfl fun k _ => singularValue_sq M k.2
  have h2 : ∏ k : Fin (Fintype.card n), hH.eigenvalues₀ k = ∏ i, hH.eigenvalues i := by
    refine Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_
    simp [IsHermitian.eigenvalues]
  have h3 : ((∏ i, hH.eigenvalues i : ℝ) : ℂ) = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
    have e := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul'] at e
    push_cast
    simpa using e.symm
  have h4 : (∏ j ∈ range (Fintype.card n), singularValue M j) ^ 2 = ‖M.det‖ ^ 2 := by
    rw [h1, h2]
    exact_mod_cast h3
  have hp : 0 ≤ ∏ j ∈ range (Fintype.card n), singularValue M j :=
    Finset.prod_nonneg fun j _ => singularValue_nonneg M j
  exact ((pow_left_inj₀ hp (norm_nonneg _) two_ne_zero).1 h4).symm

/-- `|det(w + M)| ≤ Π_j (|w| + s_j(M))`. -/
theorem norm_det_smul_one_add_le (w : ℂ) (M : Matrix n n ℂ) :
    ‖(w • (1 : Matrix n n ℂ) + M).det‖ ≤
      ∏ j ∈ range (Fintype.card n), (‖w‖ + singularValue M j) := by
  rw [norm_det_eq_prod_singularValue]
  exact Finset.prod_le_prod₀ (fun j _ => singularValue_nonneg _ j)
    fun j _ => singularValue_smul_one_add_le w M j

/-- `log |det(1 + M)| ≤ Σ_j log(1 + s_j(M))`. -/
theorem log_norm_det_one_add_le (M : Matrix n n ℂ) :
    Real.log ‖(1 + M).det‖ ≤ ∑ j ∈ range (Fintype.card n), Real.log (1 + singularValue M j) := by
  have h := norm_det_smul_one_add_le 1 M
  rw [one_smul, norm_one] at h
  have hs := singularValue_nonneg M
  rcases (norm_nonneg (1 + M).det).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Finset.sum_nonneg fun j _ => Real.log_nonneg (by linarith [hs j])
  · rw [← Real.log_prod fun j _ => (by linarith [hs j] : (1 + singularValue M j) ≠ 0)]
    exact Real.log_le_log h0 h

/-! ### Eigenvalues -/

theorem card_roots_charpoly (X : Matrix n n ℂ) :
    Multiset.card X.charpoly.roots = Fintype.card n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

/-- `det(w − X) = Π_μ (w − μ)` over the eigenvalues `μ` of `X`. -/
theorem det_smul_one_sub_eq_prod (X : Matrix n n ℂ) (w : ℂ) :
    (w • (1 : Matrix n n ℂ) - X).det = (X.charpoly.roots.map fun μ => w - μ).prod := by
  have h := Matrix.eval_charpoly X w
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h
  rw [← h]
  conv_lhs => rw [(IsAlgClosed.splits X.charpoly).eq_prod_roots]
  rw [X.charpoly_monic.leadingCoeff, map_one, one_mul, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun μ _ => ?_
  simp

/-- `det(1 + tX) = Π_μ (1 + tμ)` over the eigenvalues `μ` of `X`. -/
theorem det_one_add_smul_eq_prod (X : Matrix n n ℂ) (t : ℂ) :
    (1 + t • X).det = (X.charpoly.roots.map fun μ => 1 + t * μ).prod := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have e : (1 : Matrix n n ℂ) + t • X = (-t) • ((-t⁻¹) • (1 : Matrix n n ℂ) - X) := by
    rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ ht, one_smul, neg_smul, sub_neg_eq_add]
  rw [e, det_smul, det_smul_one_sub_eq_prod, ← card_roots_charpoly X,
    show (-t) ^ Multiset.card X.charpoly.roots = (X.charpoly.roots.map fun _ => -t).prod by
      rw [Multiset.map_const', Multiset.prod_replicate],
    ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun μ _ => ?_
  field_simp
  ring

/-- **Jensen's formula** for `z ↦ det(z − RX)`: `Σ_μ log⁺(R|μ|) ≤ Σ_j log(1 + R s_j(X))` over the
eigenvalues `μ` of `X`, for `R > 0`. -/
theorem sum_posLog_roots_le (X : Matrix n n ℂ) {R : ℝ} (hR : 0 < R) :
    (X.charpoly.roots.map fun μ => Real.posLog (R * ‖μ‖)).sum ≤
      ∑ j ∈ range (Fintype.card n), Real.log (1 + R * singularValue X j) := by
  set q : ℂ[X] := ((X.charpoly.roots.map fun μ => (R : ℂ) * μ).map
    fun r => Polynomial.X - Polynomial.C r).prod with hq
  have hmonic : q.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have hroots : q.roots = X.charpoly.roots.map fun μ => (R : ℂ) * μ :=
    roots_multiset_prod_X_sub_C _
  have hM := logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots q
  rw [hmonic.leadingCoeff, norm_one, Real.log_one, zero_add, hroots, Multiset.map_map] at hM
  have hlhs : (X.charpoly.roots.map fun μ => Real.posLog (R * ‖μ‖)).sum = q.logMahlerMeasure := by
    rw [hM]
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    simp [Complex.norm_real, abs_of_pos hR]
  rw [hlhs, logMahlerMeasure_def]
  refine Real.circleAverage_mono_on_of_le_circle
    ((circleIntegrable_def _ _ _).2 q.intervalIntegrable_mahlerMeasure) fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have heval : q.eval z = (R : ℂ) ^ Fintype.card n * ((z / R) • (1 : Matrix n n ℂ) + -X).det := by
    rw [hq, eval_multiset_prod, Multiset.map_map, Multiset.map_map, ← sub_eq_add_neg,
      det_smul_one_sub_eq_prod, ← card_roots_charpoly X,
      show (R : ℂ) ^ Multiset.card X.charpoly.roots = (X.charpoly.roots.map fun _ => (R : ℂ)).prod by
        rw [Multiset.map_const', Multiset.prod_replicate],
      ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    field_simp
  have hs : ∀ j, 0 ≤ singularValue X j := singularValue_nonneg X
  have hbound : ‖q.eval z‖ ≤ ∏ j ∈ range (Fintype.card n), (1 + R * singularValue X j) := by
    have h := norm_det_smul_one_add_le (z / R) (-X)
    simp only [singularValue_neg] at h
    rw [norm_div, hz1, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
    rw [heval, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc R ^ Fintype.card n * ‖((z / R) • (1 : Matrix n n ℂ) + -X).det‖
        ≤ R ^ Fintype.card n * ∏ j ∈ range (Fintype.card n), (1 / R + singularValue X j) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ∏ j ∈ range (Fintype.card n), (1 + R * singularValue X j) := by
          rw [show R ^ Fintype.card n = ∏ _j ∈ range (Fintype.card n), R by
            rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          field_simp
  rcases (norm_nonneg (q.eval z)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Finset.sum_nonneg fun j _ => Real.log_nonneg (by nlinarith [hs j])
  · rw [← Real.log_prod fun j _ => (by nlinarith [hs j] : (1 + R * singularValue X j) ≠ 0)]
    exact Real.log_le_log h0 hbound

/-! ### Summation against exponentially decaying singular values -/

/-- `log(1 + A e^{−x}) ≤ e L e^{−x/L}` with `L = 1 + log A`, for `A ≥ 1`, `x ≥ 0`. -/
theorem log_one_add_mul_exp_le {A x : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) :
    Real.log (1 + A * Real.exp (-x)) ≤
      Real.exp 1 * (1 + Real.log A) * Real.exp (-x / (1 + Real.log A)) := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set L := 1 + Real.log A with hL_def
  have hL : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hy : 0 < A * Real.exp (-x) := by positivity
  rcases le_or_gt x L with hxL | hxL
  · have h1 : Real.log (1 + A * Real.exp (-x)) ≤ L := by
      have hle : 1 + A * Real.exp (-x) ≤ Real.exp 1 * A := by
        have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      calc Real.log (1 + A * Real.exp (-x)) ≤ Real.log (Real.exp 1 * A) :=
            Real.log_le_log (by positivity) hle
        _ = L := by rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have h2 : L ≤ Real.exp 1 * L * Real.exp (-x / L) := by
      have h3 : Real.exp (-1) ≤ Real.exp (-x / L) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_le_neg_iff, div_le_one hLpos]
        exact hxL
      have h4 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.exp 1 * L)
      have h6 : Real.exp 1 * L * Real.exp (-1) = L := by rw [mul_right_comm, h4, one_mul]
      linarith
    linarith
  · have h1 : Real.log (1 + A * Real.exp (-x)) ≤ A * Real.exp (-x) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A * Real.exp (-x))
      linarith
    have h2 : A * Real.exp (-x) ≤ Real.exp (1 - x / L) := by
      rw [show A = Real.exp (Real.log A) from (Real.exp_log (by linarith)).symm, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : x / L ≤ x - L + 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [mul_le_mul_of_nonneg_left hxL.le (by linarith : (0 : ℝ) ≤ L - 1)]
      linarith
    have h3 : Real.exp (1 - x / L) ≤ Real.exp 1 * L * Real.exp (-x / L) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos 1).le hL)
        (Real.exp_pos _).le
    linarith

/-- `Σ_{j < N} log(1 + A e^{−bj}) ≤ 2e (1 + log A)²/b` for `A ≥ 1` and `0 < b ≤ 1`. -/
theorem sum_log_one_add_mul_exp_le {A b : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ j ∈ range N, Real.log (1 + A * Real.exp (-(b * j))) ≤
      2 * Real.exp 1 * (1 + Real.log A) ^ 2 / b := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set L := 1 + Real.log A with hL_def
  have hL : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  set r := Real.exp (-(b / L)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hs : 0 < b / L := div_pos hb hLpos
  have hs1 : b / L ≤ 1 := (div_le_one hLpos).2 (by linarith)
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ j : ℕ, Real.log (1 + A * Real.exp (-(b * j))) ≤ Real.exp 1 * L * r ^ j := by
    intro j
    have h := log_one_add_mul_exp_le hA (by positivity : 0 ≤ b * j)
    have e : Real.exp (-(b * j) / L) = r ^ j := by
      rw [hr, ← Real.exp_nat_mul]
      congr 1
      ring
    rwa [e] at h
  have hgeom : ∑ j ∈ range N, r ^ j ≤ 1 / (1 - r) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  have h1r : b / L / 2 ≤ 1 - r := by
    have h2 := Real.add_one_le_exp (b / L)
    have h3 : r * Real.exp (b / L) = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith [Real.exp_pos (b / L)]
  have hinv : 1 / (1 - r) ≤ 2 * L / b := by
    rw [div_le_div_iff₀ (by linarith) hb]
    have := mul_le_mul_of_nonneg_left h1r (by positivity : (0 : ℝ) ≤ 2 * L)
    have e : 2 * L * (b / L / 2) = b := by field_simp
    linarith
  calc ∑ j ∈ range N, Real.log (1 + A * Real.exp (-(b * j)))
      ≤ ∑ j ∈ range N, Real.exp 1 * L * r ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ = Real.exp 1 * L * ∑ j ∈ range N, r ^ j := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * L * (2 * L / b) :=
        mul_le_mul_of_nonneg_left (hgeom.trans hinv) (by positivity)
    _ = 2 * Real.exp 1 * L ^ 2 / b := by ring

/-- `log |det(1 + M)| ≤ 2e (1 + log a)²/b` if `s_j(M) ≤ a e^{−bj}` with `a ≥ 1`, `0 < b ≤ 1`. -/
theorem log_norm_det_one_add_le_of_decay (M : Matrix n n ℂ) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hb1 : b ≤ 1) (hs : ∀ j, singularValue M j ≤ a * Real.exp (-(b * j))) :
    Real.log ‖(1 + M).det‖ ≤ 2 * Real.exp 1 * (1 + Real.log a) ^ 2 / b := by
  refine (log_norm_det_one_add_le M).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (sum_log_one_add_mul_exp_le ha hb hb1 (Fintype.card n)))
  exact Real.log_le_log (by linarith [singularValue_nonneg M j]) (by linarith [hs j])

/-- `min(1, m) ≤ e² Σ_{k ≤ K} e^{−k} log⁺(e^k m) + e^{1−K}`. For `e^{1−K} ≤ m < 1` the
term `k = ⌈1 − log m⌉ ≤ K` has `log⁺(e^k m) ≥ 1` and `e^{−k} ≥ e^{−2} m`. -/
theorem min_one_le_sum_posLog (m : ℝ) (K : ℕ) :
    min 1 m ≤ Real.exp 2 * ∑ k ∈ range (K + 1), Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) +
      Real.exp (1 - K) := by
  have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) := fun k =>
    mul_nonneg (Real.exp_pos _).le Real.posLog_nonneg
  have hS : 0 ≤ ∑ k ∈ range (K + 1), Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) :=
    Finset.sum_nonneg fun k _ => hnn k
  have hsingle : ∀ k ∈ range (K + 1), Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) ≤
      ∑ k ∈ range (K + 1), Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) := fun k hk =>
    Finset.single_le_sum (f := fun k : ℕ => Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m))
      (fun k _ => hnn k) hk
  have hlog_le : ∀ x : ℝ, Real.log x ≤ Real.posLog x := fun x => by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have he0 := Real.exp_pos (1 - (K : ℝ))
  rcases lt_or_ge m (Real.exp (1 - K)) with hsmall | hlarge
  · have := min_le_right 1 m
    nlinarith [Real.exp_pos 2]
  have hmpos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hlarge
  have hlogm : 1 - (K : ℝ) ≤ Real.log m := (Real.le_log_iff_exp_le hmpos).2 hlarge
  rcases lt_or_ge m 1 with hm1 | hm1
  · have hlogneg : Real.log m < 0 := Real.log_neg hmpos hm1
    set k := ⌈1 - Real.log m⌉₊ with hk
    have hk1 : 1 - Real.log m ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < 1 - Real.log m + 1 := Nat.ceil_lt_add_one (by linarith)
    have hkK : k ≤ K := Nat.ceil_le.2 (by linarith)
    have hpos1 : 1 ≤ Real.posLog (Real.exp k * m) := by
      refine le_trans ?_ (hlog_le _)
      rw [Real.log_mul (Real.exp_pos _).ne' hmpos.ne', Real.log_exp]
      linarith
    have hexp : Real.exp (-2) * m ≤ Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_log hmpos, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hterm : Real.exp (-2) * m ≤ Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) := by
      nlinarith [Real.exp_pos (-(k : ℝ))]
    have h22 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left
      (hterm.trans (hsingle k (Finset.mem_range.2 (Nat.lt_succ_of_le hkK)))) (Real.exp_pos 2).le
    rw [← mul_assoc, h22, one_mul] at h
    rw [min_eq_right hm1.le]
    linarith
  · have hmin := min_le_left 1 m
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have : (1 : ℝ) ≤ Real.exp (1 - ((0 : ℕ) : ℝ)) := Real.one_le_exp (by norm_num)
      nlinarith [Real.exp_pos 2]
    · have hpos1 : 1 ≤ Real.posLog (Real.exp ((1 : ℕ) : ℝ) * m) := by
        refine le_trans ?_ (hlog_le _)
        rw [Real.log_mul (Real.exp_pos _).ne' hmpos.ne', Real.log_exp]
        have := Real.log_nonneg hm1
        push_cast
        linarith
      have h1 := hsingle 1 (Finset.mem_range.2 (by omega))
      have h2 : Real.exp (-((1 : ℕ) : ℝ)) ≤
          ∑ k ∈ range (K + 1), Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * m) := by
        refine le_trans ?_ h1
        nlinarith [Real.exp_pos (-((1 : ℕ) : ℝ))]
      have h11 : Real.exp 2 * Real.exp (-((1 : ℕ) : ℝ)) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le
      rw [h11] at h3
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith

theorem im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem sum_map_finset_sum {ι : Type*} (Λ : Multiset ℂ) (s : Finset ι) (g : ι → ℂ → ℝ) :
    (Λ.map fun μ => ∑ k ∈ s, g k μ).sum = ∑ k ∈ s, (Λ.map (g k)).sum := by
  induction Λ using Multiset.induction_on with
  | empty => simp
  | cons a Λ ih => simp [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]

/-- `Σ_{k < M} e^{−k} (1 + k)² ≤ 48`. -/
theorem sum_exp_neg_mul_sq_le (M : ℕ) :
    ∑ k ∈ range M, Real.exp (-(k : ℝ)) * (1 + k) ^ 2 ≤ 48 := by
  set r := Real.exp (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : r * Real.exp (1 / 2) = 1 := by rw [hr, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hterm : ∀ k : ℕ, Real.exp (-(k : ℝ)) * (1 + k) ^ 2 ≤ 16 * r ^ k := by
    intro k
    have h1 : 1 + (k : ℝ) ≤ 4 * Real.exp ((k : ℝ) / 4) := by
      have := Real.add_one_le_exp ((k : ℝ) / 4)
      linarith
    have h2 : (1 + (k : ℝ)) ^ 2 ≤ 16 * Real.exp ((k : ℝ) / 2) := by
      have h3 : (4 * Real.exp ((k : ℝ) / 4)) ^ 2 = 16 * Real.exp ((k : ℝ) / 2) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf
      rw [← h3]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h4 : Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) / 2) = r ^ k := by
      rw [← Real.exp_add, hr, ← Real.exp_nat_mul]
      congr 1
      ring
    calc Real.exp (-(k : ℝ)) * (1 + k) ^ 2 ≤ Real.exp (-(k : ℝ)) * (16 * Real.exp ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 16 * r ^ k := by rw [← h4]; ring
  have hgeom : ∑ k ∈ range M, r ^ k ≤ 1 / (1 - r) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) hr0 (by linarith)
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  have h3 : 1 / (1 - r) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ∑ k ∈ range M, Real.exp (-(k : ℝ)) * (1 + k) ^ 2 ≤ ∑ k ∈ range M, 16 * r ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 16 * ∑ k ∈ range M, r ^ k := by rw [Finset.mul_sum]
    _ ≤ 16 * 3 := by gcongr; exact hgeom.trans h3
    _ = 48 := by norm_num

/-- If `s_j(X) ≤ a e^{−bj}` with `a ≥ 1` and `0 < b ≤ 1`, then over the eigenvalues `μ` of `X`,
`Σ_μ min(1, |μ|) ≤ (96 e³ + e)(1 + log a)²/b`: by `min_one_le_sum_posLog` with `K = N`, Jensen's
formula with `R = e^k`, and `sum_log_one_add_mul_exp_le` with `A = e^k a`. -/
theorem sum_min_one_norm_roots_le (X : Matrix n n ℂ) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hb1 : b ≤ 1) (hs : ∀ j, singularValue X j ≤ a * Real.exp (-(b * j))) :
    (X.charpoly.roots.map fun μ => min 1 ‖μ‖).sum ≤
      (96 * Real.exp 3 + Real.exp 1) * (1 + Real.log a) ^ 2 / b := by
  have hlogA : 0 ≤ Real.log a := Real.log_nonneg ha
  set N := Fintype.card n with hN_def
  set L := 1 + Real.log a with hL_def
  have hL : 1 ≤ L := by linarith
  have hLb : 1 ≤ L ^ 2 / b := by
    rw [le_div_iff₀ hb]
    nlinarith
  have h1 := Multiset.sum_map_le_sum_map _ _ fun μ (_ : μ ∈ X.charpoly.roots) =>
    min_one_le_sum_posLog ‖μ‖ N
  have hswap : (X.charpoly.roots.map fun μ => Real.exp 2 * ∑ k ∈ range (N + 1),
        Real.exp (-(k : ℝ)) * Real.posLog (Real.exp k * ‖μ‖) + Real.exp (1 - N)).sum =
      Real.exp 2 * ∑ k ∈ range (N + 1), Real.exp (-(k : ℝ)) *
        (X.charpoly.roots.map fun μ => Real.posLog (Real.exp k * ‖μ‖)).sum +
        N * Real.exp (1 - N) := by
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
      Multiset.sum_replicate, card_roots_charpoly, ← hN_def, nsmul_eq_mul, sum_map_finset_sum]
    simp_rw [Multiset.sum_map_mul_left]
  have hk : ∀ k : ℕ, (X.charpoly.roots.map fun μ => Real.posLog (Real.exp k * ‖μ‖)).sum ≤
      2 * Real.exp 1 * ((1 + k) * L) ^ 2 / b := by
    intro k
    have hek : 1 ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
    refine (sum_posLog_roots_le X (Real.exp_pos k)).trans ?_
    calc ∑ j ∈ range N, Real.log (1 + Real.exp k * singularValue X j)
        ≤ ∑ j ∈ range N, Real.log (1 + (Real.exp k * a) * Real.exp (-(b * j))) := by
          refine Finset.sum_le_sum fun j _ => Real.log_le_log ?_ ?_
          · nlinarith [singularValue_nonneg X j, Real.exp_pos (k : ℝ)]
          · nlinarith [hs j, Real.exp_pos (k : ℝ)]
      _ ≤ 2 * Real.exp 1 * (1 + Real.log (Real.exp k * a)) ^ 2 / b :=
          sum_log_one_add_mul_exp_le (one_le_mul_of_one_le_of_one_le hek ha) hb hb1 N
      _ ≤ 2 * Real.exp 1 * ((1 + k) * L) ^ 2 / b := by
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hle : 1 + ((k : ℝ) + Real.log a) ≤ (1 + k) * L := by
            rw [hL_def]
            nlinarith [mul_nonneg hk0 hlogA]
          have h2 := pow_le_pow_left₀ (by linarith) hle 2
          calc 2 * Real.exp 1 * (1 + ((k : ℝ) + Real.log a)) ^ 2 / b
              = 2 * Real.exp 1 / b * (1 + ((k : ℝ) + Real.log a)) ^ 2 := by ring
            _ ≤ 2 * Real.exp 1 / b * ((1 + k) * L) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * Real.exp 1 * ((1 + k) * L) ^ 2 / b := by ring
  have hT : ∑ k ∈ range (N + 1), Real.exp (-(k : ℝ)) *
      (X.charpoly.roots.map fun μ => Real.posLog (Real.exp k * ‖μ‖)).sum ≤
        2 * Real.exp 1 * L ^ 2 / b * 48 := by
    calc _ ≤ ∑ k ∈ range (N + 1), Real.exp (-(k : ℝ)) * (2 * Real.exp 1 * ((1 + k) * L) ^ 2 / b) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (Real.exp_pos _).le
      _ = 2 * Real.exp 1 * L ^ 2 / b * ∑ k ∈ range (N + 1), Real.exp (-(k : ℝ)) * (1 + k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 2 * Real.exp 1 * L ^ 2 / b * 48 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_mul_sq_le _) (by positivity)
  have hNe : (N : ℝ) * Real.exp (1 - N) ≤ Real.exp 1 := by
    rw [sub_eq_add_neg, Real.exp_add]
    have h2 := Real.add_one_le_exp (N : ℝ)
    have h3 : Real.exp (N : ℝ) * Real.exp (-(N : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-(N : ℝ))
    have h5 : (N : ℝ) * Real.exp (-(N : ℝ)) ≤ 1 := by nlinarith
    nlinarith [Real.exp_pos 1]
  have he3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  calc (X.charpoly.roots.map fun μ => min 1 ‖μ‖).sum ≤ _ := h1
    _ = _ := hswap
    _ ≤ Real.exp 2 * (2 * Real.exp 1 * L ^ 2 / b * 48) + Real.exp 1 * (L ^ 2 / b) :=
        add_le_add (mul_le_mul_of_nonneg_left hT (Real.exp_pos 2).le)
          (hNe.trans (le_mul_of_one_le_right (Real.exp_pos 1).le hLb))
    _ = (96 * Real.exp 3 + Real.exp 1) * L ^ 2 / b := by rw [← he3]; ring

/-- `|arg(1 + μ)| ≤ 2π min(1, |μ|)`: for `|μ| ≤ 1/2`, `|log(1 + μ)| ≤ (3/2)|μ|`. -/
theorem abs_arg_one_add_le (μ : ℂ) : |Complex.arg (1 + μ)| ≤ 2 * Real.pi * min 1 ‖μ‖ := by
  rcases le_or_gt ‖μ‖ (1 / 2) with h | h
  · have h1 : |Complex.arg (1 + μ)| ≤ ‖Complex.log (1 + μ)‖ := by
      rw [← Complex.log_im]
      exact Complex.abs_im_le_norm _
    have h2 := Complex.norm_log_one_add_half_le_self h
    rw [min_eq_right (by linarith)]
    nlinarith [Real.two_le_pi, norm_nonneg μ]
  · have h1 := Complex.abs_arg_le_pi (1 + μ)
    have h3 : 1 / 2 ≤ min 1 ‖μ‖ := le_min (by norm_num) h.le
    nlinarith [Real.pi_pos]

end LTSmallExp.Local.TraceLog
