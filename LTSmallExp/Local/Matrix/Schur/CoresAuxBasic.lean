import LTSmallExp.Local.Matrix.Schur.Defs
import LTSmallExp.Local.Matrix.Sector
import LTSmallExp.Disks.AvgBounds
import LTSmallExp.Selection.Packing
import LTSmallExp.Selection.Asymp

/-!
# The cores at complex momentum: elementary tools (`local-matrix.md` §3, §6)

Inputs of `Schur/Cores.lean` which do not involve operators.

* `sum_sq_le_of_rows`: the Schur test `Σ_i (Σ_j e_ij u_j)² ≤ R² Σ_j u_j²` for weights `e ≥ 0`
  with row and column sums at most `R`; `norm_matrix_le_of_rows`: its form for the `ℓ²` operator
  norm of a complex matrix with `|M_ij| ≤ e_ij`.
* `sum_exp_neg_dist_le` (packing): for `ρ`-separated points, `Σ_j e^{-α|x_j - c|} ≤
  18 (1 + 1/(αρ))³`. The points with `nρ ≤ |x_j - c| < (n + 1)ρ` number at most
  `(2n + 3)² ≤ 18 (n+2 choose 2)` (`Selection.card_le_of_separated`), and
  `Σ_n (n+2 choose 2) q^n = (1 - q)⁻³` with `q = e^{-αρ}`, `1 - q ≥ αρ/(1 + αρ)`.
* `norm_besselK0C_sub_le_exp`: in the sector `|Im κ| ≤ Re κ`,
  `|K₀(κa) - K₀(κb)| ≤ 10 e^{-Re κ min(a,b)/2} |log(a/b)|`, since along `s ↦ κe^s`,
  `|w K₀'(w)| ≤ |w| K₁(Re w) ≤ 2 P(Re w) ≤ 10 e^{-Re w/2}` (`P(t) = t K₁(t)`);
  `norm_besselK0C_sub_le_of_ge`: for `a, b ≥ D/2` and `b ≤ 2a`,
  `|K₀(κa) - K₀(κb)| ≤ 40 e^{-Re κ D/4} |a - b| / D`.
* `exists_norm_besselK0C_sub_sub_log_le`: `|K₀(kr) - K₀(pr) - (log p - log k)| ≤ C r` for `k` in
  the sector with `|k| ≤ 2`, `0 < p ≤ 2` and `0 < r ≤ 1/2`, from the small-argument expansion
  `Sector.norm_besselK0C_add_log_le` and `t² (1 + |log t|) ≤ t` on `(0, 1]`.
* `exp_mem_sector`, `norm_exp_le_two`: for `|Im z| < 1/2`, `k = e^z` lies in the sector with
  `Re k ≥ (7/8) e^{Re z}`; for `Re z < 1/2`, `|k| ≤ 2`.
* `eventually_mul_exp_mul_coreRad_le`: `K e^{81T} d ≤ e^{-b/(2g)}` for small `g`.
-/

open MeasureTheory Metric Filter Topology Set Finset
open scoped Real

noncomputable section

namespace LTSmallExp.Local.Schur.CoresAux

open LTFixedRank (besselK0 besselK0C)

/-! ### The Schur test -/

theorem sum_sq_le_of_rows {ι : Type*} [Fintype ι] (e : ι → ι → ℝ) (u : ι → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (he : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j ≤ R)
    (hcol : ∀ j, ∑ i, e i j ≤ R) :
    ∑ i, (∑ j, e i j * u j) ^ 2 ≤ R ^ 2 * ∑ j, u j ^ 2 := by
  have h1 : ∀ i, (∑ j, e i j * u j) ^ 2 ≤ R * ∑ j, e i j * u j ^ 2 := by
    intro i
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => √(e i j)) (fun j => √(e i j) * u j)
    have e1 : ∑ j, √(e i j) * (√(e i j) * u j) = ∑ j, e i j * u j :=
      sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (he i j)]
    have e2 : ∑ j, √(e i j) ^ 2 = ∑ j, e i j :=
      sum_congr rfl fun j _ => Real.sq_sqrt (he i j)
    have e3 : ∑ j, (√(e i j) * u j) ^ 2 = ∑ j, e i j * u j ^ 2 :=
      sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (he i j)]
    rw [e1, e2, e3] at cs
    have h0 : 0 ≤ ∑ j, e i j * u j ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (he i j) (sq_nonneg _)
    exact cs.trans (mul_le_mul_of_nonneg_right (hrow i) h0)
  calc ∑ i, (∑ j, e i j * u j) ^ 2 ≤ ∑ i, R * ∑ j, e i j * u j ^ 2 :=
        sum_le_sum fun i _ => h1 i
    _ = R * ∑ j, (∑ i, e i j) * u j ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp_rw [sum_mul]
    _ ≤ R * ∑ j, R * u j ^ 2 := by
        gcongr with j
        exact hcol j
    _ = R ^ 2 * ∑ j, u j ^ 2 := by rw [← mul_sum]; ring

open scoped Matrix.Norms.L2Operator in
theorem norm_matrix_le_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (e : ι → ι → ℝ) {R : ℝ} (hR : 0 ≤ R) (he : ∀ i j, ‖M i j‖ ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j ≤ R) (hcol : ∀ j, ∑ i, e i j ≤ R) : ‖M‖ ≤ R := by
  have he0 : ∀ i j, 0 ≤ e i j := fun i j => (norm_nonneg _).trans (he i j)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i, ‖∑ j, M i j * v j‖ ^ 2 ≤ ∑ i, (∑ j, e i j * ‖v j‖) ^ 2 := by
        refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (he i j) (norm_nonneg _)
    _ ≤ R ^ 2 * ∑ j, ‖v j‖ ^ 2 := sum_sq_le_of_rows e _ hR he0 hrow hcol

/-! ### Packing -/

theorem sum_exp_neg_dist_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (c : Plane) {ρ α : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ dist (x i) (x j)) :
    ∑ j ∈ S, Real.exp (-(α * dist (x j) c)) ≤ 18 * (1 + 1 / (α * ρ)) ^ 3 := by
  classical
  have ht : 0 < α * ρ := mul_pos hα hρ
  set q := Real.exp (-(α * ρ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  set N : ι → ℕ := fun j => ⌊dist (x j) c / ρ⌋₊
  have hterm : ∀ j, Real.exp (-(α * dist (x j) c)) ≤ q ^ N j := by
    intro j
    rw [hq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h1 : (N j : ℝ) ≤ dist (x j) c / ρ := Nat.floor_le (div_nonneg dist_nonneg hρ.le)
    have h2 : (N j : ℝ) * ρ ≤ dist (x j) c := by rwa [le_div_iff₀ hρ] at h1
    nlinarith
  have hcard : ∀ n : ℕ, ((S.filter fun j => N j = n).card : ℝ) ≤
      18 * (((n + 2).choose 2 : ℕ) : ℝ) := by
    intro n
    have hR : ∀ j ∈ S.filter (fun j => N j = n), dist (x j) c ≤ (n + 1) * ρ := by
      intro j hj
      have hjn : N j = n := (Finset.mem_filter.1 hj).2
      have h1 := Nat.lt_floor_add_one (dist (x j) c / ρ)
      have h2 : dist (x j) c / ρ < n + 1 := by
        have : (⌊dist (x j) c / ρ⌋₊ : ℝ) = n := by exact_mod_cast hjn
        linarith
      rw [div_lt_iff₀ hρ] at h2
      linarith
    have h := Selection.card_le_of_separated _ x c hρ hR fun i hi j hj hij =>
      hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
    have e : 2 * ((n + 1) * ρ) / ρ + 1 = 2 * (n : ℝ) + 3 := by field_simp; ring
    rw [e] at h
    have hc : (((n + 2).choose 2 : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [hc]
    nlinarith
  have hsum : ∑ j ∈ S, Real.exp (-(α * dist (x j) c)) ≤
      ∑ n ∈ S.image N, 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n := by
    calc ∑ j ∈ S, Real.exp (-(α * dist (x j) c)) ≤ ∑ j ∈ S, q ^ N j :=
          sum_le_sum fun j _ => hterm j
      _ = ∑ n ∈ S.image N, ∑ j ∈ S with N j = n, q ^ N j :=
          (sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem N hj) _).symm
      _ = ∑ n ∈ S.image N, ((S.filter fun j => N j = n).card : ℝ) * q ^ n := by
          refine sum_congr rfl fun n _ => ?_
          rw [sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], sum_const,
            nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (hcard n) (pow_nonneg hq0.le n)
  have hsumm : Summable fun n : ℕ => 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n := by
    have := (summable_choose_mul_geometric_of_norm_lt_one 2 hqn).mul_left 18
    refine this.congr fun n => ?_
    ring
  have htsum : ∑' n : ℕ, 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n = 18 / (1 - q) ^ 3 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one 2 hqn
    rw [show (fun n : ℕ => 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n) =
        fun n : ℕ => 18 * ((((n + 2).choose 2 : ℕ) : ℝ) * q ^ n) by ext n; ring,
      tsum_mul_left, h]
    ring
  have h1q : 1 / (1 - q) ≤ 1 + 1 / (α * ρ) := by
    have hexp : 1 + α * ρ ≤ Real.exp (α * ρ) := by linarith [Real.add_one_le_exp (α * ρ)]
    have hq' : q * (1 + α * ρ) ≤ 1 := by
      calc q * (1 + α * ρ) ≤ q * Real.exp (α * ρ) := mul_le_mul_of_nonneg_left hexp hq0.le
        _ = 1 := by rw [hq, ← Real.exp_add]; simp
    rw [div_le_iff₀ (by linarith)]
    have e : (1 + 1 / (α * ρ)) * (1 - q) = 1 + (1 - q * (1 + α * ρ)) / (α * ρ) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (1 - q * (1 + α * ρ)) / (α * ρ) := div_nonneg (by linarith) ht.le
    linarith
  calc ∑ j ∈ S, Real.exp (-(α * dist (x j) c))
      ≤ ∑ n ∈ S.image N, 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n := hsum
    _ ≤ ∑' n : ℕ, 18 * (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n :=
        hsumm.sum_le_tsum _ fun n _ => by positivity
    _ = 18 * (1 / (1 - q)) ^ 3 := by rw [htsum]; field_simp
    _ ≤ 18 * (1 + 1 / (α * ρ)) ^ 3 := by
        gcongr

/-! ### `K₀` in the sector -/

open BesselSector in
theorem norm_besselK0C_sub_le_exp {κ : ℂ} (hκ : 0 < κ.re) (hκi : |κ.im| ≤ κ.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ‖besselK0C (κ * a) - besselK0C (κ * b)‖ ≤
      10 * Real.exp (-(κ.re * min a b / 2)) * |Real.log (a / b)| := by
  have hpos : ∀ s : ℝ, 0 < (κ * ((Real.exp s : ℝ) : ℂ)).re := fun s => by
    rw [Complex.re_mul_ofReal]; positivity
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => besselK0C (κ * ((Real.exp s : ℝ) : ℂ)))
      (deriv besselK0C (κ * ((Real.exp s : ℝ) : ℂ)) * (κ * ((Real.exp s : ℝ) : ℂ))) s := by
    intro s
    have hin : HasDerivAt (fun s : ℝ => κ * ((Real.exp s : ℝ) : ℂ))
        (κ * ((Real.exp s : ℝ) : ℂ)) s :=
      (Real.hasDerivAt_exp s).ofReal_comp.const_mul κ
    exact (hasDerivAt_besselK0C' (hpos s)).comp s hin
  set M := 10 * Real.exp (-(κ.re * min a b / 2)) with hM
  have hbound : ∀ s ∈ uIcc (Real.log b) (Real.log a),
      ‖deriv besselK0C (κ * ((Real.exp s : ℝ) : ℂ)) * (κ * ((Real.exp s : ℝ) : ℂ))‖ ≤ M := by
    intro s hs
    have hw := hpos s
    set w := κ * ((Real.exp s : ℝ) : ℂ) with hwdef
    have hwre : w.re = κ.re * Real.exp s := by rw [hwdef, Complex.re_mul_ofReal]
    have hwi : |w.im| ≤ w.re := by
      rw [hwdef, Complex.re_mul_ofReal, Complex.im_mul_ofReal, abs_mul,
        abs_of_pos (Real.exp_pos s)]
      exact mul_le_mul_of_nonneg_right hκi (Real.exp_pos s).le
    have h1 := norm_deriv_besselK0C_le hw
    have h2 : ‖w‖ ≤ 2 * w.re := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 * w.re := by rw [abs_of_pos hw]; linarith
    have hP : w.re * LTFixedRank.besselK1 w.re ≤ 5 * Real.exp (-w.re / 2) := by
      rw [← LTFixedRank.besselPInt_eq_mul_besselK1 hw]
      exact Disks.besselPInt_le_exp hw.le
    have hmin : min a b ≤ Real.exp s := by
      rcases Set.mem_uIcc.1 hs with h | h
      · exact (min_le_right a b).trans (by rw [← Real.exp_log hb]; exact Real.exp_le_exp.2 h.1)
      · exact (min_le_left a b).trans (by rw [← Real.exp_log ha]; exact Real.exp_le_exp.2 h.1)
    have hexp : Real.exp (-w.re / 2) ≤ Real.exp (-(κ.re * min a b / 2)) := by
      apply Real.exp_le_exp.2
      rw [hwre]
      have := mul_le_mul_of_nonneg_left hmin hκ.le
      linarith
    calc ‖deriv besselK0C w * w‖ = ‖deriv besselK0C w‖ * ‖w‖ := norm_mul _ _
      _ ≤ LTFixedRank.besselK1 w.re * (2 * w.re) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = 2 * (w.re * LTFixedRank.besselK1 w.re) := by ring
      _ ≤ 2 * (5 * Real.exp (-(κ.re * min a b / 2))) := by linarith
      _ = M := by rw [hM]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => besselK0C (κ * ((Real.exp s : ℝ) : ℂ)))
    (s := uIcc (Real.log b) (Real.log a))
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  simp only [Real.exp_log ha, Real.exp_log hb, Real.norm_eq_abs] at hmvt
  rwa [Real.log_div ha.ne' hb.ne']

theorem norm_besselK0C_sub_le_of_ge {κ : ℂ} (hκ : 0 < κ.re) (hκi : |κ.im| ≤ κ.re)
    {a b D : ℝ} (hD : 0 < D) (ha : D / 2 ≤ a) (hb : D / 2 ≤ b) (hba : b ≤ 2 * a) :
    ‖besselK0C (κ * a) - besselK0C (κ * b)‖ ≤
      40 * Real.exp (-(κ.re * D / 4)) * (|a - b| / D) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine (norm_besselK0C_sub_le_exp hκ hκi ha0 hb0).trans ?_
  have hexp : Real.exp (-(κ.re * min a b / 2)) ≤ Real.exp (-(κ.re * D / 4)) := by
    apply Real.exp_le_exp.2
    have h1 : D / 2 ≤ min a b := le_min ha hb
    have := mul_le_mul_of_nonneg_left h1 hκ.le
    linarith
  have hlog : |Real.log (a / b)| ≤ 4 * (|a - b| / D) := by
    have hq : 1 / 2 ≤ a / b := by rw [le_div_iff₀ hb0]; linarith
    refine (Point.abs_log_le_two_mul hq).trans ?_
    rw [show a / b - 1 = (a - b) / b by field_simp, abs_div, abs_of_pos hb0]
    have h1 : |a - b| / b ≤ |a - b| / (D / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hb
    have h2 : |a - b| / (D / 2) = 2 * (|a - b| / D) := by field_simp
    linarith
  calc 10 * Real.exp (-(κ.re * min a b / 2)) * |Real.log (a / b)| ≤
      10 * Real.exp (-(κ.re * D / 4)) * (4 * (|a - b| / D)) := by gcongr
    _ = 40 * Real.exp (-(κ.re * D / 4)) * (|a - b| / D) := by ring

theorem sq_mul_one_add_abs_log_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 * (1 + |Real.log t|) ≤ t := by
  have hlog : |Real.log t| ≤ 1 / t - 1 := by
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [Real.log_inv] at this
    rw [one_div]
    linarith
  calc t ^ 2 * (1 + |Real.log t|) ≤ t ^ 2 * (1 + (1 / t - 1)) := by gcongr
    _ = t := by field_simp; ring

/-- `|K₀(kr) - K₀(pr) - (log p - log k)| ≤ C r` in the sector, for `|k| ≤ 2`, `0 < p ≤ 2` and
`0 < r ≤ 1/2`. -/
theorem exists_norm_besselK0C_sub_sub_log_le : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℂ) (p r : ℝ),
    0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 2 → 0 < p → p ≤ 2 → 0 < r → r ≤ 1 / 2 →
      ‖besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k)‖ ≤
        C * r := by
  obtain ⟨C₀, hC₀, h₀⟩ := norm_besselK0C_add_log_le
  refine ⟨4 * C₀, by positivity, fun k p r hk hki hk2 hp hp2 hr hr2 => ?_⟩
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  set w₁ : ℂ := k * (r : ℂ) with hw₁
  have hw₂ : (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) := by push_cast; ring
  set w₂ : ℂ := ((p * r : ℝ) : ℂ)
  have hpr : 0 < p * r := mul_pos hp hr
  have hw₁re : 0 < w₁.re := by rw [hw₁, Complex.re_mul_ofReal]; positivity
  have hw₁im : |w₁.im| ≤ w₁.re := by
    rw [hw₁, Complex.re_mul_ofReal, Complex.im_mul_ofReal, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hki hr.le
  have hn₁ : ‖w₁‖ = ‖k‖ * r := by rw [hw₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hn₁' : ‖w₁‖ ≤ 2 * r := by rw [hn₁]; exact mul_le_mul_of_nonneg_right hk2 hr.le
  have hn₁1 : ‖w₁‖ ≤ 1 := by linarith
  have hn₁0 : 0 < ‖w₁‖ := by
    rw [hn₁]; exact mul_pos (norm_pos_iff.2 hk0) hr
  have hn₂ : ‖w₂‖ = p * r := by rw [Complex.norm_real, Real.norm_of_nonneg hpr.le]
  have hn₂' : ‖w₂‖ ≤ 2 * r := by rw [hn₂]; exact mul_le_mul_of_nonneg_right hp2 hr.le
  have hn₂1 : ‖w₂‖ ≤ 1 := by linarith
  have hw₂re : 0 < w₂.re := by simp only [w₂, Complex.ofReal_re]; exact hpr
  have hw₂im : |w₂.im| ≤ w₂.re := by simp only [w₂, Complex.ofReal_im, abs_zero]; exact hw₂re.le
  have E₁ := h₀ w₁ hw₁re hw₁im hn₁1
  have E₂ := h₀ w₂ hw₂re hw₂im hn₂1
  have hlog₁ : Complex.log (w₁ / 2) = (Real.log (r / 2) : ℂ) + Complex.log k := by
    rw [show w₁ / 2 = k * ((r / 2 : ℝ) : ℂ) by rw [hw₁]; push_cast; ring]
    exact Complex.log_mul_ofReal _ (by positivity) k hk0
  have hlog₂ : Complex.log (w₂ / 2) = (Real.log p : ℂ) + (Real.log (r / 2) : ℂ) := by
    rw [show w₂ / 2 = ((p * (r / 2) : ℝ) : ℂ) by simp only [w₂]; push_cast; ring,
      ← Complex.ofReal_log (by positivity), Real.log_mul hp.ne' (by positivity)]
    push_cast
    ring
  have hid : besselK0C (k * r) - besselK0C ((p : ℂ) * r) - ((Real.log p : ℂ) - Complex.log k) =
      (besselK0C w₁ + Complex.log (w₁ / 2) + Real.eulerMascheroniConstant) -
        (besselK0C w₂ + Complex.log (w₂ / 2) + Real.eulerMascheroniConstant) := by
    rw [hw₂, hlog₁, hlog₂]
    ring
  rw [hid]
  have hb₁ := sq_mul_one_add_abs_log_le hn₁0 hn₁1
  have hb₂ := sq_mul_one_add_abs_log_le (by rw [hn₂]; exact hpr) hn₂1
  calc _ ≤ ‖besselK0C w₁ + Complex.log (w₁ / 2) + Real.eulerMascheroniConstant‖ +
        ‖besselK0C w₂ + Complex.log (w₂ / 2) + Real.eulerMascheroniConstant‖ := norm_sub_le _ _
    _ ≤ C₀ * ‖w₁‖ ^ 2 * (1 + |Real.log ‖w₁‖|) + C₀ * ‖w₂‖ ^ 2 * (1 + |Real.log ‖w₂‖|) :=
        add_le_add E₁ E₂
    _ = C₀ * (‖w₁‖ ^ 2 * (1 + |Real.log ‖w₁‖|)) + C₀ * (‖w₂‖ ^ 2 * (1 + |Real.log ‖w₂‖|)) := by
        ring
    _ ≤ C₀ * (2 * r) + C₀ * (2 * r) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb₁.trans hn₁') hC₀.le)
          (mul_le_mul_of_nonneg_left (hb₂.trans hn₂') hC₀.le)
    _ = 4 * C₀ * r := by ring

/-! ### The sector for `k = e^z` -/

theorem exp_mem_sector {z : ℂ} (hz : |z.im| < 1 / 2) :
    |(Complex.exp z).im| ≤ (Complex.exp z).re ∧
      7 / 8 * Real.exp z.re ≤ (Complex.exp z).re := by
  rw [Complex.exp_re, Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc : 7 / 8 ≤ Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have h2 : z.im ^ 2 ≤ 1 / 4 := by
      have := sq_abs z.im
      nlinarith [abs_nonneg z.im]
    linarith
  have hs : |Real.sin z.im| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hz.le
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos z.re).le]

theorem norm_exp_le_two {z : ℂ} (hz : z.re < 1 / 2) : ‖Complex.exp z‖ ≤ 2 := by
  rw [Complex.norm_exp]
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  exact (Real.exp_le_exp.2 hz.le).trans h2

/-! ### Asymptotics in `g` -/

/-- `K e^{81T} d ≤ e^{-b/(2g)}` for small `g`. -/
theorem eventually_mul_exp_mul_coreRad_le {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∀ᶠ g in 𝓝[>] 0, K * Real.exp (81 * Scales.T g) * Disks.coreRad b g ≤
      Real.exp (-(b / 2 / g)) := by
  have hF : ∀ᶠ g in 𝓝[>] (0 : ℝ), 81 * Scales.T g ≤ b / 4 * g ^ (-(1 : ℝ)) := by
    filter_upwards [Selection.eventually_mul_rpow_neg_le (C := 324 / b)
      (show (80 / 1000 : ℝ) < 1 by norm_num)] with g hg
    have e : 81 * Scales.T g = b / 4 * (324 / b * g ^ (-(80 / 1000 : ℝ))) := by
      unfold Scales.T
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  filter_upwards [hF, Selection.eventually_exp_neg_le (a := 1) (c := b / 4) (C := K⁻¹) (N := 0)
    one_pos (by positivity) (inv_pos.2 hK), self_mem_nhdsWithin] with g hT hE (hg0 : 0 < g)
  rw [Real.rpow_neg_one] at hT hE
  rw [Real.rpow_zero, mul_one] at hE
  have hd : Disks.coreRad b g = Real.exp (-(b / 4 * g⁻¹)) * Real.exp (-(b / 4 * g⁻¹)) *
      Real.exp (-(b / 2 / g)) := by
    rw [Disks.coreRad, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hd]
  have h1 : K * Real.exp (-(b / 4 * g⁻¹)) ≤ 1 := by
    calc K * Real.exp (-(b / 4 * g⁻¹)) ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hE hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have h2 : Real.exp (81 * Scales.T g) * Real.exp (-(b / 4 * g⁻¹)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hY : 0 < Real.exp (-(b / 2 / g)) := Real.exp_pos _
  calc K * Real.exp (81 * Scales.T g) * (Real.exp (-(b / 4 * g⁻¹)) *
        Real.exp (-(b / 4 * g⁻¹)) * Real.exp (-(b / 2 / g))) =
      (K * Real.exp (-(b / 4 * g⁻¹))) * (Real.exp (81 * Scales.T g) *
        Real.exp (-(b / 4 * g⁻¹))) * Real.exp (-(b / 2 / g)) := by ring
    _ ≤ 1 * 1 * Real.exp (-(b / 2 / g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) zero_le_one) hY.le
    _ = Real.exp (-(b / 2 / g)) := by ring

end LTSmallExp.Local.Schur.CoresAux
