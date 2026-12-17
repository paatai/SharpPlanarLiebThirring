import LTSmallExp.Local.Separation.Defs
import LTSmallExp.Trace.Semicontinuity
import LTSmallExp.Trace.Gap
import LTSmallExp.Selection.Packing

/-!
# Elementary tools for Section 5

* `dkr`: integrability of bounded measurable integrands and linearity;
* measurability and bounds of the index counts `k ↦ n₊((M(k) - P)_I)`;
* `Σ_i e^{-λ|x_i - y|} ≤ 200 (1/(λρ) + 1)²` for `ρ`-separated points (dyadic shells and
  packing);
* the scale `T' = sepT g → ∞` as `g → 0⁺`.
-/

open MeasureTheory Metric Filter Topology Matrix Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0)

/-! ### Integrals against `d(k^ρ)` -/

theorem integrableOn_dkr {ρ a b M : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : Measurable f)
    (hM : ∀ k, |f k| ≤ M) : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b) := by
  have hc : ContinuousOn (fun k : ℝ => ρ * k ^ (ρ - 1)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun k hk =>
      Or.inl (ne_of_gt (lt_of_lt_of_le ha hk.1)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine Measure.integrableOn_of_bounded (M := M * C) measure_Ioc_lt_top.ne
    (hf.mul (measurable_const.mul (measurable_id.pow_const _))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  rw [norm_mul]
  have h1 : ‖f k‖ ≤ M := by rw [Real.norm_eq_abs]; exact hM k
  exact mul_le_mul h1 (hC k (Ioc_subset_Icc_self hk)) (norm_nonneg _)
    ((norm_nonneg _).trans h1)

theorem dkr_sub {ρ a b : ℝ} {f h : ℝ → ℝ}
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hh : IntegrableOn (fun k => h k * (ρ * k ^ (ρ - 1))) (Ioc a b)) :
    dkr ρ (fun k => f k - h k) a b = dkr ρ f a b - dkr ρ h a b := by
  unfold dkr
  rw [← integral_sub hf hh]
  congr 1
  ext k
  ring

theorem dkr_add {ρ a b : ℝ} {f h : ℝ → ℝ}
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hh : IntegrableOn (fun k => h k * (ρ * k ^ (ρ - 1))) (Ioc a b)) :
    dkr ρ (fun k => f k + h k) a b = dkr ρ f a b + dkr ρ h a b := by
  unfold dkr
  rw [← integral_add hf hh]
  congr 1
  ext k
  ring

theorem dkr_congr {ρ a b : ℝ} {f h : ℝ → ℝ} (hfh : ∀ k ∈ Ioc a b, f k = h k) :
    dkr ρ f a b = dkr ρ h a b := by
  unfold dkr
  refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
  simp only [hfh k hk]

/-! ### Index counts -/

section Counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem posIdx_nonneg (X : Matrix ι ι ℝ) : 0 ≤ posIdx X := Nat.cast_nonneg _

theorem posIdx_le_card {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    posIdx X ≤ Fintype.card ι := by
  unfold posIdx
  rw [Trace.posIndex_eq_card hX, ENat.toNat_natCast]
  exact_mod_cast Finset.card_le_univ _

omit [Fintype ι] in
theorem subIdx_le_card {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (I : Finset ι) :
    subIdx X I ≤ I.card := by
  unfold subIdx
  have h := posIdx_le_card (hX.submatrix (Subtype.val : I → ι))
  rwa [Fintype.card_coe] at h

omit [Fintype ι] in
theorem subIdx_nonneg (X : Matrix ι ι ℝ) (I : Finset ι) : 0 ≤ subIdx X I := posIdx_nonneg _

omit [Fintype ι] in
theorem markMat_isHermitian (s : ι → ℝ) (x : ι → Plane) (k : ℝ) :
    (markMat s x k).IsHermitian :=
  Trace.markMatrix_isHermitian s x _

omit [Fintype ι] in
theorem continuous_markMatrix_apply (s : ι → ℝ) (x : ι → Plane) (i j : ι) :
    Continuous fun z => Trace.markMatrix s x z i j :=
  Trace.continuous_yukawaMatrix_apply (ℓ := fun t i => s i - t)
    (fun _ => continuous_const.sub continuous_id) x i j

omit [Fintype ι] in
theorem measurable_subIdx_markMat (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ}
    (hP : P.IsSymm) (I : Finset ι) : Measurable fun k => subIdx (markMat s x k - P) I := by
  have hPh : P.IsHermitian := isHermitian_iff_isSymm.2 hP
  have hlsc : LowerSemicontinuous fun z => ((Trace.posIndex
      ((Trace.markMatrix s x z - P).submatrix (Subtype.val : I → ι) Subtype.val)).toNat : ℝ) :=
    Trace.lowerSemicontinuous_posIndex
      (fun i j => (continuous_markMatrix_apply s x i j).sub continuous_const)
      (fun z => ((Trace.markMatrix_isHermitian s x z).sub hPh).submatrix _)
  exact hlsc.measurable.comp Real.measurable_log

theorem measurable_posIdx_markMat (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ}
    (hP : P.IsSymm) : Measurable fun k => posIdx (markMat s x k - P) := by
  have hPh : P.IsHermitian := isHermitian_iff_isSymm.2 hP
  have hlsc : LowerSemicontinuous fun z =>
      ((Trace.posIndex (Trace.markMatrix s x z - P)).toNat : ℝ) :=
    Trace.lowerSemicontinuous_posIndex
      (fun i j => (continuous_markMatrix_apply s x i j).sub continuous_const)
      (fun z => (Trace.markMatrix_isHermitian s x z).sub hPh)
  exact hlsc.measurable.comp Real.measurable_log

theorem submatrix_sub_eq_of_support {X P : Matrix ι ι ℝ} {I : Finset ι}
    (hP : ∀ i j, P i j ≠ 0 → i ∈ I ∧ j ∈ I) :
    (X - P).submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) (Subtype.val : (Iᶜ : Finset ι) → ι) =
      X.submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) (Subtype.val : (Iᶜ : Finset ι) → ι) := by
  ext i j
  have hi : (i : ι) ∉ I := Finset.mem_compl.1 i.2
  have h0 : P i j = 0 := by
    by_contra h
    exact hi (hP i j h).1
  simp [h0]

theorem subIdx_sub_compl_eq {X P : Matrix ι ι ℝ} {I : Finset ι}
    (hP : ∀ i j, P i j ≠ 0 → i ∈ I ∧ j ∈ I) : subIdx (X - P) Iᶜ = subIdx X Iᶜ := by
  unfold subIdx
  rw [submatrix_sub_eq_of_support hP]

end Counts

/-! ### Exponential sums over separated points -/

theorem sum_exp_neg_dist_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (y : Plane) {ρ l : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ dist (x i) (x j)) :
    ∑ i ∈ S, Real.exp (-(l * dist (x i) y)) ≤ 200 * (1 / (l * ρ) + 1) ^ 2 := by
  classical
  set n : ι → ℕ := fun i => ⌊l * dist (x i) y⌋₊ with hn
  set N : ℕ := S.sup n + 1 with hN
  have hmaps : ∀ i ∈ S, n i ∈ Finset.range N := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi))
  set u : ℝ := 1 / (l * ρ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hfib : ∀ k ∈ Finset.range N, ∑ i ∈ S with n i = k, Real.exp (-(l * dist (x i) y)) ≤
      (2 * k + 3) ^ 2 * (u + 1) ^ 2 * Real.exp (-(k : ℝ)) := by
    intro k _
    have hle : ∀ i ∈ S.filter (fun i => n i = k),
        Real.exp (-(l * dist (x i) y)) ≤ Real.exp (-(k : ℝ)) := by
      intro i hi
      have hk : (k : ℝ) ≤ l * dist (x i) y := by
        rw [← (Finset.mem_filter.1 hi).2]
        exact Nat.floor_le (by positivity)
      exact Real.exp_le_exp.2 (by linarith)
    have hcard : ((S.filter fun i => n i = k).card : ℝ) ≤ (2 * k + 3) ^ 2 * (u + 1) ^ 2 := by
      have hR : ∀ i ∈ S.filter (fun i => n i = k), dist (x i) y ≤ (k + 1) / l := by
        intro i hi
        have h1 : l * dist (x i) y < k + 1 := by
          have := Nat.lt_floor_add_one (l * dist (x i) y)
          have hk' : ⌊l * dist (x i) y⌋₊ = k := (Finset.mem_filter.1 hi).2
          rw [hk'] at this
          exact_mod_cast this
        rw [le_div_iff₀ hl]
        linarith
      have h := Selection.card_le_of_separated _ x y hρ hR fun i hi j hj hij =>
        hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
      refine h.trans ?_
      have e : 2 * ((k + 1) / l) / ρ = 2 * (k + 1) * u := by
        rw [hu]; field_simp
      rw [e, ← mul_pow]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    calc ∑ i ∈ S with n i = k, Real.exp (-(l * dist (x i) y))
        ≤ ∑ i ∈ S with n i = k, Real.exp (-(k : ℝ)) := Finset.sum_le_sum hle
      _ = (S.filter fun i => n i = k).card * Real.exp (-(k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * k + 3) ^ 2 * (u + 1) ^ 2 * Real.exp (-(k : ℝ)) := by gcongr
  have hterm : ∀ k : ℕ, (2 * k + 3 : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤
      64 * Real.exp (-(1 / 2 : ℝ)) ^ k := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (k : ℝ) / 4 + 1 ≤ Real.exp ((k : ℝ) / 4) := Real.add_one_le_exp _
    have h2 : ((k : ℝ) + 4) ^ 2 ≤ 16 * Real.exp ((k : ℝ) / 2) := by
      have h3 : Real.exp ((k : ℝ) / 2) = Real.exp ((k : ℝ) / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [h3]
      nlinarith
    have h4 : (2 * k + 3 : ℝ) ^ 2 ≤ 4 * ((k : ℝ) + 4) ^ 2 := by nlinarith
    have h5 : Real.exp (-(1 / 2 : ℝ)) ^ k = Real.exp ((k : ℝ) / 2) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [h5]
    have := Real.exp_pos (-(k : ℝ))
    nlinarith
  have hq : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp _
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hgeom : ∑ k ∈ Finset.range N, Real.exp (-(1 / 2 : ℝ)) ^ k ≤ 3 := by
    have h := geom_sum_Ico_le_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le
      (lt_of_le_of_lt hq (by norm_num)) (m := 0) (n := N)
    rw [Finset.range_eq_Ico]
    refine h.trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  calc ∑ i ∈ S, Real.exp (-(l * dist (x i) y))
      = ∑ k ∈ Finset.range N, ∑ i ∈ S with n i = k, Real.exp (-(l * dist (x i) y)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range N, (2 * k + 3) ^ 2 * (u + 1) ^ 2 * Real.exp (-(k : ℝ)) :=
        Finset.sum_le_sum hfib
    _ = (u + 1) ^ 2 * ∑ k ∈ Finset.range N, (2 * k + 3) ^ 2 * Real.exp (-(k : ℝ)) := by
        rw [Finset.mul_sum]; congr 1; ext k; ring
    _ ≤ (u + 1) ^ 2 * ∑ k ∈ Finset.range N, 64 * Real.exp (-(1 / 2 : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (sq_nonneg _)
    _ = 64 * (u + 1) ^ 2 * ∑ k ∈ Finset.range N, Real.exp (-(1 / 2 : ℝ)) ^ k := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 64 * (u + 1) ^ 2 * 3 := by gcongr
    _ ≤ 200 * (u + 1) ^ 2 := by nlinarith [sq_nonneg (u + 1)]

/-- `K₀(z)² ≤ e^{-2z}` for `z ≥ 2`. -/
theorem besselK0_sq_le_exp {z : ℝ} (hz : 2 ≤ z) : besselK0 z ^ 2 ≤ Real.exp (-(2 * z)) := by
  have hz0 : 0 < z := by linarith
  have h := LTFixedRank.besselK0_le_exp_sqrt hz0
  have hs : Real.sqrt (Real.pi / (2 * z)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  have h1 : besselK0 z ≤ Real.exp (-z) :=
    h.trans (mul_le_of_le_one_right (Real.exp_pos _).le hs)
  have h0 := LTFixedRank.besselK0_nonneg z
  calc besselK0 z ^ 2 ≤ Real.exp (-z) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = Real.exp (-(2 * z)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The cross block between `J` and the rest at momentum `a/2` when `J` is at distance `≥ D`
from the other sites and `aD ≥ 4`. -/
theorem cross_sum_le {m : ℕ} (x : Fin m → Plane) {csep : ℝ} (hcsep : 0 < csep)
    (hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) (J : Finset (Fin m)) {D a : ℝ}
    (ha : 0 < a) (hD : ∀ i ∈ J, ∀ j ∉ J, D ≤ dist (x i) (x j)) (haD : 4 ≤ a * D) :
    ∑ i ∈ J, ∑ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤
      J.card * (200 * (2 / (a * csep) + 1) ^ 2 * Real.exp (-(a * D / 2))) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hterm : ∀ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤
      Real.exp (-(a * D / 2)) * Real.exp (-(a / 2 * dist (x j) (x i))) := by
    intro j hj
    have hd := hD i hi j (Finset.mem_compl.1 hj)
    have h2 : 2 ≤ a / 2 * dist (x i) (x j) := by nlinarith
    refine (besselK0_sq_le_exp h2).trans ?_
    rw [← Real.exp_add, dist_comm (x j) (x i)]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc ∑ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2
      ≤ ∑ j ∈ Jᶜ, Real.exp (-(a * D / 2)) * Real.exp (-(a / 2 * dist (x j) (x i))) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(a * D / 2)) * ∑ j ∈ Jᶜ, Real.exp (-(a / 2 * dist (x j) (x i))) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(a * D / 2)) * (200 * (1 / (a / 2 * csep) + 1) ^ 2) := by
        gcongr
        exact sum_exp_neg_dist_le _ x (x i) hcsep (by positivity)
          fun j _ k _ hjk => hsep j k hjk
    _ = 200 * (2 / (a * csep) + 1) ^ 2 * Real.exp (-(a * D / 2)) := by
        rw [show 1 / (a / 2 * csep) = 2 / (a * csep) by field_simp]
        ring

/-! ### The scale `T'` -/

theorem tendsto_sepT : Tendsto sepT (𝓝[>] 0) atTop := by
  have h := Scales.tendsto_rpow_neg_atTop (a := 80 / 1000) (by norm_num)
  exact (h.atTop_div_const (by norm_num : (0 : ℝ) < 1000)).congr' (Eventually.of_forall
    fun g => rfl)

theorem T_eq_sepT (g : ℝ) : Scales.T g = 1000 * sepT g := by
  unfold sepT; ring

theorem eventually_le_sepT (M : ℝ) : ∀ᶠ g in 𝓝[>] 0, M ≤ sepT g :=
  tendsto_sepT.eventually_ge_atTop M

theorem le_exp_self (t : ℝ) : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]

theorem pow_le_exp_mul {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : t ^ n ≤ Real.exp (n * t) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ ht (le_exp_self t) n

theorem eventually_mul_add_sq_le_pow (A K : ℝ) (hK : 0 < K) :
    ∀ᶠ t in atTop, A * t + t ^ 2 ≤ t ^ 40 / K := by
  filter_upwards [eventually_ge_atTop (max 1 (K * (|A| + 1)))] with t ht
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : K * (|A| + 1) ≤ t := le_trans (le_max_right _ _) ht
  have h3 : t ^ 3 ≤ t ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
  have h4 : A * t ≤ |A| * t ^ 2 := by
    have : A * t ≤ |A| * t := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
    have : |A| * t ≤ |A| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg A)
    linarith
  rw [le_div_iff₀ hK]
  have h5 : (A * t + t ^ 2) * K ≤ (K * (|A| + 1)) * t ^ 2 := by nlinarith
  have h6 : (K * (|A| + 1)) * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  nlinarith

/-- `K e^{At + t²} ≤ e^{t^{40}/B}` for large `t`. -/
theorem eventually_mul_exp_le_exp_pow (K A B : ℝ) (hK : 0 < K) (hB : 0 < B) :
    ∀ᶠ t in atTop, K * Real.exp (A * t + t ^ 2) ≤ Real.exp (t ^ 40 / B) := by
  filter_upwards [eventually_mul_add_sq_le_pow (A + 1) B hB,
    eventually_ge_atTop (Real.log K)] with t h1 h2
  rw [← Real.exp_log hK, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

theorem eventually_const_le_exp (K : ℝ) : ∀ᶠ t in atTop, K ≤ Real.exp t :=
  Real.tendsto_exp_atTop.eventually_ge_atTop K

end LTSmallExp.Local
