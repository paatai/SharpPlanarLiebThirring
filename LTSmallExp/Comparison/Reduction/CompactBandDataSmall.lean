import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.ExtPacking
import LTSmallExp.Comparison.TraceExp.ExpansionAux

/-!
# The band data of a compact configuration: tools for the smallness of `Q` and `J₀`

The matrices `Q(z)` and `J₀(z)` of a compact band are small in operator norm because their entries
decay exponentially in the distance between the active centers, which are separated by
`A/4 ≫ 1` in band units (lines 1712–1716). Two elementary tools turn entry bounds into norm bounds.

* **Packing sums.** Points with mutual distances at least `1` satisfy
  `Σ_i e^{−|y − p_i|/4} ≤ Σ_{m ≥ 0} (2m + 3)² e^{−m/4}` for every `y`: the shell
  `m ≤ |y − p_i| < m + 1` contains at most `(2m + 3)²` of them.
* **Schur test.** `‖A‖ ≤ c` when every row sum and every column sum of `|A_ij|` is at most `c`.

Together: if `|A_kl| ≤ B e^{−|p_k − p_l|/4}` for separated `p`, then `‖A‖ ≤ B Σ_m (2m+3)² e^{−m/4}`.

The scalar requirement `K_c(1 + log(1/d)) ≤ K` of `RealFormData.Small` holds for small `γ`, since
`K = γ^{-.039}` and `log(1/d) = .03 log(1/γ)`.
-/

open MeasureTheory Metric Filter Topology Set Matrix

noncomputable section

namespace LTSmallExp.Comparison

/-! ### Packing sums -/

theorem summable_packTerm :
    Summable fun m : ℕ => (2 * (m : ℝ) + 3) ^ 2 * Real.exp (-((m : ℝ) / 4)) := by
  set r := Real.exp (-(1 / 4 : ℝ))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  have e : ∀ m : ℕ, (2 * (m : ℝ) + 3) ^ 2 * Real.exp (-((m : ℝ) / 4)) =
      4 * ((m : ℝ) ^ 2 * r ^ m) + 12 * ((m : ℝ) ^ 1 * r ^ m) + 9 * ((m : ℝ) ^ 0 * r ^ m) := by
    intro m
    have : Real.exp (-((m : ℝ) / 4)) = r ^ m := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [this]
    ring
  simp_rw [e]
  exact (((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 4).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 12)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left 9)

/-- The packing constant `Σ_{m ≥ 0} (2m + 3)² e^{−m/4}`. -/
def packConst : ℝ := ∑' m : ℕ, (2 * (m : ℝ) + 3) ^ 2 * Real.exp (-((m : ℝ) / 4))

theorem packConst_nonneg : 0 ≤ packConst :=
  tsum_nonneg fun _ => by positivity

/-- **Packing sum.** For points with mutual distances at least `s ≥ 1`,
`Σ_i e^{−|y − p_i|/4} ≤ Σ_m (2m + 3)² e^{−m/4}`. -/
theorem sum_exp_neg_quarter_le {ι : Type*} (S : Finset ι) (p : ι → Plane) (y : Plane) {s : ℝ}
    (hs : 1 ≤ s) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ dist (p i) (p j)) :
    ∑ i ∈ S, Real.exp (-(dist y (p i) / 4)) ≤ packConst := by
  classical
  set m : ι → ℕ := fun i => ⌊dist y (p i)⌋₊ with hm
  rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := S.image m)
    (fun i hi => Finset.mem_image_of_mem m hi)]
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (Summable.sum_le_tsum _ (fun k _ => by positivity) summable_packTerm)
  set T := S.filter fun i => m i = k
  have hterm : ∀ i ∈ T, Real.exp (-(dist y (p i) / 4)) ≤ Real.exp (-((k : ℝ) / 4)) := by
    intro i hi
    have hk : m i = k := (Finset.mem_filter.1 hi).2
    have h1 : (k : ℝ) ≤ dist y (p i) := by
      rw [← hk]
      exact Nat.floor_le dist_nonneg
    exact Real.exp_le_exp.2 (by linarith)
  have hcard : (T.card : ℝ) ≤ (2 * (k : ℝ) + 3) ^ 2 := by
    have hT : ∀ i ∈ T, dist (p i) y ≤ (k : ℝ) + 1 := by
      intro i hi
      have hk : m i = k := (Finset.mem_filter.1 hi).2
      rw [dist_comm, ← hk]
      exact (Nat.lt_floor_add_one _).le
    have h := card_le_of_sep T p y (lt_of_lt_of_le one_pos hs) hT
      (fun i hi j hj hij => hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij)
    refine h.trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : 2 * ((k : ℝ) + 1) / s ≤ 2 * ((k : ℝ) + 1) := by
      rw [div_le_iff₀ (lt_of_lt_of_le one_pos hs)]
      nlinarith
    have h3 : 0 ≤ 1 + 2 * ((k : ℝ) + 1) / s := by
      have : 0 ≤ 2 * ((k : ℝ) + 1) / s := div_nonneg (by linarith) (by linarith)
      linarith
    calc (1 + 2 * ((k : ℝ) + 1) / s) ^ 2 ≤ (1 + 2 * ((k : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ h3 (by linarith) 2
      _ = (2 * (k : ℝ) + 3) ^ 2 := by ring
  calc ∑ i ∈ T, Real.exp (-(dist y (p i) / 4))
      ≤ ∑ _i ∈ T, Real.exp (-((k : ℝ) / 4)) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * Real.exp (-((k : ℝ) / 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (k : ℝ) + 3) ^ 2 * Real.exp (-((k : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-! ### The Schur test -/

/-- **Schur test.** If every row sum and every column sum of `|A_ij|` is at most `c`, then
`‖A‖ ≤ c`. -/
theorem specNorm_le_of_row_col {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ c) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ c) : specNorm A ≤ c := by
  refine specNorm_le_of_forall hc fun v => ?_
  have key : ∀ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
    intro i
    have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul]
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => ‖A i j‖ * ‖v j‖) (f := fun j => ‖A i j‖)
      (g := fun j => ‖A i j‖ * ‖v j‖ ^ 2) (fun j _ => norm_nonneg _)
      (fun j _ => by positivity) (fun j _ => le_of_eq (by ring))
    calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := h2
      _ ≤ c * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
  have hsq : vnorm (A *ᵥ v) ^ 2 ≤ (c * vnorm v) ^ 2 := by
    rw [vnorm_sq, mul_pow, vnorm_sq]
    calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ∑ i, c * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => key i
      _ = c * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ c * ∑ j, c * ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hc
      _ = c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg _) (mul_nonneg hc (vnorm_nonneg _))
    two_ne_zero).1 hsq

/-- **Entries decaying in the distance between separated points.** If `|A_kl| ≤ B e^{−|p_k−p_l|/4}`
for points with mutual distances at least `s ≥ 1`, then `‖A‖ ≤ B Σ_m (2m+3)² e^{−m/4}`. -/
theorem specNorm_le_of_sep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → Plane)
    {s B : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) (hsep : Pairwise fun k l => s ≤ dist (p k) (p l))
    (hA : ∀ k l, ‖A k l‖ ≤ B * Real.exp (-(dist (p k) (p l) / 4))) :
    specNorm A ≤ B * packConst := by
  have hsep' : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
      i ≠ j → s ≤ dist (p i) (p j) := fun i _ j _ hij => hsep hij
  refine specNorm_le_of_row_col (mul_nonneg hB packConst_nonneg) (fun k => ?_) (fun l => ?_)
  · calc ∑ l, ‖A k l‖ ≤ ∑ l, B * Real.exp (-(dist (p k) (p l) / 4)) :=
          Finset.sum_le_sum fun l _ => hA k l
      _ = B * ∑ l, Real.exp (-(dist (p k) (p l) / 4)) := by rw [Finset.mul_sum]
      _ ≤ B * packConst :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_quarter_le _ p (p k) hs hsep') hB
  · calc ∑ k, ‖A k l‖ ≤ ∑ k, B * Real.exp (-(dist (p l) (p k) / 4)) :=
          Finset.sum_le_sum fun k _ => by rw [dist_comm]; exact hA k l
      _ = B * ∑ k, Real.exp (-(dist (p l) (p k) / 4)) := by rw [Finset.mul_sum]
      _ ≤ B * packConst :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_quarter_le _ p (p l) hs hsep') hB

/-! ### The scale requirement of `RealFormData.Small` -/

/-- `K_c(1 + log(1/d₀')) ≤ K` for small `γ`: `K = γ^{-.039}` while `log(1/d₀') = .03 log(1/γ)`. -/
theorem eventually_mul_one_add_log_le_K (Kc : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, Kc * (1 + Real.log (1 / Scales.d₀' g)) ≤ Scales.K g := by
  have hr : (0 : ℝ) < 39 / 1000 := by norm_num
  have h1 : Tendsto (fun g : ℝ => g ^ (39 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_nhdsGT_zero hr
  have h2 : Tendsto (fun g : ℝ => Real.log g * g ^ (39 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero hr
  have e1 : ∀ᶠ g in 𝓝[>] 0, |Kc| * |g ^ (39 / 1000 : ℝ)| ≤ 1 / 2 := by
    have := (h1.abs.const_mul |Kc|)
    rw [abs_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have e2 : ∀ᶠ g in 𝓝[>] 0, |Kc| * (3 / 100) * |Real.log g * g ^ (39 / 1000 : ℝ)| ≤ 1 / 2 := by
    have := (h2.abs.const_mul (|Kc| * (3 / 100)))
    rw [abs_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with g e1 e2 hg
  have hg0 : 0 < g := hg
  have hpow : 0 < g ^ (39 / 1000 : ℝ) := Real.rpow_pos_of_pos hg0 _
  have hlog : Real.log (1 / Scales.d₀' g) = -(3 / 100) * Real.log g := by
    rw [Scales.d₀', one_div, Real.log_inv, Real.log_rpow hg0]
    ring
  have hK : Scales.K g * g ^ (39 / 1000 : ℝ) = 1 := by
    rw [Scales.K, ← Real.rpow_add hg0]
    norm_num
  rw [hlog]
  refine le_of_mul_le_mul_right ?_ hpow
  rw [hK]
  have e3 : Kc * (1 + -(3 / 100) * Real.log g) * g ^ (39 / 1000 : ℝ) =
      Kc * g ^ (39 / 1000 : ℝ) - Kc * (3 / 100) * (Real.log g * g ^ (39 / 1000 : ℝ)) := by ring
  rw [e3]
  have f1 : Kc * g ^ (39 / 1000 : ℝ) ≤ |Kc| * |g ^ (39 / 1000 : ℝ)| := by
    rw [← abs_mul]
    exact le_abs_self _
  have f2 : -(Kc * (3 / 100) * (Real.log g * g ^ (39 / 1000 : ℝ))) ≤
      |Kc| * (3 / 100) * |Real.log g * g ^ (39 / 1000 : ℝ)| := by
    have : |Kc| * (3 / 100) = |Kc * (3 / 100)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]
    rw [this, ← abs_mul]
    exact neg_le_abs _
  linarith

end LTSmallExp.Comparison
