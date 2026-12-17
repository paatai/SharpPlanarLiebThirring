import LTSmallExp.Comparison.Reduction.BandData

/-!
# Off-site interactions: the free resolvent as a form, multiplication operators

For `k > 0` the free resolvent `G = (−Δ + k²)⁻¹` (`LTFixedRank.resolvent 0 k`) gives the pairing
`⟪u, G v⟫ = ⟨w_u, w_v⟩_k`, where `w_v ∈ H¹` is the weak solution of `(−Δ + k²) w = v`. Hence the
pairing is symmetric and nonnegative, satisfies Cauchy–Schwarz `⟪u, G v⟫² ≤ ⟪u, G u⟫ ⟪v, G v⟫`,
and `k² ⟪v, G v⟫ ≤ ‖v‖²`.

For bounded measurable `T`, `bddMulL2 T` is multiplication by `T`: its coefficient function, its
pairings, symmetry and norm, and `‖Σ_a T_a f_a‖² ≤ ε Σ_a ‖f_a‖²` when `Σ_a T_a² ≤ ε`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.Offsite

open LTFixedRank (L2 H1 toL2 innerU)

/-! ### The free resolvent as a form -/

/-- The free resolvent solves the weak resolvent problem. -/
theorem solvesWeak_free {k : ℝ} (hk : 0 < k) :
    LTFixedRank.SolvesWeak 0 k (LTFixedRank.resolvent 0 k) := fun g =>
  LTFixedRank.resolvent_spec (γ := 1) one_pos MemLp.zero measurable_zero (fun _ => le_rfl) hk
    (LTFixedRank.Repulsive.noEigenAt_zero hk) g

/-- The weak solution of `(−Δ + k²) w = v`: `w = G v` in `L²` and `⟨w, φ⟩_k = ⟪v, φ⟫`. -/
theorem exists_weak_free {k : ℝ} (hk : 0 < k) (v : L2) :
    ∃ w : H1, toL2 w = LTFixedRank.resolvent 0 k v ∧
      ∀ φ : H1, innerU k w φ = ⟪v, toL2 φ⟫_ℝ := by
  obtain ⟨w, hw, hwφ⟩ := solvesWeak_free hk v
  exact ⟨w, hw, fun φ => by simpa [LTFixedRank.Repulsive.formV_zero] using hwφ φ⟩

/-- `⟪u, G v⟫ = ⟨w_u, w_v⟩_k` for the weak solutions `w_u, w_v`. -/
theorem inner_resolvent_eq_innerU {k : ℝ} {u v : L2} {wu wv : H1}
    (hu : ∀ φ : H1, innerU k wu φ = ⟪u, toL2 φ⟫_ℝ)
    (hv : toL2 wv = LTFixedRank.resolvent 0 k v) :
    ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ = innerU k wu wv := by
  rw [← hv, hu]

/-- Symmetry of the free resolvent: `⟪u, G v⟫ = ⟪v, G u⟫`. -/
theorem inner_resolvent_comm {k : ℝ} (hk : 0 < k) (u v : L2) :
    ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ = ⟪v, LTFixedRank.resolvent 0 k u⟫_ℝ := by
  obtain ⟨wu, hwu, hu⟩ := exists_weak_free hk u
  obtain ⟨wv, hwv, hv⟩ := exists_weak_free hk v
  rw [inner_resolvent_eq_innerU hu hwv, inner_resolvent_eq_innerU hv hwu,
    LTFixedRank.innerU_comm]

/-- Positivity of the free resolvent: `0 ≤ ⟪v, G v⟫`. -/
theorem inner_resolvent_self_nonneg {k : ℝ} (hk : 0 < k) (v : L2) :
    0 ≤ ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  obtain ⟨w, hw, hv⟩ := exists_weak_free hk v
  rw [inner_resolvent_eq_innerU hv hw]
  exact innerU_self_nonneg k w

/-- Cauchy–Schwarz for the free resolvent: `⟪u, G v⟫² ≤ ⟪u, G u⟫ ⟪v, G v⟫`. -/
theorem sq_inner_resolvent_le {k : ℝ} (hk : 0 < k) (u v : L2) :
    ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ ^ 2 ≤
      ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ * ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  obtain ⟨wu, hwu, hu⟩ := exists_weak_free hk u
  obtain ⟨wv, hwv, hv⟩ := exists_weak_free hk v
  rw [inner_resolvent_eq_innerU hu hwv, inner_resolvent_eq_innerU hu hwu,
    inner_resolvent_eq_innerU hv hwv]
  exact sq_innerU_le k wu wv

/-- `k² ⟪v, G v⟫ ≤ ‖v‖²`. -/
theorem sq_mul_inner_resolvent_self_le {k : ℝ} (hk : 0 < k) (v : L2) :
    k ^ 2 * ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  obtain ⟨w, hw, hv⟩ := exists_weak_free hk v
  rw [inner_resolvent_eq_innerU hv hw]
  have h1 : innerU k w w ≤ ‖v‖ * ‖toL2 w‖ := by
    rw [hv w]; exact real_inner_le_norm _ _
  have h2 : k ^ 2 * ‖toL2 w‖ ^ 2 ≤ innerU k w w := by
    rw [LTFixedRank.innerU_self]; exact le_add_of_nonneg_left (sq_nonneg _)
  rcases (innerU_self_nonneg k w).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc k ^ 2 * innerU k w w * innerU k w w = k ^ 2 * innerU k w w ^ 2 := by ring
      _ ≤ k ^ 2 * (‖v‖ * ‖toL2 w‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * (k ^ 2 * ‖toL2 w‖ ^ 2) := by ring
      _ ≤ ‖v‖ ^ 2 * innerU k w w := by gcongr

/-- `⟪v, G v⟫ ≤ 4 ‖v‖²` for `k ≥ 1/2`. -/
theorem inner_resolvent_self_le {k : ℝ} (hk : 1 / 2 ≤ k) (v : L2) :
    ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ ≤ 4 * ‖v‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  have h := sq_mul_inner_resolvent_self_le hk0 v
  have h0 := inner_resolvent_self_nonneg hk0 v
  have hk2 : 1 / 4 ≤ k ^ 2 := by nlinarith
  nlinarith

/-- Cauchy–Schwarz with bounds: `|⟪u, G v⟫| ≤ a b` if `⟪u, G u⟫ ≤ a²` and `⟪v, G v⟫ ≤ b²`. -/
theorem abs_inner_resolvent_le {k : ℝ} (hk : 0 < k) {u v : L2} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hu : ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ ≤ a ^ 2)
    (hv : ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ ≤ b ^ 2) :
    |⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ| ≤ a * b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg ha hb)
  calc _ ≤ _ := sq_inner_resolvent_le hk u v
    _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hv (inner_resolvent_self_nonneg hk v) (sq_nonneg a)
    _ = (a * b) ^ 2 := by ring

/-- `⟪u + v, G (u + v)⟫ = ⟪u, G u⟫ + 2 ⟪u, G v⟫ + ⟪v, G v⟫`. -/
theorem inner_resolvent_add_self {k : ℝ} (hk : 0 < k) (u v : L2) :
    ⟪u + v, LTFixedRank.resolvent 0 k (u + v)⟫_ℝ = ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ +
      2 * ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ + ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_resolvent_comm hk v u]
  ring

/-- `⟪Σ_a u_a, G Σ_a u_a⟫ = Σ_a (⟪u_a, G u_a⟫ + Σ_{b ≠ a} ⟪u_a, G u_b⟫)`. -/
theorem inner_resolvent_sum_self {ι : Type*} [DecidableEq ι] (k : ℝ) (S : Finset ι)
    (u : ι → L2) :
    ⟪∑ a ∈ S, u a, LTFixedRank.resolvent 0 k (∑ a ∈ S, u a)⟫_ℝ =
      ∑ a ∈ S, (⟪u a, LTFixedRank.resolvent 0 k (u a)⟫_ℝ +
        ∑ b ∈ S.erase a, ⟪u a, LTFixedRank.resolvent 0 k (u b)⟫_ℝ) := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [_root_.inner_sum]
  exact (Finset.add_sum_erase S (fun b => ⟪u a, LTFixedRank.resolvent 0 k (u b)⟫_ℝ) ha).symm

/-! ### Multiplication operators -/

/-- `‖f‖² = ∫ f²` on `L²`. -/
theorem norm_sq_eq_integral_sq (f : L2) : ‖f‖ ^ 2 = ∫ y, f y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, LTFixedRank.Repulsive.inner_L2_eq]
  congr 1; funext y; ring

variable {T : Plane → ℝ}

/-- `bddMulL2 T f = T f` for bounded measurable `T`. -/
theorem coeFn_bddMulL2 (hTm : Measurable T) (hTb : ∃ b, ∀ y, |T y| ≤ b) (f : L2) :
    (bddMulL2 T f : Plane → ℝ) =ᵐ[volume] fun y => T y * f y := by
  rw [bddMulL2, dite_eq_left ⟨hTm, hTb⟩]
  exact LTFixedRank.coeFn_mulL2 _ _ f

/-- `⟪T f, g⟫ = ∫ T f g` for bounded measurable `T`. -/
theorem inner_bddMulL2 (hTm : Measurable T) (hTb : ∃ b, ∀ y, |T y| ≤ b) (f g : L2) :
    ⟪bddMulL2 T f, g⟫_ℝ = ∫ y, T y * f y * g y := by
  rw [bddMulL2, dite_eq_left ⟨hTm, hTb⟩]
  exact LTFixedRank.inner_mulL2 _ _ f g

/-- Multiplication by a bounded measurable real function is symmetric. -/
theorem inner_bddMulL2_comm (hTm : Measurable T) (hTb : ∃ b, ∀ y, |T y| ≤ b) (f g : L2) :
    ⟪bddMulL2 T f, g⟫_ℝ = ⟪f, bddMulL2 T g⟫_ℝ := by
  rw [real_inner_comm (bddMulL2 T g) f, inner_bddMulL2 hTm hTb, inner_bddMulL2 hTm hTb]
  congr 1; funext y; ring

/-- `‖T f‖² = ∫ T² f²` for bounded measurable `T`. -/
theorem norm_bddMulL2_sq (hTm : Measurable T) (hTb : ∃ b, ∀ y, |T y| ≤ b) (f : L2) :
    ‖bddMulL2 T f‖ ^ 2 = ∫ y, T y ^ 2 * f y ^ 2 := by
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bddMulL2 hTm hTb f] with y hy
  rw [hy]; ring

/-- `T f = T₁ f + T₂ f` if `T = T₁ + T₂`, all bounded and measurable. -/
theorem bddMulL2_eq_add {T₁ T₂ : Plane → ℝ} (hTm : Measurable T) (hTb : ∃ b, ∀ y, |T y| ≤ b)
    (h₁m : Measurable T₁) (h₁b : ∃ b, ∀ y, |T₁ y| ≤ b) (h₂m : Measurable T₂)
    (h₂b : ∃ b, ∀ y, |T₂ y| ≤ b) (h : ∀ y, T y = T₁ y + T₂ y) (f : L2) :
    bddMulL2 T f = bddMulL2 T₁ f + bddMulL2 T₂ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_bddMulL2 hTm hTb f, coeFn_bddMulL2 h₁m h₁b f, coeFn_bddMulL2 h₂m h₂b f,
    Lp.coeFn_add (bddMulL2 T₁ f) (bddMulL2 T₂ f)] with y h0 h1 h2 h3
  rw [h0, h3, Pi.add_apply, h1, h2, h y]; ring

/-- `‖Σ_a T_a f_a‖² ≤ ε Σ_a ‖f_a‖²` if `Σ_a T_a² ≤ ε` pointwise. -/
theorem norm_sum_bddMulL2_sq_le {ι : Type*} (S : Finset ι) {T : ι → Plane → ℝ} {ε : ℝ}
    (hTm : ∀ a, Measurable (T a)) (hTb : ∀ a, ∃ b, ∀ y, |T a y| ≤ b)
    (hε : ∀ y, ∑ a ∈ S, T a y ^ 2 ≤ ε) (f : ι → L2) :
    ‖∑ a ∈ S, bddMulL2 (T a) (f a)‖ ^ 2 ≤ ε * ∑ a ∈ S, ‖f a‖ ^ 2 := by
  have h1 : ∀ᵐ y, ∀ a ∈ S, (bddMulL2 (T a) (f a) : Plane → ℝ) y = T a y * f a y :=
    (Filter.eventually_all_finset S).2 fun a _ => coeFn_bddMulL2 (hTm a) (hTb a) (f a)
  have hint : Integrable fun y => ε * ∑ a ∈ S, f a y ^ 2 :=
    (integrable_finsetSum S fun a _ => (Lp.memLp (f a)).integrable_sq).const_mul ε
  calc ‖∑ a ∈ S, bddMulL2 (T a) (f a)‖ ^ 2 = ∫ y, (∑ a ∈ S, T a y * f a y) ^ 2 := by
        rw [norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [LTFixedRank.Stability.coeFn_finset_sum S
          (fun a => bddMulL2 (T a) (f a)), h1] with y hy hy1
        rw [hy, Finset.sum_apply, Finset.sum_congr rfl hy1]
    _ ≤ ∫ y, ε * ∑ a ∈ S, f a y ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hint
          (ae_of_all _ fun y => ?_)
        calc (∑ a ∈ S, T a y * f a y) ^ 2 ≤ (∑ a ∈ S, T a y ^ 2) * ∑ a ∈ S, f a y ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ ε * ∑ a ∈ S, f a y ^ 2 :=
              mul_le_mul_of_nonneg_right (hε y) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    _ = ε * ∑ a ∈ S, ‖f a‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum S fun a _ => (Lp.memLp (f a)).integrable_sq]
        simp_rw [norm_sq_eq_integral_sq]

end LTSmallExp.Comparison.BandGaps.Offsite
