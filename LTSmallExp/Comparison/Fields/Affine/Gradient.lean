import LTSmallExp.Comparison.Fields.Affine.Defs
import LTSmallExp.Comparison.Maximal

/-!
# Elementary lemmas for the gradient bound (A3)

* averages against probability densities supported in a set (`IsProbDensity`): a function of
  oscillation at most `D` on the set stays within `D` of its average, and `(∫ φ ρ)² ≤ ∫ φ² ρ`;
* an affine function `c + λ(y - x)` has modulus at least `R ‖λ‖ / 2` on a disk of radius `R/4`
  inside `B(x, R)` (`exists_ball_le_abs_affine`);
* the resulting lower bound for a function close to such an affine function in `L²(B(x, R))`
  (`sq_le_setIntegral_trunc`);
* the gradient of the mollification at `x` is bounded by the maximal function of `|∇f|` at any
  point of `B(x, R)` (`norm_fderiv_smoothOp_le`);
* disks of distinct groups containing a common point have geometrically decreasing radii
  (`sum_groupRad_inv_sq_le`).
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

open LTFixedRank

/-! ### Probability densities -/

/-- A probability density supported in `s`. -/
structure IsProbDensity (ρ : Plane → ℝ) (s : Set Plane) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ y, 0 ≤ ρ y
  integral_eq_one : ∫ y, ρ y = 1
  support_subset : support ρ ⊆ s

namespace IsProbDensity

variable {ρ : Plane → ℝ} {s : Set Plane}

theorem integrable (hρ : IsProbDensity ρ s) : Integrable ρ :=
  integrable_of_integral_eq_one hρ.integral_eq_one

theorem eq_zero_of_notMem (hρ : IsProbDensity ρ s) {y : Plane} (hy : y ∉ s) : ρ y = 0 :=
  notMem_support.1 fun h => hy (hρ.support_subset h)

/-- `φ ρ` is integrable if `φ` is a.e. strongly measurable and bounded on `s`. -/
theorem integrable_mul (hρ : IsProbDensity ρ s) {φ : Plane → ℝ}
    (hφ : AEStronglyMeasurable φ volume) {K : ℝ} (hK : ∀ y ∈ s, |φ y| ≤ K) :
    Integrable (fun y => φ y * ρ y) := by
  refine (hρ.integrable.const_mul K).mono' (hφ.mul hρ.measurable.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg y)]
  by_cases hy : y ∈ s
  · exact mul_le_mul_of_nonneg_right (hK y hy) (hρ.nonneg y)
  · rw [hρ.eq_zero_of_notMem hy]; simp

/-- A function of oscillation at most `D` on `s` stays within `D` of its `ρ`-average on `s`. -/
theorem abs_sub_integral_le (hρ : IsProbDensity ρ s) {φ : Plane → ℝ}
    (hφ : Integrable (fun y => φ y * ρ y)) {D : ℝ}
    (hD : ∀ y ∈ s, ∀ y' ∈ s, |φ y - φ y'| ≤ D) {y : Plane} (hy : y ∈ s) :
    |φ y - ∫ y', φ y' * ρ y'| ≤ D := by
  have h1 : φ y = ∫ y', φ y * ρ y' := by
    rw [integral_const_mul, hρ.integral_eq_one, mul_one]
  have hint : Integrable (fun y' => φ y * ρ y') := hρ.integrable.const_mul _
  rw [h1, ← integral_sub hint hφ]
  have h2 : ∫ y', D * ρ y' = D := by rw [integral_const_mul, hρ.integral_eq_one, mul_one]
  rw [← h2]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hρ.integrable.const_mul D)
    (Filter.Eventually.of_forall fun y' => ?_))
  show |φ y * ρ y' - φ y' * ρ y'| ≤ D * ρ y'
  rw [← sub_mul, abs_mul, abs_of_nonneg (hρ.nonneg y')]
  by_cases hy' : y' ∈ s
  · exact mul_le_mul_of_nonneg_right (hD y hy y' hy') (hρ.nonneg y')
  · rw [hρ.eq_zero_of_notMem hy']; simp

/-- `(∫ φ ρ)² ≤ ∫ φ² ρ` (the variance is nonnegative). -/
theorem sq_integral_le (hρ : IsProbDensity ρ s) {φ : Plane → ℝ}
    (h1 : Integrable (fun y => φ y * ρ y)) (h2 : Integrable (fun y => φ y ^ 2 * ρ y)) :
    (∫ y, φ y * ρ y) ^ 2 ≤ ∫ y, φ y ^ 2 * ρ y := by
  set c := ∫ y, φ y * ρ y
  have h0 : 0 ≤ ∫ y, (φ y - c) ^ 2 * ρ y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hρ.nonneg y)
  have hexp : (fun y => (φ y - c) ^ 2 * ρ y) =
      fun y => φ y ^ 2 * ρ y - (2 * c) * (φ y * ρ y) + c ^ 2 * ρ y := by
    funext y; ring
  have hA : Integrable (fun y => φ y ^ 2 * ρ y - (2 * c) * (φ y * ρ y)) :=
    h2.sub (h1.const_mul _)
  rw [hexp, integral_add hA (hρ.integrable.const_mul _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const_mul, hρ.integral_eq_one] at h0
  nlinarith

end IsProbDensity

/-! ### Affine functions on disks -/

/-- An affine function `c + λ(y - x)` has modulus at least `R ‖λ‖ / 2` on a disk of radius
`R/4` contained in `B(x, R)`: one of the disks `B(x ± (3R/4) e, R/4)`, `e` the unit vector with
`λ e = ‖λ‖`. -/
theorem exists_ball_le_abs_affine (l : Plane →L[ℝ] ℝ) (c : ℝ) (x : Plane) {R : ℝ}
    (hR : 0 < R) : ∃ z, ball z (R / 4) ⊆ ball x R ∧
      ∀ y ∈ ball z (R / 4), R * ‖l‖ / 2 ≤ |c + l (y - x)| := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact ⟨x, ball_subset_ball (by linarith), fun y _ => by simp⟩
  set v : Plane := (InnerProductSpace.toDual ℝ Plane).symm l
  have hv : ‖v‖ = ‖l‖ := by simp [v]
  have hlv : ∀ z, l z = inner ℝ v z := fun z => by
    simp [v, InnerProductSpace.toDual_symm_apply]
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl
  set e : Plane := ‖l‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, hv, inv_mul_cancel₀ hlpos.ne']
  have hle : l e = ‖l‖ := by
    rw [hlv, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    field_simp
  -- the sign `σ = ±1` is chosen so that `σ c ≥ 0`
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ σ * c := by
    rcases le_total 0 c with hc | hc
    · exact ⟨1, by simp, by simpa using hc⟩
    · exact ⟨-1, by simp, by nlinarith⟩
  refine ⟨x + (σ * (3 * R / 4)) • e, ?_, ?_⟩
  · intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y x ≤ dist y (x + (σ * (3 * R / 4)) • e) + dist (x + (σ * (3 * R / 4)) • e) x :=
          dist_triangle _ _ _
      _ < R / 4 + 3 * R / 4 := by
          refine add_lt_add_of_lt_of_le hy (le_of_eq ?_)
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
            abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
      _ = R := by ring
  · intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h1 : y - x = (σ * (3 * R / 4)) • e + (y - (x + (σ * (3 * R / 4)) • e)) := by abel
    have h2 : |l (y - (x + (σ * (3 * R / 4)) • e))| ≤ ‖l‖ * (R / 4) :=
      (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))
    have h3 : σ * (c + l (y - x)) = σ * c + σ ^ 2 * (3 * R / 4) * ‖l‖ +
        σ * l (y - (x + (σ * (3 * R / 4)) • e)) := by
      rw [h1, map_add, map_smul, hle, smul_eq_mul]; ring
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have h4 : |σ * l (y - (x + (σ * (3 * R / 4)) • e))| ≤ ‖l‖ * (R / 4) := by
      rw [abs_mul, hσ, one_mul]; exact h2
    have h5 : R * ‖l‖ / 2 ≤ σ * (c + l (y - x)) := by
      rw [h3, hσ2]
      nlinarith [neg_abs_le (σ * l (y - (x + (σ * (3 * R / 4)) • e)))]
    calc R * ‖l‖ / 2 ≤ σ * (c + l (y - x)) := h5
      _ ≤ |σ * (c + l (y - x))| := le_abs_self _
      _ = |c + l (y - x)| := by rw [abs_mul, hσ, one_mul]


theorem volume_ball_toReal (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball x r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- Lower bound for a function `w` close in `L²(B)` to a function `ℓ` which is at most `3b` on
`B = B(x, R)` and at least `b/2` on a disk of radius `R/4` inside `B`:
`b² |B| ≤ 512 ∫_B w² 1_{|w| ≤ 4b}` once `∫_B (w - ℓ)² ≤ |B| b² / 2048`. The truncation keeps
`|w| ≤ 4b` where the bound is used. -/
theorem sq_mul_volume_le_setIntegral_trunc {w ℓ : Plane → ℝ} {x z : Plane} {R b : ℝ}
    (hR : 0 < R) (hw : Measurable w) (hz : ball z (R / 4) ⊆ ball x R)
    (hlow : ∀ y ∈ ball z (R / 4), b / 2 ≤ |ℓ y|) (hup : ∀ y ∈ ball x R, |ℓ y| ≤ 3 * b)
    (hint : IntegrableOn (fun y => (w y - ℓ y) ^ 2) (ball x R))
    (hclose : ∫ y in ball x R, (w y - ℓ y) ^ 2 ≤ (volume (ball x R)).toReal * b ^ 2 / 2048) :
    b ^ 2 * (volume (ball x R)).toReal ≤
      512 * ∫ y in ball x R, (if |w y| ≤ 4 * b then w y ^ 2 else 0) := by
  have hb : 0 ≤ b := by
    have := hup x (mem_ball_self hR); linarith [abs_nonneg (ℓ x)]
  set ψ : Plane → ℝ := fun y => if |w y| ≤ 4 * b then w y ^ 2 else 0
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by
    simp only [ψ]; split_ifs <;> positivity
  have hψm : Measurable ψ :=
    Measurable.ite (measurableSet_le hw.abs measurable_const) (hw.pow_const 2) measurable_const
  have hψb : ∀ y, ψ y ≤ 16 * b ^ 2 := fun y => by
    simp only [ψ]; split_ifs with h
    · have := abs_le.1 h; nlinarith
    · positivity
  have hψint : IntegrableOn ψ (ball x R) := by
    refine Measure.integrableOn_of_bounded (M := 16 * b ^ 2) (volume_ball_plane_ne_top x R)
      hψm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hψ0 y)]; exact hψb y
  have hpt : ∀ y ∈ ball z (R / 4), b ^ 2 / 16 - (w y - ℓ y) ^ 2 ≤ ψ y := by
    intro y hy
    have hl1 := hlow y hy
    have hl2 := hup y (hz hy)
    have hD : |w y| - |ℓ y| ≤ |w y - ℓ y| ∧ |ℓ y| - |w y| ≤ |w y - ℓ y| :=
      ⟨by simpa using abs_sub_abs_le_abs_sub (w y) (ℓ y),
        by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (ℓ y) (w y)⟩
    have hsq : (w y - ℓ y) ^ 2 = |w y - ℓ y| ^ 2 := (sq_abs _).symm
    simp only [ψ]
    split_ifs with h
    · rcases le_or_gt (b / 4) |w y| with h4 | h4
      · have : (b / 4) ^ 2 ≤ |w y| ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        rw [sq_abs] at this; nlinarith [sq_nonneg (w y - ℓ y)]
      · have : b / 4 ≤ |w y - ℓ y| := by linarith [hD.2]
        have : (b / 4) ^ 2 ≤ |w y - ℓ y| ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        nlinarith [sq_nonneg (w y)]
    · have : b / 4 ≤ |w y - ℓ y| := by linarith [hD.1]
      have : (b / 4) ^ 2 ≤ |w y - ℓ y| ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      nlinarith
  have hsmall : (volume (ball z (R / 4))).toReal = (volume (ball x R)).toReal / 16 := by
    rw [volume_ball_toReal z (by positivity), volume_ball_toReal x hR.le]; ring
  have hint' : IntegrableOn (fun y => (w y - ℓ y) ^ 2) (ball z (R / 4)) := hint.mono_set hz
  have h1 : ∫ y in ball z (R / 4), (b ^ 2 / 16 - (w y - ℓ y) ^ 2) ≤ ∫ y in ball z (R / 4), ψ y :=
    setIntegral_mono_on ((integrableOn_const (volume_ball_plane_ne_top z _)).sub hint')
      (hψint.mono_set hz) measurableSet_ball hpt
  have h2 : ∫ y in ball z (R / 4), ψ y ≤ ∫ y in ball x R, ψ y :=
    setIntegral_mono_set hψint (Filter.Eventually.of_forall hψ0) (Filter.Eventually.of_forall hz)
  have h3 : ∫ y in ball z (R / 4), (w y - ℓ y) ^ 2 ≤ ∫ y in ball x R, (w y - ℓ y) ^ 2 :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hz)
  rw [integral_sub (integrableOn_const (volume_ball_plane_ne_top z _)) hint', setIntegral_const,
    smul_eq_mul, Measure.real, hsmall] at h1
  show b ^ 2 * _ ≤ 512 * ∫ y in ball x R, ψ y
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := volume (ball x R))) (sq_nonneg b)]

/-- Disks of distinct groups through a common point: with `R_*` the smallest radius,
`Σ_j R_j⁻² ≤ (4/3) R_*⁻²` (at most one disk per group, radii `e^{-(m+1)h}`, `h ≥ log 2`). -/
theorem sum_groupRad_inv_sq_le {ι : Type*} {h : ℝ} (hh : Real.log 2 ≤ h) {x : ι → Plane}
    {m : ι → ℤ} (hsep : GroupSeparated h x m) (J : Finset ι) {y : Plane}
    (hJ : ∀ j ∈ J, y ∈ ball (x j) (groupRad h (m j))) {j₀ : ι}
    (hmin : ∀ j ∈ J, groupRad h (m j₀) ≤ groupRad h (m j)) :
    ∑ j ∈ J, (groupRad h (m j) ^ 2)⁻¹ ≤ 4 / 3 * (groupRad h (m j₀) ^ 2)⁻¹ := by
  have hh0 : 0 < h := lt_of_lt_of_le (Real.log_pos one_lt_two) hh
  set r := Real.exp (-(2 * h)) with hr_def
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr : r ≤ 1 / 4 := by
    have h4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      rw [show -(2 * Real.log 2) = Real.log (1 / 4) by
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
      exact Real.exp_log (by norm_num)
    rw [← h4]; exact Real.exp_le_exp.2 (by linarith)
  have hle : ∀ j ∈ J, m j ≤ m j₀ := by
    intro j hj
    have h1 := hmin j hj
    simp only [groupRad, Real.exp_le_exp] at h1
    have h2 : ((m j : ℝ) + 1) * h ≤ ((m j₀ : ℝ) + 1) * h := by linarith
    have h3 : (m j : ℝ) + 1 ≤ m j₀ + 1 := le_of_mul_le_mul_right h2 hh0
    have h4 : (m j : ℝ) ≤ m j₀ := by linarith
    exact_mod_cast h4
  have hinj : Set.InjOn (fun j => (m j₀ - m j).toNat) J := by
    intro i hi j hj hij
    have hmij : m i = m j := by
      have h1 := hle i hi; have h2 := hle j hj
      simp only at hij
      omega
    by_contra hne
    exact Set.disjoint_left.1 (hsep i j hne hmij) (hJ i hi) (hJ j hj)
  have hterm : ∀ j ∈ J, (groupRad h (m j) ^ 2)⁻¹ =
      (groupRad h (m j₀) ^ 2)⁻¹ * r ^ (m j₀ - m j).toNat := by
    intro j hj
    have hk : ((m j₀ - m j).toNat : ℝ) = (m j₀ : ℝ) - m j := by
      have := hle j hj
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hr_def, ← Real.exp_nat_mul, hk]
    simp only [groupRad]
    rw [← Real.exp_nat_mul _ 2, ← Real.exp_nat_mul _ 2, ← Real.exp_neg, ← Real.exp_neg,
      ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_comm]
  gcongr
  rw [← Finset.sum_image (f := fun k => r ^ k) hinj]
  have hsum : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 (by linarith)
  calc ∑ k ∈ J.image (fun j => (m j₀ - m j).toNat), r ^ k ≤ ∑' k, r ^ k :=
        hsum.sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 (by linarith)
    _ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith


/-! ### The gradient of the mollification and the maximal function -/

/-- `|(k * H)(z)| ≤ K ∫_{B(z, ρ)} |H|` for a kernel `0 ≤ k ≤ K` supported in `B(0, ρ)`. -/
theorem abs_conv_le_mul_setIntegral {k H : Plane → ℝ} {ρ K : ℝ} (hk : support k ⊆ ball 0 ρ)
    (hk0 : ∀ y, 0 ≤ k y) (hkK : ∀ y, k y ≤ K) (hH : Integrable H) (z : Plane) :
    |conv k H z| ≤ K * ∫ u in ball z ρ, |H u| := by
  have hK : 0 ≤ K := (hk0 0).trans (hkK 0)
  have hind : Integrable (fun t => (ball z ρ).indicator (fun u => |H u|) (z - t)) :=
    (hH.abs.indicator measurableSet_ball).comp_sub_left z
  calc |conv k H z| = |∫ t, k t * H (z - t)| := rfl
    _ ≤ ∫ t, |k t * H (z - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * (ball z ρ).indicator (fun u => |H u|) (z - t) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _)
          (hind.const_mul K) (Filter.Eventually.of_forall fun t => ?_)
        show |k t * H (z - t)| ≤ K * (ball z ρ).indicator (fun u => |H u|) (z - t)
        rw [abs_mul, abs_of_nonneg (hk0 t)]
        by_cases ht : t ∈ support k
        · have h1 := hk ht
          rw [mem_ball_zero_iff] at h1
          have hmem : z - t ∈ ball z ρ := by rw [mem_ball, dist_eq_norm]; simpa using h1
          rw [indicator_of_mem hmem]
          exact mul_le_mul (hkK t) le_rfl (abs_nonneg _) hK
        · rw [notMem_support.1 ht, zero_mul]
          exact mul_nonneg hK (indicator_nonneg (fun _ _ => abs_nonneg _) _)
    _ = K * ∫ u, (ball z ρ).indicator (fun u => |H u|) u := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun u => (ball z ρ).indicator (fun u => |H u|) u) volume z]
    _ = K * ∫ u in ball z ρ, |H u| := by rw [integral_indicator measurableSet_ball]

theorem integrable_dil_bump {R : ℝ} (hR : 0 < R) : Integrable (dil R bump) :=
  integrable_dil hR integrable_bump

theorem integral_dil_bump {R : ℝ} (hR : 0 < R) : ∫ y, dil R bump y = 1 := by
  rw [integral_dil hR, integral_bump]

theorem support_dil_bump {R : ℝ} (hR : 0 < R) : support (dil R bump) ⊆ ball 0 (R / 32) := by
  have := support_dil hR support_bump
  rwa [mul_one_div] at this

theorem bumpMass_mul_inv_nonneg (R : ℝ) : 0 ≤ (bumpMass * R ^ 2)⁻¹ :=
  inv_nonneg.2 (mul_nonneg bumpMass_pos.le (sq_nonneg R))

theorem dil_bump_le {R : ℝ} (x : Plane) : dil R bump x ≤ (bumpMass * R ^ 2)⁻¹ := by
  simp only [dil, mul_inv, mul_comm (bumpMass⁻¹)]
  exact mul_le_mul_of_nonneg_left (bump_le _) (inv_nonneg.2 (sq_nonneg R))

/-- `|(φ_R * H)(x)| ≤ (∫b R²)⁻¹ ∫_{B(x, R/16)} |H|`. -/
theorem abs_smoothOp_le {H : Plane → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H) {R : ℝ}
    (hR : 0 < R) (x : Plane) :
    |smoothOp R H x| ≤ (bumpMass * R ^ 2)⁻¹ * ∫ u in ball x (R / 16), |H u| := by
  set k := dil R bump
  have hk0 : ∀ y, 0 ≤ k y := dil_nonneg bump_nonneg
  have hHi : Integrable H := hH.integrable_of_hasCompactSupport hHc
  have hG : Continuous (conv k H) := by
    rw [conv_eq_convolution]
    exact hHc.continuous_convolution_right _ (integrable_dil_bump hR).locallyIntegrable hH
  refine abs_conv_le (support_dil_bump hR) hk0 (integral_dil_bump hR) hG.aestronglyMeasurable
    (mul_nonneg (bumpMass_mul_inv_nonneg R) (setIntegral_nonneg measurableSet_ball
      fun _ _ => abs_nonneg _)) fun z hz => ?_
  refine (abs_conv_le_mul_setIntegral (support_dil_bump hR) hk0 dil_bump_le hHi z).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (bumpMass_mul_inv_nonneg R)
  refine setIntegral_mono_set hHi.abs.integrableOn (Filter.Eventually.of_forall fun _ =>
    abs_nonneg _) (Filter.Eventually.of_forall fun u hu => ?_)
  rw [mem_ball] at hu hz ⊢
  calc dist u x ≤ dist u z + dist z x := dist_triangle _ _ _
    _ < R / 32 + R / 32 := add_lt_add hu hz
    _ = R / 16 := by ring

theorem contDiff_conv_dil_bump {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ContDiff ℝ (⊤ : ℕ∞) (conv (dil R bump) f) :=
  contDiff_conv_right (integrable_dil_bump hR).locallyIntegrable hf.1 hf.2

theorem hasCompactSupport_conv_dil_bump {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) : HasCompactSupport (conv (dil R bump) f) :=
  hasCompactSupport_conv (hasCompactSupport_dil hR hasCompactSupport_bump) hf.2

/-- The mollification of a test function is a test function. -/
theorem smoothOp_mem {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    smoothOp R f ∈ testFunctions :=
  ⟨contDiff_conv_dil_bump hR ⟨contDiff_conv_dil_bump hR hf, hasCompactSupport_conv_dil_bump hR hf⟩,
    hasCompactSupport_conv_dil_bump hR
      ⟨contDiff_conv_dil_bump hR hf, hasCompactSupport_conv_dil_bump hR hf⟩⟩

/-- Derivatives commute with the mollification: `∂_v (φ_R * f) = φ_R * ∂_v f`. -/
theorem fderiv_smoothOp_apply {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    (x v : Plane) :
    fderiv ℝ (smoothOp R f) x v = smoothOp R (fun z => fderiv ℝ f z v) x := by
  have hk := (integrable_dil_bump hR).locallyIntegrable
  rw [smoothOp, fderiv_conv_right_apply hk ((contDiff_conv_dil_bump hR hf).of_le (by simp))
    (hasCompactSupport_conv_dil_bump hR hf)]
  unfold smoothOp
  congr 1
  funext z
  exact fderiv_conv_right_apply hk (hf.1.of_le (by simp)) hf.2 z v

theorem continuous_fderiv_apply {f : Plane → ℝ} (hf : f ∈ testFunctions) (v : Plane) :
    Continuous fun z => fderiv ℝ f z v :=
  (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply {f : Plane → ℝ} (hf : f ∈ testFunctions) (v : Plane) :
    HasCompactSupport fun z => fderiv ℝ f z v :=
  (hf.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Plane →L[ℝ] ℝ => L v) (by simp)

/-- `|∇(φ_R * f)(x)| ≤ (∫b R²)⁻¹ ∫_{B(x,R)} |∇f|`. -/
theorem norm_fderiv_smoothOp_le {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    (x : Plane) :
    ‖fderiv ℝ (smoothOp R f) x‖ ≤ (bumpMass * R ^ 2)⁻¹ * ∫ u in ball x R, ‖fderiv ℝ f u‖ := by
  have hint : Integrable fun u => ‖fderiv ℝ f u‖ :=
    ((hf.1.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (hf.2.fderiv (𝕜 := ℝ)).norm
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (bumpMass_mul_inv_nonneg R)
    (setIntegral_nonneg measurableSet_ball fun _ _ => norm_nonneg _)) fun v => ?_
  rw [fderiv_smoothOp_apply hR hf, Real.norm_eq_abs]
  refine (abs_smoothOp_le (continuous_fderiv_apply hf v) (hasCompactSupport_fderiv_apply hf v)
    hR x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bumpMass_mul_inv_nonneg R)
  rw [← integral_mul_const]
  calc ∫ u in ball x (R / 16), |fderiv ℝ f u v|
      ≤ ∫ u in ball x (R / 16), ‖fderiv ℝ f u‖ * ‖v‖ :=
        setIntegral_mono_on ((continuous_fderiv_apply hf v).abs.integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hf v).abs).integrableOn
          (hint.mul_const _).integrableOn measurableSet_ball fun u _ =>
            (fderiv ℝ f u).le_opNorm v
    _ ≤ ∫ u in ball x R, ‖fderiv ℝ f u‖ * ‖v‖ :=
        setIntegral_mono_set (hint.mul_const _).integrableOn
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))

/-- `|∇(φ_R * f)(x)| ≤ (4π/∫b) M G (y)` for `y ∈ B(x, R)` and `|∇f| ≤ |G|` on `B(x, R)`. -/
theorem ofReal_norm_fderiv_smoothOp_le_maxFun {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) {x y : Plane} (hy : y ∈ ball x R) {G : Plane → ℝ}
    (hGi : IntegrableOn G (ball x R)) (hG : ∀ z ∈ ball x R, ‖fderiv ℝ f z‖ ≤ |G z|) :
    ENNReal.ofReal ‖fderiv ℝ (smoothOp R f) x‖ ≤
      ENNReal.ofReal (4 * Real.pi / bumpMass) * maxFun G y := by
  have hint : Integrable fun u => ‖fderiv ℝ f u‖ :=
    ((hf.1.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (hf.2.fderiv (𝕜 := ℝ)).norm
  have h1 : ∫ u in ball x R, ‖fderiv ℝ f u‖ ≤ ∫ u in ball x R, ‖G u‖ :=
    setIntegral_mono_on hint.integrableOn hGi.norm measurableSet_ball fun z hz => by
      rw [Real.norm_eq_abs]; exact hG z hz
  have h2 : ENNReal.ofReal (∫ u in ball x R, ‖G u‖) ≤
      volume (ball x R) * (4 * maxFun G y) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hGi,
      ← measure_mul_setLAverage _ (volume_ball_plane_ne_top x R)]
    gcongr
    exact laverage_le_maxFun G hy
  calc ENNReal.ofReal ‖fderiv ℝ (smoothOp R f) x‖
      ≤ ENNReal.ofReal ((bumpMass * R ^ 2)⁻¹ * ∫ u in ball x R, ‖G u‖) :=
        ENNReal.ofReal_le_ofReal ((norm_fderiv_smoothOp_le hR hf x).trans
          (mul_le_mul_of_nonneg_left h1 (bumpMass_mul_inv_nonneg R)))
    _ = ENNReal.ofReal ((bumpMass * R ^ 2)⁻¹) * ENNReal.ofReal (∫ u in ball x R, ‖G u‖) :=
        ENNReal.ofReal_mul (bumpMass_mul_inv_nonneg R)
    _ ≤ ENNReal.ofReal ((bumpMass * R ^ 2)⁻¹) * (volume (ball x R) * (4 * maxFun G y)) := by
        gcongr
    _ = ENNReal.ofReal (4 * Real.pi / bumpMass) * maxFun G y := by
        have hb := bumpMass_pos
        rw [EuclideanSpace.volume_ball_fin_two, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (bumpMass_mul_inv_nonneg R),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp


/-! ### Hölder bounds for the remainder on a disk -/

theorem setAverage_ball_eq (F : Plane → ℝ) (x : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ⨍ y in ball x R, F y = (Real.pi * R ^ 2)⁻¹ * ∫ y in ball x R, F y := by
  rw [setAverage_eq, Measure.real, volume_ball_toReal x hR, smul_eq_mul]

theorem memLp_restrict_ball_of_continuous {F : Plane → ℝ} (hF : Continuous F) (x : Plane)
    (R : ℝ) (q : ℝ≥0∞) : MemLp F q (volume.restrict (ball x R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_plane_ne_top x R)
  obtain ⟨K, hK⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable K ?_
  rw [ae_restrict_iff' measurableSet_ball]
  exact Filter.Eventually.of_forall fun y hy => hK y (ball_subset_closedBall hy)

theorem sq_rpow_eq_abs_rpow (t Q : ℝ) : (t ^ 2) ^ Q = |t| ^ (2 * Q) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- Hölder against a core: `∫ r² ρ ≤ 4 C₁ (⨍_B |r|^{2Q})^{1/Q}` for a probability density `ρ`
supported in `B = B(x, R)` with `‖ρ‖_p ≤ C₁ R^{-2/Q}` (`Q = (1+g)/g`, `p = 1+g` conjugate). -/
theorem integral_sq_mul_le {g : ℝ} (hg : 0 < g) {ρ r : Plane → ℝ} {x : Plane} {R C₁ : ℝ}
    (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hρ : IsProbDensity ρ (ball x R))
    (hρp : eLpNorm ρ (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / Exps.Q g)))
    (hr : Continuous r) :
    ∫ y, r y ^ 2 * ρ y ≤ 4 * C₁ * (⨍ y in ball x R, |r y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ := by
  set Q := Exps.Q g with hQ
  set p := Exps.p g with hp
  have hQ1 : 1 < Q := Exps.one_lt_Q hg
  have hp1 : 1 < p := Exps.one_lt_p hg
  have hconj : Q.HolderConjugate p := (Exps.holderConjugate hg).symm
  have hp0 : 0 < p := by linarith
  have hQ0 : 0 < Q := by linarith
  have hρLp : MemLp ρ (ENNReal.ofReal p) volume := hρp.trans_lt ENNReal.ofReal_lt_top
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball x R)) hconj
    (Filter.Eventually.of_forall fun y => sq_nonneg (r y))
    (Filter.Eventually.of_forall hρ.nonneg)
    (memLp_restrict_ball_of_continuous (hr.pow 2) x R _) (hρLp.restrict _)
  have e1 : ∫ y, r y ^ 2 * ρ y = ∫ y in ball x R, r y ^ 2 * ρ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hρ.eq_zero_of_notMem hy, mul_zero]).symm
  have e3 : (∫ y in ball x R, ρ y ^ p) ^ (1 / p) ≤ C₁ * R ^ (-2 / Q) := by
    have eρ := hρLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hρ.nonneg _)] at eρ
    rw [eρ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hρp
    have hint : Integrable (fun y => ρ y ^ p) := by
      have := hρLp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hρ.nonneg _)] using this
    calc (∫ y in ball x R, ρ y ^ p) ^ (1 / p) ≤ (∫ y, ρ y ^ p) ^ p⁻¹ := by
          rw [one_div]
          exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun y _ =>
            Real.rpow_nonneg (hρ.nonneg y) _) (setIntegral_le_integral hint
              (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (hρ.nonneg y) _))
            (inv_nonneg.2 hp0.le)
      _ ≤ C₁ * R ^ (-2 / Q) := hρp
  have e2 : ∫ y in ball x R, (r y ^ 2) ^ Q = Real.pi * R ^ 2 *
      ⨍ y in ball x R, |r y| ^ (2 * Q) := by
    rw [setAverage_ball_eq _ x hR.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp_rw [sq_rpow_eq_abs_rpow]
  have hA0 : 0 ≤ ⨍ y in ball x R, |r y| ^ (2 * Q) :=
    average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have hpi : (Real.pi * R ^ 2) ^ Q⁻¹ * R ^ (-2 / Q) ≤ 4 := by
    rw [Real.mul_rpow Real.pi_pos.le (by positivity), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
      show ((2 : ℕ) : ℝ) * Q⁻¹ + -2 / Q = 0 by push_cast; ring, Real.rpow_zero, mul_one]
    calc Real.pi ^ Q⁻¹ ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
            (inv_le_one_of_one_le₀ hQ1.le)
      _ ≤ 4 := by rw [Real.rpow_one]; linarith [Real.pi_lt_four]
  have e3' : (∫ y in ball x R, ρ y ^ p) ^ p⁻¹ ≤ C₁ * R ^ (-2 / Q) := by
    rw [← one_div]; exact e3
  have hP0 : 0 ≤ (Real.pi * R ^ 2) ^ Q⁻¹ := Real.rpow_nonneg (by positivity) _
  have hA0' : 0 ≤ (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ := Real.rpow_nonneg hA0 _
  rw [e1]
  refine hH.trans ?_
  rw [e2, Real.mul_rpow (by positivity) hA0, one_div, one_div]
  calc (Real.pi * R ^ 2) ^ Q⁻¹ * (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ *
        (∫ y in ball x R, ρ y ^ p) ^ p⁻¹
      ≤ (Real.pi * R ^ 2) ^ Q⁻¹ * (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ *
        (C₁ * R ^ (-2 / Q)) := mul_le_mul_of_nonneg_left e3' (mul_nonneg hP0 hA0')
    _ = ((Real.pi * R ^ 2) ^ Q⁻¹ * R ^ (-2 / Q)) * C₁ *
        (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ := by ring
    _ ≤ 4 * C₁ * (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hC₁) hA0'

/-- `⨍_B r² ≤ (⨍_B |r|^{2Q})^{1/Q}` (Hölder on the disk). -/
theorem setAverage_sq_le {g : ℝ} (hg : 0 < g) {r : Plane → ℝ} (hr : Continuous r) (x : Plane)
    {R : ℝ} (hR : 0 < R) :
    ⨍ y in ball x R, r y ^ 2 ≤ (⨍ y in ball x R, |r y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ := by
  set Q := Exps.Q g with hQ
  set p := Exps.p g with hp
  have hQ1 : 1 < Q := Exps.one_lt_Q hg
  have hp1 : 1 < p := Exps.one_lt_p hg
  have hconj : Q.HolderConjugate p := (Exps.holderConjugate hg).symm
  have hp0 : 0 < p := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball x R)) hconj
    (Filter.Eventually.of_forall fun y => sq_nonneg (r y))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (memLp_restrict_ball_of_continuous (hr.pow 2) x R _)
    (memLp_restrict_ball_of_continuous continuous_const x R _)
  simp only [mul_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    volume_ball_toReal x hR.le] at hH
  set V := Real.pi * R ^ 2 with hV
  have hV0 : 0 < V := by positivity
  have hA0 : 0 ≤ ⨍ y in ball x R, |r y| ^ (2 * Q) :=
    average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have e2 : ∫ y in ball x R, (r y ^ 2) ^ Q = V * ⨍ y in ball x R, |r y| ^ (2 * Q) := by
    rw [setAverage_ball_eq _ x hR.le, ← hV, ← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul]
    simp_rw [sq_rpow_eq_abs_rpow]
  rw [e2, Real.mul_rpow hV0.le hA0] at hH
  rw [setAverage_ball_eq _ x hR.le, ← hV]
  have hsum : 1 / Q + 1 / p = 1 := by
    have := hconj.inv_add_inv_eq_one; simpa [one_div] using this
  calc V⁻¹ * ∫ y in ball x R, r y ^ 2
      ≤ V⁻¹ * (V ^ (1 / Q) * (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ (1 / Q) * V ^ (1 / p)) := by
        gcongr
    _ = (V⁻¹ * (V ^ (1 / Q) * V ^ (1 / p))) * (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ (1 / Q) := by
        ring
    _ = (⨍ y in ball x R, |r y| ^ (2 * Q)) ^ Q⁻¹ := by
        rw [← Real.rpow_add hV0, hsum, Real.rpow_one, inv_mul_cancel₀ hV0.ne', one_mul, one_div]


/-! ### Summation over uncontrolled sites by the maximal theorem -/

/-- The pointwise geometric summation of (A3) (paper lines 1334–1336). Let `b_j` satisfy
`b_j ≤ C_g R_j M G(y)` on `B_j` for `j ∈ S`. At a point `y`, among the disks `B_j ∋ y` with
`|w(y)| ≤ 4 b_j` the smallest radius `R_*` controls `|w(y)| ≤ 4 C_g R_* M G(y)`, while
`Σ_j R_j⁻² ≤ (4/3) R_*⁻²`; integrating and using the maximal theorem on `L²`,
`Σ_{j∈S} m_j ⨍_{B_j} w² 1_{|w| ≤ 4b_j} ≤ 1600 C_g² M ∫ G²`. -/
theorem sum_wt_trunc_le {ι : Type*} [Fintype ι] {h : ℝ} (hh : Real.log 2 ≤ h) {x : ι → Plane}
    {m : ι → ℤ} (hsep : GroupSeparated h x m) {w : Plane → ℝ} (hw : Measurable w) (b : ι → ℝ)
    (S : Finset ι) {G : Plane → ℝ} (hGm : Measurable G) (hG2 : Integrable fun y => G y ^ 2)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hb : ∀ j ∈ S, ∀ y ∈ ball (x j) (groupRad h (m j)),
      ENNReal.ofReal (b j) ≤ ENNReal.ofReal (Cg * groupRad h (m j)) * maxFun G y)
    {wt : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hwt0 : ∀ j, 0 ≤ wt j) (hwtM : ∀ j, wt j ≤ M) :
    ∑ j ∈ S, wt j * ⨍ y in ball (x j) (groupRad h (m j)),
        (if |w y| ≤ 4 * b j then w y ^ 2 else 0) ≤ 1600 * Cg ^ 2 * M * ∫ y, G y ^ 2 := by
  classical
  set R : ι → ℝ := fun j => groupRad h (m j) with hR
  have hRpos : ∀ j, 0 < R j := fun j => groupRad_pos h (m j)
  set ψ : ι → Plane → ℝ := fun j y => if |w y| ≤ 4 * b j then w y ^ 2 else 0 with hψ
  have hψ0 : ∀ j y, 0 ≤ ψ j y := fun j y => by
    simp only [hψ]; split_ifs <;> positivity
  have hψm : ∀ j, Measurable (ψ j) := fun j =>
    Measurable.ite (measurableSet_le hw.abs measurable_const) (hw.pow_const 2) measurable_const
  have hψb : ∀ j y, ψ j y ≤ 16 * b j ^ 2 := fun j y => by
    simp only [hψ]; split_ifs with h'
    · have := abs_le.1 h'; nlinarith
    · positivity
  set gj : ι → Plane → ℝ := fun j => (ball (x j) (R j)).indicator
    (fun y => wt j * (Real.pi * R j ^ 2)⁻¹ * ψ j y) with hgj
  have hgnn : ∀ j y, 0 ≤ gj j y := fun j y =>
    indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (hwt0 j)
      (inv_nonneg.2 (by positivity))) (hψ0 j y)) y
  have hgint : ∀ j, Integrable (gj j) := by
    intro j
    refine (Measure.integrableOn_of_bounded (M := wt j * (Real.pi * R j ^ 2)⁻¹ * (16 * b j ^ 2))
      (volume_ball_plane_ne_top (x j) (R j))
      ((measurable_const.mul (hψm j)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)).integrable_indicator measurableSet_ball
    show ‖wt j * (Real.pi * R j ^ 2)⁻¹ * ψ j y‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hwt0 j) (inv_nonneg.2 (by positivity)))
      (hψ0 j y))]
    exact mul_le_mul_of_nonneg_left (hψb j y)
      (mul_nonneg (hwt0 j) (inv_nonneg.2 (by positivity)))
  have hLHS : ∑ j ∈ S, wt j * ⨍ y in ball (x j) (R j), ψ j y = ∫ y, ∑ j ∈ S, gj j y := by
    rw [integral_finsetSum _ fun j _ => hgint j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgj, integral_indicator measurableSet_ball, setAverage_ball_eq _ _ (hRpos j).le,
      integral_const_mul]
    ring
  set c : ℝ := 64 / (3 * Real.pi) * M * Cg ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- the pointwise bound
  have hpt : ∀ y, ENNReal.ofReal (∑ j ∈ S, gj j y) ≤ ENNReal.ofReal c * maxFun G y ^ 2 := by
    intro y
    set J := S.filter (fun j => y ∈ ball (x j) (R j) ∧ |w y| ≤ 4 * b j) with hJ
    have hsum : ∑ j ∈ S, gj j y = ∑ j ∈ J, wt j * (Real.pi * R j ^ 2)⁻¹ * w y ^ 2 := by
      rw [hJ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hgj, hψ, indicator]
      by_cases h1 : y ∈ ball (x j) (R j) <;> by_cases h2 : |w y| ≤ 4 * b j <;> simp [h1, h2]
    rw [hsum]
    rcases J.eq_empty_or_nonempty with hJe | hJne
    · rw [hJe, Finset.sum_empty, ENNReal.ofReal_zero]; exact zero_le
    obtain ⟨j₀, hj₀, hmin⟩ := J.exists_min_image R hJne
    have hj₀' := (Finset.mem_filter.1 hj₀).2
    have hJsub : J ⊆ S := Finset.filter_subset _ _
    have hgeo := sum_groupRad_inv_sq_le hh hsep J (y := y)
      (fun j hj => (Finset.mem_filter.1 hj).2.1) (j₀ := j₀) hmin
    have hR0 := hRpos j₀
    have hle1 : ∑ j ∈ J, wt j * (Real.pi * R j ^ 2)⁻¹ * w y ^ 2 ≤
        M / Real.pi * (4 / 3) * ((R j₀ ^ 2)⁻¹ * w y ^ 2) := by
      calc ∑ j ∈ J, wt j * (Real.pi * R j ^ 2)⁻¹ * w y ^ 2
          ≤ ∑ j ∈ J, M / Real.pi * ((R j ^ 2)⁻¹ * w y ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [mul_inv, show M / Real.pi * ((R j ^ 2)⁻¹ * w y ^ 2) =
              M * (Real.pi⁻¹ * (R j ^ 2)⁻¹) * w y ^ 2 by ring]
            gcongr
            exact hwtM j
        _ = M / Real.pi * ((∑ j ∈ J, (R j ^ 2)⁻¹) * w y ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_mul]
        _ ≤ M / Real.pi * ((4 / 3 * (R j₀ ^ 2)⁻¹) * w y ^ 2) := by gcongr
        _ = M / Real.pi * (4 / 3) * ((R j₀ ^ 2)⁻¹ * w y ^ 2) := by ring
    have hw4 : ENNReal.ofReal |w y| ≤ 4 * (ENNReal.ofReal (Cg * R j₀) * maxFun G y) := by
      calc ENNReal.ofReal |w y| ≤ ENNReal.ofReal (4 * b j₀) := ENNReal.ofReal_le_ofReal hj₀'.2
        _ ≤ 4 * ENNReal.ofReal (b j₀) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
        _ ≤ 4 * (ENNReal.ofReal (Cg * R j₀) * maxFun G y) := by
            gcongr; exact hb j₀ (hJsub hj₀) y hj₀'.1
    have hkey : ENNReal.ofReal ((R j₀ ^ 2)⁻¹ * w y ^ 2) ≤
        ENNReal.ofReal (16 * Cg ^ 2) * maxFun G y ^ 2 := by
      have e1 : ENNReal.ofReal ((R j₀ ^ 2)⁻¹ * w y ^ 2) =
          (ENNReal.ofReal (R j₀)⁻¹ * ENNReal.ofReal |w y|) ^ 2 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, inv_pow, sq_abs]
      rw [e1]
      calc (ENNReal.ofReal (R j₀)⁻¹ * ENNReal.ofReal |w y|) ^ 2
          ≤ (ENNReal.ofReal (R j₀)⁻¹ * (4 * (ENNReal.ofReal (Cg * R j₀) * maxFun G y))) ^ 2 := by
            gcongr
        _ = ENNReal.ofReal (16 * Cg ^ 2) * maxFun G y ^ 2 := by
            have e2 : ENNReal.ofReal (R j₀)⁻¹ * (4 * (ENNReal.ofReal (Cg * R j₀) * maxFun G y)) =
                ENNReal.ofReal (4 * Cg) * maxFun G y := by
              rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (R j₀)⁻¹) 4,
                mul_assoc 4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              field_simp
            rw [e2, mul_pow, ← ENNReal.ofReal_pow (by positivity)]
            congr 2
            ring
    calc ENNReal.ofReal (∑ j ∈ J, wt j * (Real.pi * R j ^ 2)⁻¹ * w y ^ 2)
        ≤ ENNReal.ofReal (M / Real.pi * (4 / 3) * ((R j₀ ^ 2)⁻¹ * w y ^ 2)) :=
          ENNReal.ofReal_le_ofReal hle1
      _ = ENNReal.ofReal (M / Real.pi * (4 / 3)) * ENNReal.ofReal ((R j₀ ^ 2)⁻¹ * w y ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (M / Real.pi * (4 / 3)) * (ENNReal.ofReal (16 * Cg ^ 2) *
          maxFun G y ^ 2) := by gcongr
      _ = ENNReal.ofReal c * maxFun G y ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hc]; field_simp; ring
  -- integrate
  have hsumint : Integrable fun y => ∑ j ∈ S, gj j y := integrable_finsetSum _ fun j _ => hgint j
  have hsum0 : ∀ y, 0 ≤ ∑ j ∈ S, gj j y := fun y => Finset.sum_nonneg fun j _ => hgnn j y
  have hG2' : ∫⁻ y, ‖G y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ y, G y ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG2 (Filter.Eventually.of_forall fun y => sq_nonneg _)]
    congr 1; funext y
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hmax := lintegral_maxFn_rpow_le hGm (le_refl (2 : ℝ))
  rw [hG2'] at hmax
  have hlint : ENNReal.ofReal (∫ y, ∑ j ∈ S, gj j y) ≤
      ENNReal.ofReal c * (15 ^ (2 : ℝ) * ENNReal.ofReal (∫ y, G y ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsumint (Filter.Eventually.of_forall hsum0)]
    calc ∫⁻ y, ENNReal.ofReal (∑ j ∈ S, gj j y) ≤ ∫⁻ y, ENNReal.ofReal c * maxFun G y ^ 2 :=
          lintegral_mono hpt
      _ = ENNReal.ofReal c * ∫⁻ y, maxFun G y ^ (2 : ℝ) := by
          rw [lintegral_const_mul _ ((measurable_maxFun G).pow_const 2)]
          simp_rw [ENNReal.rpow_two]
      _ ≤ ENNReal.ofReal c * (15 ^ (2 : ℝ) * ENNReal.ofReal (∫ y, G y ^ 2)) := by
          gcongr; exact hmax
  rw [show (15 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 225 by
      rw [ENNReal.rpow_two]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hc0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (mul_nonneg (by norm_num)
      (integral_nonneg fun y => sq_nonneg _)))] at hlint
  rw [hLHS]
  refine hlint.trans ?_
  have hpi : 64 / (3 * Real.pi) * 225 ≤ 1600 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hI0 : 0 ≤ ∫ y, G y ^ 2 := integral_nonneg fun y => sq_nonneg _
  rw [hc]
  calc 64 / (3 * Real.pi) * M * Cg ^ 2 * (225 * ∫ y, G y ^ 2)
      = (64 / (3 * Real.pi) * 225) * (Cg ^ 2 * M * ∫ y, G y ^ 2) := by ring
    _ ≤ 1600 * (Cg ^ 2 * M * ∫ y, G y ^ 2) := by gcongr
    _ = 1600 * Cg ^ 2 * M * ∫ y, G y ^ 2 := by ring

end LTSmallExp.Comparison.AffineApprox
