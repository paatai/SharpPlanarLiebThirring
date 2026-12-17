import LTSmallExp.Local.Matrix.Point.Expansion
import LTSmallExp.Local.Matrix.Sector
import LTFixedRank.Screen.Component.CapEnergyH1

/-!
# (point)(iii): the static limit (`local-matrix.md` §3)

On zero sums `Σ_i a_i = 0` the quadratic form of `M(k)` is that of `M(k) + (log k) 𝟙𝟙ᵀ`, whose
off-diagonal entries `K₀(k D_ij) + log k` tend to `log(c_B / D_ij)` as `k ↓ 0`
(`tendsto_besselK0_mul_add_log`), since `K₀(t) + log(t/2) + γ → 0` as `t ↓ 0`
(`tendsto_besselK0_add_log`, from the small-argument expansion `norm_besselK0C_add_log_le` at
real arguments). So `aᵀ M(k) a → aᵀ A a` (`tendsto_quad_markMat`). As `q_k(u)` decreases in `k`,
(point)(i) at every `k' ≤ k` gives (point)(iii) in the limit `k' ↓ 0` (`form_le_static_of`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul besselK0 besselK0C)

namespace Point

/-- `K₀(t) + log(t/2) + γ → 0` as `t ↓ 0`. -/
theorem tendsto_besselK0_add_log :
    Tendsto (fun t => besselK0 t + Real.log (t / 2) + Real.eulerMascheroniConstant) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := norm_besselK0C_add_log_le
  have hlim : Tendsto (fun t : ℝ => C * (t ^ 2 + |Real.log t * t ^ (2 : ℝ)|)) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 : Tendsto (fun t : ℝ => |Real.log t * t ^ (2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)).abs
      simpa using this
    have := (h1.add h2).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hw := hbd (t : ℂ) (by simpa using ht0) (by simpa using ht0.le) (by rw [hnt]; exact ht1.le)
  have e1 : besselK0C (t : ℂ) + Complex.log ((t : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ) =
      ((besselK0 t + Real.log (t / 2) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [LTFixedRank.besselK0C_ofReal, show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by linarith)]
    push_cast
    ring
  rw [e1, Complex.norm_real, hnt] at hw
  refine hw.trans (le_of_eq ?_)
  rw [abs_mul, Real.rpow_two, abs_of_nonneg (sq_nonneg t)]
  ring

/-- `K₀(kD) + log k → log(c_B / D)` as `k ↓ 0`. -/
theorem tendsto_besselK0_mul_add_log {D : ℝ} (hD : 0 < D) :
    Tendsto (fun k => besselK0 (k * D) + Real.log k) (𝓝[>] 0) (𝓝 (Real.log (cB / D))) := by
  have hmul : Tendsto (fun k : ℝ => k * D) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).mul_const D
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact mul_pos hk hD
  have h := (tendsto_besselK0_add_log.comp hmul).add_const (Real.log (cB / D))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  simp only [Function.comp]
  rw [cB, Real.log_div (by positivity) hD.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_div (mul_pos hk hD).ne' (by norm_num), Real.log_mul hk.ne' hD.ne']
  ring

open Matrix in
/-- On zero sums, `aᵀ M(k) a → aᵀ A a` as `k ↓ 0`. -/
theorem tendsto_quad_markMat {m : ℕ} (s : Fin m → ℝ) (x : Fin m → Plane)
    (hx : ∀ i j, i ≠ j → 0 < ‖x i - x j‖) (a : Fin m → ℝ) (ha : ∑ i, a i = 0) :
    Tendsto (fun k => a ⬝ᵥ (markMat s x k *ᵥ a)) (𝓝[>] 0) (𝓝 (a ⬝ᵥ (staticMat s x *ᵥ a))) := by
  classical
  have hquad : ∀ N : Matrix (Fin m) (Fin m) ℝ,
      a ⬝ᵥ (N *ᵥ a) = ∑ i, ∑ j, a i * a j * N i j := by
    intro N
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlog : ∀ k : ℝ, ∑ i, ∑ j, a i * a j * Real.log k = 0 := by
    intro k
    have : ∑ i, ∑ j, a i * a j * Real.log k = (∑ i, a i) * (∑ j, a j) * Real.log k := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [this, ha, zero_mul, zero_mul]
  have e : ∀ k : ℝ, a ⬝ᵥ (markMat s x k *ᵥ a) =
      ∑ i, ∑ j, a i * a j * (markMat s x k i j + Real.log k) := by
    intro k
    rw [hquad]
    have : ∑ i, ∑ j, a i * a j * (markMat s x k i j + Real.log k) =
        ∑ i, ∑ j, a i * a j * markMat s x k i j + ∑ i, ∑ j, a i * a j * Real.log k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]
    rw [this, hlog, add_zero]
  simp only [e]
  rw [hquad]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  refine Tendsto.const_mul _ ?_
  by_cases hij : i = j
  · subst hij
    have : (fun k => markMat s x k i i + Real.log k) = fun _ => staticMat s x i i := by
      funext k
      rw [markMat_apply_self]
      simp [staticMat]
    rw [this]
    exact tendsto_const_nhds
  · have hst : staticMat s x i j = Real.log (cB / ‖x i - x j‖) := by simp [staticMat, hij]
    rw [hst]
    refine (tendsto_besselK0_mul_add_log (hx i j hij)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [markMat_apply_of_ne _ _ hk hij]

section Limit

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

open Matrix

/-- **(point)(iii)** with an explicit error: on zero sums, for `ν ≤ 1/4`, `4d ≤ csep` and
`0 < k ≤ 4`, `q_k(u) ≤ 2g aᵀ A a - Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫ +
256 g d (1 + |I| / csep) (|a|² + Σ_i ‖v_i‖²)`. -/
theorem form_le_static_of (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 4) (hcsep : 0 < csep) (hd : 4 * Disks.coreRad b g ≤ csep)
    (I : Finset (Fin m)) {k : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) {u : L2}
    (hu : restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u)
    (hsum : ∑ i, chargeCoord g b Z x u i = 0) :
    ⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 ≤
      2 * g * (chargeCoord g b Z x u ⬝ᵥ
          (staticMat (markAt g b Z x) x *ᵥ chargeCoord g b Z x u)) -
        neutralGap g b Z x I u +
        256 * g * Disks.coreRad b g * (1 + I.card / csep) *
          (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  have hx : ∀ i j, i ≠ j → 0 < ‖x i - x j‖ := fun i j hij => by
    rw [← dist_eq_norm]
    exact hcsep.trans_le (H.sep i j hij)
  have hlim := tendsto_quad_markMat (markAt g b Z x) x hx (chargeCoord g b Z x u) hsum
  have hF := ((hlim.const_mul (2 * g)).sub_const (neutralGap g b Z x I u)).add_const
    (256 * g * Disks.coreRad b g * (1 + I.card / csep) *
      (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u))
  refine ge_of_tendsto hF ?_
  filter_upwards [Ioo_mem_nhdsGT hk] with k' hk'
  obtain ⟨hk'0, hk'k⟩ := hk'
  have hmono : ⟪bsMul Z k u, u⟫ ≤ ⟪bsMul Z k' u, u⟫ :=
    LTFixedRank.inner_bsMul_anti hg
      (⟨hZ.measurable, hZ.nonneg, hZ.memLp⟩ : LTFixedRank.BSData g Z) hk'0 hk'k.le u
  have hexp := (abs_le.1 (form_expansion_le hg hZ H hν0 hν hcsep hd I hk'0
    (hk'k.le.trans hk4) hu)).2
  linarith

end Limit

end Point

end LTSmallExp.Local
