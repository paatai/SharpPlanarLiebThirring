import LTFixedRank.Bessel.Bounds

/-!
# Smoothness of `K₀` and derivatives of `z ↦ K₀(k|z - x|)`

* `hasDerivAt_besselK1`: `K₁' = -K₀ - K₁/z`; `contDiffOn_besselK0`: `K₀` is `C^∞` on `(0, ∞)`
  (bootstrapping the system `K₀' = -K₁`, `K₁' = -K₀ - K₁/z`);
* `kerG k x z = K₀(k|z - x|) = kerH k (|z - x|²)` with `kerH k s = K₀(k √s)`, whose derivatives are
  `kerA` and `kerB`; hence for `z ≠ x`
  `‖D kerG‖ = k K₁(kr)` and `‖D² kerG‖ ≤ k² K₀(kr) + 3 k K₁(kr)/r`, `r = |z - x|`
  (`norm_fderiv_kerG`, `norm_fderiv_fderiv_kerG_le`).
-/

open Real Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace PointSource

theorem hasDerivAt_besselK1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt besselK1 (-besselK0 z - besselK1 z / z) z := by
  have h := (hasDerivAt_besselPInt hz).div (hasDerivAt_id z) hz.ne'
  have heq : besselK1 =ᶠ[𝓝 z] fun w => besselPInt w / id w := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact besselK1_eq_besselPInt_div hw
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [besselK1_eq_besselPInt_div hz]
  simp only [id]
  field_simp

theorem contDiffOn_besselK01 (n : ℕ) :
    ContDiffOn ℝ n besselK0 (Ioi 0) ∧ ContDiffOn ℝ n besselK1 (Ioi 0) := by
  have hd0 : DifferentiableOn ℝ besselK0 (Ioi 0) := fun z hz =>
    (hasDerivAt_besselK0 hz).differentiableAt.differentiableWithinAt
  have hd1 : DifferentiableOn ℝ besselK1 (Ioi 0) := fun z hz =>
    (hasDerivAt_besselK1 hz).differentiableAt.differentiableWithinAt
  induction n with
  | zero => exact ⟨contDiffOn_zero.2 hd0.continuousOn, contDiffOn_zero.2 hd1.continuousOn⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Nat.cast_succ]
    refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨hd0, fun h => by simp at h, ?_⟩,
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨hd1, fun h => by simp at h, ?_⟩⟩
    · exact h1.neg.congr fun z hz => (hasDerivAt_besselK0 hz).deriv
    · have : ContDiffOn ℝ n (fun z => -besselK0 z - besselK1 z / z) (Ioi 0) :=
        h0.neg.sub (h1.div contDiffOn_id fun z hz => ne_of_gt hz)
      exact this.congr fun z hz => (hasDerivAt_besselK1 hz).deriv

theorem contDiffOn_besselK0 : ContDiffOn ℝ (⊤ : ℕ∞) besselK0 (Ioi 0) :=
  contDiffOn_infty.2 fun n => (contDiffOn_besselK01 n).1

/-! ### `K₀(k √s)` and its derivatives -/

/-- `K₀(k √s)`. -/
def kerH (k s : ℝ) : ℝ := besselK0 (k * √s)

/-- `d/ds K₀(k √s) = -k K₁(k√s) / (2√s)`. -/
def kerA (k s : ℝ) : ℝ := -(k * besselK1 (k * √s) / (2 * √s))

/-- `d²/ds² K₀(k √s) = k² K₀(k√s)/(4s) + k K₁(k√s)/(2 s √s)`. -/
def kerB (k s : ℝ) : ℝ := k ^ 2 * besselK0 (k * √s) / (4 * s) + k * besselK1 (k * √s) / (2 * s * √s)

variable {k s : ℝ}

theorem hasDerivAt_sqrt' (hs : 0 < s) : HasDerivAt Real.sqrt (1 / (2 * √s)) s :=
  Real.hasDerivAt_sqrt hs.ne'

theorem hasDerivAt_kerH (hk : 0 < k) (hs : 0 < s) : HasDerivAt (kerH k) (kerA k s) s := by
  have hu : 0 < k * √s := mul_pos hk (Real.sqrt_pos.2 hs)
  have h := (hasDerivAt_besselK0 hu).comp s ((hasDerivAt_sqrt' hs).const_mul k)
  refine h.congr_deriv ?_
  simp only [kerA]
  field_simp

theorem hasDerivAt_kerA (hk : 0 < k) (hs : 0 < s) : HasDerivAt (kerA k) (kerB k s) s := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hu : 0 < k * √s := mul_pos hk hsq
  have h1 : HasDerivAt (fun y => besselK1 (k * √y))
      ((-besselK0 (k * √s) - besselK1 (k * √s) / (k * √s)) * (k * (1 / (2 * √s)))) s :=
    HasDerivAt.comp (h₂ := besselK1) s (hasDerivAt_besselK1 hu) ((hasDerivAt_sqrt' hs).const_mul k)
  have h2 : HasDerivAt (fun y => 2 * √y) (2 * (1 / (2 * √s))) s :=
    (hasDerivAt_sqrt' hs).const_mul 2
  have h2' : (2 * √s) ≠ 0 := by positivity
  have h3 := HasDerivAt.div (c := fun y => k * besselK1 (k * √y)) (d := fun y => 2 * √y)
    (h1.const_mul k) h2 h2'
  have h4 := HasDerivAt.neg (f := fun y => k * besselK1 (k * √y) / (2 * √y)) h3
  show HasDerivAt (fun s => -(k * besselK1 (k * √s) / (2 * √s))) _ s
  refine h4.congr_deriv ?_
  obtain ⟨u, hu0, rfl⟩ : ∃ u, 0 < u ∧ s = u ^ 2 := ⟨√s, hsq, (Real.sq_sqrt hs.le).symm⟩
  simp only [kerB, Real.sqrt_sq hu0.le]
  field_simp
  ring

theorem kerA_neg (hk : 0 < k) (hs : 0 < s) : kerA k s = -(k * besselK1 (k * √s) / (2 * √s)) :=
  rfl

theorem kerB_nonneg (hk : 0 < k) (hs : 0 < s) : 0 ≤ kerB k s := by
  have hu : 0 < k * √s := mul_pos hk (Real.sqrt_pos.2 hs)
  have := besselK0_pos hu
  have := besselK1_pos hu
  unfold kerB
  positivity

/-! ### `z ↦ K₀(k |z - x|)` -/

/-- The real inner product as a bilinear continuous map. -/
def innerCLM : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ

lemma innerCLM_apply (v : Plane) : innerCLM v = innerSL ℝ v := rfl

theorem norm_innerCLM_le : ‖innerCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [innerCLM_apply, innerSL_apply_norm, one_mul]

/-- `K₀(k |z - x|)`. -/
def kerG (k : ℝ) (x z : Plane) : ℝ := besselK0 (k * ‖z - x‖)

variable {x z : Plane}

theorem kerG_eq_kerH (k : ℝ) (x z : Plane) : kerG k x z = kerH k (‖z - x‖ ^ 2) := by
  simp [kerG, kerH, Real.sqrt_sq (norm_nonneg _)]

theorem hasFDerivAt_normSq_sub (x z : Plane) :
    HasFDerivAt (fun w : Plane => ‖w - x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - x)) z := by
  have := ((hasFDerivAt_id z).sub_const x).norm_sq
  refine this.congr_fderiv ?_
  ext v
  simp [two_smul]

theorem hasFDerivAt_kerG (hk : 0 < k) (hz : z ≠ x) :
    HasFDerivAt (kerG k x) (kerA k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (z - x))) z := by
  have hs : 0 < ‖z - x‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hz); positivity
  have h := HasDerivAt.comp_hasFDerivAt (h₂ := kerH k) z (hasDerivAt_kerH hk hs)
    (hasFDerivAt_normSq_sub x z)
  have heq : kerG k x = kerH k ∘ fun w : Plane => ‖w - x‖ ^ 2 := by
    funext w; exact kerG_eq_kerH k x w
  rw [heq]; exact h

theorem fderiv_kerG_eventuallyEq (hk : 0 < k) (hz : z ≠ x) :
    fderiv ℝ (kerG k x) =ᶠ[𝓝 z] fun w => kerA k (‖w - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (w - x)) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (hasFDerivAt_kerG hk hw).fderiv

theorem hasFDerivAt_fderiv_kerG (hk : 0 < k) (hz : z ≠ x) :
    HasFDerivAt (fderiv ℝ (kerG k x))
      (kerA k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerCLM) +
        (kerB k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (z - x))).smulRight ((2 : ℝ) • innerSL ℝ (z - x))) z := by
  have hs : 0 < ‖z - x‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hz); positivity
  have hc : HasFDerivAt (kerA k ∘ fun w : Plane => ‖w - x‖ ^ 2)
      (kerB k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (z - x))) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := kerA k) z (hasDerivAt_kerA hk hs)
      (hasFDerivAt_normSq_sub x z)
  have hf : HasFDerivAt (fun w : Plane => (2 : ℝ) • innerSL ℝ (w - x))
      ((2 : ℝ) • innerCLM) z := by
    have := ((2 : ℝ) • innerCLM).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x)
    exact this.congr_fderiv (by ext v w; simp)
  refine (hc.smul hf).congr_of_eventuallyEq ?_
  filter_upwards [fderiv_kerG_eventuallyEq hk hz] with w hw
  rw [hw]; rfl


theorem norm_fderiv_kerG (hk : 0 < k) (hz : z ≠ x) :
    ‖fderiv ℝ (kerG k x) z‖ = k * besselK1 (k * ‖z - x‖) := by
  have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hK1 := besselK1_pos (mul_pos hk hr)
  rw [(hasFDerivAt_kerG hk hz).fderiv, norm_smul, norm_smul, innerSL_apply_norm, kerA,
    Real.sqrt_sq hr.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (show 0 < k * besselK1 (k * ‖z - x‖) / (2 * ‖z - x‖) by positivity),
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  field_simp

theorem norm_fderiv_fderiv_kerG_le (hk : 0 < k) (hz : z ≠ x) :
    ‖fderiv ℝ (fderiv ℝ (kerG k x)) z‖ ≤
      k ^ 2 * besselK0 (k * ‖z - x‖) + 3 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖ := by
  have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hs : 0 < ‖z - x‖ ^ 2 := by positivity
  have hK0 := besselK0_pos (mul_pos hk hr)
  have hK1 := besselK1_pos (mul_pos hk hr)
  rw [(hasFDerivAt_fderiv_kerG hk hz).fderiv]
  have hsum := norm_add_le (kerA k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerCLM))
    ((kerB k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (z - x))).smulRight
      ((2 : ℝ) • innerSL ℝ (z - x)))
  refine hsum.trans ?_
  have hA : ‖kerA k (‖z - x‖ ^ 2)‖ = k * besselK1 (k * ‖z - x‖) / (2 * ‖z - x‖) := by
    rw [kerA, Real.sqrt_sq hr.le, Real.norm_eq_abs, abs_neg,
      abs_of_pos (show 0 < k * besselK1 (k * ‖z - x‖) / (2 * ‖z - x‖) by positivity)]
  have hB : ‖kerB k (‖z - x‖ ^ 2)‖ =
      k ^ 2 * besselK0 (k * ‖z - x‖) / (4 * ‖z - x‖ ^ 2) +
        k * besselK1 (k * ‖z - x‖) / (2 * ‖z - x‖ ^ 2 * ‖z - x‖) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (kerB_nonneg hk hs), kerB, Real.sqrt_sq hr.le]
  have h1 : ‖kerA k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerCLM)‖ ≤
      k * besselK1 (k * ‖z - x‖) / ‖z - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖kerA k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ v)‖ ≤ _
    rw [norm_smul, norm_smul, innerSL_apply_norm, hA, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    field_simp
    rfl
  have hι : ‖(2 : ℝ) • innerSL ℝ (z - x)‖ = 2 * ‖z - x‖ := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h2 : ‖(kerB k (‖z - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (z - x))).smulRight
      ((2 : ℝ) • innerSL ℝ (z - x))‖ =
      k ^ 2 * besselK0 (k * ‖z - x‖) + 2 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, hι, hB]
    field_simp
    ring
  rw [h2]
  have : 3 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖ =
      k * besselK1 (k * ‖z - x‖) / ‖z - x‖ + 2 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖ := by ring
  rw [this]
  linarith

theorem contDiffAt_kerG (hk : 0 < k) (hz : z ≠ x) : ContDiffAt ℝ (⊤ : ℕ∞) (kerG k x) z := by
  have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Plane => k * ‖w - x‖) z :=
    contDiffAt_const.mul ((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z
      ((contDiff_id.sub contDiff_const).contDiffAt))
  exact (contDiffOn_besselK0.contDiffAt (Ioi_mem_nhds (mul_pos hk hr))).comp z hn

end PointSource

end LTFixedRank
