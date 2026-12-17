import LTFixedRank.Shallow.Blocks.Strip
import LTFixedRank.Spectral.EigSlope

/-!
# The slope of a one-cell block (helper for `TreeAccount.far_slope`)

For a background `W` and a cell `Y`, `A(t) = √Y R_{e^t}^W √Y` (`blkA W Y Y t`). Under `BaseHyp` at
`t₀`, the exact spectral-parameter form `blkAForm` gives the Gram identity
`A'(t₀) = -2u² B* B`, `B = R_u √Y`, `u = e^{t₀}` (`hasDerivAt_blkA_self`), so that
`-⟪A'(t₀) x, x⟫ = 2u² ‖B x‖²`; the derivative is continuous on any set where `BaseHyp` holds.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace FarSlope

variable {γ : ℝ} {W Y : Plane → ℝ} {C₀ K : ℝ}

/-- `R_u √Y`. -/
def bOp (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => resolventKernel W u x y * Real.sqrt (Y y)

/-- The slope operator `-2u² B* B`. -/
def slopeOp (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  (-(2 * u ^ 2)) • (ContinuousLinearMap.adjoint (bOp W Y u) ∘L bOp W Y u)

lemma hasDerivAt_exp_sq_sub (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s ^ 2 - Real.exp t₀ ^ 2) (2 * Real.exp t ^ 2) t := by
  have h := ((Real.hasDerivAt_exp t).pow 2).sub_const (Real.exp t₀ ^ 2)
  convert h using 1; ring

/-- The derivative of the explicit form at its base point. -/
theorem hasDerivAt_blkAForm_self {t₀ : ℝ} (H : BaseHyp γ W Y Y t₀ C₀ K) :
    HasDerivAt (blkAForm W Y Y t₀) (slopeOp W Y (Real.exp t₀)) t₀ := by
  set R := resolvent W (Real.exp t₀)
  set c : ℝ → ℝ := fun s => Real.exp s ^ 2 - Real.exp t₀ ^ 2
  have hc0 : c t₀ = 0 := by simp [c]
  have hcd : ∀ t, HasDerivAt c (2 * Real.exp t ^ 2) t := hasDerivAt_exp_sq_sub t₀
  set X := ContinuousLinearMap.adjoint (bOp W Y (Real.exp t₀)) ∘L bOp W Y (Real.exp t₀)
  set M : ℝ → L2 →L[ℝ] L2 := fun s => ContinuousLinearMap.adjoint (bOp W Y (Real.exp t₀)) ∘L
      (R ∘L Ring.inverse (1 + c s • R)) ∘L bOp W Y (Real.exp t₀)
  have hM : DifferentiableAt ℝ M t₀ := by
    have hc : ‖(-(c t₀)) • R‖ < 1 := by rw [hc0, norm_smul]; simp
    have h1 : ContDiffAt ℝ ⊤ Ring.inverse (1 + c t₀ • R) := by
      have := contDiffAt_ringInverse ℝ (n := ⊤) (Units.oneSub _ hc)
      rwa [oneSub_coe_eq hc] at this
    have hcd' : ContDiff ℝ ⊤ c := (Real.contDiff_exp.pow 2).sub contDiff_const
    have hlin : ContDiffAt ℝ ⊤ (fun s : ℝ => (1 : L2 →L[ℝ] L2) + c s • R) t₀ :=
      contDiffAt_const.add (hcd'.contDiffAt.smul contDiffAt_const)
    have hinv : ContDiffAt ℝ ⊤ (Ring.inverse ∘ fun s : ℝ => (1 : L2 →L[ℝ] L2) + c s • R) t₀ :=
      h1.comp t₀ hlin
    exact (contDiffAt_const.clm_comp ((contDiffAt_const.clm_comp hinv).clm_comp
      contDiffAt_const)).differentiableAt (by simp)
  have hform : blkAForm W Y Y t₀ = fun s => blkA W Y Y t₀ - c s • X + c s ^ 2 • M s := by
    funext s; rfl
  rw [hform]
  have h1 : HasDerivAt (fun s => c s • X) ((2 * Real.exp t₀ ^ 2) • X) t₀ :=
    (hcd t₀).smul_const X
  have h2 : HasDerivAt (fun s => c s ^ 2 • M s) (0 : L2 →L[ℝ] L2) t₀ := by
    have hc2 : HasDerivAt (fun s => c s ^ 2) (2 * c t₀ * (2 * Real.exp t₀ ^ 2)) t₀ := by
      have := (hcd t₀).pow 2
      convert this using 1; ring
    have := hc2.smul hM.hasDerivAt
    convert this using 1
    rw [hc0]; ext1 f; simp
  have := ((hasDerivAt_const t₀ (blkA W Y Y t₀)).sub h1).add h2
  convert this using 1
  simp only [slopeOp, X, zero_sub, add_zero]
  ext1 f; simp

/-- The derivative of the blocks at a base point: the Gram identity `A' = -2u² B* B`. -/
theorem hasDerivAt_blkA_self (hγ : 0 < γ) {t₀ : ℝ} (H : BaseHyp γ W Y Y t₀ C₀ K) :
    HasDerivAt (blkA W Y Y) (slopeOp W Y (Real.exp t₀)) t₀ :=
  (hasDerivAt_blkAForm_self H).congr_of_eventuallyEq
    (blkA_eventuallyEq hγ H (by simp [stripRadius_pos H.C₀_pos]))

/-- The slope operator is continuous on any set where `BaseHyp` holds. -/
theorem continuousOn_slopeOp (hγ : 0 < γ) {S : Set ℝ}
    (hS : ∀ t ∈ S, BaseHyp γ W Y Y t C₀ K) :
    ContinuousOn (fun t => slopeOp W Y (Real.exp t)) S := by
  intro t₀ ht₀
  have H := hS t₀ ht₀
  set D := {s : ℝ | |s - t₀| < stripRadius C₀}
  have hDo : IsOpen D := isOpen_disc t₀ _
  have hDt : t₀ ∈ D := by simp [D, stripRadius_pos H.C₀_pos]
  have hcd : ContDiffOn ℝ ⊤ (blkAForm W Y Y t₀) D := fun s hs =>
    (contDiffAt_blkAForm H hs).contDiffWithinAt
  have hcont : ContinuousOn (deriv (blkAForm W Y Y t₀)) D :=
    hcd.continuousOn_deriv_of_isOpen hDo (by simp)
  have heq : ∀ s ∈ S ∩ D, slopeOp W Y (Real.exp s) = deriv (blkAForm W Y Y t₀) s := by
    intro s hs
    have h1 := hasDerivAt_blkA_self hγ (hS s hs.1)
    have h2 : blkA W Y Y =ᶠ[𝓝 s] blkAForm W Y Y t₀ := blkA_eventuallyEq hγ H hs.2
    exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm
  have hca := (hcont t₀ hDt).continuousAt (hDo.mem_nhds hDt)
  refine (hca.continuousWithinAt (s := S)).congr_of_eventuallyEq ?_ (heq t₀ ⟨ht₀, hDt⟩)
  filter_upwards [inter_mem_nhdsWithin S (hDo.mem_nhds hDt)] with s hs
  exact heq s hs

/-- The Gram form of the slope: `-⟪A' x, x⟫ = 2u² ‖B x‖²`. -/
theorem neg_inner_slopeOp (u : ℝ) (x : L2) :
    -⟪slopeOp W Y u x, x⟫_ℝ = 2 * u ^ 2 * ‖bOp W Y u x‖ ^ 2 := by
  simp only [slopeOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  ring

/-! ### The abstract slope estimate -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The rank-one projection `x ↦ ⟪w, x⟫ w`. -/
def projW (w : H) : H →L[ℝ] H := (innerSL ℝ w).smulRight w

lemma rayleigh_smul_projW (c : ℝ) (w x : H) :
    rayleigh (c • projW w) x = c * (⟪w, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) := by
  simp only [rayleigh, projW, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_left, real_inner_comm x w]
  ring

lemma norm_projW_le {w : H} (hw : ‖w‖ = 1) : ‖projW w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp only [projW, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, hw,
    mul_one, Real.norm_eq_abs, one_mul]
  have := abs_real_inner_le_norm w x
  rwa [hw, one_mul] at this

lemma sq_inner_div_le {w : H} (hw : ‖w‖ = 1) {x : H} (hx : x ≠ 0) :
    ⟪w, x⟫_ℝ ^ 2 / ‖x‖ ^ 2 ≤ 1 := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [div_le_one (by positivity)]
  have := abs_real_inner_le_norm w x
  rw [hw, one_mul] at this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- **The slope core.** If `A` is differentiable on `[0, 1]` with `eig A(0) = 1`, `-A' ≈ m P_w`
and `A(t) ≈ a(t) P_w` in operator norm, then every near-top vector has
`-⟪A'(t) x, x⟫ ≥ (m/2 - ε) ‖x‖²`. -/
theorem slope_core {A A' : ℝ → H →L[ℝ] H} {w : H} (hw : ‖w‖ = 1) {m ε ε₂ η : ℝ}
    (hm0 : 0 ≤ m) (hsmall : m + ε ≤ 1 / 4) (hε₂ : ε₂ ≤ 1 / 20) (hη : η ≤ 1 / 20)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt A (A' t) (Set.Icc 0 1) t)
    (hA0 : eig (A 0) 1 = 1)
    (hslope : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖-A' t - m • projW w‖ ≤ ε)
    (hneut : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ, ‖A t - a • projW w‖ ≤ ε₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : H, x ≠ 0 → eig (A t) 1 - η ≤ rayleigh (A t) x →
      m / 2 - ε ≤ -rayleigh (A' t) x := by
  intro t ht x hx hnear
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hP := norm_projW_le hw
  -- `‖A'‖ ≤ m + ε`
  have hA' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A' s‖ ≤ m + ε := fun s hs => by
    have h1 : ‖A' s‖ = ‖-A' s‖ := (norm_neg _).symm
    have h2 : ‖m • projW w‖ ≤ m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm0]
      exact mul_le_of_le_one_right hm0 hP
    have h3 := norm_sub_norm_le (-A' s) (m • projW w)
    linarith [hslope s hs]
  -- `eig A(t) ≥ 3/4`
  have hdiff : ‖A t - A 0‖ ≤ (m + ε) * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hA'
      ⟨le_rfl, zero_le_one⟩ ht
  have hE : 3 / 4 ≤ eig (A t) 1 := by
    have h1 := abs_eig_one_sub_le (A t) (A 0)
    have h2 : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    have h3 : (m + ε) * ‖t - 0‖ ≤ 1 / 4 := by
      have hme : 0 ≤ m + ε := (norm_nonneg _).trans (hA' t ht)
      calc (m + ε) * ‖t - 0‖ ≤ (m + ε) * 1 := mul_le_mul_of_nonneg_left h2 hme
        _ ≤ 1 / 4 := by linarith
    rw [hA0, abs_le] at h1
    linarith
  -- near-top vectors point along `w`
  obtain ⟨a, ha⟩ := hneut t ht
  set q := ⟪w, x⟫_ℝ ^ 2 / ‖x‖ ^ 2
  have hq1 : q ≤ 1 := sq_inner_div_le hw hx
  have hq0 : 0 ≤ q := by positivity
  have haw : a - ε₂ ≤ eig (A t) 1 := by
    have h1 := abs_rayleigh_sub_le (A t) (a • projW w) w
    have h2 := rayleigh_le_eig_one_of_ne (A t) hw0
    have h3 : rayleigh (a • projW w) w = a := by
      rw [rayleigh_smul_projW, real_inner_self_eq_norm_sq, hw]; simp
    rw [h3, abs_le] at h1
    linarith
  have hax : rayleigh (A t) x ≤ a * q + ε₂ := by
    have h1 := abs_rayleigh_sub_le (A t) (a • projW w) x
    rw [rayleigh_smul_projW, abs_le] at h1
    linarith
  have hq : 1 / 2 ≤ q := by
    have h1 : eig (A t) 1 - η - ε₂ ≤ a * q := by linarith
    have hapos : 0 < a := by
      by_contra h
      push Not at h
      have : a * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq0
      linarith
    have h2 : a / 2 ≤ a * q := by linarith
    nlinarith
  -- the slope
  have h1 := abs_rayleigh_sub_le (-A' t) (m • projW w) x
  rw [rayleigh_smul_projW, abs_le] at h1
  have h2 : rayleigh (-A' t) x = -rayleigh (A' t) x := by
    simp only [rayleigh, ContinuousLinearMap.neg_apply, inner_neg_left, neg_div]
  have h4 : ‖-A' t - m • projW w‖ ≤ ε := hslope t ht
  have h5 : m * (1 / 2) ≤ m * q := mul_le_mul_of_nonneg_left hq hm0
  have h6 := abs_rayleigh_sub_le (-A' t) (m • projW w) x
  rw [rayleigh_smul_projW, abs_le] at h6
  have h7 : |rayleigh (-A' t) x - m * q| ≤ ε := by
    rw [abs_le]; constructor <;> linarith [h6.1, h6.2, (abs_rayleigh_sub_le (-A' t) (m • projW w) x).trans h4]
  rw [abs_le] at h7
  linarith

/-! ### Assembly for one cell -/

lemma bsBg_eq_blkA {W Y : Plane → ℝ} {p : ℝ} (hp : 0 < p) (t : ℝ) :
    bsBg W Y (p * Real.exp t) = blkA W Y Y (Real.log p + t) := by
  rw [blkA, Real.exp_add, Real.exp_log hp]; rfl

/-- The slope statement for one cell, from `BaseHyp` on `[log p, log p + 1]`, the crossing at
`t = 0`, and the two operator-norm approximations. -/
theorem slope_of (hγ : 0 < γ) {W Y : Plane → ℝ} {p : ℝ} (hp : 0 < p) {w : L2} (hw : ‖w‖ = 1)
    {m ε ε₂ η : ℝ} (hm0 : 0 ≤ m) (hsmall : m + ε ≤ 1 / 4) (hε₂ : ε₂ ≤ 1 / 20) (hη : η ≤ 1 / 20)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, BaseHyp γ W Y Y (Real.log p + t) C₀ K)
    (hA0 : eig (bsBg W Y p) 1 = 1)
    (hdiag : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-slopeOp W Y (p * Real.exp t) - m • projW w‖ ≤ ε)
    (hneut : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ, ‖bsBg W Y (p * Real.exp t) - a • projW w‖ ≤ ε₂) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => bsBg W Y (p * Real.exp t))
      (slopeOp W Y (p * Real.exp t)) (Set.Icc 0 1) t) ∧
      ContinuousOn (fun t => slopeOp W Y (p * Real.exp t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : L2, x ≠ 0 →
        eig (bsBg W Y (p * Real.exp t)) 1 - η ≤ rayleigh (bsBg W Y (p * Real.exp t)) x →
          m / 2 - ε ≤ -rayleigh (slopeOp W Y (p * Real.exp t)) x := by
  have hfun : (fun t => bsBg W Y (p * Real.exp t)) = fun t => blkA W Y Y (Real.log p + t) := by
    funext t; exact bsBg_eq_blkA hp t
  have hexp : ∀ t, Real.exp (Real.log p + t) = p * Real.exp t := fun t => by
    rw [Real.exp_add, Real.exp_log hp]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => bsBg W Y (p * Real.exp t))
      (slopeOp W Y (p * Real.exp t)) (Set.Icc 0 1) t := by
    intro t ht
    have h := hasDerivAt_blkA_self hγ (hbase t ht)
    rw [hexp] at h
    have h2 : HasDerivAt (fun s => blkA W Y Y (Real.log p + s)) (slopeOp W Y (p * Real.exp t)) t := by
      have := h.comp_const_add (Real.log p) t
      simpa using this
    rw [hfun]
    exact h2.hasDerivWithinAt
  have hcont : ContinuousOn (fun t => slopeOp W Y (p * Real.exp t)) (Set.Icc 0 1) := by
    have h := continuousOn_slopeOp hγ (S := (fun t => Real.log p + t) '' Set.Icc 0 1)
      (fun s hs => by obtain ⟨t, ht, rfl⟩ := hs; exact hbase t ht)
    have h2 := h.comp (continuous_const.add continuous_id).continuousOn
      (Set.mapsTo_image _ _)
    refine h2.congr fun t _ => ?_
    show slopeOp W Y (p * Real.exp t) = slopeOp W Y (Real.exp (Real.log p + id t))
    rw [id, hexp]
  refine ⟨hderiv, hcont, ?_⟩
  have hA0' : eig ((fun t => bsBg W Y (p * Real.exp t)) 0) 1 = 1 := by simpa using hA0
  exact slope_core hw hm0 hsmall hε₂ hη hderiv hA0' hdiag hneut

end FarSlope

end LTFixedRank
