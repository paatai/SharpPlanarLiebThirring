import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# Band gaps: positivity of `𝒰ᵀ𝒰` and the exterior data of a band

At real `x` the quadratic form of `𝒰ᵀ𝒰` is a sum of squared norms of indicator restrictions of
the gradient combinations, with nonnegative weights, plus `Σ c_i² 𝒯_i`; hence `‖𝒰c‖² ≥ 0`. The
weight `q`, the function `θ`, the potential `Z_κ` and the residual of a band are measurable,
nonnegative and bounded, and `α² = 1 + τ/10`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2C)

/-! ### Multiplication by an indicator -/

section Indicator

theorem ugram_norm_indicator_le (A : Set Plane) (ξ : Plane) :
    ‖A.indicator (fun _ => (1 : ℂ)) ξ‖ ≤ 1 := by
  by_cases h : ξ ∈ A
  · rw [Set.indicator_of_mem h, norm_one]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact zero_le_one

/-- Multiplication by an indicator is idempotent. -/
theorem ugram_indMulC_comp_self (A : Set Plane) : indMulC A ∘L indMulC A = indMulC A := by
  unfold indMulC
  by_cases hm : Measurable (A.indicator fun _ => (1 : ℂ))
  · rw [mulL2C_comp_mulL2C hm (ugram_norm_indicator_le A) hm (ugram_norm_indicator_le A)]
    congr 1
    funext ξ
    by_cases h : ξ ∈ A
    · rw [Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, mul_zero]
  · rw [ElimCol.mulL2C_of_not fun h => hm h.1, ContinuousLinearMap.zero_comp]

/-- Multiplication by an indicator is self-adjoint. -/
theorem ugram_adjoint_indMulC (A : Set Plane) :
    ContinuousLinearMap.adjoint (indMulC A) = indMulC A := by
  unfold indMulC
  rw [adjoint_mulL2C]
  congr 1
  funext ξ
  by_cases h : ξ ∈ A
  · rw [Set.indicator_of_mem h, map_one]
  · rw [Set.indicator_of_notMem h, map_zero]

/-- `Re ⟪u, 1_A u⟫ = ‖1_A u‖² ≥ 0`. -/
theorem ugram_re_inner_indMulC_nonneg (A : Set Plane) (u : L2C) :
    0 ≤ (⟪u, indMulC A u⟫_ℂ).re := by
  have h : ⟪u, indMulC A u⟫_ℂ = ⟪indMulC A u, indMulC A u⟫_ℂ := by
    conv_lhs => rw [← ugram_indMulC_comp_self A]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ugram_adjoint_indMulC]
  rw [h]
  exact inner_self_nonneg (𝕜 := ℂ) (x := indMulC A u)

/-- `‖1_A‖ ≤ 1` as an operator on `L²`. -/
theorem ugram_norm_indMulC_le (A : Set Plane) : ‖indMulC A‖ ≤ 1 := by
  by_cases hm : Measurable (A.indicator fun _ => (1 : ℂ))
  · exact norm_mulL2C_le hm (ugram_norm_indicator_le A)
  · rw [indMulC, ElimCol.mulL2C_of_not fun h => hm h.1, norm_zero]
    exact zero_le_one

/-- The series `Σ_j e^{−9000j} ⟪u, 1_{A_j} v⟫` converges absolutely. -/
theorem ugram_summable (A : ℕ → Set Plane) (u v : L2C) :
    Summable fun j : ℕ => ((Real.exp (-(9000 * j)) : ℝ) : ℂ) * ⟪u, indMulC (A j) v⟫_ℂ := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos (-9000)).le
    (Real.exp_lt_one_iff.2 (by norm_num))).mul_right (‖u‖ * ‖v‖)) fun j => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
    show (j : ℝ) * -9000 = -(9000 * j) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc ‖⟪u, indMulC (A j) v⟫_ℂ‖ ≤ ‖u‖ * ‖indMulC (A j) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (1 * ‖v‖) := mul_le_mul_of_nonneg_left
        (((indMulC (A j)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (ugram_norm_indMulC_le _) (norm_nonneg _)))
        (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := by rw [one_mul]

end Indicator

/-! ### Quadratic forms with real coefficients -/

section Quad

variable {N : ℕ} (c : Fin N → ℝ)

/-- For real `c`, `Σ_kl c_k c_l Re ⟪G_k, T G_l⟫ = Re ⟪Γ, T Γ⟫` with `Γ = Σ_k c_k G_k`. -/
theorem ugram_quad_re_inner (T : L2C →L[ℂ] L2C) (G : Fin N → L2C) :
    ∑ k, ∑ l, c k * c l * (⟪G k, T (G l)⟫_ℂ).re =
      (⟪∑ k, (c k : ℂ) • G k, T (∑ k, (c k : ℂ) • G k)⟫_ℂ).re := by
  rw [map_sum, sum_inner]
  simp only [map_smul, _root_.inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `Σ_kl c_k c_l Re Σ_j e^{−9000j} ⟪G_k, 1_{A_j} G_l⟫ = Σ_j e^{−9000j} ‖1_{A_j} Γ‖² ≥ 0`. -/
theorem ugram_quad_tsum_nonneg (A : ℕ → Set Plane) (G : Fin N → L2C) :
    0 ≤ ∑ k, ∑ l, c k * c l *
      (∑' j : ℕ, ((Real.exp (-(9000 * j)) : ℝ) : ℂ) * ⟪G k, indMulC (A j) (G l)⟫_ℂ).re := by
  have h := hasSum_sum fun k (_ : k ∈ Finset.univ) => hasSum_sum fun l (_ : l ∈ Finset.univ) =>
    (Complex.hasSum_re (ugram_summable A (G k) (G l)).hasSum).mul_left (c k * c l)
  refine h.nonneg fun j => ?_
  have e : ∑ k, ∑ l, c k * c l *
      (((Real.exp (-(9000 * j)) : ℝ) : ℂ) * ⟪G k, indMulC (A j) (G l)⟫_ℂ).re =
      Real.exp (-(9000 * j)) * ∑ k, ∑ l, c k * c l * (⟪G k, indMulC (A j) (G l)⟫_ℂ).re := by
    simp only [Complex.re_ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e, ugram_quad_re_inner]
  exact mul_nonneg (Real.exp_pos _).le (ugram_re_inner_indMulC_nonneg _ _)

/-- `Σ_kl c_k c_l δ_kl s_k = Σ_k c_k² s_k ≥ 0` for `s ≥ 0`. -/
theorem ugram_quad_diag_nonneg (s : Fin N → ℝ) (hs : ∀ k, 0 ≤ s k) :
    0 ≤ ∑ k, ∑ l, c k * c l * (if k = l then s k else 0) := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_self_nonneg _) (hs k)

/-- If `M = Σ_m (A_m + B_m) + D` and the quadratic forms of `A_m`, `B_m`, `D` at `c` are
nonnegative, so is that of `M`. -/
theorem ugram_quad_split_nonneg (M D : Fin N → Fin N → ℝ) (A B : Fin 2 → Fin N → Fin N → ℝ)
    (hM : ∀ k l, M k l = ∑ m : Fin 2, (A m k l + B m k l) + D k l)
    (hA : ∀ m, 0 ≤ ∑ k, ∑ l, c k * c l * A m k l)
    (hB : ∀ m, 0 ≤ ∑ k, ∑ l, c k * c l * B m k l)
    (hD : 0 ≤ ∑ k, ∑ l, c k * c l * D k l) : 0 ≤ ∑ k, ∑ l, c k * c l * M k l := by
  have e : ∑ k, ∑ l, c k * c l * M k l = ∑ m : Fin 2, (∑ k, ∑ l, c k * c l * A m k l +
      ∑ k, ∑ l, c k * c l * B m k l) + ∑ k, ∑ l, c k * c l * D k l := by
    simp only [hM, Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]
  rw [e]
  exact add_nonneg (Finset.sum_nonneg fun m _ => add_nonneg (hA m) (hB m)) hD

end Quad

section UGram

variable {ι : Type*} [Fintype ι] (S : BandSites ι) (κc : BandConsts)

omit [Fintype ι] in
/-- `𝒯_i ≥ 0`. -/
theorem ugram_srcErr_nonneg (i : ι) : 0 ≤ S.srcErr i :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **`𝒰ᵀ𝒰` is positive semidefinite on real vectors.** At real `x`, with
`Γ_m = Σ_k c_k ∂_m u_k(x)`, the quadratic form is
`Σ_m (‖1_{Ω_*} Γ_m‖² + Σ_l e^{−9000l} ‖1_{Ω_l} Γ_m‖²) + Σ_k c_k² 𝒯_k ≥ 0`. -/
theorem quad_UtU_nonneg (x : ℝ) (c : Fin S.nAct → ℝ) :
    0 ≤ ∑ k, ∑ l, c k * c l * (S.UtU κc x k l).re := by
  refine ugram_quad_split_nonneg c (fun k l => (S.UtU κc x k l).re)
    (fun k l => if k = l then S.srcErr (S.site k) else 0)
    (fun m k l => (⟪S.gradCol κc m (S.site k) x,
      indMulC S.Ωs (S.gradCol κc m (S.site l) x)⟫_ℂ).re)
    (fun m k l => (∑' j : ℕ, ((Real.exp (-(9000 * j)) : ℝ) : ℂ) *
      ⟪S.gradCol κc m (S.site k) x, indMulC (S.Ωl j) (S.gradCol κc m (S.site l) x)⟫_ℂ).re)
    (fun k l => ?_) (fun m => ?_) (fun m => ugram_quad_tsum_nonneg c _ _)
    (ugram_quad_diag_nonneg c _ fun k => ugram_srcErr_nonneg S _)
  · simp only [BandSites.UtU, Matrix.of_apply, Complex.conj_ofReal, Complex.add_re,
      Complex.re_sum]
    split_ifs <;> simp
  · rw [ugram_quad_re_inner c (indMulC S.Ωs) fun k => S.gradCol κc m (S.site k) x]
    exact ugram_re_inner_indMulC_nonneg _ _

/-- `‖𝒰c‖² ≥ 0` at the active scalars `c = Φ_c f`. -/
theorem uGram_nonneg (x : ℝ) (f : BandSrc ι) : 0 ≤ S.uGram κc x f :=
  quad_UtU_nonneg S κc x (S.Φc κc x f)

end UGram

section Ext

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ CZ : ℝ}

theorem ugram_measurable_bandScale {κ : ℝ} {X : Plane → ℝ} (hX : Measurable X) :
    Measurable (Config.bandScale κ X) :=
  measurable_const.mul (hX.comp (continuous_const_smul κ⁻¹).measurable)

theorem ugram_bandScale_nonneg {κ : ℝ} {X : Plane → ℝ} (hX : ∀ y, 0 ≤ X y) (y : Plane) :
    0 ≤ Config.bandScale κ X y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg κ)) (hX _)

theorem ugram_bandScale_le {κ B : ℝ} {X : Plane → ℝ} (hX : ∀ y, X y ≤ B) (y : Plane) :
    Config.bandScale κ X y ≤ (κ ^ 2)⁻¹ * B :=
  mul_le_mul_of_nonneg_left (hX _) (inv_nonneg.2 (sq_nonneg κ))

omit [Fintype ι] in
/-- `μ_j⁰ = C_j/∫C_j ≥ 0`. -/
theorem ugram_dens_C_nonneg (j : ι) (y : Plane) : 0 ≤ dens (cfg.C g j) y :=
  div_nonneg (cfg.C_nonneg g j y) (integral_nonneg (cfg.C_nonneg g j))

theorem measurable_qb (hb : cfg.Basic g) (n : ℤ) :
    Measurable (cfg.bandSites g c₀ CZ β n).qb := by
  unfold BandSites.qb BandSites.bs fastWeight dens
  exact ugram_measurable_bandScale (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (cfg.measurable_C g hb j).div_const _))

theorem qb_nonneg (hg : 0 ≤ g) (n : ℤ) (y : Plane) : 0 ≤ (cfg.bandSites g c₀ CZ β n).qb y :=
  ugram_bandScale_nonneg (fun y => mul_nonneg hg (Finset.sum_nonneg fun j _ =>
    ugram_dens_C_nonneg cfg j y)) y

theorem qb_bdd (hb : cfg.Basic g) (n : ℤ) :
    ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).qb y ≤ B := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have key : ∀ (s : Finset ι) (y : Plane),
      fastWeight g (cfg.C g) s y ≤ |g| * ∑ j ∈ s, MV / mass (cfg.C g j) := by
    intro s y
    have hC : ∀ j, cfg.C g j y ≤ MV := fun j =>
      ((Set.indicator_le_self' (fun y _ => cfg.W_nonneg g y) y).trans
        (cfg.W_le_V g hb.V_nonneg y)).trans (hMV ⟨y, rfl⟩)
    calc fastWeight g (cfg.C g) s y = g * ∑ j ∈ s, dens (cfg.C g j) y := rfl
      _ ≤ |g| * ∑ j ∈ s, dens (cfg.C g j) y := mul_le_mul_of_nonneg_right (le_abs_self g)
          (Finset.sum_nonneg fun j _ => ugram_dens_C_nonneg cfg j y)
      _ ≤ |g| * ∑ j ∈ s, MV / mass (cfg.C g j) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hC j)
            (integral_nonneg (cfg.C_nonneg g j)))
          (abs_nonneg g)
  exact ⟨_, fun y => show Config.bandScale _ (fastWeight g (cfg.C g) _) y ≤ _ from
    ugram_bandScale_le (key _) y⟩

theorem measurable_extθ (hb : cfg.Basic g) (n : ℤ) :
    Measurable (cfg.bandSites g c₀ CZ β n).ext.θ :=
  (cfg.measurable_θ hb c₀).comp (continuous_const_smul _).measurable

theorem extθ_nonneg (n : ℤ) (y : Plane) : 0 ≤ (cfg.bandSites g c₀ CZ β n).ext.θ y :=
  cfg.θ_nonneg c₀ _

theorem extθ_bdd (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (n : ℤ) : ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).ext.θ y ≤ B :=
  ⟨_, fun _ => cfg.θ_le hg hg1 hb hh _⟩

theorem measurable_extZ (n : ℤ) : Measurable (cfg.bandSites g c₀ CZ β n).ext.Z :=
  ugram_measurable_bandScale (Finset.measurable_sum _ fun _ _ =>
    measurable_const.indicator measurableSet_ball)

theorem extZ_nonneg (hCZ : 0 ≤ CZ) (n : ℤ) (y : Plane) :
    0 ≤ (cfg.bandSites g c₀ CZ β n).ext.Z y :=
  ugram_bandScale_nonneg (fun y => Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y) y

theorem extZ_bdd (n : ℤ) : ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).ext.Z y ≤ B := by
  have h : ∀ j, ∃ M, ∀ y, cfg.Zj g CZ j y ≤ M := fun j =>
    ⟨_, fun y => indicator_const_le_abs (cfg.Vd j) _ y⟩
  choose M hM using h
  exact ⟨_, fun y => show Config.bandScale _ (fun y => ∑ j ∈ _, cfg.Zj g CZ j y) y ≤ _ from
    ugram_bandScale_le (fun y => Finset.sum_le_sum fun j _ => hM j y) y⟩

theorem measurable_resPiece (hb : cfg.Basic g) (n : ℤ) :
    Measurable (cfg.bandSites g c₀ CZ β n).resPiece :=
  ugram_measurable_bandScale (cfg.measurable_R g hb)

-- The hypothesis `cfg.Basic g` belongs to the interface; `R ≥ 0` holds for every configuration.
set_option linter.unusedVariables false in
theorem resPiece_nonneg (hb : cfg.Basic g) (n : ℤ) (y : Plane) :
    0 ≤ (cfg.bandSites g c₀ CZ β n).resPiece y :=
  ugram_bandScale_nonneg (cfg.R_nonneg g) y

theorem resPiece_bdd (hb : cfg.Basic g) (n : ℤ) :
    ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).resPiece y ≤ B := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  exact ⟨_, ugram_bandScale_le fun y => (cfg.R_le_V g hb.V_nonneg y).trans (hMV ⟨y, rfl⟩)⟩

theorem ext_α_sq (n : ℤ) : (cfg.bandSites g c₀ CZ β n).ext.α ^ 2 = 1 + Scales.τ g / 10 :=
  Real.sq_sqrt (by unfold αsq; linarith [Scales.τ_pos g])

end Ext

end LTSmallExp.Comparison.BandGaps
