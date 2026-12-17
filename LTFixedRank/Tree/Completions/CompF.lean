import LTFixedRank.Tree.Completions.Inertia

/-!
# The diagonal completion `f_i`: slope and separate roots

Paper, Section 6.1. `f_i = m_ii⁻¹ ⟨ζ_i, (1 - A_ii) ζ_i⟩` is minus the one-site charge matrix
`M_{{i}}`, so the stationarity of the lifts (`Good.hasDerivAt_chargeMat`) gives
`f_i' = -m_ii⁻¹ ⟨A_ii' ζ_i, ζ_i⟩`. With `(diagder)` `A_ii' = -(μ_i/2π)|w_i⟩⟨w_i| + o(γ)`,
`⟨w_i, ζ_i⟩ = 1` and `‖ζ_i‖ ≤ 2` this is `1 + o(1)`. Differentiating the stationarity relation
`Q (1 - A) ζ = 0` gives `ζ' = N⁻¹ Q A' ζ`, hence `‖ζ'‖ = O(γ)` and, with `‖A''‖ = O(γ)` and
`m_ii⁻¹ = O(1/γ)`, `f_i'' = O(1)`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

namespace CompFAux

variable {w : L2} (hw : ‖w‖ = 1)
include hw

omit hw in
theorem neutralProj_apply' (x : L2) : neutralProj w x = x - ⟪w, x⟫_ℝ • w := rfl

theorem norm_neutralProj_le' : ‖neutralProj w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖neutralProj w x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have e : ‖x‖ ^ 2 = ‖neutralProj w x‖ ^ 2 + ⟪w, x⟫_ℝ ^ 2 := by
      have hx : x = neutralProj w x + ⟪w, x⟫_ℝ • w := by rw [neutralProj_apply']; abel
      conv_lhs => rw [hx]
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm w (neutralProj w x),
        inner_neutralProj_right hw, norm_smul, hw]
      simp
    rw [e]; nlinarith [sq_nonneg ⟪w, x⟫_ℝ]
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem neutralOp_eq' (B : L2 →L[ℝ] L2) :
    neutralOp w B = 1 - neutralProj w ∘L B ∘L neutralProj w := by
  have hQ := neutralProj_mul_self hw
  have h1 : rankOneOp w w = 1 - neutralProj w := by
    rw [neutralProj, ← ContinuousLinearMap.one_def, sub_sub_cancel]
  simp only [neutralOp, h1]
  change neutralProj w * (1 - B) * neutralProj w + (1 - neutralProj w) = 1 - neutralProj w * B * neutralProj w
  rw [mul_sub, mul_one, sub_mul, hQ]; abel

omit hw in
/-- `‖N⁻¹ y‖ ≤ 2 ‖y‖` for `N = 1 - X`, `‖X‖ ≤ 1/2`. -/
theorem norm_inverse_apply_le {N X : L2 →L[ℝ] L2} (hN : N = 1 - X) (hX : ‖X‖ ≤ 1 / 2) (y : L2) :
    ‖Ring.inverse N y‖ ≤ 2 * ‖y‖ := by
  have hu : IsUnit N := by
    rw [hN]; exact (Units.oneSub X (by linarith)).isUnit
  set z := Ring.inverse N y
  have hz : N z = y := by
    change (N * Ring.inverse N) y = y
    rw [Ring.mul_inverse_cancel _ hu]; rfl
  have h1 : ‖X z‖ ≤ 1 / 2 * ‖z‖ := (X.le_opNorm z).trans (mul_le_mul_of_nonneg_right hX
    (norm_nonneg _))
  have h2 : ‖z‖ ≤ ‖N z‖ + ‖X z‖ := by
    have : z = N z + X z := by rw [hN]; simp
    calc ‖z‖ = ‖N z + X z‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  rw [hz] at h2
  linarith

end CompFAux

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable (P : TreeNode C)

open SiteSpace CompFAux

/-- `f_i = -(M_{{i}})_{ii}`: the one-site column vanishes. -/
theorem compF_eq_neg_chargeMat (n : ℕ) (i : Fin F.q) (s : ℝ) :
    P.compF n i s = -P.chargeMat n {i} s ⟨i, Finset.mem_singleton_self i⟩
      ⟨i, Finset.mem_singleton_self i⟩ := by
  have hcol : P.column n {i} i s = 0 := by
    unfold column
    rw [show (fun k : Fin F.q => if k ∈ ({i} : Finset (Fin F.q)) ∧ k ≠ i then
      neutralProj (P.hyp.w n k) (P.hyp.A n k i s (P.zeta n i s)) else 0) = fun _ => 0 by
        funext k; rw [if_neg]; rintro ⟨h1, h2⟩; exact h2 (Finset.mem_singleton.1 h1)]
    exact map_zero _
  simp [chargeMat, compE, hcol]

theorem lift_singleton (n : ℕ) (i : Fin F.q) (s : ℝ) :
    P.lift n {i} i s = (P.sw n i)⁻¹ • sing i (P.zeta n i s) := by
  have hcol : P.column n {i} i s = 0 := by
    unfold column
    rw [show (fun k : Fin F.q => if k ∈ ({i} : Finset (Fin F.q)) ∧ k ≠ i then
      neutralProj (P.hyp.w n k) (P.hyp.A n k i s (P.zeta n i s)) else 0) = fun _ => 0 by
        funext k; rw [if_neg]; rintro ⟨h1, h2⟩; exact h2 (Finset.mem_singleton.1 h1)]
    exact map_zero _
  rw [lift, hcol, map_zero, add_zero]

theorem blockOp_singleton_sing (A : Fin F.q → Fin F.q → L2 →L[ℝ] L2) (i : Fin F.q) (v : L2) :
    blockOp A {i} (sing i v) = sing i (A i i v) := by
  rw [blockOp_eq_sum, Finset.sum_singleton, Finset.sum_singleton, sing_apply, if_pos rfl]

omit P in
theorem differentiableAt_deriv_A {P : TreeNode C} {n : ℕ} {i k : Fin F.q} {U : Set ℝ}
    (hU : ContDiffOn ℝ ⊤ (P.hyp.A n i k) U) (hUo : IsOpen U) {t : ℝ} (htU : t ∈ U) :
    DifferentiableAt ℝ (deriv (P.hyp.A n i k)) t := by
  have h1 : ContDiffOn ℝ 1 (deriv (P.hyp.A n i k)) U :=
    hU.deriv_of_isOpen hUo le_top
  exact (h1.differentiableOn one_ne_zero t htU).differentiableAt (hUo.mem_nhds htU)

omit P in
theorem smoothAt_singleton {P : TreeNode C} {n : ℕ} {i : Fin F.q} {U : Set ℝ}
    (hU : ContDiffOn ℝ ⊤ (P.hyp.A n i i) U) (hUo : IsOpen U) {t : ℝ} (htU : t ∈ U) :
    P.SmoothAt n {i} t := fun i' hi' k hk => by
  rw [Finset.mem_singleton] at hi' hk
  subst hi' hk
  exact hU.contDiffAt (hUo.mem_nhds htU)

variable {P}

theorem sw_sq {n : ℕ} {i : Fin F.q} (hμ : 0 < P.hyp.μ n i) :
    (P.sw n i)⁻¹ * (P.sw n i)⁻¹ = (chargeWeight (P.hyp.μ n) i i)⁻¹ := by
  rw [← mul_inv, sw, Real.mul_self_sqrt]
  unfold chargeWeight
  positivity

theorem chargeWeight_self {n : ℕ} {i : Fin F.q} (hμ : 0 < P.hyp.μ n i) :
    chargeWeight (P.hyp.μ n) i i = P.hyp.μ n i / (2 * Real.pi) := by
  unfold chargeWeight
  rw [Real.sqrt_mul_self hμ.le]

/-- The slope of `f_i` at a good point: `f_i' = -m_ii⁻¹ ⟨A_ii' ζ_i, ζ_i⟩`. -/
theorem hasDerivAt_compF {n : ℕ} {i : Fin F.q} {t : ℝ} (hG : P.Good n {i} t)
    (hD : P.SmoothAt n {i} t) :
    HasDerivAt (P.compF n i) (-(chargeWeight (P.hyp.μ n) i i)⁻¹ *
      ⟪deriv (P.hyp.A n i i) t (P.zeta n i t), P.zeta n i t⟫_ℝ) t := by
  have hi : i ∈ ({i} : Finset (Fin F.q)) := Finset.mem_singleton_self i
  have h := (hG.hasDerivAt_chargeMat hD ⟨i, hi⟩ ⟨i, hi⟩).neg
  have e : (-fun s => P.chargeMat n {i} s ⟨i, hi⟩ ⟨i, hi⟩) = P.compF n i := by
    funext s; rw [compF_eq_neg_chargeMat]; rfl
  rw [e] at h
  convert h using 1
  rw [lift_singleton, map_smul, blockOp_singleton_sing, inner_smul_left, inner_smul_right,
    inner_sing_left, sing_apply, if_pos rfl, conj_trivial, ← mul_assoc, sw_sq (hG.mass i hi)]
  ring

/-- Stationarity: `ζ' = N⁻¹ Q A' ζ`, hence `‖ζ'‖ ≤ 2 ‖A'‖ ‖ζ‖`. -/
theorem norm_deriv_zeta_le {n : ℕ} {i : Fin F.q} {t : ℝ} (hG : P.Good n {i} t)
    (hD : P.SmoothAt n {i} t) (hX : ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t ∘L neutralProj (P.hyp.w n i)‖ ≤ 1 / 2) :
    ‖deriv (fun s => P.zeta n i s) t‖ ≤
      2 * (‖deriv (P.hyp.A n i i) t‖ * ‖P.zeta n i t‖) := by
  have hi : i ∈ ({i} : Finset (Fin F.q)) := Finset.mem_singleton_self i
  have hw := P.hyp.norm_w n i
  set w := P.hyp.w n i
  set Q := neutralProj w
  have hζd := (differentiableAt_zeta hD hi (hG.isUnit_site hi)).hasDerivAt
  set ζ' := deriv (fun s => P.zeta n i s) t
  have hAd := (differentiableAt_A hD hi hi).hasDerivAt
  -- `Q (ζ - A ζ) = 0` near `t`
  have h1 : HasDerivAt (fun s => Q (P.zeta n i s - P.hyp.A n i i s (P.zeta n i s)))
      (Q (ζ' - (deriv (P.hyp.A n i i) t (P.zeta n i t) + P.hyp.A n i i t ζ'))) t :=
    Q.hasFDerivAt.comp_hasDerivAt t (hζd.sub (hAd.clm_apply hζd))
  have h1' : HasDerivAt (fun s => Q (P.zeta n i s - P.hyp.A n i i s (P.zeta n i s))) 0 t := by
    refine (hasDerivAt_const t (0 : L2)).congr_of_eventuallyEq ?_
    filter_upwards [hG.eventually_nhds hD] with s hs
    exact neutralProj_one_sub_compVec hw (hs.isUnit_site hi)
  have hQ : Q (ζ' - (deriv (P.hyp.A n i i) t (P.zeta n i t) + P.hyp.A n i i t ζ')) = 0 :=
    h1.unique h1'
  -- `⟨w, ζ⟩ = 1` near `t`
  have h2 : HasDerivAt (fun s => ⟪w, P.zeta n i s⟫_ℝ) ⟪w, ζ'⟫_ℝ t :=
    (hasDerivAt_const t w).inner ℝ hζd |>.congr_deriv (by simp)
  have h2' : HasDerivAt (fun s => ⟪w, P.zeta n i s⟫_ℝ) 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hG.eventually_nhds hD] with s hs
    exact hs.zeta_charge hi
  have hwζ : ⟪w, ζ'⟫_ℝ = 0 := h2.unique h2'
  have hQζ : Q ζ' = ζ' := by
    rw [neutralProj_apply', hwζ, zero_smul, sub_zero]
  -- `N ζ' = Q A' ζ`
  set N := neutralOp w (P.hyp.A n i i t)
  have hN : N ζ' = Q (deriv (P.hyp.A n i i) t (P.zeta n i t)) := by
    have e : N ζ' = Q (ζ' - P.hyp.A n i i t ζ') := by
      simp only [N, neutralOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      rw [hQζ]
      change Q (ζ' - P.hyp.A n i i t ζ') + rankOneOp w w ζ' = _
      rw [show rankOneOp w w ζ' = ⟪w, ζ'⟫_ℝ • w from rfl, hwζ, zero_smul, add_zero]
    rw [e]
    have : Q (ζ' - P.hyp.A n i i t ζ') =
        Q (ζ' - (deriv (P.hyp.A n i i) t (P.zeta n i t) + P.hyp.A n i i t ζ')) +
          Q (deriv (P.hyp.A n i i) t (P.zeta n i t)) := by
      rw [← map_add]; congr 1; abel
    rw [this, hQ, zero_add]
  have hu := hG.isUnit_site hi
  have hζ'eq : ζ' = Ring.inverse N (Q (deriv (P.hyp.A n i i) t (P.zeta n i t))) := by
    rw [← hN]
    change ζ' = (Ring.inverse N * N) ζ'
    rw [Ring.inverse_mul_cancel _ hu]; rfl
  rw [hζ'eq]
  refine (norm_inverse_apply_le (neutralOp_eq' hw _) hX _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖Q (deriv (P.hyp.A n i i) t (P.zeta n i t))‖
      ≤ ‖Q‖ * ‖deriv (P.hyp.A n i i) t (P.zeta n i t)‖ := Q.le_opNorm _
    _ ≤ 1 * (‖deriv (P.hyp.A n i i) t‖ * ‖P.zeta n i t‖) :=
        mul_le_mul (norm_neutralProj_le' hw) ((deriv (P.hyp.A n i i) t).le_opNorm _)
          (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `‖ζ‖ ≤ 1 + 2 ‖Q A‖`. -/
theorem norm_zeta_le {n : ℕ} {i : Fin F.q} {t : ℝ}
    (hX : ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t ∘L neutralProj (P.hyp.w n i)‖ ≤ 1 / 2) :
    ‖P.zeta n i t‖ ≤ 1 + 2 * ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t‖ := by
  have hw := P.hyp.norm_w n i
  unfold zeta compVec
  refine (norm_add_le _ _).trans ?_
  rw [hw]
  refine add_le_add le_rfl ((norm_inverse_apply_le (neutralOp_eq' hw _) hX _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have := (neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t).le_opNorm (P.hyp.w n i)
  rw [hw, mul_one] at this
  exact this

/-- The second derivative of `f_i` at a good point. -/
theorem deriv_deriv_compF {n : ℕ} {i : Fin F.q} {t : ℝ} (hG : P.Good n {i} t) {U : Set ℝ}
    (hU : ContDiffOn ℝ ⊤ (P.hyp.A n i i) U) (hUo : IsOpen U) (htU : t ∈ U) :
    deriv (deriv (P.compF n i)) t = -(chargeWeight (P.hyp.μ n) i i)⁻¹ *
      (⟪deriv (P.hyp.A n i i) t (P.zeta n i t), deriv (fun s => P.zeta n i s) t⟫_ℝ +
        ⟪deriv (deriv (P.hyp.A n i i)) t (P.zeta n i t) +
          deriv (P.hyp.A n i i) t (deriv (fun s => P.zeta n i s) t), P.zeta n i t⟫_ℝ) := by
  have hi : i ∈ ({i} : Finset (Fin F.q)) := Finset.mem_singleton_self i
  have hD := smoothAt_singleton hU hUo htU
  have hζd := (differentiableAt_zeta hD hi (hG.isUnit_site hi)).hasDerivAt
  have hA'd := (differentiableAt_deriv_A hU hUo htU).hasDerivAt
  have hg : HasDerivAt (fun s => -(chargeWeight (P.hyp.μ n) i i)⁻¹ *
      ⟪deriv (P.hyp.A n i i) s (P.zeta n i s), P.zeta n i s⟫_ℝ)
      (-(chargeWeight (P.hyp.μ n) i i)⁻¹ *
        (⟪deriv (P.hyp.A n i i) t (P.zeta n i t), deriv (fun s => P.zeta n i s) t⟫_ℝ +
          ⟪deriv (deriv (P.hyp.A n i i)) t (P.zeta n i t) +
            deriv (P.hyp.A n i i) t (deriv (fun s => P.zeta n i s) t), P.zeta n i t⟫_ℝ)) t :=
    ((hA'd.clm_apply hζd).inner ℝ hζd).const_mul _
  rw [← hg.deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hG.eventually_nhds hD, hUo.mem_nhds htU] with s hs hsU
  exact (hasDerivAt_compF hs (smoothAt_singleton hU hUo hsU)).deriv

/-- The slope estimate at one point. -/
theorem abs_slope_sub_one_le {A' R : L2 →L[ℝ] L2} {w ζ : L2} {m γ ε : ℝ} (hm : 0 < m)
    (hmγ : γ ≤ m) (hγ : 0 < γ) (hε : 0 ≤ ε) (hA' : A' = R - m • rankOneOp w w)
    (hc : ⟪w, ζ⟫_ℝ = 1) (hR : ‖R‖ ≤ ε / 4 * γ) (hζ : ‖ζ‖ ≤ 2) :
    |-m⁻¹ * ⟪A' ζ, ζ⟫_ℝ - 1| ≤ ε := by
  have hexp : ⟪A' ζ, ζ⟫_ℝ = ⟪R ζ, ζ⟫_ℝ - m := by
    rw [hA', ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
      real_inner_smul_left, show rankOneOp w w ζ = ⟪w, ζ⟫_ℝ • w from rfl, real_inner_smul_left,
      hc]
    ring
  rw [hexp]
  have h1 : -m⁻¹ * (⟪R ζ, ζ⟫_ℝ - m) - 1 = -(m⁻¹ * ⟪R ζ, ζ⟫_ℝ) := by
    field_simp; ring
  rw [h1, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hm)]
  have h2 : |⟪R ζ, ζ⟫_ℝ| ≤ ε / 4 * γ * 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := R.le_opNorm ζ
    have h4 : ‖R‖ * ‖ζ‖ * ‖ζ‖ ≤ (ε / 4 * γ) * 2 * 2 := by
      have := norm_nonneg ζ
      have := norm_nonneg R
      have : 0 ≤ ε / 4 * γ := by positivity
      calc ‖R‖ * ‖ζ‖ * ‖ζ‖ ≤ (ε / 4 * γ) * ‖ζ‖ * ‖ζ‖ := by gcongr
        _ ≤ (ε / 4 * γ) * 2 * 2 := by gcongr
    nlinarith [norm_nonneg ζ]
  have hminv : m⁻¹ * γ ≤ 1 := by rw [inv_mul_le_iff₀ hm]; linarith
  calc m⁻¹ * |⟪R ζ, ζ⟫_ℝ| ≤ m⁻¹ * (ε / 4 * γ * 4) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 hm).le
    _ = ε * (m⁻¹ * γ) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hminv hε
    _ = ε := mul_one ε

/-- The curvature estimate at one point. -/
theorem abs_curv_le {A' A'' : L2 →L[ℝ] L2} {ζ ζ' : L2} {m γ Kb : ℝ} (hm : 0 < m)
    (hmγ : γ ≤ m) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKb0 : 0 ≤ Kb) (hA'n : ‖A'‖ ≤ Kb * γ)
    (hA''n : ‖A''‖ ≤ Kb * γ) (hζ : ‖ζ‖ ≤ 2) (hζ' : ‖ζ'‖ ≤ 2 * (‖A'‖ * ‖ζ‖)) :
    |-m⁻¹ * (⟪A' ζ, ζ'⟫_ℝ + ⟪A'' ζ + A' ζ', ζ⟫_ℝ)| ≤ 4 * |Kb| + 16 * Kb ^ 2 := by
  have hA'0 := norm_nonneg A'
  have hA''0 := norm_nonneg A''
  have hζ0 := norm_nonneg ζ
  have hζ'0 := norm_nonneg ζ'
  have hb1 : |⟪A'' ζ + A' ζ', ζ⟫_ℝ| ≤ ‖A''‖ * ‖ζ‖ * ‖ζ‖ + ‖A'‖ * ‖ζ'‖ * ‖ζ‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := norm_add_le (A'' ζ) (A' ζ')
    have h3 := A''.le_opNorm ζ
    have h4 := A'.le_opNorm ζ'
    have : ‖A'' ζ + A' ζ'‖ ≤ ‖A''‖ * ‖ζ‖ + ‖A'‖ * ‖ζ'‖ := by linarith
    nlinarith
  have hb2 : |⟪A' ζ, ζ'⟫_ℝ| ≤ ‖A'‖ * ‖ζ‖ * ‖ζ'‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A'.le_opNorm ζ) hζ'0)
  have hζ'2 : ‖ζ'‖ ≤ 4 * ‖A'‖ := by
    have := mul_le_mul_of_nonneg_left hζ hA'0
    linarith
  have hz2 : ‖ζ‖ * ‖ζ‖ ≤ 4 := by nlinarith
  have e1 : ‖A''‖ * ‖ζ‖ * ‖ζ‖ ≤ 4 * ‖A''‖ := by
    rw [mul_assoc]; nlinarith [mul_le_mul_of_nonneg_left hz2 hA''0]
  have hzz : ‖ζ'‖ * ‖ζ‖ ≤ 8 * ‖A'‖ := by
    have h1 := mul_le_mul hζ'2 hζ hζ0 (by positivity)
    linarith
  have e2 : ‖A'‖ * ‖ζ'‖ * ‖ζ‖ ≤ 8 * ‖A'‖ ^ 2 := by
    rw [mul_assoc]; nlinarith [mul_le_mul_of_nonneg_left hzz hA'0]
  have e3 : ‖A'‖ * ‖ζ‖ * ‖ζ'‖ ≤ 8 * ‖A'‖ ^ 2 := by
    rw [mul_assoc, mul_comm ‖ζ‖]; nlinarith [mul_le_mul_of_nonneg_left hzz hA'0]
  have e4 : ‖A'‖ ^ 2 ≤ (Kb * γ) ^ 2 := pow_le_pow_left₀ hA'0 hA'n 2
  have hsum : |⟪A' ζ, ζ'⟫_ℝ + ⟪A'' ζ + A' ζ', ζ⟫_ℝ| ≤ 4 * (Kb * γ) + 16 * (Kb * γ) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    nlinarith
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hm)]
  have hminv : m⁻¹ * γ ≤ 1 := by rw [inv_mul_le_iff₀ hm]; linarith
  have hm0 : 0 ≤ m⁻¹ * γ := by positivity
  calc m⁻¹ * |⟪A' ζ, ζ'⟫_ℝ + ⟪A'' ζ + A' ζ', ζ⟫_ℝ|
      ≤ m⁻¹ * (4 * (Kb * γ) + 16 * (Kb * γ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.2 hm).le
    _ = (m⁻¹ * γ) * (4 * Kb + 16 * Kb ^ 2 * γ) := by ring
    _ ≤ 1 * (4 * Kb + 16 * Kb ^ 2 * 1) := by
        apply mul_le_mul hminv _ (by positivity) zero_le_one
        nlinarith [sq_nonneg Kb]
    _ ≤ 4 * |Kb| + 16 * Kb ^ 2 := by rw [abs_of_nonneg hKb0]; linarith

variable (P)

/-- Local stationarity: `f_i' = 1 + o(1)` and `|f_i''| ≤ C` on the window. -/
theorem compF_deriv (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∃ K : ℝ, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ S, |deriv (P.compF n i) t - 1| ≤ ε ∧ |deriv (deriv (P.compF n i)) t| ≤ K := by
  obtain ⟨Kb, hKb⟩ := P.hyp.bounds
  refine ⟨4 * |Kb| + 16 * Kb ^ 2, fun ε hε => ?_⟩
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ S, ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      P.Good n {i} t := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact eventually_good P {i} (Finset.singleton_subset_iff.2 (hS hi))
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ S, 2 * Real.pi * T.γ n ≤ P.hyp.μ n i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(P.hyp.mass i (hS hi)).eventually (lt_mem_nhds (show (-1 / 2 : ℝ) < 0 by
      norm_num))] with n hn
    have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
    have h1 : -1 / 2 + 1 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
    rw [lt_div_iff₀ hg] at h1
    linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim (Iic_mem_nhds one_pos)
  filter_upwards [hgood, P.hyp.neutral (1 / 4) (by norm_num), P.hyp.diag_deriv (ε / 4)
    (by positivity), hKb, hmass, hγ1, P.hyp.smooth] with n hgood hneu hdd hKb hmass hγ1 hsm t ht i hi
  have hG := hgood i hi t ht
  obtain ⟨U, hUo, hsU, hsmU⟩ := hsm
  have hU := hsmU i (hS hi) i (hS hi)
  have hD := smoothAt_singleton hU hUo (hsU ht)
  have hγ := T.γ_pos n
  have hi' : i ∈ ({i} : Finset (Fin F.q)) := Finset.mem_singleton_self i
  have hμ : 0 < P.hyp.μ n i := hG.mass i hi'
  have hw := P.hyp.norm_w n i
  set w := P.hyp.w n i
  set A := P.hyp.A n i i t
  set A' := deriv (P.hyp.A n i i) t
  set A'' := deriv (deriv (P.hyp.A n i i)) t
  set ζ := P.zeta n i t
  set ζ' := deriv (fun s => P.zeta n i s) t
  set m := chargeWeight (P.hyp.μ n) i i
  have hm : m = P.hyp.μ n i / (2 * Real.pi) := chargeWeight_self hμ
  have hmγ : T.γ n ≤ m := by
    rw [hm, le_div_iff₀ (by positivity)]; linarith [hmass i hi]
  have hm0 : 0 < m := lt_of_lt_of_le hγ hmγ
  have hminv : m⁻¹ * T.γ n ≤ 1 := by
    rw [inv_mul_le_iff₀ hm0]; linarith
  -- norms
  have hQA : ‖neutralProj w ∘L A‖ ≤ 1 / 4 := hneu t ht i (hS hi)
  have hX : ‖neutralProj w ∘L A ∘L neutralProj w‖ ≤ 1 / 2 := by
    rw [← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := norm_neutralProj_le' hw
    nlinarith [norm_nonneg (neutralProj w ∘L A)]
  have hζ : ‖ζ‖ ≤ 2 := by
    have := norm_zeta_le (P := P) (n := n) (i := i) (t := t) hX
    linarith
  have hζ' : ‖ζ'‖ ≤ 2 * (‖A'‖ * ‖ζ‖) := norm_deriv_zeta_le hG hD hX
  have hKbt := hKb t ht i (hS hi) i (hS hi)
  rw [iteratedDeriv_one] at hKbt
  have hA2 : iteratedDeriv 2 (P.hyp.A n i i) = deriv (deriv (P.hyp.A n i i)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hA2] at hKbt
  have hA'n : ‖A'‖ ≤ Kb * T.γ n := by linarith [norm_nonneg A'']
  have hA''n : ‖A''‖ ≤ Kb * T.γ n := by linarith [norm_nonneg A']
  have hKb0 : 0 ≤ Kb := by
    have : 0 ≤ Kb * T.γ n := (norm_nonneg A').trans hA'n
    exact nonneg_of_mul_nonneg_left this hγ
  constructor
  · rw [(hasDerivAt_compF hG hD).deriv]
    refine abs_slope_sub_one_le hm0 hmγ hγ hε.le (R := A' + m • rankOneOp w w) (by abel)
      (hG.zeta_charge hi') ?_ hζ
    rw [hm]; exact hdd t ht i (hS hi)
  · rw [deriv_deriv_compF hG hU hUo (hsU ht)]
    exact abs_curv_le hm0 hmγ hγ hγ1 hKb0 hA'n hA''n hζ hζ'


variable {P} in
/-- At a good point where the diagonal block has the eigenvalue `1`, `f_i = 0`. -/
theorem compF_eq_zero_of_fixed {n : ℕ} {i : Fin F.q} {t : ℝ} (hG : P.Good n {i} t) {v : L2}
    (hv0 : v ≠ 0) (hv : P.hyp.A n i i t v = v) : P.compF n i t = 0 := by
  have hi : i ∈ ({i} : Finset (Fin F.q)) := Finset.mem_singleton_self i
  set x := sing i v
  have hx0 : x ≠ 0 := by
    intro h
    apply hv0
    have := congrArg (fun y : SiteSpace F.q => y i) h
    simpa [x, sing_apply] using this
  have hmem : x ∈ (LinearMap.ker ((1 - blockOp (fun i k => P.hyp.A n i k t) {i} :
        SiteSpace F.q →L[ℝ] SiteSpace F.q) : SiteSpace F.q →ₗ[ℝ] SiteSpace F.q) ⊓
      ⨅ k ∈ ({i} : Finset (Fin F.q))ᶜ, LinearMap.ker ((PiLp.proj 2 (fun _ : Fin F.q => L2) k :
        SiteSpace F.q →L[ℝ] L2) : SiteSpace F.q →ₗ[ℝ] L2)) := by
    rw [mem_crossSpace]
    refine ⟨?_, fun k hk => ?_⟩
    · change x - blockOp (fun i k => P.hyp.A n i k t) {i} x = 0
      rw [blockOp_singleton_sing, hv, sub_self]
    · rw [sing_apply, if_neg (fun h : k = i => hk (h ▸ hi))]
  rw [hG.crossSpace_eq] at hmem
  obtain ⟨a, ha, hax⟩ := hmem
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply] at ha
  have ha0 : a ⟨i, hi⟩ ≠ 0 := by
    intro h0
    have : a = 0 := by
      funext k
      obtain ⟨k, hk⟩ := k
      rw [Finset.mem_singleton] at hk
      subst hk
      exact h0
    rw [this, map_zero] at hax
    exact hx0 hax.symm
  have h1 := congrFun ha ⟨i, hi⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique] at h1
  have hdef : (⟨i, hi⟩ : ({i} : Finset (Fin F.q))) = default := Subsingleton.elim _ _
  rw [← hdef] at h1
  simp only [Pi.zero_apply] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_right ha0
  rw [compF_eq_neg_chargeMat]
  rw [h2, neg_zero]

variable {P} in
/-- `f_i(log p_i) = 0` once `log p_i` lies in the window. -/
theorem compF_sep_of_window (hwin : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
    Real.log (P.sep n i) ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n)) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, P.compF n i (Real.log (P.sep n i)) = 0 := by
  have hgood : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      P.Good n {i} t := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact eventually_good P {i} (Finset.singleton_subset_iff.2 hi)
  filter_upwards [hgood, hwin, P.hyp.sep_cross] with n hgood hwin hsep i hi
  set t := Real.log (P.sep n i)
  have hG := hgood i hi t (hwin i hi)
  set A := P.hyp.A n i i t
  have hsymm : A.IsSymmetric := fun x y => by
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    exact P.hyp.symm n i i t x y
  have h1 : eig A 1 = 1 := hsep i hi
  obtain ⟨D⟩ := exists_eigenData_of_eig_pos hsymm (P.hyp.compact n i i t)
    (by rw [h1]; exact one_pos)
  have hlam : D.lam 0 = 1 := by rw [← D.eig_eq (Nat.zero_lt_one), h1]
  have hv : A (D.e 0) = D.e 0 := by rw [D.eigen 0 Nat.zero_lt_one, hlam, one_smul]
  have hv0 : D.e 0 ≠ 0 := by
    intro h
    have := D.norm_e (Nat.zero_lt_one)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact compF_eq_zero_of_fixed hG hv0 hv

/-- The diagonal completion vanishes at the separate root. -/
theorem compF_sep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
    P.compF n i (Real.log (P.sep n i)) = 0 :=
  P.compF_sep_of_window (P.hyp.sep_window.mono fun _ h i hi => h i hi)

end TreeNode

end LTFixedRank
