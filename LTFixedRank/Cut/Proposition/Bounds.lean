import LTFixedRank.Cut.Proposition.Data
import LTFixedRank.Cut.Proposition.Asymp

/-!
# Per-index estimates of Proposition `cut`

At one index, under `Regime` (the eventual size conditions as `γ → 0`, `γT ≥ c`):

* `lintegral_Zbar_le`: `∫ Z̄_i^p ≤ εγ/c₁` from (smalladd);
* `lintegral_Zbar_tail_le`: `∫_{|X|>e^{k/γ}} Z̄_i^p ≤ α + β e^{-e^{k/γ}/8}` with
  `α = (C₁+C₂)(γ/c₁) e^{-rT_i}`, `β = C₂ γ/c₁`, from the cap and (farprice)
  (the paper's `Π_i({r_i ≥ R}) ≤ C(e^{-rT_i} + e^{-R/8})`);
* `lintegral_Wf_le_small`, `lintegral_Wf_le_far`: `∫ W_f^p ≤ εγ/c₁` and
  `∫ W_f^p ≤ (C₁+C₂)(γ/c₁) e^{-rT_C}` (the outer shell is far from every site).
-/

open MeasureTheory Metric Filter
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace LTFixedRank.Cut

namespace CutData

variable {m : ℕ} (D : CutData m) (θ σ : ℝ)

/-- The eventual size conditions used at one index. -/
structure Regime (c₁ : ℝ) : Prop where
  γ_pos : 0 < D.γ
  γ_le : D.γ ≤ 1
  Tm_nonneg : 0 ≤ D.Tm
  m_lt : (m : ℝ) - 1 < Real.exp (σ * D.Tm)
  four_le : 4 ≤ Real.exp (σ * D.Tm)
  six_le : 6 ≤ Real.exp (1 / D.γ) / 16
  inv_sq_le_exp : D.γ⁻¹ ^ 2 ≤ Real.exp (1 / D.γ)
  inv_sq_le_H : D.γ⁻¹ ^ 2 ≤ Real.exp ((θ - σ) * D.Tm) / 2
  rT_le : 2 * D.γ * D.Tm ≤ Real.exp ((θ - σ) * D.Tm) / 16
  L_ge : c₁ / D.γ ≤ D.L₁

variable {D θ σ} {ν C₁ C₂ c₁ : ℝ}

section
variable (H : D.Hyp θ σ ν C₁ C₂) (R : D.Regime θ σ c₁) (hc₁ : 0 < c₁)
  (hσ : 0 < σ) (hσθ : σ < θ) (hθσ : θ + σ ≤ 1)
include H R hc₁ hσ hσθ hθσ

lemma L_pos : 0 < D.L₁ := lt_of_lt_of_le (div_pos hc₁ R.γ_pos) R.L_ge

lemma inv_L_le : 1 / D.L₁ ≤ D.γ / c₁ := by
  have hL := L_pos H R hc₁ hσ hσθ hθσ
  rw [div_le_div_iff₀ hL hc₁, one_mul]
  have := R.L_ge
  rw [div_le_iff₀ R.γ_pos] at this
  linarith

lemma Tc_ge (i : Fin m) : D.Tm ≤ D.T (D.c θ σ i) := H.Tm_le _

lemma hsmall_all (i : Fin m) :
    ((m : ℝ) - 1) * Real.exp (-σ * D.T (cen (edgeGraph D.x D.T θ σ) D.T i)) < 1 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from i.pos)
  have hT := H.Tm_le (cen (edgeGraph D.x D.T θ σ) D.T i)
  have h1 : Real.exp (-σ * D.T (cen (edgeGraph D.x D.T θ σ) D.T i)) ≤ Real.exp (-σ * D.Tm) :=
    exp_mul_anti (by linarith) hT
  have h2 : ((m : ℝ) - 1) * Real.exp (-σ * D.Tm) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact R.m_lt
  calc ((m : ℝ) - 1) * Real.exp (-σ * D.T (cen (edgeGraph D.x D.T θ σ) D.T i))
      ≤ ((m : ℝ) - 1) * Real.exp (-σ * D.Tm) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ < 1 := h2

lemma piece_subset (i : Fin m) :
    assignSet D.x D.T θ σ D.K i ⊆ D.dom θ σ \ D.Kall := by
  have hU := iUnion_assignSet (x := D.x) (T := D.T) (θ := θ) (σ := σ) (K := D.K)
    (by linarith) (by linarith) (hsmall_all H R hc₁ hσ hσθ hθσ)
  intro y hy
  have : y ∈ ⋃ j, assignSet D.x D.T θ σ D.K j := Set.mem_iUnion.2 ⟨i, hy⟩
  rw [hU] at this
  exact this

/-- `∫ Z̄_i^p ≤ εγ/c₁` from (smalladd). -/
lemma lintegral_Zbar_le {ε : ℝ} (hε : 0 ≤ ε)
    (hsm : D.price (D.dom θ σ \ D.Kall) ≤ ENNReal.ofReal (Real.exp (2 * D.γ * D.Tm) * ε))
    (i : Fin m) :
    ∫⁻ X, ENNReal.ofReal (D.Zbar θ σ i X) ^ (1 + D.γ) ≤ ENNReal.ofReal (ε * D.γ / c₁) := by
  have hL := L_pos H R hc₁ hσ hσθ hθσ
  rw [lintegral_Zbar_pow H R.γ_pos]
  have h1 := lintegral_le_of_ePrice hL hsm
  have h2 : ∫⁻ x in assignSet D.x D.T θ σ D.K i, ENNReal.ofReal (D.V x) ^ (1 + D.γ) ≤
      ENNReal.ofReal (Real.exp (2 * D.γ * D.Tm) * ε / D.L₁) :=
    (lintegral_mono_set (piece_subset H R hc₁ hσ hσθ hθσ i)).trans h1
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hT := H.Tm_le i
  have he : Real.exp (-(2 * D.γ) * D.T i) * Real.exp (2 * D.γ * D.Tm) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [R.γ_pos]
  have hiL := inv_L_le H R hc₁ hσ hσθ hθσ
  calc Real.exp (-(2 * D.γ) * D.T i) * (Real.exp (2 * D.γ * D.Tm) * ε / D.L₁)
      = (Real.exp (-(2 * D.γ) * D.T i) * Real.exp (2 * D.γ * D.Tm)) * ε * (1 / D.L₁) := by
        ring
    _ ≤ 1 * ε * (D.γ / c₁) := by gcongr
    _ = ε * D.γ / c₁ := by ring

/-- Shell tails: `∫_{|X|>e^{k/γ}} Z̄_i^p ≤ α + β e^{-e^{k/γ}/8}`. -/
lemma lintegral_Zbar_tail_le (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (i : Fin m) (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ X in {X : Plane | Real.exp (k / D.γ) < ‖X‖},
        ENNReal.ofReal (D.Zbar θ σ i X) ^ (1 + D.γ) ≤
      ENNReal.ofReal ((C₁ + C₂) * (D.γ / c₁) * Real.exp (-(2 * D.γ) * D.T i) +
        C₂ * (D.γ / c₁) * Real.exp (-(Real.exp (k / D.γ) / 8))) := by
  have hγ := R.γ_pos
  have hL := L_pos H R hc₁ hσ hσθ hθσ
  set Rk := Real.exp (k / D.γ)
  set Hmin := Real.exp (θ * D.Tm)
  set y₀ := min Rk Hmin
  rw [lintegral_Zbar_tail H hγ i Rk]
  set E := assignSet D.x D.T θ σ D.K i ∩ {x | Rk < natDist D.x D.T i x}
  have hEm : MeasurableSet E := (measurableSet_piece H i).inter
    (measurableSet_lt measurable_const ((continuous_id.dist continuous_const).measurable.const_mul _))
  have hEK : Disjoint E D.Kall :=
    (assignSet_disjoint_compl i).mono_left Set.inter_subset_left
  have hHmin_ge : Real.exp ((θ - σ) * D.Tm) / 2 ≤ Hmin := by
    have : Real.exp ((θ - σ) * D.Tm) ≤ Hmin :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) R.Tm_nonneg)
    linarith [Real.exp_pos ((θ - σ) * D.Tm)]
  have hy₀ : D.γ⁻¹ ^ 2 ≤ y₀ := by
    refine le_min ?_ ?_
    · refine R.inv_sq_le_exp.trans (Real.exp_le_exp.2 ?_)
      rw [div_le_div_iff_of_pos_right hγ]; exact_mod_cast hk
    · exact R.inv_sq_le_H.trans hHmin_ge
  have hcapE : ∀ y ∈ E, ∀ j, y₀ ≤ natDist D.x D.T j y := by
    intro y hy j
    have hH : ∀ j, Hmin ≤ nat_H D.T θ j := fun j =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (H.Tm_le j) (by linarith))
    refine le_trans ?_ (cap hH hy.1 j)
    exact min_le_min_right _ (le_of_lt hy.2)
  have hP := H.farprice E hEm hEK y₀ hy₀ hcapE
  have hI := lintegral_le_of_ePrice hL hP
  refine (mul_le_mul_right hI _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hT := H.Tm_le i
  have hiL := inv_L_le H R hc₁ hσ hσθ hθσ
  -- `e^{-rT_i} e^{rT - y₀/8} ≤ e^{-rT_i} + e^{-R/8}`
  have hkey : Real.exp (-(2 * D.γ) * D.T i) * Real.exp (2 * D.γ * D.Tm - y₀ / 8) ≤
      Real.exp (-(2 * D.γ) * D.T i) + Real.exp (-(Rk / 8)) := by
    rw [← Real.exp_add]
    rcases le_total Rk Hmin with h | h
    · have : y₀ = Rk := min_eq_left h
      rw [this]
      have : Real.exp (-(2 * D.γ) * D.T i + (2 * D.γ * D.Tm - Rk / 8)) ≤ Real.exp (-(Rk / 8)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith [Real.exp_pos (-(2 * D.γ) * D.T i)]
    · have : y₀ = Hmin := min_eq_right h
      rw [this]
      have h8 : 2 * D.γ * D.Tm - Hmin / 8 ≤ 0 := by
        have := R.rT_le; linarith
      have : Real.exp (-(2 * D.γ) * D.T i + (2 * D.γ * D.Tm - Hmin / 8)) ≤
          Real.exp (-(2 * D.γ) * D.T i) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-(Rk / 8))]
  have hE1 := Real.exp_pos (-(2 * D.γ) * D.T i)
  have hE2 := Real.exp_pos (-(Rk / 8))
  have hgc : 0 ≤ D.γ / c₁ := by positivity
  calc Real.exp (-(2 * D.γ) * D.T i) * ((C₁ + C₂ * Real.exp (2 * D.γ * D.Tm - y₀ / 8)) / D.L₁)
      = (C₁ * Real.exp (-(2 * D.γ) * D.T i) +
          C₂ * (Real.exp (-(2 * D.γ) * D.T i) * Real.exp (2 * D.γ * D.Tm - y₀ / 8))) *
          (1 / D.L₁) := by ring
    _ ≤ (C₁ * Real.exp (-(2 * D.γ) * D.T i) +
          C₂ * (Real.exp (-(2 * D.γ) * D.T i) + Real.exp (-(Rk / 8)))) * (D.γ / c₁) := by
        gcongr
    _ = _ := by ring

lemma shellSet_subset (i : Fin m) : D.shellSet θ σ i ⊆ D.dom θ σ \ D.Kall := by
  intro y hy
  exact ⟨Set.mem_iUnion.2 ⟨i, hy.1.1⟩, hy.1.2⟩

/-- `∫ W_f^p ≤ εγ/c₁` from (smalladd). -/
lemma lintegral_Wf_le_small {ε : ℝ} (hε : 0 ≤ ε)
    (hsm : D.price (D.dom θ σ \ D.Kall) ≤ ENNReal.ofReal (Real.exp (2 * D.γ * D.Tm) * ε))
    (i : Fin m) :
    ∫⁻ X, ENNReal.ofReal (D.Wf θ σ i X) ^ (1 + D.γ) ≤ ENNReal.ofReal (ε * D.γ / c₁) := by
  have hL := L_pos H R hc₁ hσ hσθ hθσ
  rw [lintegral_Wf_pow H R.γ_pos]
  have h2 := (lintegral_mono_set (shellSet_subset H R hc₁ hσ hσθ hθσ i)).trans
    (lintegral_le_of_ePrice hL hsm)
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hT := Tc_ge H R hc₁ hσ hσθ hθσ i
  have he : Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) * Real.exp (2 * D.γ * D.Tm) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [R.γ_pos]
  have hiL := inv_L_le H R hc₁ hσ hσθ hθσ
  calc Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) * (Real.exp (2 * D.γ * D.Tm) * ε / D.L₁)
      = (Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) * Real.exp (2 * D.γ * D.Tm)) * ε *
          (1 / D.L₁) := by ring
    _ ≤ 1 * ε * (D.γ / c₁) := by gcongr
    _ = ε * D.γ / c₁ := by ring

/-- `∫ W_f^p ≤ (C₁+C₂)(γ/c₁) e^{-rT_C}`: the outer shell is at native distance
`≥ e^{(θ-σ)T}/2` from every site, so (farprice) bounds its price by `C₁ + C₂`. -/
lemma lintegral_Wf_le_far (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (i : Fin m) :
    ∫⁻ X, ENNReal.ofReal (D.Wf θ σ i X) ^ (1 + D.γ) ≤
      ENNReal.ofReal ((C₁ + C₂) * (D.γ / c₁) * Real.exp (-(2 * D.γ) * D.T (D.c θ σ i))) := by
  have hγ := R.γ_pos
  have hL := L_pos H R hc₁ hσ hσθ hθσ
  rw [lintegral_Wf_pow H hγ]
  set y₀ := Real.exp ((θ - σ) * D.Tm) / 2
  set G := edgeGraph D.x D.T θ σ
  have hEK : Disjoint (D.shellSet θ σ i) D.Kall := Set.disjoint_left.2 fun y hy => hy.1.2
  have hfar : ∀ y ∈ D.shellSet θ σ i, ∀ j, y₀ ≤ natDist D.x D.T j y := by
    intro y hy j
    by_cases hj : G.Reachable i j
    · have hcj : cen G D.T j = cen G D.T i := (cen_eq_cen G D.T hj).symm
      have hy' : 5 * (m + 1) * Real.exp ((θ - σ) * D.T (cen G D.T j)) ≤
          nat_s D.T (cen G D.T j) * dist y (D.x (cen G D.T j)) := by
        rw [hcj]; exact hy.2
      have h1 := shell_own (x := D.x) (T := D.T) (θ := θ) (σ := σ) (by linarith) hy'
      have h2 : Real.exp ((θ - σ) * D.Tm) ≤ Real.exp ((θ - σ) * D.T (cen G D.T j)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (H.Tm_le _) (by linarith))
      have := Real.exp_pos ((θ - σ) * D.Tm)
      simp only [y₀]; linarith
    · have h4 : 4 ≤ Real.exp (σ * D.T (cen G D.T i)) :=
        R.four_le.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (H.Tm_le _) hσ.le))
      have h1 := shell_outside H.dich hθσ hj hy.1.1 h4
      have h2 : Real.exp ((θ - σ) * D.Tm) ≤ Real.exp ((θ + σ) * D.T j) := by
        apply Real.exp_le_exp.2
        have := H.Tm_le j
        nlinarith [R.Tm_nonneg]
      simp only [y₀]; linarith
  have hy₀ : D.γ⁻¹ ^ 2 ≤ y₀ := R.inv_sq_le_H
  have hP := H.farprice _ (measurableSet_shellSet H i) hEK y₀ hy₀ hfar
  have hI := lintegral_le_of_ePrice hL hP
  refine (mul_le_mul_right hI _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h8 : Real.exp (2 * D.γ * D.Tm - y₀ / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := R.rT_le; simp only [y₀]; linarith
  have hiL := inv_L_le H R hc₁ hσ hσθ hθσ
  have hE1 := Real.exp_pos (-(2 * D.γ) * D.T (D.c θ σ i))
  calc Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) *
        ((C₁ + C₂ * Real.exp (2 * D.γ * D.Tm - y₀ / 8)) / D.L₁)
      = Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) *
          (C₁ + C₂ * Real.exp (2 * D.γ * D.Tm - y₀ / 8)) * (1 / D.L₁) := by ring
    _ ≤ Real.exp (-(2 * D.γ) * D.T (D.c θ σ i)) * (C₁ + C₂ * 1) * (D.γ / c₁) := by
        gcongr
    _ = _ := by ring

end

end CutData

end LTFixedRank.Cut

end
