import LTSmallExp.Trace.MatrixFacts
import LTSmallExp.Trace.Stieltjes
import LTSmallExp.Trace.Isolation

/-!
# The inequality (pin)

Paper, lines 477–483. For a real symmetric `P` with `J = J(P) = 1_{P>0}`, points `y_i`, the
defects `E_i = (PJ)_ii - P_ii J_ii ≥ 0` and `β(t) = t K₁(t)/K₀(t)`, `β(0) = 0`:
`tr J(β(|y_i - y_j|) P_ij) ≥ c Σ_i E_i/(1 + log₊(1/min_{j≠i}|y_i - y_j|))`.

The points must be pairwise distinct (for `y₁ = y₂` and `P = [[0,1],[1,0]]` the left side is `0`
and `E₁ = E₂ = 1/2`); see `docs/paper-gaps.md`. Here the minimal distance is replaced by any
`δ_i > 0` with `δ_i ≤ |y_i - y_j|` for `j ≠ i`, which forces distinct points (and allows `δ_i = 1`
for a single point).

## Proof (blueprint §1.5 and §5)

With `P₊ = PJ`, `P₋ = PJ - P` and `C_ij = (δ_ij - J_ij)(P₊)_ij + J_ij (P₋)_ij`, the linear form
`D(Φ) = Σ_{ij} Φ_ij C_ij = tr((1-J)(Φ ⊙ P₊)) + tr(J(Φ ⊙ P₋))` satisfies

* `D(Φ) ≥ 0` for `Φ ⪰ 0` (Schur product theorem);
* `D(𝟙𝟙ᵀ) = 0`, `D(diag θ) = Σ θ_i E_i`, and `tr(J(B ⊙ P)) = -D(B)` if `B_ii = 0`.

By the Stieltjes representation `β(d) = d + ∫_0^∞ w(s) d/(s+d) ds` and `d/(s+d) = 1 - s/(s+d)`,
`tr(J(B ⊙ P)) = -D(d_ij) + ∫_0^∞ w(s) D(s/(s+d_ij)) ds`. The first term is `≥ 0` (it is the
limit of `s D(s/(s+d_ij)) ≥ 0` as `s → ∞`), and the isolation bound gives
`D(s/(s+d_ij)) ≥ c₂ Σ_{δ_i ≥ s} E_i`; integrating against `w` and using
`∫_0^δ w ≥ 1/(C(1 + log₊(1/δ)))` gives (pin).
-/

open Matrix MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Trace

universe u

section Functional

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

/-- The coefficients `C_ij = (δ_ij - J_ij)(P₊)_ij + J_ij (P₋)_ij` of the linear form `D`. -/
def pinCoeff (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ((1 : Matrix ι ι ℝ) i j - posProj P i j) * posPartM P i j +
    posProj P i j * negPartM P i j

/-- The linear form `D(Φ) = Σ_{ij} Φ_ij C_ij` (blueprint 1.5). -/
def pinForm (P Φ : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, Φ i j * pinCoeff P i j

omit [DecidableEq ι] in
theorem trace_mul_hadamard {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Φ X : Matrix ι ι ℝ) :
    (A * (Φ ⊙ X)).trace = ∑ i, ∑ j, Φ i j * (A i j * X i j) := by
  simp only [trace, diag, Matrix.mul_apply, hadamard_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : A j i = A i j := by rw [← transpose_apply A i j, hA]
  rw [h]; ring

theorem pinForm_eq (hP : P.IsHermitian) (Φ : Matrix ι ι ℝ) :
    pinForm P Φ = ((1 - posProj P) * (Φ ⊙ posPartM P)).trace +
      (posProj P * (Φ ⊙ negPartM P)).trace := by
  have h1 : (1 - posProj P)ᵀ = 1 - posProj P := by
    rw [transpose_sub, transpose_one, posProj_transpose hP]
  rw [trace_mul_hadamard h1, trace_mul_hadamard (posProj_transpose hP), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pinCoeff, of_apply, Matrix.sub_apply]
  ring

theorem pinForm_nonneg (hP : P.IsHermitian) {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosSemidef) :
    0 ≤ pinForm P Φ := by
  rw [pinForm_eq hP]
  exact add_nonneg
    (trace_mul_nonneg_of_posSemidef (one_sub_posProj_posSemidef hP)
      (hΦ.hadamard (posPartM_posSemidef hP)))
    (trace_mul_nonneg_of_posSemidef (posProj_posSemidef hP)
      (hΦ.hadamard (negPartM_posSemidef hP)))

theorem sum_pinCoeff (hP : P.IsHermitian) : ∑ i, ∑ j, pinCoeff P i j = 0 := by
  have h := pinForm_eq hP (Matrix.of fun _ _ => 1)
  have e1 : ∀ X : Matrix ι ι ℝ, (Matrix.of fun _ _ => (1 : ℝ)) ⊙ X = X := fun X => by
    ext i j; simp
  rw [e1, e1, Matrix.sub_mul, Matrix.one_mul, trace_sub, posProj_mul_posPartM hP,
    posProj_mul_negPartM hP, sub_self, trace_zero, add_zero] at h
  simpa [pinForm] using h

theorem pinCoeff_self (P : Matrix ι ι ℝ) (i : ι) : pinCoeff P i i = pinDefect P i := by
  have h := congrFun (congrFun (posPartM_sub_negPartM (A := P)) i) i
  simp only [Matrix.sub_apply] at h
  have e : pinDefect P i = posPartM P i i - P i i * posProj P i i := rfl
  rw [e]
  simp only [pinCoeff, of_apply, one_apply_eq]
  linear_combination (-(posProj P i i)) * h

theorem pinForm_diagonal (P : Matrix ι ι ℝ) (θ : ι → ℝ) :
    pinForm P (diagonal θ) = ∑ i, θ i * pinDefect P i := by
  simp only [pinForm, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact Finset.sum_congr rfl fun i _ => by rw [pinCoeff_self]

theorem pinForm_sub (P Φ Ψ : Matrix ι ι ℝ) : pinForm P (Φ - Ψ) = pinForm P Φ - pinForm P Ψ := by
  simp only [pinForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pinForm_smul (P Φ : Matrix ι ι ℝ) (c : ℝ) : pinForm P (c • Φ) = c * pinForm P Φ := by
  simp only [pinForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `tr(J(B ⊙ P)) = -D(B)` for `B` with zero diagonal (blueprint 1.5). -/
theorem trace_posProj_mul_hadamard (hP : P.IsHermitian) (B : Matrix ι ι ℝ)
    (hB : ∀ i, B i i = 0) :
    (posProj P * Matrix.of fun i j => B i j * P i j).trace = -pinForm P B := by
  rw [show (Matrix.of fun i j => B i j * P i j) = B ⊙ P from rfl,
    trace_mul_hadamard (posProj_transpose hP)]
  simp only [pinForm, pinCoeff, of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hPij := congrFun (congrFun (posPartM_sub_negPartM (A := P)) i) j
  simp only [Matrix.sub_apply] at hPij
  by_cases h : i = j
  · subst h; rw [hB]; ring
  · rw [one_apply_ne h, ← hPij]; ring

end Functional

/-- `E_i ≥ 0` (paper, line 479), by the spectral theorem. -/
theorem pinDefect_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (i : ι) : 0 ≤ pinDefect P i := by
  rw [← pinCoeff_self]
  simp only [pinCoeff, of_apply, one_apply_eq]
  have h1 := posProj_diag_nonneg hP i
  have h2 := posProj_diag_le_one hP i
  have h3 : 0 ≤ posPartM P i i := (posPartM_posSemidef hP).diag_nonneg
  have h4 : 0 ≤ negPartM P i i := (negPartM_posSemidef hP).diag_nonneg
  exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg h1 h4)

theorem integrableOn_stieltjesWeight_mul {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ s, 0 < s → |g s| ≤ 1) :
    IntegrableOn (fun s => stieltjesWeight s * g s) (Ioi 0) :=
  Integrable.mul_bdd integrableOn_stieltjesWeight hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
      rw [Real.norm_eq_abs]; exact hb s hs)

theorem tendsto_mul_div_add {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun s : ℝ => s * (a / (s + a))) atTop (𝓝 a) := by
  have h1 : Tendsto (fun s : ℝ => a - a ^ 2 / (s + a)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ a tendsto_id))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have : s + a ≠ 0 := by linarith
  field_simp
  ring

/-- **(pin)** (paper, lines 477–483). -/
theorem pin : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (y : ι → Plane) (δ : ι → ℝ),
      (∀ i, 0 < δ i) → (∀ i j, i ≠ j → δ i ≤ ‖y i - y j‖) →
      ∀ P : Matrix ι ι ℝ, P.IsHermitian →
        c * ∑ i, pinDefect P i / (1 + max 0 (Real.log (1 / δ i))) ≤
          (posProj P * Matrix.of fun i j => betaRatio ‖y i - y j‖ * P i j).trace := by
  obtain ⟨c₂, hc₂, hiso⟩ := stieltjesKernel_isolation
  obtain ⟨Cw, hCw, hW⟩ := stieltjesWeight_integral_ge
  refine ⟨c₂ / Cw, div_pos hc₂ hCw, ?_⟩
  intro ι _ _ y δ hδ hδy P hP
  set d : ι → ι → ℝ := fun i j => ‖y i - y j‖ with hd_def
  have hd0 : ∀ i j, 0 ≤ d i j := fun i j => norm_nonneg _
  have hdsymm : ∀ i j, d i j = d j i := fun i j => norm_sub_rev _ _
  set w := stieltjesWeight with hw_def
  have hw0 : ∀ s, 0 < s → 0 ≤ w s := fun s hs => (stieltjesWeight_pos hs).le
  set Φ : ℝ → Matrix ι ι ℝ := fun s => Matrix.of fun i j => s / (s + d i j) with hΦ_def
  set θ : ℝ → ι → ℝ := fun s i => if s ≤ δ i then 1 else 0 with hθ_def
  set E := pinDefect P with hE_def
  have hE0 : ∀ i, 0 ≤ E i := pinDefect_nonneg hP
  -- isolation: `Φ_s ⪰ c₂ diag(1_{δ_i ≥ s})`
  have hΦpsd : ∀ s, 0 < s → (Φ s - c₂ • diagonal (θ s)).PosSemidef := by
    intro s hs
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, of_apply, diagonal_apply,
        hΦ_def, smul_eq_mul]
      rw [hdsymm j i]
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    · have hq := hiso y s hs v
      have hsub : ∑ i ∈ Finset.univ.filter (fun i => s ≤ δ i), v i ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i => ∀ j, j ≠ i → s ≤ ‖y i - y j‖), v i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact fun j hj => hi.trans (hδy i j (Ne.symm hj)))
          (fun i _ _ => sq_nonneg _)
      have e1 : star v ⬝ᵥ ((Φ s - c₂ • diagonal (θ s)) *ᵥ v) =
          ∑ i, ∑ j, v i * v j * (s / (s + ‖y i - y j‖)) -
            c₂ * ∑ i ∈ Finset.univ.filter (fun i => s ≤ δ i), v i ^ 2 := by
        have hrow : ∀ i, v i * ∑ j, (s / (s + d i j) - c₂ * (if i = j then θ s i else 0)) * v j =
            ∑ j, v i * v j * (s / (s + ‖y i - y j‖)) - c₂ * (θ s i * v i ^ 2) := by
          intro i
          rw [Finset.mul_sum]
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => by ring
          · ring
        simp only [star_trivial, dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply, of_apply,
          diagonal_apply, smul_eq_mul, hΦ_def]
        rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_filter]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hθ_def]
        split_ifs <;> ring
      rw [e1]
      nlinarith
  have hlow : ∀ s, 0 < s → c₂ * ∑ i, θ s i * E i ≤ pinForm P (Φ s) := by
    intro s hs
    have := pinForm_nonneg hP (hΦpsd s hs)
    rw [pinForm_sub, pinForm_smul, pinForm_diagonal] at this
    linarith
  have hθE : ∀ s, 0 ≤ ∑ i, θ s i * E i := fun s => Finset.sum_nonneg fun i _ =>
    mul_nonneg (by simp only [hθ_def]; split_ifs <;> norm_num) (hE0 i)
  -- `Σ_{ij} m (d_ij/(s+d_ij)) C_ij = -m D(Φ_s)` for `s > 0`
  have hsplit : ∀ m s, 0 < s → ∑ i, ∑ j, m * (d i j / (s + d i j)) * pinCoeff P i j =
      -(m * pinForm P (Φ s)) := by
    intro m s hs
    have e : ∀ i j, m * (d i j / (s + d i j)) * pinCoeff P i j =
        m * pinCoeff P i j - m * (s / (s + d i j) * pinCoeff P i j) := by
      intro i j
      have : s + d i j ≠ 0 := by linarith [hd0 i j]
      field_simp
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pinCoeff hP, pinForm, hΦ_def,
      of_apply]
    ring
  -- the Stieltjes representation, entrywise
  have hInt1 : ∀ a, 0 ≤ a → IntegrableOn (fun s => w s * (a / (s + a))) (Ioi 0) := by
    intro a ha
    refine integrableOn_stieltjesWeight_mul (by fun_prop) fun s hs => ?_
    rw [abs_of_nonneg (div_nonneg ha (by linarith))]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hInt2 : ∀ a, 0 ≤ a → IntegrableOn (fun s => w s * (s / (s + a))) (Ioi 0) := by
    intro a ha
    refine integrableOn_stieltjesWeight_mul (by fun_prop) fun s hs => ?_
    rw [abs_of_nonneg (div_nonneg hs.le (by linarith))]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hB : ∀ i j, betaRatio (d i j) = d i j + ∫ s in Ioi 0, w s * (d i j / (s + d i j)) := by
    intro i j
    rcases (hd0 i j).eq_or_lt with h | h
    · rw [← h]; simp [betaRatio]
    · exact betaRatio_eq_integral h
  have hpinB : pinForm P (Matrix.of fun i j => betaRatio (d i j)) =
      pinForm P (Matrix.of d) +
        ∫ s in Ioi 0, ∑ i, ∑ j, w s * (d i j / (s + d i j)) * pinCoeff P i j := by
    have hI : ∀ i j, Integrable (fun s => w s * (d i j / (s + d i j)) * pinCoeff P i j)
        (volume.restrict (Ioi 0)) := fun i j => Integrable.mul_const (hInt1 _ (hd0 i j)) _
    simp only [pinForm, of_apply, hB, add_mul, Finset.sum_add_distrib]
    congr 1
    symm
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hI i j]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  have hF : ∫ s in Ioi 0, ∑ i, ∑ j, w s * (d i j / (s + d i j)) * pinCoeff P i j =
      -∫ s in Ioi 0, w s * pinForm P (Φ s) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => hsplit (w s) s hs
  -- `D(d_ij) ≤ 0`
  have hDist : pinForm P (Matrix.of d) ≤ 0 := by
    have hT : Tendsto (fun s : ℝ => ∑ i, ∑ j, s * (d i j / (s + d i j)) * pinCoeff P i j) atTop
        (𝓝 (pinForm P (Matrix.of d))) := by
      simp only [pinForm, of_apply]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (tendsto_mul_div_add (hd0 i j)).mul_const _
    refine le_of_tendsto hT ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [hsplit s s hs]
    have h0 : 0 ≤ pinForm P (Φ s) := le_trans (mul_nonneg hc₂.le (hθE s)) (hlow s hs)
    exact neg_nonpos.2 (mul_nonneg hs.le h0)
  -- the integral against `w`
  have hIntD : IntegrableOn (fun s => w s * pinForm P (Φ s)) (Ioi 0) := by
    have e : (fun s => w s * pinForm P (Φ s)) =
        fun s => ∑ i, ∑ j, w s * (s / (s + d i j)) * pinCoeff P i j := by
      funext s
      simp only [pinForm, hΦ_def, of_apply, Finset.mul_sum, mul_assoc]
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      Integrable.mul_const (hInt2 _ (hd0 i j)) _
  have hIntL : ∀ i, IntegrableOn (fun s => c₂ * E i * (Ioc 0 (δ i)).indicator w s) (Ioi 0) :=
    fun i => Integrable.const_mul (Integrable.indicator integrableOn_stieltjesWeight
      measurableSet_Ioc) _
  have hmain : ∑ i, c₂ * E i * ∫ s in Ioc 0 (δ i), w s ≤ ∫ s in Ioi 0, w s * pinForm P (Φ s) := by
    have e : ∑ i, c₂ * E i * ∫ s in Ioc 0 (δ i), w s =
        ∫ s in Ioi 0, ∑ i, c₂ * E i * (Ioc 0 (δ i)).indicator w s := by
      rw [integral_finsetSum _ fun i _ => hIntL i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 Ioc_subset_Ioi_self]
    rw [e]
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => hIntL i) hIntD
      measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    have e2 : ∑ i, c₂ * E i * (Ioc 0 (δ i)).indicator w s = w s * (c₂ * ∑ i, θ s i * E i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [indicator_apply, mem_Ioc, hθ_def, hs', true_and]
      split_ifs <;> ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (hlow s hs') (hw0 s hs')
  -- assembling
  have htr : (posProj P * Matrix.of fun i j => betaRatio ‖y i - y j‖ * P i j).trace =
      -pinForm P (Matrix.of fun i j => betaRatio (d i j)) :=
    trace_posProj_mul_hadamard hP (Matrix.of fun i j => betaRatio (d i j))
      fun i => by simp [hd_def, betaRatio]
  rw [htr, hpinB, hF]
  have hfin : c₂ / Cw * ∑ i, E i / (1 + max 0 (Real.log (1 / δ i))) ≤
      ∑ i, c₂ * E i * ∫ s in Ioc 0 (δ i), w s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hden : 0 < 1 + max 0 (Real.log (1 / δ i)) := by positivity
    have h1 := hW (δ i) (hδ i)
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hCw hden)]
    nlinarith [mul_nonneg hc₂.le (hE0 i)]
  linarith

end LTSmallExp.Trace
