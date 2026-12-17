import LTFixedRank.Tree.Terminal.Charge
import LTFixedRank.Tree.Terminal.TraceTail
import LTFixedRank.Tree.Terminal.Residue

/-!
# One circle of the contour formula (paper §6.4)

On a circle around a cluster `a` of separate log roots, `e^{rz} Σ_ν tr X_f^ν / ν` splits as
* the linear term `linTerm = Σ_i e^{rz} E_ii / f_i`, evaluated by residues (`circle_lin`);
* the pure quadratic term `pureTerm = ½ Σ_{i ≠ j} e^{rz} c_ij² / (f_i f_j)`, evaluated by
  residues (`circle_pure`);
* an analytic part `anaTerm` (mixed quadratic terms with both indices off the cluster, and the
  tail of the off-cluster matrix), whose integral vanishes (`differentiableOn_anaTerm`);
* the remainder `circleRem = e^{rz} (½ Σ_{i ∈ a ∨ j ∈ a} Mix_ij / (f_i f_j) + T₃(X) - T₃(X_ā))`.

`circle_decomp` assembles these.
-/

open Complex Set Metric Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The mixed quadratic numerator `N_ij² - [i ≠ j] c_ij²`. -/
def mixQ (c E : Fin n → Fin n → ℂ → ℂ) (i j : Fin n) (z : ℂ) : ℂ :=
  2 * (if i = j then 0 else c i j z) * E i j z + E i j z ^ 2

/-- The linear term. -/
def linTerm (f : Fin n → ℂ → ℂ) (E : Fin n → Fin n → ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ∑ i, Complex.exp (r * z) * E i i z / f i z

/-- The pure quadratic term. -/
def pureTerm (f : Fin n → ℂ → ℂ) (c : Fin n → Fin n → ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i, ∑ j,
    (if i = j then 0 else Complex.exp (r * z) * c i j z ^ 2 / (f i z * f j z))

/-- The part that is analytic inside the circle around the cluster `a`. -/
def anaTerm (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (a : Finset (Fin n)) (r : ℝ)
    (z : ℂ) : ℂ :=
  Complex.exp (r * z) * ((1 / 2 : ℂ) * ∑ i, ∑ j,
    (if i ∉ a ∧ j ∉ a then mixQ c E i j z / (f i z * f j z) else 0) +
      logDetTail (offCluster a (chargeX f c E z)))

/-- The remainder on the circle around the cluster `a`. -/
def circleRem (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (a : Finset (Fin n)) (r : ℝ)
    (z : ℂ) : ℂ :=
  Complex.exp (r * z) * ((1 / 2 : ℂ) * ∑ i, ∑ j,
    (if i ∈ a ∨ j ∈ a then mixQ c E i j z / (f i z * f j z) else 0) +
    (logDetTail (chargeX f c E z) - logDetTail (offCluster a (chargeX f c E z))))

lemma chargeN_sq (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) (i j : Fin n) :
    chargeN c E z i j ^ 2 = (if i = j then 0 else c i j z ^ 2) + mixQ c E i j z := by
  simp only [chargeN, of_apply, mixQ]
  split_ifs <;> ring

/-- **Pointwise decomposition.** -/
lemma decomp_pointwise {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} (a : Finset (Fin n))
    (r : ℝ) {z : ℂ} (hcs : ∀ i j, c i j = c j i) (hEs : ∀ i j, E i j = E j i)
    (hf : ∀ i, f i z ≠ 0)
    (hsum : Summable (fun ν : ℕ => (chargeX f c E z ^ (ν + 1)).trace / (ν + 1))) :
    Complex.exp (r * z) * LogDet.logDetSeries (chargeX f c E z) =
      linTerm f E r z + pureTerm f c r z + anaTerm f c E a r z + circleRem f c E a r z := by
  rw [logDetSeries_eq_add_tail hsum, trace_chargeX, trace_chargeX_sq hcs hEs hf]
  set e := Complex.exp (r * z)
  set P : Fin n → Fin n → ℂ := fun i j => if i = j then 0 else c i j z ^ 2 / (f i z * f j z)
  set Mi : Fin n → Fin n → ℂ := fun i j =>
    if i ∈ a ∨ j ∈ a then mixQ c E i j z / (f i z * f j z) else 0
  set Mo : Fin n → Fin n → ℂ := fun i j =>
    if i ∉ a ∧ j ∉ a then mixQ c E i j z / (f i z * f j z) else 0
  have hsq : ∀ i j, chargeN c E z i j ^ 2 / (f i z * f j z) = P i j + Mi i j + Mo i j := by
    intro i j
    rw [chargeN_sq, add_div]
    have hP : (if i = j then 0 else c i j z ^ 2) / (f i z * f j z) = P i j := by
      simp only [P]; split_ifs <;> simp
    have hM : mixQ c E i j z / (f i z * f j z) = Mi i j + Mo i j := by
      simp only [Mi, Mo]
      by_cases ha : i ∈ a ∨ j ∈ a
      · have : ¬ (i ∉ a ∧ j ∉ a) := by tauto
        rw [if_pos ha, if_neg this, add_zero]
      · have : i ∉ a ∧ j ∉ a := by tauto
        rw [if_neg ha, if_pos this, zero_add]
    rw [hP, hM]; ring
  have hpure : pureTerm f c r z = (1 / 2 : ℂ) * (e * ∑ i, ∑ j, P i j) := by
    unfold pureTerm
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P]
    split_ifs <;> ring
  have hlin : linTerm f E r z = e * ∑ i, E i i z / f i z := by
    simp only [linTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum2 : ∑ i, ∑ j, chargeN c E z i j ^ 2 / (f i z * f j z) =
      ∑ i, ∑ j, P i j + ∑ i, ∑ j, Mi i j + ∑ i, ∑ j, Mo i j := by
    simp only [hsq, Finset.sum_add_distrib]
  rw [hpure, hlin, hsum2]
  simp only [anaTerm, circleRem]
  ring

/-- **The linear residue of one site.** -/
lemma circle_lin_term {fi αi Eii : ℂ → ℂ} {ℓi : ℝ} {r : ℝ} {x₀ : ℂ} {R R' : ℝ} {Ω₀ : Set ℂ}
    (hR : 0 < R) (hRR' : R < R') (hballΩ : ball x₀ R' ⊆ Ω₀)
    (hfα : ∀ z, fi z = (z - ℓi) * αi z) (hα_an : DifferentiableOn ℂ αi Ω₀)
    (hE_an : DifferentiableOn ℂ Eii Ω₀) (hα0 : ∀ z ∈ Ω₀, αi z ≠ 0)
    (hℓs : (ℓi : ℂ) ∉ sphere x₀ R) [Decidable ((ℓi : ℂ) ∈ ball x₀ R)] :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(x₀, R), Complex.exp (r * z) * Eii z / fi z) =
      if (ℓi : ℂ) ∈ ball x₀ R then Complex.exp (r * ℓi) * Eii ℓi / αi ℓi else 0 := by
  have hG : DifferentiableOn ℂ (fun z => Complex.exp (r * z) * Eii z / αi z) (ball x₀ R') :=
    ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (r * z)) _).mul
      (hE_an.mono hballΩ)).div (hα_an.mono hballΩ) fun z hz => hα0 z (hballΩ hz)
  have := circleIntegral_div_sub hR hRR' hG hℓs
  convert this using 2
  · apply circleIntegral.integral_congr hR.le
    intro z hz
    have hzs : z ∈ ball x₀ R' := (sphere_subset_closedBall.trans (closedBall_subset_ball hRR')) hz
    have hzℓ : z - ℓi ≠ 0 := sub_ne_zero.2 fun h => hℓs (h ▸ hz)
    have := hα0 z (hballΩ hzs)
    simp only
    rw [hfα]
    field_simp

/-- **The pure residue of one pair**, rewritten with the quotients `α`. -/
lemma circle_pure_term {fi fj αi αj cij : ℂ → ℂ} {ℓi ℓj : ℝ} {r : ℝ} {x₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hfi : ∀ z, fi z = (z - ℓi) * αi z) (hfj : ∀ z, fj z = (z - ℓj) * αj z)
    (hα0 : ∀ z ∈ sphere x₀ R, αi z ≠ 0 ∧ αj z ≠ 0)
    (hℓ : ∀ z ∈ sphere x₀ R, z ≠ ℓi ∧ z ≠ ℓj) :
    (∮ z in C(x₀, R), Complex.exp (r * z) * cij z ^ 2 / (fi z * fj z)) =
      ∮ z in C(x₀, R), (Complex.exp (r * z) * cij z ^ 2 / (αi z * αj z)) /
        ((z - ℓi) * (z - ℓj)) := by
  apply circleIntegral.integral_congr hR.le
  intro z hz
  obtain ⟨h1, h2⟩ := hα0 z hz
  obtain ⟨h3, h4⟩ := hℓ z hz
  have h3' := sub_ne_zero.2 h3
  have h4' := sub_ne_zero.2 h4
  simp only
  rw [hfi, hfj]
  field_simp

/-- **Analyticity of the off-cluster part.** -/
lemma differentiableOn_anaTerm {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ}
    {a : Finset (Fin n)} {r μ : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hf_an : ∀ i, DifferentiableOn ℂ (f i) V) (hc_an : ∀ i j, DifferentiableOn ℂ (c i j) V)
    (hE_an : ∀ i j, DifferentiableOn ℂ (E i j) V) (hfout : ∀ i ∉ a, ∀ z ∈ V, f i z ≠ 0)
    (hμ : 0 ≤ μ) (hnμ : n * μ ≤ 1 / 2)
    (hXa : ∀ z ∈ V, ∀ i j, i ∉ a → j ∉ a → ‖chargeX f c E z i j‖ ≤ μ) :
    DifferentiableOn ℂ (anaTerm f c E a r) V := by
  have hXa_an : ∀ i j, DifferentiableOn ℂ (fun z => offCluster a (chargeX f c E z) i j) V := by
    intro i j
    by_cases h : i ∉ a ∧ j ∉ a
    · have e : (fun z => offCluster a (chargeX f c E z) i j) = fun z =>
          ((if i = j then 0 else c i j z) + E i j z) / f i z := by
        funext z; simp [offCluster, chargeX, chargeN, h]
      rw [e]
      refine DifferentiableOn.div ?_ (hf_an i) (hfout i h.1)
      split_ifs
      · exact (differentiableOn_const 0).add (hE_an i j)
      · exact (hc_an i j).add (hE_an i j)
    · have e : (fun z => offCluster a (chargeX f c E z) i j) = fun _ => 0 := by
        funext z; simp [offCluster, h]
      rw [e]; exact differentiableOn_const 0
  have hXa_bd : ∀ z ∈ V, ∀ i j, ‖offCluster a (chargeX f c E z) i j‖ ≤ μ := by
    intro z hz i j
    by_cases h : i ∉ a ∧ j ∉ a
    · simp only [offCluster, of_apply, h, and_self, if_true]; exact hXa z hz i j h.1 h.2
    · simp only [offCluster, of_apply, h, if_false, norm_zero]; exact hμ
  have htail := differentiableOn_logDetTail hV hXa_an hμ hnμ hXa_bd
  have hterm : ∀ i j, DifferentiableOn ℂ (fun z =>
      if i ∉ a ∧ j ∉ a then mixQ c E i j z / (f i z * f j z) else 0) V := by
    intro i j
    by_cases h : i ∉ a ∧ j ∉ a
    · simp only [h, and_self, if_true]
      have hnum : DifferentiableOn ℂ (fun z => mixQ c E i j z) V := by
        unfold mixQ
        by_cases hij : i = j
        · simp only [hij, if_true]
          exact (((differentiableOn_const _).mul (differentiableOn_const 0)).mul
            (hE_an j j)).add ((hE_an j j).pow 2)
        · simp only [hij, if_false]
          exact (((differentiableOn_const _).mul (hc_an i j)).mul (hE_an i j)).add
            ((hE_an i j).pow 2)
      have hden : DifferentiableOn ℂ (fun z => f i z * f j z) V := (hf_an i).mul (hf_an j)
      exact hnum.div hden fun z hz => mul_ne_zero (hfout i h.1 z hz) (hfout j h.2 z hz)
    · simp only [h, if_false]; exact differentiableOn_const 0
  have hexp : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (r * z)) V := by fun_prop
  exact hexp.mul (((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ =>
    DifferentiableOn.fun_sum fun j _ => hterm i j)).add htail)

/-- **Continuity of the remainder.** -/
lemma continuousOn_circleRem {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ}
    {a : Finset (Fin n)} {r μ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf_an : ∀ i, DifferentiableOn ℂ (f i) U) (hc_an : ∀ i j, DifferentiableOn ℂ (c i j) U)
    (hE_an : ∀ i j, DifferentiableOn ℂ (E i j) U) (hf0 : ∀ i, ∀ z ∈ U, f i z ≠ 0)
    (hμ : 0 ≤ μ) (hnμ : n * μ ≤ 1 / 2) (hX : ∀ z ∈ U, ∀ i j, ‖chargeX f c E z i j‖ ≤ μ) :
    ContinuousOn (circleRem f c E a r) U := by
  have hX_an : ∀ i j, DifferentiableOn ℂ (fun z => chargeX f c E z i j) U := by
    intro i j
    have e : (fun z => chargeX f c E z i j) = fun z =>
        ((if i = j then 0 else c i j z) + E i j z) / f i z := by
      funext z; simp [chargeX, chargeN]
    rw [e]
    refine DifferentiableOn.div ?_ (hf_an i) (hf0 i)
    split_ifs
    · exact (differentiableOn_const 0).add (hE_an i j)
    · exact (hc_an i j).add (hE_an i j)
  have hXa_an : ∀ i j, DifferentiableOn ℂ (fun z => offCluster a (chargeX f c E z) i j) U := by
    intro i j
    by_cases h : i ∉ a ∧ j ∉ a
    · simp only [offCluster, of_apply, h, and_self, if_true]; exact hX_an i j
    · simp only [offCluster, of_apply, h, if_false]; exact differentiableOn_const 0
  have hXa_bd : ∀ z ∈ U, ∀ i j, ‖offCluster a (chargeX f c E z) i j‖ ≤ μ := by
    intro z hz i j
    by_cases h : i ∉ a ∧ j ∉ a
    · simp only [offCluster, of_apply, h, and_self, if_true]; exact hX z hz i j
    · simp only [offCluster, of_apply, h, if_false, norm_zero]; exact hμ
  have ht1 := (differentiableOn_logDetTail hU hX_an hμ hnμ hX).continuousOn
  have ht2 := (differentiableOn_logDetTail hU hXa_an hμ hnμ hXa_bd).continuousOn
  have hterm : ∀ i j, ContinuousOn (fun z =>
      if i ∈ a ∨ j ∈ a then mixQ c E i j z / (f i z * f j z) else 0) U := by
    intro i j
    by_cases h : i ∈ a ∨ j ∈ a
    · simp only [h, if_true]
      have hnum : ContinuousOn (fun z => mixQ c E i j z) U := by
        unfold mixQ
        by_cases hij : i = j
        · simp only [hij, if_true]
          exact ((continuousOn_const.mul continuousOn_const).mul (hE_an j j).continuousOn).add
            ((hE_an j j).continuousOn.pow 2)
        · simp only [hij, if_false]
          exact ((continuousOn_const.mul (hc_an i j).continuousOn).mul
            (hE_an i j).continuousOn).add ((hE_an i j).continuousOn.pow 2)
      have hden : ContinuousOn (fun z => f i z * f j z) U :=
        (hf_an i).continuousOn.mul (hf_an j).continuousOn
      exact hnum.div hden fun z hz => mul_ne_zero (hf0 i z hz) (hf0 j z hz)
    · simp only [h, if_false]; exact continuousOn_const
  have hexp : ContinuousOn (fun z : ℂ => Complex.exp (r * z)) U := by fun_prop
  exact hexp.mul ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => hterm i j)).add (ht1.sub ht2))

open scoped Classical in
/-- **The decomposition on one circle.** -/
theorem circle_decomp {f α : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {ℓ : Fin n → ℝ}
    {r : ℝ} {x₀ : ℂ} {R R' μ : ℝ} {a : Finset (Fin n)} {Ω₀ U : Set ℂ}
    (hR : 0 < R) (hRR' : R < R') (hball : closedBall x₀ R' ⊆ Ω₀)
    (hU : IsOpen U) (hsU : sphere x₀ R ⊆ U) (hUΩ : U ⊆ Ω₀)
    (hfα : ∀ i z, f i z = (z - ℓ i) * α i z)
    (hα_an : ∀ i, DifferentiableOn ℂ (α i) Ω₀) (hc_an : ∀ i j, DifferentiableOn ℂ (c i j) Ω₀)
    (hE_an : ∀ i j, DifferentiableOn ℂ (E i j) Ω₀)
    (hα0 : ∀ i, ∀ z ∈ Ω₀, α i z ≠ 0)
    (hout : ∀ i ∉ a, (ℓ i : ℂ) ∉ closedBall x₀ R')
    (hU0 : ∀ i, ∀ z ∈ U, z ≠ ℓ i)
    (hcs : ∀ i j, c i j = c j i) (hEs : ∀ i j, E i j = E j i)
    (hμ : 0 ≤ μ) (hnμ : n * μ ≤ 1 / 2)
    (hXU : ∀ z ∈ U, ∀ i j, ‖chargeX f c E z i j‖ ≤ μ)
    (hXa : ∀ z ∈ ball x₀ R', ∀ i j, i ∉ a → j ∉ a → ‖chargeX f c E z i j‖ ≤ μ) :
    (2 * Real.pi * I : ℂ)⁻¹ *
        (∮ z in C(x₀, R), Complex.exp (r * z) * LogDet.logDetSeries (chargeX f c E z)) =
      ∑ i, (if (ℓ i : ℂ) ∈ ball x₀ R then
        Complex.exp (r * ℓ i) * E i i (ℓ i) / α i (ℓ i) else 0) +
      (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else
        (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(x₀, R),
          (Complex.exp (r * z) * c i j z ^ 2 / (α i z * α j z)) / ((z - ℓ i) * (z - ℓ j))) +
      (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(x₀, R), circleRem f c E a r z := by
  have hsub : closedBall x₀ R ⊆ ball x₀ R' := closedBall_subset_ball hRR'
  have hballΩ : ball x₀ R' ⊆ Ω₀ := ball_subset_closedBall.trans hball
  have hsph : sphere x₀ R ⊆ ball x₀ R' := sphere_subset_closedBall.trans hsub
  have hf_an : ∀ i, DifferentiableOn ℂ (f i) Ω₀ := fun i => by
    have : f i = fun z => (z - ℓ i) * α i z := funext (hfα i)
    rw [this]; exact (differentiableOn_id.sub_const _).mul (hα_an i)
  have hfU : ∀ i, ∀ z ∈ U, f i z ≠ 0 := fun i z hz => by
    rw [hfα]; exact mul_ne_zero (sub_ne_zero.2 (hU0 i z hz)) (hα0 i z (hUΩ hz))
  have hfout : ∀ i ∉ a, ∀ z ∈ ball x₀ R', f i z ≠ 0 := fun i hi z hz => by
    rw [hfα]
    exact mul_ne_zero (sub_ne_zero.2 fun h => hout i hi (h ▸ ball_subset_closedBall hz))
      (hα0 i z (hballΩ hz))
  have hfs : ∀ i, ∀ z ∈ sphere x₀ R, f i z ≠ 0 := fun i z hz => hfU i z (hsU hz)
  -- pieces and their continuity
  have hdecomp : ∀ z ∈ sphere x₀ R, Complex.exp (r * z) * LogDet.logDetSeries (chargeX f c E z) =
      linTerm f E r z + pureTerm f c r z + anaTerm f c E a r z + circleRem f c E a r z :=
    fun z hz => decomp_pointwise a r hcs hEs (fun i => hfs i z hz)
      (summable_trace_series hμ hnμ (hXU z (hsU hz)))
  have hexp : ContinuousOn (fun z : ℂ => Complex.exp (r * z)) (sphere x₀ R) := by fun_prop
  have hfc : ∀ i, ContinuousOn (f i) (sphere x₀ R) := fun i =>
    (hf_an i).continuousOn.mono (hsph.trans hballΩ)
  have hEc : ∀ i j, ContinuousOn (E i j) (sphere x₀ R) := fun i j =>
    (hE_an i j).continuousOn.mono (hsph.trans hballΩ)
  have hcc : ∀ i j, ContinuousOn (c i j) (sphere x₀ R) := fun i j =>
    (hc_an i j).continuousOn.mono (hsph.trans hballΩ)
  have hlinc_i : ∀ i, ContinuousOn (fun z => Complex.exp (r * z) * E i i z / f i z)
      (sphere x₀ R) := fun i => (hexp.mul (hEc i i)).div (hfc i) (hfs i)
  have hpurec_ij : ∀ i j, ContinuousOn (fun z => if i = j then (0 : ℂ) else
      Complex.exp (r * z) * c i j z ^ 2 / (f i z * f j z)) (sphere x₀ R) := by
    intro i j
    by_cases h : i = j
    · simp only [h, if_true]; exact continuousOn_const
    · simp only [h, if_false]
      exact (hexp.mul ((hcc i j).pow 2)).div ((hfc i).mul (hfc j))
        fun z hz => mul_ne_zero (hfs i z hz) (hfs j z hz)
  have hLinc : ContinuousOn (linTerm f E r) (sphere x₀ R) :=
    continuousOn_finsetSum _ fun i _ => hlinc_i i
  have hPurec : ContinuousOn (pureTerm f c r) (sphere x₀ R) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => hpurec_ij i j)
  have hAna_an := differentiableOn_anaTerm (r := r) isOpen_ball (fun i => (hf_an i).mono hballΩ)
    (fun i j => (hc_an i j).mono hballΩ) (fun i j => (hE_an i j).mono hballΩ) hfout hμ hnμ hXa
  have hAnac : ContinuousOn (anaTerm f c E a r) (sphere x₀ R) := hAna_an.continuousOn.mono hsph
  have hAna0 : (∮ z in C(x₀, R), anaTerm f c E a r z) = 0 :=
    circleIntegral_eq_zero_of_closedBall hR.le (hAna_an.mono hsub)
  have hRemc : ContinuousOn (circleRem f c E a r) (sphere x₀ R) :=
    (continuousOn_circleRem hU (fun i => (hf_an i).mono hUΩ) (fun i j => (hc_an i j).mono hUΩ)
      (fun i j => (hE_an i j).mono hUΩ) hfU hμ hnμ hXU).mono hsU
  have hint : (∮ z in C(x₀, R), Complex.exp (r * z) * LogDet.logDetSeries (chargeX f c E z)) =
      (∮ z in C(x₀, R), linTerm f E r z) + (∮ z in C(x₀, R), pureTerm f c r z) +
        (∮ z in C(x₀, R), anaTerm f c E a r z) + ∮ z in C(x₀, R), circleRem f c E a r z := by
    rw [circleIntegral.integral_congr hR.le hdecomp,
      circleIntegral.integral_add
        (f := fun z => linTerm f E r z + pureTerm f c r z + anaTerm f c E a r z)
        (g := circleRem f c E a r)
        (((hLinc.add hPurec).add hAnac).circleIntegrable hR.le) (hRemc.circleIntegrable hR.le),
      circleIntegral.integral_add (f := fun z => linTerm f E r z + pureTerm f c r z)
        (g := anaTerm f c E a r)
        ((hLinc.add hPurec).circleIntegrable hR.le) (hAnac.circleIntegrable hR.le),
      circleIntegral.integral_add (f := linTerm f E r) (g := pureTerm f c r)
        (hLinc.circleIntegrable hR.le) (hPurec.circleIntegrable hR.le)]
  -- the linear residues
  have hLin : (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(x₀, R), linTerm f E r z) =
      ∑ i, (if (ℓ i : ℂ) ∈ ball x₀ R then
        Complex.exp (r * ℓ i) * E i i (ℓ i) / α i (ℓ i) else 0) := by
    simp only [linTerm]
    rw [circleIntegral.integral_fun_sum fun i _ => (hlinc_i i).circleIntegrable hR.le,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact circle_lin_term hR hRR' hballΩ (hfα i) (hα_an i) (hE_an i i) (hα0 i)
      (fun h => hU0 i _ (hsU h) rfl)
  -- the pure residues
  have hPure : (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(x₀, R), pureTerm f c r z) =
      (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else
        (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(x₀, R),
          (Complex.exp (r * z) * c i j z ^ 2 / (α i z * α j z)) / ((z - ℓ i) * (z - ℓ j))) := by
    simp only [pureTerm]
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_fun_sum fun i _ =>
      (continuousOn_finsetSum _ fun j _ => hpurec_ij i j).circleIntegrable hR.le]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [circleIntegral.integral_fun_sum fun j _ => (hpurec_ij i j).circleIntegrable hR.le,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp only [hij, if_true]
      have h0 : (∮ z in C(x₀, R), (0 : ℂ)) = 0 := by simp [circleIntegral]
      rw [h0, mul_zero]
    · simp only [hij, if_false]
      rw [circle_pure_term (cij := c i j) (r := r) hR (hfα i) (hfα j)
        (fun z hz => ⟨hα0 i z (hUΩ (hsU hz)), hα0 j z (hUΩ (hsU hz))⟩)
        (fun z hz => ⟨hU0 i z (hsU hz), hU0 j z (hsU hz)⟩)]
  rw [hint, mul_add, mul_add, mul_add, hAna0, mul_zero, add_zero, hLin, hPure]

end LTFixedRank
