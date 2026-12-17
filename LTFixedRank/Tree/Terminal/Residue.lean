import LTFixedRank.Complex.ArgumentPrinciple

/-!
# Residues on a circle, finite zero sets, orders of products

Paper §6.4 evaluates the linear and pure quadratic terms of the contour formula by residues:
`∮ e^{rz} E_ii / f_i` picks `e^{rℓ_i} E_ii(ℓ_i) / f_i'(ℓ_i)`, and `∮ G / ((z - ℓ_i)(z - ℓ_j))`,
summed over the circles containing the two poles, is the divided difference
`dslope G ℓ_i ℓ_j` (the derivative when `ℓ_i = ℓ_j`).
-/

open Complex Set Metric Filter
open scoped Topology

noncomputable section

namespace LTFixedRank

private lemma differentiableOn_div_sub_of_notMem {G : ℂ → ℂ} {U : Set ℂ} {b : ℂ}
    (hG : DifferentiableOn ℂ G U) (hb : b ∉ U) :
    DifferentiableOn ℂ (fun z => G z / (z - b)) U :=
  hG.div (by fun_prop) fun z hz => sub_ne_zero.2 fun h => hb (h ▸ hz)

private lemma notMem_ball_of_mem_sphere {c z : ℂ} {R : ℝ} (hz : z ∈ sphere c R) :
    z ∉ ball c R := fun h => by rw [mem_sphere] at hz; rw [mem_ball] at h; linarith

private lemma notMem_closedBall_of {c a : ℂ} {R : ℝ} (ha : a ∉ sphere c R) (ha' : a ∉ ball c R) :
    a ∉ closedBall c R := by
  rw [← ball_union_sphere]; rintro (h | h) <;> contradiction

open scoped Classical in
/-- **Simple pole on a circle.** -/
theorem circleIntegral_div_sub {c a : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball c R')) (ha : a ∉ sphere c R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(c, R), G z / (z - a)) =
      if a ∈ ball c R then G a else 0 := by
  have hsub : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
  split_ifs with h
  · have := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty h (hG.mono hsub).continuousOn
      (fun z hz => hG.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1))))
    simp only [smul_eq_mul] at this
    rw [← this]
    congr 2; funext z; rw [div_eq_inv_mul]
  · have hout := notMem_closedBall_of ha h
    rw [circleIntegral_eq_zero_of_closedBall hR.le
      (differentiableOn_div_sub_of_notMem (hG.mono hsub) hout), mul_zero]

/-- `∮ (z - a)⁻¹ (z - b)⁻¹ = 0` when both points are inside. -/
private lemma circleIntegral_inv_mul_inv_eq_zero {c a b : ℂ} {R : ℝ} (ha : a ∈ ball c R)
    (hb : b ∈ ball c R) : (∮ z in C(c, R), 1 / ((z - a) * (z - b))) = 0 := by
  have hR : 0 < R := pos_of_mem_ball ha
  by_cases hab : a = b
  · subst hab
    have := circleIntegral.integral_sub_zpow_of_ne (n := -2) (by norm_num) c a R
    rw [← this]
    apply circleIntegral.integral_congr hR.le
    intro z _
    simp [zpow_neg, sq]
  · have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    have hsa : ∀ z ∈ sphere c R, z - a ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h; subst h; exact notMem_ball_of_mem_sphere hz ha
    have hsb : ∀ z ∈ sphere c R, z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h; subst h; exact notMem_ball_of_mem_sphere hz hb
    have heq : EqOn (fun z => 1 / ((z - a) * (z - b)))
        (fun z => (a - b)⁻¹ * ((z - a)⁻¹ - (z - b)⁻¹)) (sphere c R) := by
      intro z hz
      have := hsa z hz; have := hsb z hz
      simp only; field_simp; ring
    rw [circleIntegral.integral_congr hR.le heq, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub, circleIntegral.integral_sub_inv_of_mem_ball ha,
      circleIntegral.integral_sub_inv_of_mem_ball hb, sub_self, mul_zero]
    · exact circleIntegrable_sub_inv_iff.2 (Or.inr fun h =>
        notMem_ball_of_mem_sphere (by rwa [abs_of_pos hR] at h) ha)
    · exact circleIntegrable_sub_inv_iff.2 (Or.inr fun h =>
        notMem_ball_of_mem_sphere (by rwa [abs_of_pos hR] at h) hb)

open scoped Classical in
/-- **Two poles on a circle.** With `G` analytic near the closed disc and `a, b` off the circle,
`(2πi)⁻¹ ∮ G / ((z - a)(z - b))` is `dslope G a b` if both points are inside, the residue at the
inside point if only one is, and `0` otherwise. -/
theorem circleIntegral_div_sub_mul_sub {c a b : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball c R')) (ha : a ∉ sphere c R)
    (hb : b ∉ sphere c R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(c, R), G z / ((z - a) * (z - b))) =
      if a ∈ ball c R then (if b ∈ ball c R then dslope G a b else G a / (a - b))
      else (if b ∈ ball c R then G b / (b - a) else 0) := by
  have hsub : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
  have hsa : ∀ z ∈ sphere c R, z ≠ a := fun z hz h => ha (h ▸ hz)
  have hsb : ∀ z ∈ sphere c R, z ≠ b := fun z hz h => hb (h ▸ hz)
  -- a smaller enlarged disc avoiding an outside point
  have shrink : ∀ p, p ∉ closedBall c R →
      ∃ R'', R < R'' ∧ ball c R'' ⊆ ball c R' ∧ p ∉ ball c R'' := by
    intro p hp
    rw [mem_closedBall, not_le] at hp
    refine ⟨min R' (dist p c), lt_min hRR' hp, ball_subset_ball (min_le_left _ _), ?_⟩
    rw [mem_ball, not_lt]; exact min_le_right _ _
  split_ifs with h1 h2 h2
  · -- both inside
    set g₁ := dslope G a
    have hg₁ : DifferentiableOn ℂ g₁ (ball c R') :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall h1)))).2
        hG
    have heq : EqOn (fun z => G z / ((z - a) * (z - b)))
        (fun z => G a * (1 / ((z - a) * (z - b))) + g₁ z / (z - b)) (sphere c R) := by
      intro z hz
      have hza : z - a ≠ 0 := sub_ne_zero.2 (hsa z hz)
      have hzb : z - b ≠ 0 := sub_ne_zero.2 (hsb z hz)
      have hfac : G z = G a + (z - a) * g₁ z := by
        have := sub_smul_dslope G a z
        rw [smul_eq_mul] at this; linear_combination -this
      simp only
      rw [hfac]; field_simp
    have hden : ContinuousOn (fun z : ℂ => (z - a) * (z - b)) (sphere c R) := by fun_prop
    have hc₁ : ContinuousOn (fun z => G a * (1 / ((z - a) * (z - b)))) (sphere c R) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_const hden
      intro z hz
      exact mul_ne_zero (sub_ne_zero.2 (hsa z hz)) (sub_ne_zero.2 (hsb z hz))
    have hlin : ContinuousOn (fun z : ℂ => z - b) (sphere c R) := by fun_prop
    have hc₂ : ContinuousOn (fun z => g₁ z / (z - b)) (sphere c R) := by
      apply ContinuousOn.div (hg₁.continuousOn.mono (sphere_subset_closedBall.trans hsub)) hlin
      intro z hz
      exact sub_ne_zero.2 (hsb z hz)
    rw [circleIntegral.integral_congr hR.le heq,
      circleIntegral.integral_add (hc₁.circleIntegrable hR.le) (hc₂.circleIntegrable hR.le),
      circleIntegral.integral_const_mul, circleIntegral_inv_mul_inv_eq_zero h1 h2, mul_zero,
      zero_add, circleIntegral_div_sub hR hRR' hg₁ hb, ite_eq_left h2]
  · -- only `a` inside
    obtain ⟨R'', hR'', hsub'', hbR''⟩ := shrink b (notMem_closedBall_of hb h2)
    have hGb := differentiableOn_div_sub_of_notMem (hG.mono hsub'') hbR''
    have := circleIntegral_div_sub hR hR'' hGb ha
    rw [ite_eq_left h1] at this
    rw [← this]
    congr 2; funext z; rw [div_div, mul_comm (z - b)]
  · -- only `b` inside
    obtain ⟨R'', hR'', hsub'', haR''⟩ := shrink a (notMem_closedBall_of ha h1)
    have hGa := differentiableOn_div_sub_of_notMem (hG.mono hsub'') haR''
    have := circleIntegral_div_sub hR hR'' hGa hb
    rw [ite_eq_left h2] at this
    rw [← this]
    congr 2; funext z; rw [div_div]
  · -- both outside
    have hao := notMem_closedBall_of ha h1
    have hbo := notMem_closedBall_of hb h2
    have hd : DifferentiableOn ℂ (fun z => G z / ((z - a) * (z - b))) (closedBall c R) :=
      (hG.mono hsub).div (by fun_prop) fun z hz =>
        mul_ne_zero (sub_ne_zero.2 fun h => hao (h ▸ hz)) (sub_ne_zero.2 fun h => hbo (h ▸ hz))
    rw [circleIntegral_eq_zero_of_closedBall hR.le hd, mul_zero]

/-- **Finitely many zeros.** If `g` is analytic near the closed disc and nonzero on the circle,
its zeros in the closed disc form a finite set inside the open disc. -/
theorem exists_finset_zeros {c : ℂ} {R R' : ℝ} (hRR' : R < R') {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c R')) (hsph : ∀ z ∈ sphere c R, g z ≠ 0)
    (hne : (sphere c R).Nonempty) :
    ∃ S : Finset ℂ, (∀ z ∈ closedBall c R, g z = 0 → z ∈ S) ∧ (∀ z ∈ S, z ∈ ball c R) := by
  have hsub : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
  set Z0 := {z | z ∈ closedBall c R ∧ g z = 0}
  have hfin : Z0.Finite := by
    by_contra hinf
    obtain ⟨p, hp, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall c R) (fun z hz => hz.1)
    have hfreq : ∃ᶠ z in 𝓝[≠] p, g z = 0 := by
      rw [accPt_iff_frequently] at hacc
      rw [Filter.Frequently, Filter.Eventually, mem_nhdsWithin]
      intro hev
      obtain ⟨U, hU, hpU, hUsub⟩ := hev
      have : ∀ᶠ y in 𝓝 p, ¬ (y ≠ p ∧ y ∈ Z0) := by
        filter_upwards [hU.mem_nhds hpU] with y hy
        rintro ⟨hyp, hyZ⟩
        exact hUsub ⟨hy, hyp⟩ hyZ.2
      exact hacc this
    have hzero := (hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball c R').isPreconnected (hsub hp) hfreq
    obtain ⟨z, hz⟩ := hne
    exact hsph z hz (hzero (hsub (sphere_subset_closedBall hz)))
  refine ⟨hfin.toFinset, fun z hz h0 => (Set.Finite.mem_toFinset hfin).2 ⟨hz, h0⟩,
    fun z hz => ?_⟩
  rw [Set.Finite.mem_toFinset] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [← ball_union_sphere] at hz1
  rcases hz1 with h | h
  · exact h
  · exact absurd hz2 (hsph z h)

/-- Order of a finite product (in `ℕ∞`). -/
theorem analyticOrderAt_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (ha : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    analyticOrderAt (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  | insert i s hi ih =>
    have ha' : ∀ j ∈ s, AnalyticAt ℂ (f j) z := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show (fun w => f i w * ∏ j ∈ s, f j w) = f i * fun w => ∏ j ∈ s, f j w from rfl,
      analyticOrderAt_mul (ha i (Finset.mem_insert_self i s)) (Finset.analyticAt_fun_prod s ha'),
      ih ha']

/-- **Order of a finite product.** -/
theorem analyticOrderNatAt_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (ha : ∀ i ∈ s, AnalyticAt ℂ (f i) z) (hfin : ∀ i ∈ s, analyticOrderAt (f i) z ≠ ⊤) :
    analyticOrderNatAt (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderNatAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, this]
  | insert i s hi ih =>
    have ha' : ∀ j ∈ s, AnalyticAt ℂ (f j) z := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hfin' : ∀ j ∈ s, analyticOrderAt (f j) z ≠ ⊤ :=
      fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    have hprodfin : analyticOrderAt (fun w => ∏ j ∈ s, f j w) z ≠ ⊤ := by
      rw [analyticOrderAt_prod s ha']
      exact WithTop.sum_ne_top.2 hfin'
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show (fun w => f i w * ∏ j ∈ s, f j w) = f i * fun w => ∏ j ∈ s, f j w from rfl,
      analyticOrderNatAt_mul (ha i (Finset.mem_insert_self i s)) (Finset.analyticAt_fun_prod s ha')
        (hfin i (Finset.mem_insert_self i s)) hprodfin, ih ha' hfin']

end LTFixedRank
