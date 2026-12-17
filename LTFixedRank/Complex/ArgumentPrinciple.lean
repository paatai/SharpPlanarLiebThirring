import Mathlib

/-!
# Weighted zero sums on circles

Paper §6.4 counts the zeros of `det (-M z)` inside contours and computes
`Σ e^{r z_k} - Σ e^{r ℓ_i}` (coupled minus separate powers) by integrating `log det (I - X_f)`
by parts. We work with circles (each cluster of roots is enclosed by one circle) and prove:

* `LTFixedRank.circleIntegral_mul_logDeriv_eq_sum` (weighted argument principle): if `g` is
  analytic on `ball c R'`, `R < R'`, and every zero of `g` in `closedBall c R` lies in a finite set
  `S ⊆ ball c R`, then for every `φ` analytic on `ball c R'`
  `(2πi)⁻¹ ∮_{|z-c|=R} φ g'/g = Σ_{s ∈ S} ord_s g · φ s`.
* `LTFixedRank.circleIntegral_logDeriv_sub` (integration by parts): if `g = h · exp L` near the
  circle then `∮ φ g'/g - ∮ φ h'/h = -∮ φ' L`.
* `LTFixedRank.sum_zeros_sub_sum_zeros`: the two combined,
  `Σ_S ord g · φ - Σ_T ord h · φ = -(2πi)⁻¹ ∮ φ' L`, with the special cases
  `LTFixedRank.sum_order_eq_sum_order` (`φ = 1`: equal zero counts, which replaces the homotopy
  and Rouché argument) and `LTFixedRank.sum_exp_zeros_sub_sum_exp_zeros` (`φ = e^{r z}`).

Also Cauchy's estimate and Cauchy's theorem in the form used in §6.4.
-/

open Complex Set Metric

namespace LTFixedRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy's estimate** on a closed disc. -/
theorem norm_deriv_le_of_closedBall {f : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hf.diffContOnCl_ball subset_rfl)
    (fun z hz => hM z (sphere_subset_closedBall hz))

/-- **Cauchy's theorem** on a circle for a function analytic on a neighbourhood of the closed
disc. -/
theorem circleIntegral_eq_zero_of_closedBall [CompleteSpace E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f (closedBall c R)) : (∮ z in C(c, R), f z) = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty hf.continuousOn
    (fun z hz => hf.differentiableAt (closedBall_mem_nhds_of_mem (by simpa using hz)))

private lemma two_pi_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

private lemma analyticOrderNatAt_sub_const (s₀ s : ℂ) :
    analyticOrderNatAt (fun z : ℂ => z - s₀) s = if s = s₀ then 1 else 0 := by
  split_ifs with h
  · subst h
    have := analyticOrderAt_centeredMonomial (z₀ := s) (n := 1)
    simp only [pow_one] at this
    simp [analyticOrderNatAt, this]
  · have : analyticOrderAt (fun z : ℂ => z - s₀) s = 0 :=
      analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 h))
    simp [analyticOrderNatAt, this]

private lemma analyticOrderAt_sub_const_ne_top (s₀ s : ℂ) :
    analyticOrderAt (fun z : ℂ => z - s₀) s ≠ ⊤ := by
  by_cases h : s = s₀
  · subst h
    have := analyticOrderAt_centeredMonomial (z₀ := s) (n := 1)
    simp only [pow_one] at this
    rw [show (fun z : ℂ => z - s) = (· - s) from rfl, this]
    exact ENat.natCast_ne_top 1
  · have h0 : analyticOrderAt (fun z : ℂ => z - s₀) s = 0 :=
      analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 h))
    rw [h0]
    exact ENat.zero_ne_top

private lemma analyticOrderAt_ne_top_of_ne_zero {c : ℂ} {R' : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c R')) {x y : ℂ} (hx : x ∈ ball c R') (hgx : g x ≠ 0)
    (hy : y ∈ ball c R') : analyticOrderAt g y ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hg.analyticOnNhd isOpen_ball)
    (convex_ball c R').isPreconnected hx hy
    (by rw [Ne, analyticOrderAt_eq_top]; intro h; exact hgx h.self_of_nhds)

/-- **Weighted argument principle on a circle.** -/
theorem circleIntegral_mul_logDeriv_eq_sum {c : ℂ} {R R' : ℝ} {g φ : ℂ → ℂ} (hR : 0 < R)
    (hRR' : R < R') (hg : DifferentiableOn ℂ g (ball c R'))
    (hφ : DifferentiableOn ℂ φ (ball c R')) (S : Finset ℂ)
    (hS : ∀ z ∈ closedBall c R, g z = 0 → z ∈ S) (hSb : ∀ z ∈ S, z ∈ ball c R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(c, R), φ z * (deriv g z / g z)) =
      ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * φ s := by
  have hsub : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
  have hU : IsOpen (ball c R') := isOpen_ball
  -- induction on the total order of the zeros in `S`
  suffices H : ∀ n : ℕ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R') →
      (∀ z ∈ closedBall c R, g z = 0 → z ∈ S) →
      ∑ s ∈ S, analyticOrderNatAt g s = n →
      (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(c, R), φ z * (deriv g z / g z)) =
        ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * φ s from H _ g hg hS rfl
  intro n
  induction n with
  | zero =>
    intro g hg hS hn
    have hfin : ∀ s ∈ S, analyticOrderAt g s ≠ ⊤ := by
      intro s hs
      have hc : c + R ∈ ball c R' := hsub (by simp [abs_of_pos hR])
      have hgc : g (c + R) ≠ 0 := by
        intro h0
        have := hSb _ (hS _ (by simp [abs_of_pos hR]) h0)
        simp [abs_of_pos hR] at this
      exact analyticOrderAt_ne_top_of_ne_zero hg hc hgc (hsub (ball_subset_closedBall (hSb s hs)))
    have hz : ∀ s ∈ S, analyticOrderNatAt g s = 0 := by
      intro s hs; exact (Finset.sum_eq_zero_iff.1 hn) s hs
    have hne : ∀ z ∈ closedBall c R, g z ≠ 0 := by
      intro z hz0 h0
      have hs := hS z hz0 h0
      have h1 := hz z hs
      have h2 : analyticOrderAt g z = 0 := by
        rcases ENat.toNat_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h (hfin z hs)
      rw [analyticOrderAt_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact h2 (hg.analyticOnNhd hU z (hsub hz0))
      · exact h2 h0
    have hd : DifferentiableOn ℂ (fun z => φ z * (deriv g z / g z)) (closedBall c R) :=
      ((hφ.mono hsub).mul (((hg.deriv hU).mono hsub).div (hg.mono hsub) hne))
    rw [circleIntegral_eq_zero_of_closedBall hR.le hd]
    simp
    exact (Finset.sum_eq_zero fun s hs => by simp [hz s hs]).symm
  | succ m ih =>
    intro g hg hS hn
    obtain ⟨s₀, hs₀, hpos⟩ : ∃ s₀ ∈ S, analyticOrderNatAt g s₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hn
      exact Nat.zero_ne_add_one m hn
    have hs₀b : s₀ ∈ ball c R' := hsub (ball_subset_closedBall (hSb s₀ hs₀))
    have hg0 : g s₀ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos
    set g₁ := dslope g s₀ with hg₁def
    have hfac : ∀ z, g z = (z - s₀) * g₁ z := by
      intro z
      have := sub_smul_dslope g s₀ z
      rw [hg0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfac' : g = (fun z => z - s₀) * g₁ := funext hfac
    have hg₁ : DifferentiableOn ℂ g₁ (ball c R') :=
      (Complex.differentiableOn_dslope (hU.mem_nhds hs₀b)).2 hg
    have hS₁ : ∀ z ∈ closedBall c R, g₁ z = 0 → z ∈ S := by
      intro z hz h0
      exact hS z hz (by rw [hfac, h0, mul_zero])
    -- orders
    have hord : ∀ s ∈ S, analyticOrderNatAt g s =
        (if s = s₀ then 1 else 0) + analyticOrderNatAt g₁ s := by
      intro s hs
      have hsU : s ∈ ball c R' := hsub (ball_subset_closedBall (hSb s hs))
      have ha₁ : AnalyticAt ℂ g₁ s := hg₁.analyticOnNhd hU s hsU
      have hlin : AnalyticAt ℂ (fun z : ℂ => z - s₀) s := by fun_prop
      have hc : c + R ∈ ball c R' := hsub (by simp [abs_of_pos hR])
      have hgc : g (c + R) ≠ 0 := by
        intro h0
        have := hSb _ (hS _ (by simp [abs_of_pos hR]) h0)
        simp [abs_of_pos hR] at this
      have htop : analyticOrderAt g₁ s ≠ ⊤ := by
        intro htop
        have hgtop : analyticOrderAt g s = ⊤ := by
          rw [hfac']; exact analyticOrderAt_mul_eq_top_of_right htop
        exact analyticOrderAt_ne_top_of_ne_zero hg hc hgc hsU hgtop
      have hlintop := analyticOrderAt_sub_const_ne_top s₀ s
      rw [hfac', analyticOrderNatAt_mul hlin ha₁ hlintop htop, analyticOrderNatAt_sub_const]
    have hn₁ : ∑ s ∈ S, analyticOrderNatAt g₁ s = m := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib, Finset.sum_ite_eq' S s₀,
        ite_eq_left hs₀] at hn
      omega
    have IH := ih g₁ hg₁ hS₁ hn₁
    -- the integrand splits on the circle
    have hsph : ∀ z ∈ sphere c R, z ≠ s₀ ∧ g₁ z ≠ 0 := by
      intro z hz
      have hz' : z ∉ ball c R := by
        intro hb; rw [mem_sphere] at hz; rw [mem_ball] at hb; linarith
      refine ⟨fun h => hz' (h ▸ hSb s₀ hs₀), fun h0 => hz' (hSb z ?_)⟩
      exact hS₁ z (sphere_subset_closedBall hz) h0
    have hderiv : ∀ z ∈ ball c R', deriv g z = g₁ z + (z - s₀) * deriv g₁ z := by
      intro z hz
      have hd₁ := (hg₁.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have := ((hasDerivAt_id z).sub_const s₀).mul hd₁
      rw [hfac']
      simpa using this.deriv
    have heq : EqOn (fun z => φ z * (deriv g z / g z))
        (fun z => (z - s₀)⁻¹ • φ z + φ z * (deriv g₁ z / g₁ z)) (sphere c R) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hsph z hz
      have h1' : z - s₀ ≠ 0 := sub_ne_zero.2 h1
      simp only [smul_eq_mul]
      rw [hderiv z (hsub (sphere_subset_closedBall hz)), hfac z]
      field_simp
    have hcont₁ : ContinuousOn (fun z => (z - s₀)⁻¹ • φ z) (sphere c R) := by
      have hinv : ContinuousOn (fun z : ℂ => (z - s₀)⁻¹) (sphere c R) :=
        ContinuousOn.inv₀ (by fun_prop) (fun z hz => sub_ne_zero.2 (hsph z hz).1)
      exact hinv.smul (hφ.mono (sphere_subset_closedBall.trans hsub)).continuousOn
    have hcont₂ : ContinuousOn (fun z => φ z * (deriv g₁ z / g₁ z)) (sphere c R) := by
      have hs' := sphere_subset_closedBall.trans hsub
      exact (hφ.mono hs').continuousOn.mul
        (((hg₁.deriv hU).mono hs').continuousOn.div (hg₁.mono hs').continuousOn
          fun z hz => (hsph z hz).2)
    rw [circleIntegral.integral_congr hR.le heq,
      circleIntegral.integral_add (hcont₁.circleIntegrable hR.le)
        (hcont₂.circleIntegrable hR.le), mul_add, IH]
    have hcauchy := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty (hSb s₀ hs₀) (hφ.mono hsub).continuousOn
      (fun z hz => hφ.differentiableAt (hU.mem_nhds (hsub (ball_subset_closedBall hz.1))))
    rw [smul_eq_mul] at hcauchy
    have hsum : ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * φ s =
        ∑ s ∈ S, (((if s = s₀ then 1 else 0 : ℕ) + analyticOrderNatAt g₁ s : ℕ) : ℂ) * φ s :=
      Finset.sum_congr rfl (fun s hs => by rw [hord s hs])
    rw [hcauchy, hsum]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hs₀]

/-- **Integration by parts against a logarithm.** If `g = h · exp L` on an open set containing
the circle, then `∮ φ g'/g - ∮ φ h'/h = -∮ φ' L`. -/
theorem circleIntegral_logDeriv_sub {c : ℂ} {R : ℝ} {g h L φ : ℂ → ℂ} {U : Set ℂ} (hR : 0 ≤ R)
    (hU : IsOpen U) (hsU : sphere c R ⊆ U) (hh : DifferentiableOn ℂ h U)
    (hL : DifferentiableOn ℂ L U) (hφ : DifferentiableOn ℂ φ U)
    (hgh : ∀ z ∈ U, g z = h z * exp (L z)) (hh0 : ∀ z ∈ sphere c R, h z ≠ 0) :
    (∮ z in C(c, R), φ z * (deriv g z / g z)) - (∮ z in C(c, R), φ z * (deriv h z / h z)) =
      -∮ z in C(c, R), deriv φ z * L z := by
  have hderiv : ∀ z ∈ U, deriv g z = deriv h z * exp (L z) + h z * (exp (L z) * deriv L z) := by
    intro z hz
    have hev : g =ᶠ[nhds z] fun w => h w * exp (L w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hgh
    rw [hev.deriv_eq]
    have hhd := (hh.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hLd := (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    exact (hhd.mul hLd.cexp).deriv
  have heq : EqOn (fun z => φ z * (deriv g z / g z))
      (fun z => φ z * (deriv h z / h z) + φ z * deriv L z) (sphere c R) := by
    intro z hz
    have hzU := hsU hz
    simp only
    rw [hderiv z hzU, hgh z hzU]
    have := hh0 z hz
    have := exp_ne_zero (L z)
    field_simp
  have hcφ := hφ.continuousOn.mono hsU
  have hcL := hL.continuousOn.mono hsU
  have hcdL := (hL.deriv hU).continuousOn.mono hsU
  have hcdφ := (hφ.deriv hU).continuousOn.mono hsU
  have hc₁ : ContinuousOn (fun z => φ z * (deriv h z / h z)) (sphere c R) :=
    hcφ.mul (((hh.deriv hU).continuousOn.mono hsU).div (hh.continuousOn.mono hsU) hh0)
  have hc₂ : ContinuousOn (fun z => φ z * deriv L z) (sphere c R) := hcφ.mul hcdL
  have hc₃ : ContinuousOn (fun z => deriv φ z * L z) (sphere c R) := hcdφ.mul hcL
  have hparts : (∮ z in C(c, R), φ z * deriv L z) + (∮ z in C(c, R), deriv φ z * L z) = 0 := by
    rw [← circleIntegral.integral_add (hc₂.circleIntegrable hR) (hc₃.circleIntegrable hR)]
    have := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (c := c) (f := fun z => φ z * L z)
      (f' := fun z => deriv φ z * L z + φ z * deriv L z) hR (fun z hz => by
        have hφd := (hφ.differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt
        have hLd := (hL.differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt
        exact (hφd.mul hLd).hasDerivWithinAt)
    rw [← this]
    congr 1; ext z; ring
  rw [circleIntegral.integral_congr hR heq,
    circleIntegral.integral_add (hc₁.circleIntegrable hR) (hc₂.circleIntegrable hR)]
  linear_combination hparts

/-- **Coupled minus separate weighted zero sums.** If `g = h · exp L` near the circle and the
zeros of `g`, `h` in the closed disc lie in finite sets `S`, `T` inside the open disc, then
`Σ_S ord g · φ - Σ_T ord h · φ = -(2πi)⁻¹ ∮ φ' L`. -/
theorem sum_zeros_sub_sum_zeros {c : ℂ} {R R' : ℝ} {g h L φ : ℂ → ℂ} {U : Set ℂ} (hR : 0 < R)
    (hRR' : R < R') (hg : DifferentiableOn ℂ g (ball c R')) (hh : DifferentiableOn ℂ h (ball c R'))
    (hφ : DifferentiableOn ℂ φ (ball c R')) (hU : IsOpen U) (hsU : sphere c R ⊆ U)
    (hUb : U ⊆ ball c R') (hL : DifferentiableOn ℂ L U) (hgh : ∀ z ∈ U, g z = h z * exp (L z))
    (S T : Finset ℂ) (hS : ∀ z ∈ closedBall c R, g z = 0 → z ∈ S) (hSb : ∀ z ∈ S, z ∈ ball c R)
    (hT : ∀ z ∈ closedBall c R, h z = 0 → z ∈ T) (hTb : ∀ z ∈ T, z ∈ ball c R) :
    ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * φ s - ∑ s ∈ T, (analyticOrderNatAt h s : ℂ) * φ s =
      -((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, R), deriv φ z * L z) := by
  have hh0 : ∀ z ∈ sphere c R, h z ≠ 0 := by
    intro z hz h0
    have := hTb z (hT z (sphere_subset_closedBall hz) h0)
    rw [mem_sphere] at hz; rw [mem_ball] at this; linarith
  rw [← circleIntegral_mul_logDeriv_eq_sum hR hRR' hg hφ S hS hSb,
    ← circleIntegral_mul_logDeriv_eq_sum hR hRR' hh hφ T hT hTb, ← mul_sub,
    circleIntegral_logDeriv_sub hR.le hU hsU (hh.mono hUb) hL (hφ.mono hUb) hgh hh0, mul_neg]

/-- Equal zero counts (`φ = 1`): if `g = h · exp L` near the circle, `g` and `h` have the same
number of zeros in the disc, counted with multiplicity. -/
theorem sum_order_eq_sum_order {c : ℂ} {R R' : ℝ} {g h L : ℂ → ℂ} {U : Set ℂ} (hR : 0 < R)
    (hRR' : R < R') (hg : DifferentiableOn ℂ g (ball c R')) (hh : DifferentiableOn ℂ h (ball c R'))
    (hU : IsOpen U) (hsU : sphere c R ⊆ U) (hUb : U ⊆ ball c R') (hL : DifferentiableOn ℂ L U)
    (hgh : ∀ z ∈ U, g z = h z * exp (L z))
    (S T : Finset ℂ) (hS : ∀ z ∈ closedBall c R, g z = 0 → z ∈ S) (hSb : ∀ z ∈ S, z ∈ ball c R)
    (hT : ∀ z ∈ closedBall c R, h z = 0 → z ∈ T) (hTb : ∀ z ∈ T, z ∈ ball c R) :
    ∑ s ∈ S, analyticOrderNatAt g s = ∑ s ∈ T, analyticOrderNatAt h s := by
  have := sum_zeros_sub_sum_zeros (φ := fun _ => 1) hR hRR' hg hh (differentiableOn_const 1)
    hU hsU hUb hL hgh S T hS hSb hT hTb
  have h0 : (∮ z in C(c, R), deriv (fun _ : ℂ => (1 : ℂ)) z * L z) = 0 := by
    simp [circleIntegral]
  rw [h0, mul_zero, neg_zero, sub_eq_zero] at this
  simp only [mul_one] at this
  exact_mod_cast this

/-- The case `φ = e^{r z}` used for powers `H^r = e^{r log H}`:
`Σ_S ord g · e^{r s} - Σ_T ord h · e^{r s} = -r (2πi)⁻¹ ∮ e^{r z} L z`. -/
theorem sum_exp_zeros_sub_sum_exp_zeros {c : ℂ} {R R' : ℝ} {g h L : ℂ → ℂ} {U : Set ℂ}
    (r : ℂ) (hR : 0 < R)
    (hRR' : R < R') (hg : DifferentiableOn ℂ g (ball c R')) (hh : DifferentiableOn ℂ h (ball c R'))
    (hU : IsOpen U) (hsU : sphere c R ⊆ U) (hUb : U ⊆ ball c R') (hL : DifferentiableOn ℂ L U)
    (hgh : ∀ z ∈ U, g z = h z * exp (L z))
    (S T : Finset ℂ) (hS : ∀ z ∈ closedBall c R, g z = 0 → z ∈ S) (hSb : ∀ z ∈ S, z ∈ ball c R)
    (hT : ∀ z ∈ closedBall c R, h z = 0 → z ∈ T) (hTb : ∀ z ∈ T, z ∈ ball c R) :
    ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * exp (r * s) -
        ∑ s ∈ T, (analyticOrderNatAt h s : ℂ) * exp (r * s) =
      -(r * ((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, R), exp (r * z) * L z)) := by
  have hφ : DifferentiableOn ℂ (fun z => exp (r * z)) (ball c R') := by fun_prop
  rw [sum_zeros_sub_sum_zeros hR hRR' hg hh hφ hU hsU hUb hL hgh S T hS hSb hT hTb]
  have hd : ∀ z, deriv (fun z => exp (r * z)) z = r * exp (r * z) := by
    intro z
    have := ((hasDerivAt_id z).const_mul r).cexp
    simpa [mul_comm] using this.deriv
  simp only [hd, mul_assoc, circleIntegral.integral_const_mul]
  ring

end LTFixedRank
