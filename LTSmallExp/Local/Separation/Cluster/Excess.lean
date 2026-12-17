import LTSmallExp.Local.Separation.Cluster.Config

/-!
# `tr(B₁)₋` and the integrated trace excess (paper, lines 873–878)

On `[1, 2]` the matrices `B_t = M_J(t/r₀)` have nonnegative diagonals and decrease in `t`
(`quadForm_markMatrix_le`), so `tr(B₁)₋ ≤ tr(B_t)₋ = H_J(log(t/r₀))` (`Trace.traceGap_eq_negTrace`;
the marks of `J` are not clipped). By restriction monotonicity (`Trace.traceGap_comp_le`)
`H_J ≤ H_I` for `J ⊆ I`, and integrating over `z = log(t/r₀) ∈ [log(1/r₀), log(2/r₀)]`, where
`e^{rz} ≥ 1/2`, gives `(log 2/2) tr(B₁)₋ ≤ P(I)` (`negTrace_le_excessInt`). The integral defining
`P(I)` converges since `H_I` is continuous and vanishes for large `z` (`integrableOn_excess`).
-/

open MeasureTheory Set Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local.Cluster

open LTFixedRank.Exps (r)

variable {m : ℕ} {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem clusterMat_eq (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m))
    (r₀ t : ℝ) :
    clusterMat g b Z x J r₀ t = Trace.markMatrix (markAt g b Z x ∘ Subtype.val)
      (x ∘ Subtype.val) (Real.log (t / r₀)) := by
  rw [clusterMat, markMat, submatrix_markMatrix Subtype.val_injective]

theorem norm_rescale_le {c : Plane} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : sitesNear x c r₀) :
    ‖rescale (x ∘ Subtype.val) c r₀ l‖ ≤ 1 := by
  rw [rescale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀), Function.comp_apply,
    ← dist_eq_norm, inv_mul_le_iff₀ hr₀, mul_one]
  exact (Finset.mem_filter.1 l.2).2

/-- `e^{rz} H_I(z)` is integrable on `(a, ∞)`. -/
theorem integrableOn_excess (hx : Function.Injective x) (hT : 0 < Scales.T g)
    (I : Finset (Fin m)) (a : ℝ) :
    IntegrableOn (fun z => Real.exp (r g * z) * excess g b Z x I z) (Ioi a) := by
  have hc : Continuous fun z => Real.exp (r g * z) * excess g b Z x I z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Trace.continuous_traceGap (30 * Scales.T g)
        (fun l : I => max (markAt g b Z x l) (-(20 * Scales.T g))) (fun l : I => x l))
  obtain ⟨Z₀, hZ₀⟩ := Trace.eventually_traceGap_eq_zero (x := fun l : I => x l)
    (hx.comp Subtype.val_injective) (fun l : I => max (markAt g b Z x l) (-(20 * Scales.T g)))
    (by positivity : 0 < 30 * Scales.T g)
  have h1 : IntegrableOn (fun z => Real.exp (r g * z) * excess g b Z x I z)
      (Ioc a (max Z₀ a)) := hc.integrableOn_Ioc
  have h2 : IntegrableOn (fun z => Real.exp (r g * z) * excess g b Z x I z) (Ioi (max Z₀ a)) := by
    refine integrableOn_zero.congr_fun (fun z hz => ?_) measurableSet_Ioi
    have h0 : excess g b Z x I z = 0 := (hZ₀ z ((le_max_left _ _).trans (le_of_lt hz))).1
    simp [h0]
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right Z₀ a)]
  exact h1.union h2

/-- `(log 2/2) tr(B₁)₋ ≤ P(I)` for `J = J(r₀) ⊆ I = J(R)` (lines 873–878). -/
theorem negTrace_le_excessInt (hx : Function.Injective x) (c : Plane) {r₀ R : ℝ}
    (hT : 0 < Scales.T g) (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hlow : -(25 * Scales.T g) < -Real.log r₀)
    (hexp : ∀ z, -Real.log r₀ ≤ z → 1 / 2 ≤ Real.exp (r g * z))
    (hmark : ∀ l ∈ sitesNear x c r₀, -(20 * Scales.T g) ≤ markAt g b Z x l)
    (hdiag : ∀ l ∈ sitesNear x c r₀, Real.log 2 ≤ markAt g b Z x l + Real.log r₀) :
    Real.log 2 / 2 * Trace.negTrace (clusterMat g b Z x (sitesNear x c r₀) r₀ 1) ≤
      excessInt g b Z x (sitesNear x c R) := by
  set J := sitesNear x c r₀ with hJ
  set I := sitesNear x c R with hI
  set N₁ := Trace.negTrace (clusterMat g b Z x J r₀ 1) with hN₁
  have hJI : ∀ l ∈ J, l ∈ I := fun l hl => by
    simp only [hJ, hI, sitesNear, Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.trans hR⟩
  have hpJ : Function.Injective (x ∘ (Subtype.val : J → Fin m)) := hx.comp Subtype.val_injective
  obtain ⟨KH, -, hheat⟩ := exists_heatData.{0}
  have hstep : ∀ z ∈ Icc (-Real.log r₀) (-Real.log r₀ + Real.log 2),
      N₁ ≤ excess g b Z x I z := by
    intro z hz
    set t := r₀ * Real.exp z with ht
    have ht1 : 1 ≤ t := by
      have h1 : Real.exp (-Real.log r₀) ≤ Real.exp z := Real.exp_le_exp.2 hz.1
      rw [Real.exp_neg, Real.exp_log hr₀] at h1
      calc (1 : ℝ) = r₀ * r₀⁻¹ := (mul_inv_cancel₀ hr₀.ne').symm
        _ ≤ t := mul_le_mul_of_nonneg_left h1 hr₀.le
    have hzt : Real.log (t / r₀) = z := by
      rw [ht, mul_div_cancel_left₀ _ hr₀.ne', Real.log_exp]
    have hmono : N₁ ≤ Trace.negTrace (clusterMat g b Z x J r₀ t) := by
      rw [hN₁, clusterMat_eq, clusterMat_eq]
      have h := Trace.negTrace_le_of_quadForm
        (Trace.markMatrix_isHermitian (markAt g b Z x ∘ (Subtype.val : J → Fin m))
          (x ∘ Subtype.val) (Real.log (t / r₀)))
        (Trace.markMatrix_isHermitian (markAt g b Z x ∘ (Subtype.val : J → Fin m))
          (x ∘ Subtype.val) (Real.log (1 / r₀))) zero_le_one le_rfl (fun v => ?_)
      · simpa using h
      · rw [one_mul, zero_mul, sub_zero]
        exact quadForm_markMatrix_le _ hpJ c hr₀ ht1 v (hheat _ (norm_rescale_le hr₀) v)
    have hgap : Trace.negTrace (clusterMat g b Z x J r₀ t) ≤ excess g b Z x I z := by
      have hdz : ∀ l : J, 0 ≤ (markAt g b Z x ∘ Subtype.val) l - z := by
        intro l
        have h1 := hdiag l.1 l.2
        have h2 := hz.2
        simp only [Function.comp_apply]
        linarith
      have hU : ∀ l : J, -(2 * (30 * Scales.T g)) ≤ (markAt g b Z x ∘ Subtype.val) l - z :=
        fun l => by have := hdz l; linarith
      have heq := Trace.traceGap_eq_negTrace (30 * Scales.T g) (markAt g b Z x ∘ Subtype.val)
        (x ∘ Subtype.val) hU
      have h0 : ∑ l : J, max (z - (markAt g b Z x ∘ Subtype.val) l) 0 = 0 :=
        Finset.sum_eq_zero fun l _ => max_eq_right (by linarith [hdz l])
      rw [h0, sub_zero] at heq
      rw [clusterMat_eq, hzt, ← heq]
      let f : J → I := fun l => ⟨l.1, hJI l.1 l.2⟩
      have hf : Function.Injective f := fun l k h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h'
      have hle := Trace.traceGap_comp_le hf (30 * Scales.T g)
        (fun l : I => max (markAt g b Z x l) (-(20 * Scales.T g))) (fun l : I => x l) z
      have hs : (fun l : I => max (markAt g b Z x l) (-(20 * Scales.T g))) ∘ f =
          markAt g b Z x ∘ Subtype.val := funext fun l => max_eq_left (hmark l.1 l.2)
      rw [hs] at hle
      exact hle
    exact hmono.trans hgap
  have hF := integrableOn_excess (b := b) (Z := Z) hx hT I (-(25 * Scales.T g))
  have hsub : Icc (-Real.log r₀) (-Real.log r₀ + Real.log 2) ⊆ Ioi (-(25 * Scales.T g)) :=
    fun z hz => lt_of_lt_of_le hlow hz.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc Real.log 2 / 2 * N₁ = ∫ _ in Icc (-Real.log r₀) (-Real.log r₀ + Real.log 2), N₁ / 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ ≤ ∫ z in Icc (-Real.log r₀) (-Real.log r₀ + Real.log 2),
          Real.exp (r g * z) * excess g b Z x I z := by
        refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hF.mono_set hsub)
          measurableSet_Icc fun z hz => ?_
        have h1 := hstep z hz
        have h2 := hexp z hz.1
        have h3 : 0 ≤ excess g b Z x I z := Trace.traceGap_nonneg _ _ _ _
        nlinarith
    _ ≤ excessInt g b Z x I := by
        refine setIntegral_mono_set hF
          (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le
            (Trace.traceGap_nonneg _ _ _ _))
          (Eventually.of_forall fun z (hz : z ∈ Icc (-Real.log r₀) (-Real.log r₀ + Real.log 2)) =>
            (hsub hz : z ∈ Ioi (-(25 * Scales.T g))))

end LTSmallExp.Local.Cluster
