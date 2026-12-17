import LTSmallExp.Local.Matrix.Schur.Operator
import LTSmallExp.Local.Matrix.Schur.Cores
import LTSmallExp.Local.Matrix.Schur.Diffuse
import LTSmallExp.Local.Matrix.Schur.Support

/-!
# The Schur complement of the cores: the neutral-plus-diffuse block (`local-matrix.md` §6)

The two bounds on the inputs neutral on every core that the Schur complement needs, at complex
momentum `k = e^z` on the rectangle `-27T < Re z < 1/2`, `|Im z| < c₀`:

* `coupling_le`: `‖P (B_Z(e^z) - 1) (Σ_j a_j ζ_j)‖ ≤ e^{-c/g} |a|`;
* `neutral_block_le`: `‖P B_Z(e^z) P‖ ≤ 1 - √g/2`, so the neutral block `1 - P B_Z(e^z) P` is
  invertible with inverse of norm `≤ 2/√g`.

Proof. The charge vectors live on the core region `D`, so `P` commutes with `1_D` and
`1_{Dᶜ} P = 1_{Dᶜ}`; the pole vectors live on `D`. Hence
`P A ζ_a = 1_D P A ζ_a + 1_{Dᶜ} B_Z(e^z) 1_D ζ_a` (`core_coupling_le`, `diffuse_coupling_le`,
`‖ζ_a‖² ≤ 2 |a|²`), and `P B P` is the block-diagonal operator
`1_D P B P 1_D ⊕ 1_{Dᶜ} B 1_{Dᶜ}` (norm `≤ max(1/2, 1 - √g)` by `neutral_core_block_le`,
`diffuse_block_le`) plus the two couplings `1_D P B 1_{Dᶜ}` and `1_{Dᶜ} B P 1_D` (norm `≤ e^{-c/g}`
by `diffuse_coupling_le` at `z` and, through `adjoint_bsC`, at `z̄`). Neither bound involves a sum
over the cores, so nothing depends on their number `m`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-- **The coupling of the charges to the neutral inputs**:
`‖P (B_Z(e^z) - 1) (Σ_j a_j ζ_j)‖ ≤ e^{-c/g} |a|`. -/
theorem coupling_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c c₀ : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
        ∀ a : Fin m → ℂ,
          ‖projN g b Z x (formOpC Z z (poleComb g b Z x a))‖ ≤
            Real.exp (-(c / g)) * Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, c₁, c₁', hν₁, hc₁, hc₁', E1⟩ := core_coupling_le b csep hb hcsep
  obtain ⟨ν₂, c₂, c₂', hν₂, hc₂, hc₂', E2⟩ := diffuse_coupling_le b csep hb hcsep
  set c := min c₁ c₂ / 2 with hc_def
  have hc : 0 < c := by positivity
  have hc1 : 2 * c ≤ c₁ := by rw [hc_def]; linarith [min_le_left c₁ c₂]
  have hc2 : 2 * c ≤ c₂ := by rw [hc_def]; linarith [min_le_right c₁ c₂]
  refine ⟨min (min ν₁ ν₂) (1 / 16), c, min c₁' c₂', by positivity, hc, by positivity, ?_⟩
  intro ν hν0 hν
  have hνa : ν ≤ ν₁ := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνb : ν ≤ ν₂ := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν16 : ν ≤ 1 / 16 := hν.trans (min_le_right _ _)
  filter_upwards [E1 ν hν0 hνa, E2 ν hν0 hνb, Point.eventually_four_coreRad_le hb hcsep,
    Selection.eventually_exp_neg_le (a := 1) (c := c) (C := 1 / 3) (N := 0) one_pos hc
      (by norm_num), self_mem_nhdsWithin] with g hE1 hE2 hd hs hg
  have hg : (0 : ℝ) < g := hg
  rw [Real.rpow_neg_one, Real.rpow_zero, mul_one] at hs
  intro n Cs lam ε Z m x hLP hε H z h1 h2 h3 a
  have hZ : IsPot g Z := hLP.admissible.isPot
  have h3a : |z.im| < c₁' := h3.trans_le (min_le_left _ _)
  have h3b : |z.im| < c₂' := h3.trans_le (min_le_right _ _)
  set E := Real.exp (-(c / g)) with hE_def
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE3 : E ≤ 1 / 3 := by rw [hE_def, div_eq_mul_inv]; exact hs
  have hx : ∀ c' : ℝ, 2 * c ≤ c' → Real.exp (-(c' / g)) ≤ E ^ 2 := by
    intro c' hc'
    rw [hE_def, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * c / g ≤ c' / g := by gcongr
    have h2 : 2 * c / g = c / g + c / g := by ring
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by norm_num)
  set s := Real.sqrt (∑ j, ‖a j‖ ^ 2) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h2nd : restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
      (projN g b Z x (formOpC Z z (poleComb g b Z x a))) =
      (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
        bsC Z (Complex.exp z) ∘L restrC (coreRegion g b x) (measurableSet_coreRegion g b x))
        (poleComb g b Z x a) := by
    rw [restrC_compl_projN, formOpC, sub_apply, one_apply_eq_self, map_sub, restrC_compl_poleComb hg hZ H, sub_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, restrC_poleComb hg hZ H]
  have hdec : projN g b Z x (formOpC Z z (poleComb g b Z x a)) =
      restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (projN g b Z x (formOpC Z z (poleComb g b Z x a))) +
      (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
        bsC Z (Complex.exp z) ∘L restrC (coreRegion g b x) (measurableSet_coreRegion g b x))
        (poleComb g b Z x a) := by
    rw [← h2nd, restrC_add_restrC_compl]
  rw [hdec]
  calc _ ≤ ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
          (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ +
        ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
          bsC Z (Complex.exp z) ∘L restrC (coreRegion g b x) (measurableSet_coreRegion g b x)‖ *
          ‖poleComb g b Z x a‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ Real.exp (-(c₁ / g)) * s + Real.exp (-(c₂ / g)) * (Real.sqrt 2 * s) :=
        add_le_add (hE1 n Cs lam ε Z m x hLP hε H z h1 h2 h3a a)
          (mul_le_mul (hE2 n Cs lam ε Z m x hLP hε H z h1 h2 h3b)
            (norm_poleComb_le hg hZ H hd hν0.le hν16 a) (norm_nonneg _) (Real.exp_pos _).le)
    _ ≤ E ^ 2 * s + E ^ 2 * (2 * s) := by
        gcongr
        · exact hx c₁ hc1
        · exact hx c₂ hc2
    _ = (3 * E) * (E * s) := by ring
    _ ≤ 1 * (E * s) := by gcongr; linarith
    _ = E * s := one_mul _

/-- **The neutral block**: `‖P B_Z(e^z) P‖ ≤ 1 - √g/2`. -/
theorem neutral_block_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c₀ : ℝ, 0 < ν₀ ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
          ‖projN g b Z x ∘L bsC Z (Complex.exp z) ∘L projN g b Z x‖ ≤ 1 - Real.sqrt g / 2 := by
  intro b csep hb hcsep
  obtain ⟨ν₁, c₁', hν₁, hc₁', E1⟩ := neutral_core_block_le b csep hb hcsep
  obtain ⟨ν₂, c₂', hν₂, hc₂', E2⟩ := diffuse_block_le b csep hb hcsep
  obtain ⟨ν₃, c₃, c₃', hν₃, hc₃, hc₃', E3⟩ := diffuse_coupling_le b csep hb hcsep
  refine ⟨min (min ν₁ ν₂) ν₃, min (min c₁' c₂') (min c₃' 1), by positivity, by positivity, ?_⟩
  intro ν hν0 hν
  have hνa : ν ≤ ν₁ := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνb : ν ≤ ν₂ := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνc : ν ≤ ν₃ := hν.trans (min_le_right _ _)
  filter_upwards [E1 ν hν0 hνa, E2 ν hν0 hνb, E3 ν hν0 hνc,
    Selection.eventually_exp_neg_le (a := 1) (c := c₃) (C := 1 / 4) (N := 1) one_pos hc₃
      (by norm_num), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with g hE1 hE2 hE3 hs hg4
  obtain ⟨hg, hg4⟩ := hg4
  rw [Real.rpow_neg_one, Real.rpow_one] at hs
  intro n Cs lam ε Z m x hLP hε H z h1 h2 h3
  have hZ : IsPot g Z := hLP.admissible.isPot
  have h3a : |z.im| < c₁' := h3.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h3b : |z.im| < c₂' := h3.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3c : |z.im| < c₃' := h3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h31 : |z.im| < 1 := h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set sg := Real.sqrt g with hsg_def
  have hsg0 : 0 ≤ sg := Real.sqrt_nonneg _
  have hsg2 : sg ^ 2 = g := Real.sq_sqrt hg.le
  have hsg : sg ≤ 1 / 2 := by nlinarith
  have hE : Real.exp (-(c₃ / g)) ≤ sg / 4 := by
    have h' : Real.exp (-(c₃ / g)) ≤ 1 / 4 * g := by rw [div_eq_mul_inv]; exact hs
    nlinarith
  have hk : 0 < (Complex.exp z).re := by
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [neg_abs_le z.im, Real.pi_gt_three]
    · linarith [le_abs_self z.im, Real.pi_gt_three]
  have hadj : ContinuousLinearMap.adjoint
      (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) ∘L bsC Z (Complex.exp z) ∘L
        restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl) =
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
        bsC Z (Complex.exp (conj z)) ∘L
        restrC (coreRegion g b x) (measurableSet_coreRegion g b x) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_restrC, adjoint_restrC, adjoint_bsC hg hZ hk, ← Complex.exp_conj,
      ContinuousLinearMap.comp_assoc]
  have hrev : ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x) ∘L
      bsC Z (Complex.exp z) ∘L
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl‖ ≤
      Real.exp (-(c₃ / g)) := by
    rw [← ContinuousLinearMap.adjoint.norm_map, hadj]
    refine hE3 n Cs lam ε Z m x hLP hε H (conj z) ?_ ?_ ?_
    · rw [Complex.conj_re]; exact h1
    · rw [Complex.conj_re]; exact h2
    · rw [Complex.conj_im, abs_neg]; exact h3c
  have hfwd := hE3 n Cs lam ε Z m x hLP hε H z h1 h2 h3c
  have hU : ∀ f, ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
      (projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
        (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f))))‖ ≤ (1 - sg) * ‖f‖ := by
    intro f
    have := (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right
      (hE1 n Cs lam ε Z m x hLP hε H z h1 h2 h3a) (norm_nonneg f))
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
  have hV : ∀ f, ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
      (bsC Z (Complex.exp z)
        (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f))‖ ≤
      (1 - sg) * ‖f‖ := by
    intro f
    have := (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right
      (hE2 n Cs lam ε Z m x hLP hε H z h1 h2 h3b) (norm_nonneg f))
    simpa only [ContinuousLinearMap.comp_apply] using this
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun f => ?_
  have hsplit : ∀ v : L2C, v = restrC (coreRegion g b x) (measurableSet_coreRegion g b x) v +
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl v :=
    fun v => (restrC_add_restrC_compl (measurableSet_coreRegion g b x) v).symm
  have e1 : projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x f)) =
      projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
        (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f))) +
      projN g b Z x (bsC Z (Complex.exp z)
        (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f)) := by
    conv_lhs => rw [hsplit f]
    rw [map_add, map_add, map_add, projN_restrC_compl]
  have e2 : projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
        (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f))) =
      restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
          (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f)))) +
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
        (bsC Z (Complex.exp z) (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
          (projN g b Z x f))) := by
    rw [restrC_projN f]
    conv_lhs => rw [hsplit (projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
        (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f))))]
    rw [restrC_compl_projN]
  have e3 : projN g b Z x (bsC Z (Complex.exp z)
        (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f)) =
      projN g b Z x (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (bsC Z (Complex.exp z)
          (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f))) +
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
        (bsC Z (Complex.exp z)
          (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f)) := by
    conv_lhs => rw [hsplit (projN g b Z x (bsC Z (Complex.exp z)
        (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f)))]
    rw [restrC_projN, restrC_compl_projN]
  have hblock := norm_block_apply_le (measurableSet_coreRegion g b x)
    (fun v => projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x v)))
    (fun v => bsC Z (Complex.exp z) v) (by linarith) hU hV f
  have hc1 : ‖projN g b Z x (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
      (bsC Z (Complex.exp z)
        (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f)))‖ ≤
      Real.exp (-(c₃ / g)) * ‖f‖ := by
    refine ((neutralC g b Z x).norm_starProjection_apply_le _).trans ?_
    have := (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right hrev (norm_nonneg f))
    simpa only [ContinuousLinearMap.comp_apply] using this
  have hc2 : ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
      (bsC Z (Complex.exp z) (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
        (projN g b Z x f)))‖ ≤ Real.exp (-(c₃ / g)) * ‖f‖ := by
    have := (ContinuousLinearMap.le_opNorm _ (projN g b Z x f)).trans
      (mul_le_mul_of_nonneg_right hfwd (norm_nonneg _))
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      ((neutralC g b Z x).norm_starProjection_apply_le f) (Real.exp_pos _).le)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, e3]
  calc _ = ‖(restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
          (projN g b Z x (bsC Z (Complex.exp z) (projN g b Z x
            (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f)))) +
        restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
          (bsC Z (Complex.exp z)
            (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f))) +
        projN g b Z x (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
          (bsC Z (Complex.exp z)
            (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f))) +
        restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
          (bsC Z (Complex.exp z) (restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
            (projN g b Z x f)))‖ := by
        congr 1
        abel
    _ ≤ (1 - sg) * ‖f‖ + Real.exp (-(c₃ / g)) * ‖f‖ + Real.exp (-(c₃ / g)) * ‖f‖ :=
        (norm_add₃_le).trans (add_le_add (add_le_add hblock hc1) hc2)
    _ ≤ (1 - sg / 2) * ‖f‖ := by nlinarith [norm_nonneg f]

end Schur

end LTSmallExp.Local
