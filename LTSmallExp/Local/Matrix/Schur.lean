import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Matrix.Point
import LTSmallExp.Local.Matrix.StripSchur
import LTSmallExp.Local.Matrix.Schur.Blocks
import LTSmallExp.Local.Matrix.Schur.Algebra
import LTSmallExp.Local.Matrix.Schur.Inertia

/-!
# The Schur complement of the cores (`local-matrix.md` §6, first bullet)

Let `C_1, …, C_m` be the cores of `Disks.LocalCores` and `w_i = chargeVec g b Z x i`, so that
`⟪w_i, u⟫` is the charge of an input `u` on the `i`-th core. Every input splits uniquely as
`u = ∑ a_i ζ_i + w`, with `a_i = ⟪w_i, u⟫`, `ζ_i` the normalized top eigenvector of the `i`-th
core at its pole (`local-matrix.md` §2) and `w` in the space `𝒩` of inputs neutral on every core.
On `𝒩` the form `⟪B_Z(k) u, u⟫ - ‖u‖²` is negative definite, uniformly for `Re k ≥ e^{-28T}`,
so the charge coordinates can be eliminated: the form becomes `2g ⟨a, S(k) a⟩` after maximizing
over `w`. The matrix `S` is the Schur complement; it is analytic in `z = log k` and agrees with
the marked matrix `M` (`markMatC`) up to `e^{-c/g}` in operator norm (by (point)(ii)).

A penalty `penalty g P w` with `P` supported on `J × J` only changes the charge block, by `-2g P`,
and inputs neutral on the cores of `J` are those with `a_J = 0`. Therefore the two positive
counts that `dropPen` subtracts are the positive indices of `S - P` and of the principal
submatrix of `S` on `Jᶜ`.

* `schur_reduction`: the statement, with `S : ℂ → Matrix (Fin m) (Fin m) ℂ` indexed by all
  cores, its real restriction `SR`, analyticity and the bound against `markMatC` on the
  rectangle `-27T < Re z < 1/2`, `|Im z| < c₀`, and the two index identities on the real
  segment `-25T ≤ t ≤ 0`, `k = e^t`.

The operator norm of a complex matrix is the `ℓ²` operator norm
(`Matrix.Norms.L2Operator`).

## Assembly

`S z` is the symmetric part of the raw Schur complement `Schur.schurRaw` at `k = e^z`,
`2g S_ij = ⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A D⁻¹ P A ζ_j⟫` with `A = B_Z(e^z) - 1`, `P` the projection onto
the inputs neutral on every core and `D = 1 - P B_Z(e^z) P`; `SR` is the same at real `t`.

* holomorphy: `Schur.differentiableAt_bsC_exp`, the neutral block is invertible
  (`Schur.neutral_block_le`, `Schur.isUnit_neutralBlockC`) and
  `Schur.differentiableAt_schurRaw_apply`;
* real points: `Schur.schurRaw_ofReal`;
* the bound against `markMatC`: the charge block (`Schur.charge_block_le`) plus the coupling term,
  `‖P A ζ_a‖, ‖P A† ζ_a‖ ≤ e^{-c₂/g} |a|` (`Schur.coupling_le` at `z` and `z̄`, with
  `A(z)† = A(z̄)` from `Schur.adjoint_bsC`) and `‖D⁻¹‖ ≤ 2/√g` (`Schur.neutral_block_le`), so the
  coupling term is `≤ e^{-2c₂/g}/g^{3/2}` (`Schur.norm_schurRaw_sub_le`);
* the index identities: `Schur.index_identities` at `k = e^t`, its hypothesis
  `‖P B_Z(e^t) P‖ < 1` from `Schur.norm_compressR_le` and `Schur.neutral_block_le`, and the indices
  only see the quadratic form (`Schur.posIdx_symm2_sub`, `Schur.subIdx_symm2`).
-/

open MeasureTheory Metric Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

/-- **The Schur complement of the cores** (`local-matrix.md` §6, first bullet). -/
theorem schur_reduction : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c c₀ : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∃ (S : ℂ → Matrix (Fin m) (Fin m) ℂ) (SR : ℝ → Matrix (Fin m) (Fin m) ℝ),
          (∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
            DifferentiableAt ℂ S z) ∧
          (∀ z : ℂ, (S z).IsSymm) ∧
          (∀ t : ℝ, S t = (SR t).map (fun a : ℝ => (a : ℂ)) ∧ (SR t).IsSymm) ∧
          (∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
            ‖S z - markMatC (markAt g b Z x) x z‖ ≤ Real.exp (-(c / g))) ∧
          ∀ (J : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ) (t : ℝ),
            P.IsSymm → (∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) →
            -(25 * Scales.T g) ≤ t → t ≤ 0 →
            ((posDim (bsMul Z (Real.exp t) - penalty g P (chargeVec g b Z x)) ⊤).toNat : ℝ) =
                posIdx (SR t - P) ∧
              ((posDim (bsMul Z (Real.exp t) - penalty g P (chargeVec g b Z x))
                  (neutralOn g b Z x J)).toNat : ℝ) = subIdx (SR t) Jᶜ := by
  intro b csep hb hcsep
  obtain ⟨ν₁, c₁, c₁', hν₁, hc₁, hc₁', E1⟩ := Schur.charge_block_le b csep hb hcsep
  obtain ⟨ν₂, c₂, c₂', hν₂, hc₂, hc₂', E2⟩ := Schur.coupling_le b csep hb hcsep
  obtain ⟨ν₃, c₃', hν₃, hc₃', E3⟩ := Schur.neutral_block_le b csep hb hcsep
  set c := min c₁ c₂ / 2 with hc_def
  have hc : 0 < c := by positivity
  have h2c₁ : 2 * c ≤ c₁ := by rw [hc_def]; linarith [min_le_left c₁ c₂]
  have h2c₂ : 2 * c ≤ c₂ := by rw [hc_def]; linarith [min_le_right c₁ c₂]
  set c₀ := min (min c₁' c₂') (min c₃' 1) with hc₀_def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀₁ : c₀ ≤ c₁' := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀₂ : c₀ ≤ c₂' := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀₃ : c₀ ≤ c₃' := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀₄ : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min ν₁ ν₂) (min ν₃ (1 / 4)), c, c₀, by positivity, hc, hc₀, fun ν hν0 hν => ?_⟩
  have hν1 : ν ≤ ν₁ := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : ν ≤ ν₂ := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : ν ≤ ν₃ := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν4 : ν ≤ 1 / 4 := hν.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [E1 ν hν0 hν1, E2 ν hν0 hν2, E3 ν hν0 hν3, Point.eventually_four_coreRad_le hb hcsep,
    Selection.eventually_exp_neg_le (a := 1) (c := c) (C := 1 / 2) (N := 0) one_pos hc
      (by norm_num),
    Selection.eventually_exp_neg_le (a := 1) (c := 3 * c) (C := 1 / 2) (N := 2) one_pos
      (by positivity) (by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hE1 hE2 hNE hd hs1 hs2 hg01
  obtain ⟨hg, hg1⟩ := hg01
  rw [Real.rpow_neg_one, Real.rpow_zero, mul_one] at hs1
  rw [Real.rpow_neg_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hs2
  intro n Cs lam ε Z m x hLP hε H
  have hZ : IsPot g Z := hLP.admissible.isPot
  have hT : 0 < Scales.T g := Scales.T_pos hg
  set E := Real.exp (-(c / g)) with hE_def
  have hE0 : 0 < E := Real.exp_pos _
  have hE12 : E ≤ 1 / 2 := by rw [hE_def, div_eq_mul_inv]; exact hs1
  have hE3c : E ^ 3 ≤ g ^ 2 / 2 := by
    calc E ^ 3 = Real.exp (-(3 * c * g⁻¹)) := by
          rw [hE_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ 1 / 2 * g ^ 2 := hs2
      _ = g ^ 2 / 2 := by ring
  have hx : ∀ c' : ℝ, 2 * c ≤ c' → Real.exp (-(c' / g)) ≤ E ^ 2 := by
    intro c' hc'
    rw [hE_def, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * c / g ≤ c' / g := by gcongr
    have h2 : 2 * c / g = c / g + c / g := by ring
    linarith
  have hs0 : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hs1' : Real.sqrt g ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hg1.le
  have hnum : E ^ 2 + (2 * g)⁻¹ * (E ^ 2 * (2 / Real.sqrt g) * E ^ 2) ≤ E := by
    have hg' : g = Real.sqrt g ^ 2 := (Real.sq_sqrt hg.le).symm
    set s := Real.sqrt g with hs_def
    have h3 : E ^ 3 ≤ s ^ 4 / 2 := by
      have : s ^ 4 = g ^ 2 := by rw [hg']; ring
      rw [this]; exact hE3c
    have h4 : s ^ 4 ≤ s ^ 3 := by
      have : s ^ 4 = s ^ 3 * s := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hs1'
    have h5 : (2 * g)⁻¹ * (E ^ 2 * (2 / s) * E ^ 2) = E ^ 4 / s ^ 3 := by
      rw [hg']; field_simp
    rw [h5]
    have h6 : E ^ 4 / s ^ 3 ≤ E / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hE0.le, mul_le_mul_of_nonneg_left h4 hE0.le]
    nlinarith [mul_le_mul_of_nonneg_left hE12 hE0.le]
  have hNB : ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
      ‖Schur.projN g b Z x ∘L Schur.bsC Z (Complex.exp z) ∘L Schur.projN g b Z x‖ ≤
        1 - Real.sqrt g / 2 :=
    fun z h1 h2 h3 => hNE n Cs lam ε Z m x hLP hε H z h1 h2 (h3.trans_le hc₀₃)
  have hπ : ∀ z : ℂ, |z.im| < c₀ → |z.im| < Real.pi / 2 := fun z h =>
    h.trans_le (hc₀₄.trans (by linarith [Real.pi_gt_three]))
  have hU : ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
      IsUnit (Schur.neutralBlockC g b Z x z) := fun z h1 h2 h3 =>
    Schur.isUnit_neutralBlockC ((hNB z h1 h2 h3).trans_lt (by linarith))
  have hadj : ∀ z : ℂ, |z.im| < c₀ →
      ContinuousLinearMap.adjoint (Schur.formOpC Z z) = Schur.formOpC Z (starRingEnd ℂ z) := by
    intro z hz
    have hz' := abs_lt.mp (hπ z hz)
    have hk : 0 < (Complex.exp z).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hz'.1, hz'.2⟩)
    simp only [Schur.formOpC]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one,
      ContinuousLinearMap.star_eq_adjoint, Schur.adjoint_bsC hg hZ hk, ← Complex.exp_conj]
  refine ⟨fun z => Schur.symm2 (Schur.schurRaw g b Z x z),
    fun t => Schur.symm2 (Schur.schurRawR g b Z x t), ?_, fun z => Schur.symm2_isSymm _, ?_, ?_, ?_⟩
  · intro z h1 h2 h3
    apply Schur.differentiableAt_of_entries
    intro i j
    have hA := Schur.differentiableAt_bsC_exp hg hZ (hπ z h3)
    have hu := hU z h1 h2 h3
    simp only [Schur.symm2, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact ((Schur.differentiableAt_schurRaw_apply hA hu i j).add
      (Schur.differentiableAt_schurRaw_apply hA hu j i)).const_mul _
  · intro t
    refine ⟨?_, Schur.symm2_isSymm _⟩
    show Schur.symm2 (Schur.schurRaw g b Z x t) = (Schur.symm2 (Schur.schurRawR g b Z x t)).map _
    rw [Schur.schurRaw_ofReal hg hZ x t, Schur.symm2_map_ofReal]
  · intro z h1 h2 h3
    have hz' : |(starRingEnd ℂ z).im| < c₂' := by
      rw [Complex.conj_im, abs_neg]; exact h3.trans_le hc₀₂
    have hM : (markMatC (markAt g b Z x) x z)ᵀ = markMatC (markAt g b Z x) x z := by
      ext i j; rw [Matrix.transpose_apply]; exact markMatC_symm _ _ _ j i
    have hN := hNB z h1 h2 h3
    have hD : ‖Ring.inverse (Schur.neutralBlockC g b Z x z)‖ ≤ 2 / Real.sqrt g := by
      refine (Schur.norm_inverse_neutralBlockC_le (hN.trans_lt (by linarith))).trans ?_
      rw [← inv_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hR := Schur.norm_schurRaw_sub_le hg (ε := Real.exp (-(c₂ / g)))
      (ε' := Real.exp (-(c₂ / g))) (Real.exp_pos _).le (Real.exp_pos _).le
      (fun a => hE2 n Cs lam ε Z m x hLP hε H z h1 h2 (h3.trans_le hc₀₂) a)
      (fun a => by
        rw [hadj z h3]
        exact hE2 n Cs lam ε Z m x hLP hε H (starRingEnd ℂ z) (by rw [Complex.conj_re]; exact h1)
          (by rw [Complex.conj_re]; exact h2) hz' a)
      (markMatC (markAt g b Z x) x z)
    have hC := hE1 n Cs lam ε Z m x hLP hε H z h1 h2 (h3.trans_le hc₀₁)
    calc ‖Schur.symm2 (Schur.schurRaw g b Z x z) - markMatC (markAt g b Z x) x z‖
        ≤ ‖Schur.schurRaw g b Z x z - markMatC (markAt g b Z x) x z‖ :=
          Schur.norm_symm2_sub_le hM
      _ ≤ _ := hR
      _ ≤ E ^ 2 + (2 * g)⁻¹ * (E ^ 2 * (2 / Real.sqrt g) * E ^ 2) := by
          gcongr
          · exact hC.trans (hx c₁ h2c₁)
          · exact hx c₂ h2c₂
          · exact hx c₂ h2c₂
      _ ≤ E := hnum
  · intro J P t hP hPJ ht1 ht2
    have hN : ‖Schur.projNR g b Z x ∘L bsMul Z (Real.exp t) ∘L Schur.projNR g b Z x‖ < 1 := by
      refine (Schur.norm_compressR_le hg hZ x t).trans_lt ?_
      refine (hNB (t : ℂ) ?_ ?_ ?_).trans_lt (by linarith)
      · rw [Complex.ofReal_re]; linarith
      · rw [Complex.ofReal_re]; linarith
      · rw [Complex.ofReal_im, abs_zero]; exact hc₀
    obtain ⟨h1, h2⟩ := Schur.index_identities hg hZ H hν4 hd hN J P hP hPJ
    exact ⟨h1.trans (Schur.posIdx_symm2_sub _ _).symm, h2.trans (Schur.subIdx_symm2 _ _).symm⟩

end LTSmallExp.Local
