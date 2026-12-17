import LTSmallExp.Comparison.TraceExp.ElimColIdent

/-!
# Section 10: holomorphy of the band matrices

(paper, lines 1790–1797.) The free resolvent `G(s)` and `∂_j G(s)` are holomorphic in operator
norm on `Re s > 0`, with derivatives `−G(s)²` and `−∂_j G(s) G(s)`, by the first resolvent
identity; the resolvent `G_W(s) = G + G√W(1 − K_W)⁻¹√W G` is holomorphic where `1 − K_W(s)` is
invertible. Composing with `s = e^{2z}`, the fields, the columns `w_i`, `h_i`, `W₀`, `B_i` and the
matrices `S₀`, `J′` and `S′` are holomorphic on the band rectangle (`S′` where `1 − K_{X_κ}` is
invertible). The forms `z ↦ ⟨f(z̄), g(z)⟩` with `f, g` holomorphic are holomorphic.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-! ### The free resolvent -/

/-- `∂_j G(s) − ∂_j G(t) = (t − s) ∂_j G(s) G(t)`. -/
theorem freeGradC_sub_freeGradC (j : Fin 2) {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    freeGradC j s - freeGradC j t = (t - s) • (freeGradC j s ∘L freeResC t) := by
  rw [ElimCol.freeGradC_eq_fmul, ElimCol.freeGradC_eq_fmul, ElimCol.freeResC_eq_fmul,
    ElimCol.fmul_comp (ElimCol.measurable_gradSymbol j s) (ElimCol.norm_gradSymbol_le j hs)
      (ElimCol.measurable_freeSymbol t) (ElimCol.norm_freeSymbol_le ht),
    ← ElimCol.fmul_const_mul _ (m := fun ξ => ElimCol.gradSymbol j s ξ * freeSymbol t ξ)
      ((ElimCol.measurable_gradSymbol j s).mul (ElimCol.measurable_freeSymbol t))
      (ElimCol.norm_mul_le_mul (ElimCol.norm_gradSymbol_le j hs) (ElimCol.norm_freeSymbol_le ht)),
    ← ElimCol.fmul_sub (ElimCol.measurable_gradSymbol j s) (ElimCol.norm_gradSymbol_le j hs)
      (ElimCol.measurable_gradSymbol j t) (ElimCol.norm_gradSymbol_le j ht)]
  congr 1
  funext ξ
  have h := ElimCol.freeSymbol_sub hs ht ξ
  simp only [ElimCol.gradSymbol]
  linear_combination ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I * h

/-- An operator family with `F(t) − F(s) = (s − t) F(t) G` near `s`, locally bounded, has
derivative `−F(s) G` at `s`. -/
theorem hasDerivAt_of_sub_eq {F : ℂ → L2C →L[ℂ] L2C} {G : L2C →L[ℂ] L2C} {s : ℂ} {r B : ℝ}
    (hr : 0 < r) (hsub : ∀ t, dist t s < r → F t - F s = (s - t) • (F t ∘L G))
    (hB : ∀ t, dist t s < r → ‖F t‖ ≤ B) : HasDerivAt F (-(F s ∘L G)) s := by
  have hc : ContinuousAt F s := by
    refine continuousAt_of_locally_lipschitz hr (B * ‖G‖) fun t ht => ?_
    rw [dist_eq_norm, hsub t ht, norm_smul, dist_eq_norm, ← norm_neg (t - s), neg_sub]
    calc ‖s - t‖ * ‖F t ∘L G‖ ≤ ‖s - t‖ * (B * ‖G‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))) (norm_nonneg _)
      _ = B * ‖G‖ * ‖s - t‖ := by ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t => -(F t ∘L G)) (𝓝[≠] s) (𝓝 (-(F s ∘L G))) :=
    ((hc.clm_comp continuousAt_const).neg).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds s hr)] with t ht htr
  have hts : t - s ≠ 0 := sub_ne_zero.2 ht
  rw [slope_def_module, hsub t htr, smul_smul]
  have h1 : (t - s)⁻¹ * (s - t) = -1 := by
    rw [← neg_sub t s, mul_neg, inv_mul_cancel₀ hts]
  rw [h1]
  exact (neg_one_smul ℂ (F t ∘L G)).symm

/-- `G(s)` is holomorphic on `Re s > 0`, with derivative `−G(s)²`. -/
theorem hasDerivAt_freeResC {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt freeResC (-(freeResC s ∘L freeResC s)) s := by
  refine hasDerivAt_of_sub_eq (r := s.re / 2) (B := 2 / s.re) (half_pos hs)
    (fun t ht => ?_) (fun t ht => ?_)
  · have htre : 0 < t.re := by
      have := Complex.abs_re_le_norm (t - s)
      rw [← dist_eq_norm, Complex.sub_re] at this
      have := abs_le.1 this
      linarith
    exact freeResC_sub_freeResC htre hs
  · have htre : s.re / 2 ≤ t.re := by
      have := Complex.abs_re_le_norm (t - s)
      rw [← dist_eq_norm, Complex.sub_re] at this
      have := abs_le.1 this
      linarith
    refine (norm_freeResC_le (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hs]
    linarith

/-- `∂_j G(s)` is holomorphic on `Re s > 0`, with derivative `−∂_j G(s) G(s)`. -/
theorem hasDerivAt_freeGradC (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (freeGradC j) (-(freeGradC j s ∘L freeResC s)) s := by
  refine hasDerivAt_of_sub_eq (r := s.re / 2) (B := 1 / (2 * Real.sqrt (s.re / 2)))
    (half_pos hs) (fun t ht => ?_) (fun t ht => ?_)
  · have htre : 0 < t.re := by
      have := Complex.abs_re_le_norm (t - s)
      rw [← dist_eq_norm, Complex.sub_re] at this
      have := abs_le.1 this
      linarith
    exact freeGradC_sub_freeGradC j htre hs
  · have htre : s.re / 2 ≤ t.re := by
      have := Complex.abs_re_le_norm (t - s)
      rw [← dist_eq_norm, Complex.sub_re] at this
      have := abs_le.1 this
      linarith
    refine (norm_freeGradC_le j (by linarith)).trans ?_
    have h1 : 0 < Real.sqrt (s.re / 2) := Real.sqrt_pos.2 (by linarith)
    have h2 : Real.sqrt (s.re / 2) ≤ Real.sqrt t.re := Real.sqrt_le_sqrt htre
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem differentiableAt_freeResC {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ freeResC s :=
  (hasDerivAt_freeResC hs).differentiableAt

theorem differentiableAt_freeGradC (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (freeGradC j) s :=
  (hasDerivAt_freeGradC j hs).differentiableAt

/-- `K_W(s)` is holomorphic on `Re s > 0`. -/
theorem differentiableAt_bsOpC (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (bsOpC W) s :=
  (differentiableAt_const _).clm_comp ((differentiableAt_freeResC hs).clm_comp
    (differentiableAt_const _))

/-- `G_W(s)` is holomorphic where `Re s > 0` and `1 − K_W(s)` is invertible. -/
theorem differentiableAt_potResC (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hu : IsUnit (1 - bsOpC W s)) : DifferentiableAt ℂ (potResC W) s := by
  have hG := differentiableAt_freeResC hs
  have hinv : DifferentiableAt ℂ (fun t => Ring.inverse (1 - bsOpC W t)) s :=
    ((differentiableAt_const _).sub (differentiableAt_bsOpC W hs)).inverse hu
  exact hG.add (hG.clm_comp ((differentiableAt_const _).clm_comp (hinv.clm_comp
    ((differentiableAt_const _).clm_comp hG))))

/-! ### Forms `⟨f(z̄), g(z)⟩` -/

/-- If `f` is holomorphic at `z̄` and `g` at `z`, then `w ↦ ⟨f(w̄), g(w)⟩` is holomorphic at `z`. -/
theorem HasDerivAt.inner_conj {f g : ℂ → L2C} {f' g' : L2C} {z : ℂ}
    (hf : HasDerivAt f f' (conj z)) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => ⟪f (conj w), g w⟫_ℂ) (⟪f', g z⟫_ℂ + ⟪f (conj z), g'⟫_ℂ) z := by
  have hc : HasFDerivAt (fun w : ℂ => conj w)
      (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have hf' := (hf.hasFDerivAt.restrictScalars ℝ).comp z hc
  have hg' := hg.hasFDerivAt.restrictScalars ℝ
  have hi := HasFDerivAt.inner ℂ hf' hg'
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ hi ?_
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, inner_smul_left, inner_smul_right, Complex.conj_conj, smul_eq_mul]
  ring

theorem DifferentiableAt.inner_conj {f g : ℂ → L2C} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun w => ⟪f (conj w), g w⟫_ℂ) z :=
  (HasDerivAt.inner_conj hf.hasDerivAt hg.hasDerivAt).differentiableAt

/-! ### `s = e^{2z}` -/

theorem differentiableAt_exp_two_mul (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.exp (2 * w)) z := by
  fun_prop

theorem DifferentiableAt.comp_exp_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {z : ℂ} (h : DifferentiableAt ℂ F (Complex.exp (2 * z))) :
    DifferentiableAt ℂ (fun w => F (Complex.exp (2 * w))) z :=
  h.comp z (differentiableAt_exp_two_mul z)

/-! ### The columns -/

namespace RealFormData

variable {Cu Cψ : ℝ} {N : ℕ} {D : RealFormData N} {P : ElimChoice}

theorem re_exp_pos_band (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    0 < (Complex.exp (2 * z)).re :=
  lt_of_lt_of_le (by norm_num) (re_exp_two_mul_ge hD.d_le hz)

theorem differentiableAt_freeResC_band (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (fun w => freeResC (Complex.exp (2 * w))) z :=
  DifferentiableAt.comp_exp_two_mul (differentiableAt_freeResC (re_exp_pos_band hD hz))

theorem differentiableAt_freeGradC_band (hD : D.Hyp Cu) (j : Fin 2) {z : ℂ}
    (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (fun w => freeGradC j (Complex.exp (2 * w))) z :=
  DifferentiableAt.comp_exp_two_mul (differentiableAt_freeGradC j (re_exp_pos_band hD hz))

theorem differentiableAt_src (hD : D.Hyp Cu) (i : Fin N) {z : ℂ} (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (D.src i) z :=
  (hD.src_holo i).differentiableAt ((isOpen_bandRect _).mem_nhds hz)

theorem differentiableAt_field (hD : D.Hyp Cu) (i : Fin N) {z : ℂ} (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (D.field i) z :=
  (differentiableAt_freeResC_band hD hz).clm_apply (differentiableAt_src hD i hz)

theorem differentiableAt_mulL2C {m : Plane → ℂ} {u : ℂ → L2C} {z : ℂ}
    (hu : DifferentiableAt ℂ u z) : DifferentiableAt ℂ (fun w => mulL2C m (u w)) z :=
  (differentiableAt_const (mulL2C m)).clm_apply hu

theorem differentiableAt_col (hD : D.Hyp Cu) (i : Fin N) {z : ℂ} (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (D.col P i) z := by
  by_cases hi : i ∈ D.exc P
  · have : D.col P i = fun _ => 0 := funext fun w => by simp [RealFormData.col, hi]
    rw [this]
    exact differentiableAt_const _
  · have : D.col P i = fun w => ((D.α : ℂ)⁻¹) • mulL2C (fun y => (P.ψ y : ℂ)) (D.field i w) :=
      funext fun w => by simp [RealFormData.col, hi]
    rw [this]
    exact (differentiableAt_mulL2C (differentiableAt_field hD i hz)).const_smul ((D.α : ℂ)⁻¹)

theorem differentiableAt_W₀ (hD : D.Hyp Cu) (i : Fin N) {z : ℂ} (hz : z ∈ bandRect D.d) :
    DifferentiableAt ℂ (D.W₀ P i) z :=
  differentiableAt_mulL2C (differentiableAt_col hD i hz)

theorem differentiableAt_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) (i : Fin N) {z : ℂ}
    (hz : z ∈ bandRect D.d) : DifferentiableAt ℂ (D.srcCol P i) z := by
  have hev := (isOpen_bandRect D.d).mem_nhds hz
  by_cases hi : i ∈ D.exc P
  · refine (differentiableAt_const (0 : L2C)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    rw [srcCol_eq hD hC hw i, ite_eq_left hi]
  · have h1 : DifferentiableAt ℂ (fun w => mulL2C (fun y => (P.ψ y : ℂ)) (D.src i w)) z :=
      differentiableAt_mulL2C (differentiableAt_src hD i hz)
    have h2 : DifferentiableAt ℂ (fun w => ∑ k : Fin 2, mulL2C (fun y => (partialR P.ψ k y : ℂ))
        (freeGradC k (Complex.exp (2 * w)) (D.src i w))) z :=
      DifferentiableAt.fun_sum fun k _ => differentiableAt_mulL2C
        ((differentiableAt_freeGradC_band hD k hz).clm_apply (differentiableAt_src hD i hz))
    have h3 : DifferentiableAt ℂ (fun w => mulL2C (fun y => (laplR P.ψ y : ℂ)) (D.field i w)) z :=
      differentiableAt_mulL2C (differentiableAt_field hD i hz)
    have h4 : DifferentiableAt ℂ (fun w => ((D.α : ℂ)⁻¹) •
        (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i w) -
          (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.ψ k y : ℂ))
            (freeGradC k (Complex.exp (2 * w)) (D.src i w)) -
          mulL2C (fun y => (laplR P.ψ y : ℂ)) (D.field i w))) z :=
      ((h1.sub (h2.const_smul (2 : ℂ))).sub h3).const_smul ((D.α : ℂ)⁻¹)
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    rw [srcCol_eq hD hC hw i, ite_eq_right hi]

theorem differentiableAt_GA₀ (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d)
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) : DifferentiableAt ℂ D.GA₀ z :=
  DifferentiableAt.comp_exp_two_mul (differentiableAt_potResC D.Y₀ (re_exp_pos_band hD hz) hU)

theorem differentiableAt_GA (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d)
    (hU : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z)))) : DifferentiableAt ℂ D.GA z :=
  DifferentiableAt.comp_exp_two_mul (differentiableAt_potResC D.Xκ (re_exp_pos_band hD hz) hU)

theorem differentiableAt_Bcol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ)
    (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))) (i : Fin N)
    {z : ℂ} (hz : z ∈ bandRect D.d) : DifferentiableAt ℂ (D.Bcol P i) z := by
  have hev := (isOpen_bandRect D.d).mem_nhds hz
  have hh := differentiableAt_srcCol hD hC i hz
  have hg : DifferentiableAt ℂ (fun w => D.GA₀ w (D.srcCol P i w)) z :=
    (differentiableAt_GA₀ hD hz (hU z hz)).clm_apply hh
  have h1 : DifferentiableAt ℂ (fun w => mulL2C (fun y => (P.χ y : ℂ)) (D.srcCol P i w)) z :=
    differentiableAt_mulL2C hh
  have h2 : DifferentiableAt ℂ (fun w => ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ))
      (freeGradC k (Complex.exp (2 * w))
        (D.srcCol P i w + mulL2C (fun y => (D.Y₀ y : ℂ)) (D.GA₀ w (D.srcCol P i w))))) z :=
    DifferentiableAt.fun_sum fun k _ => differentiableAt_mulL2C
      ((differentiableAt_freeGradC_band hD k hz).clm_apply (hh.add (differentiableAt_mulL2C hg)))
  have h3 : DifferentiableAt ℂ
      (fun w => mulL2C (fun y => (laplR P.χ y : ℂ)) (D.GA₀ w (D.srcCol P i w))) z :=
    differentiableAt_mulL2C hg
  have h4 : DifferentiableAt ℂ (fun w => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      (mulL2C (fun y => (P.χ y : ℂ)) (D.srcCol P i w) -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ))
          (freeGradC k (Complex.exp (2 * w))
            (D.srcCol P i w + mulL2C (fun y => (D.Y₀ y : ℂ)) (D.GA₀ w (D.srcCol P i w)))) -
        mulL2C (fun y => (laplR P.χ y : ℂ)) (D.GA₀ w (D.srcCol P i w)))) z :=
    ((h1.sub (h2.const_smul (2 : ℂ))).sub h3).const_smul (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  exact Bcol_eq hD hC hw (hU w hw) i

/-! ### The matrices, entry by entry -/

theorem differentiableAt_S₀_apply (hD : D.Hyp Cu)
    (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i j : Fin N) : DifferentiableAt ℂ (fun w => D.S₀ P w i j) z := by
  have hc := conj_mem_bandRect hz
  have h1 : DifferentiableAt ℂ (D.W₀ P i) (conj z) := differentiableAt_W₀ hD i hc
  have h2 : DifferentiableAt ℂ
      (fun w => (1 + sqrtMulC D.Y₀ ∘L D.GA₀ w ∘L sqrtMulC D.Y₀) (D.W₀ P j w)) z :=
    ((differentiableAt_const (1 : L2C →L[ℂ] L2C)).add
      ((differentiableAt_const (sqrtMulC D.Y₀)).clm_comp
      ((differentiableAt_GA₀ hD hz (hU z hz)).clm_comp
        (differentiableAt_const (sqrtMulC D.Y₀))))).clm_apply
      (differentiableAt_W₀ hD j hz)
  exact (differentiableAt_const _).mul (DifferentiableAt.inner_conj h1 h2)

theorem differentiableAt_Jp_apply (hD : D.Hyp Cu)
    (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i j : Fin N) : DifferentiableAt ℂ (fun w => D.Jp P w i j) z := by
  have hJ := hD.J₀_holo.differentiableAt ((isOpen_bandRect _).mem_nhds hz)
  show DifferentiableAt ℂ (fun w => D.J₀ w i j +
    (((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ))) i j + D.S₀ P w i j) z
  exact ((differentiableAt_pi.1 (differentiableAt_pi.1 hJ i) j).add
    (differentiableAt_const _)).add (differentiableAt_S₀_apply hD hU hz i j)

theorem differentiableAt_extS_apply (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ)
    (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z)))) (i j : Fin N) :
    DifferentiableAt ℂ (fun w => D.extS P w i j) z := by
  have hc := conj_mem_bandRect hz
  exact DifferentiableAt.inner_conj (differentiableAt_Bcol hD hC hU i hc)
    (((differentiableAt_GA hD hz hX).sub (differentiableAt_GA₀ hD hz (hU z hz))).clm_apply
      (differentiableAt_Bcol hD hC hU j hz))

/-- `H = Q + J′ + S′` is holomorphic on any subset of the band rectangle on which
`1 − K_{X_κ}(e^{2z})` is invertible. -/
theorem differentiableOn_H (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ)
    (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))) {U : Set ℂ}
    (hUb : U ⊆ bandRect D.d)
    (hX : ∀ z ∈ U, IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z)))) :
    DifferentiableOn ℂ (fun z => D.Q z + D.Jp P z + D.extS P z) U := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  intro z hz
  have hzb := hUb hz
  have hQ := hD.Q_holo.differentiableAt ((isOpen_bandRect _).mem_nhds hzb)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((differentiableAt_pi.1 (differentiableAt_pi.1 hQ i) j).add
    (differentiableAt_Jp_apply hD hU hzb i j)).add
    (differentiableAt_extS_apply hD hC hU hzb (hX z hz) i j)

end RealFormData

end LTSmallExp.Comparison
