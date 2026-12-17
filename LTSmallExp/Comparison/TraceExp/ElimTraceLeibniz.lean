import LTSmallExp.Comparison.TraceExp.ElimTraceIBP

/-!
# Section 10: the Leibniz rule for the free resolvent

(paper, lines 1621–1632, 1647, 1661.) For a real cutoff `ψ ∈ C²(ℝ²)` with `ψ, ∇ψ, ∇²ψ` bounded
and `Re s > 0`, the function `ψ u`, `u = G(s) f`, lies in the operator domain of `−Δ + s`, with
`(−Δ + s)(ψ u) = ψ f − 2 ∇ψ · ∇u − (Δψ) u` and `∇(ψ u) = ψ ∇u + u ∇ψ`:

* `freeResC_leibniz`: `G(s)(ψ f − 2 Σ_k ∂_kψ ∂_k G(s) f − Δψ G(s) f) = ψ G(s) f`;
* `freeGradC_leibniz`: `∂_j G(s)(ψ f − 2 Σ_k ∂_kψ ∂_k G(s) f − Δψ G(s) f) =
  ψ ∂_j G(s) f + ∂_jψ G(s) f`.

Here `partialR ψ j = ∂_jψ` and `laplR ψ = Δψ = Σ_j ∂_j∂_jψ` are the classical derivatives
(`TraceExp/ElimTraceIBP.lean`).

Consequences for the columns of Section 10 on the band rectangle, where
`Re e^{2z} = e^{2x} cos 2y > 0`:

* `freeResC_srcCol`, `srcCol_eq`: `G h_i = w_i`, and on the retained columns
  `h_i = α⁻¹(ψ s_i − 2 ∇ψ · ∇G s_i − Δψ G s_i)` (`h_i = 0` on the excess columns);
* `freeGradC_srcCol`: `∇w_i = α⁻¹(ψ ∇u_i + u_i ∇ψ)`;
* `GA₀_Bcol`, `Bcol_eq`: when `1 − K_{Y₀}(e^{2z})` is invertible,
  `G_{A₀} B_i = √(2π) χ G_{A₀} h_i` and
  `B_i/√(2π) = χ h_i − 2 ∇χ · ∇(G φ) − Δχ G_{A₀} h_i` with `φ = h_i + Y₀ G_{A₀} h_i`
  (so that `G φ = G_{A₀} h_i`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-- `mulL2C Δψ = Σ_j mulL2C ∂_j∂_jψ`. -/
theorem mulL2C_laplR {ψ : Plane → ℝ} {C : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψd : ∀ y, ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C) :
    mulL2C (fun y => (laplR ψ y : ℂ)) =
      mulL2C (fun y => (partialR (partialR ψ 0) 0 y : ℂ)) +
        mulL2C (fun y => (partialR (partialR ψ 1) 1 y : ℂ)) := by
  have hm : ∀ j : Fin 2, Measurable fun y => (partialR (partialR ψ j) j y : ℂ) := fun j =>
    measurable_ofReal_comp (continuous_partialR (contDiff_partialR hψ j) j)
  have hb : ∀ j : Fin 2, ∀ y, ‖(partialR (partialR ψ j) j y : ℂ)‖ ≤ C := fun j =>
    norm_ofReal_comp_le fun y => (abs_partialR_partialR_le hψ j j y).trans (hψd y)
  rw [← mulL2C_add (hm 0) (hb 0) (hm 1) (hb 1)]
  congr 1
  ext y
  simp [laplR, Fin.sum_univ_two]

/-- The source of the Leibniz rule is `(−Δ + s)(ψu) = s ψu − Σ_k ∂_k∂_k(ψu)`, `u = G(s) f`. -/
theorem leibniz_source_eq {ψ : Plane → ℝ} {C : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C) {s : ℂ} (hs : 0 < s.re)
    (f : L2C) :
    mulL2C (fun y => (ψ y : ℂ)) f -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR ψ k y : ℂ)) (freeGradC k s f) -
        mulL2C (fun y => (laplR ψ y : ℂ)) (freeResC s f) =
      s • mulL2C (fun y => (ψ y : ℂ)) (freeResC s f) - ∑ k : Fin 2,
        (mulL2C (fun y => (ψ y : ℂ)) (freeHessC k s f) +
          (2 : ℂ) • mulL2C (fun y => (partialR ψ k y : ℂ)) (freeGradC k s f) +
          mulL2C (fun y => (partialR (partialR ψ k) k y : ℂ)) (freeResC s f)) := by
  have hH := congrArg (mulL2C (fun y => (ψ y : ℂ))) (sum_freeHessC hs f)
  rw [map_sum, Fin.sum_univ_two, map_sub, map_smul] at hH
  rw [mulL2C_laplR hψ (fun y => (hψd y).2), Fin.sum_univ_two, Fin.sum_univ_two, add_apply]
  linear_combination (norm := module) hH

/-- **The Leibniz rule for the free resolvent.** For `ψ ∈ C²` with `ψ, ∇ψ, ∇²ψ` bounded and
`Re s > 0`: `G(s)(ψ f − 2 Σ_k ∂_kψ ∂_k G(s) f − Δψ G(s) f) = ψ G(s) f`, i.e. `ψ G(s) f` is in
the domain of `−Δ + s` and `(−Δ + s)(ψ u) = ψ f − 2 ∇ψ · ∇u − (Δψ) u`. -/
theorem freeResC_leibniz {ψ : Plane → ℝ} {A C : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ0 : ∀ y, |ψ y| ≤ A)
    (hψd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C) {s : ℂ} (hs : 0 < s.re)
    (f : L2C) :
    freeResC s (mulL2C (fun y => (ψ y : ℂ)) f -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR ψ k y : ℂ)) (freeGradC k s f) -
        mulL2C (fun y => (laplR ψ y : ℂ)) (freeResC s f)) =
      mulL2C (fun y => (ψ y : ℂ)) (freeResC s f) := by
  rw [leibniz_source_eq hψ hψd hs f]
  exact freeResC_of_hasWeakDeriv hs
    (fun k => hasWeakDeriv_mul_freeResC (hψ.of_le (by norm_num)) hψ0 (fun y => (hψd y).1) hs k f)
    (fun k => hasWeakDeriv_mul_freeGradC hψ hψ0 hψd hs k f)

/-- **The Leibniz rule for the gradient of the free resolvent**: with the same source as in
`freeResC_leibniz`, `∂_j G(s)(…) = ∂_j(ψ u) = ψ ∂_j u + ∂_jψ u`, `u = G(s) f`. -/
theorem freeGradC_leibniz {ψ : Plane → ℝ} {A C : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ0 : ∀ y, |ψ y| ≤ A)
    (hψd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ C) {s : ℂ} (hs : 0 < s.re)
    (j : Fin 2) (f : L2C) :
    freeGradC j s (mulL2C (fun y => (ψ y : ℂ)) f -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR ψ k y : ℂ)) (freeGradC k s f) -
        mulL2C (fun y => (laplR ψ y : ℂ)) (freeResC s f)) =
      mulL2C (fun y => (ψ y : ℂ)) (freeGradC j s f) +
        mulL2C (fun y => (partialR ψ j y : ℂ)) (freeResC s f) := by
  rw [leibniz_source_eq hψ hψd hs f]
  exact freeGradC_of_hasWeakDeriv hs
    (fun k => hasWeakDeriv_mul_freeResC (hψ.of_le (by norm_num)) hψ0 (fun y => (hψd y).1) hs k f)
    (fun k => hasWeakDeriv_mul_freeGradC hψ hψ0 hψd hs k f) j

private theorem abs_le_one_of_mem {ψ : Plane → ℝ} (h : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (y : Plane) :
    |ψ y| ≤ 1 :=
  abs_le.2 ⟨by linarith [(h y).1], (h y).2⟩

/-- From `G_W − G = G_W M G`, `[χ, M] = 0`, `X = β + χ M v` and `G X = χ v`: `G_W β = χ v`. -/
private theorem resolvent_aux {G GA M χm : L2C →L[ℂ] L2C} (h1 : GA - G = GA ∘L M ∘L G)
    (hcomm : χm ∘L M = M ∘L χm) {X β v : L2C} (hX : X = β + χm (M v)) (hGX : G X = χm v) :
    GA β = χm v := by
  have e := congrArg (fun T : L2C →L[ℂ] L2C => T X) h1
  simp only [sub_apply, ContinuousLinearMap.comp_apply, hGX] at e
  have e' := congrArg (fun T : L2C →L[ℂ] L2C => T v) hcomm
  simp only [ContinuousLinearMap.comp_apply] at e'
  rw [hX, map_add, e'] at e
  linear_combination (norm := module) e

/-- From `G_W − G = G M G_W`: `G(h + M G_W h) = G_W h`. -/
private theorem resolvent_aux' {G GA M : L2C →L[ℂ] L2C} (h1 : GA - G = G ∘L M ∘L GA)
    (h : L2C) : G (h + M (GA h)) = GA h := by
  have e := congrArg (fun T : L2C →L[ℂ] L2C => T h) h1
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at e
  rw [map_add, ← e]
  abel

namespace RealFormData

variable {Cu Cψ : ℝ} {N : ℕ} {D : RealFormData N} {P : ElimChoice}

private theorem re_exp_two_mul_pos (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    0 < (Complex.exp (2 * z)).re :=
  lt_of_lt_of_le (by norm_num) (re_exp_two_mul_ge hD.d_le hz)

/-- `G(e^{2z}) h_i = w_i` on the band rectangle (line 1632): `h_i` is a genuine preimage. -/
theorem freeResC_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i : Fin N) :
    freeResC (Complex.exp (2 * z)) (D.srcCol P i z) = D.col P i z := by
  have hex : ∃ h, freeResC (Complex.exp (2 * z)) h = D.col P i z := by
    by_cases hi : i ∈ D.exc P
    · exact ⟨0, by rw [map_zero, RealFormData.col, ite_eq_left hi]⟩
    · refine ⟨((D.α : ℂ)⁻¹) • (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i z) -
          (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.ψ k y : ℂ))
            (freeGradC k (Complex.exp (2 * z)) (D.src i z)) -
          mulL2C (fun y => (laplR P.ψ y : ℂ)) (freeResC (Complex.exp (2 * z)) (D.src i z))), ?_⟩
      rw [map_smul, freeResC_leibniz hC.ψ_smooth (abs_le_one_of_mem hC.ψ_mem) hC.ψ_deriv
        (re_exp_two_mul_pos hD hz), RealFormData.col, ite_eq_right hi, RealFormData.field]
  rw [RealFormData.srcCol, preimC, dite_eq_left hex]
  exact hex.choose_spec

/-- `h_i = α⁻¹(ψ s_i − 2 ∇ψ · ∇G s_i − Δψ G s_i)` on the band rectangle for the retained
columns, `h_i = 0` for the excess ones (line 1632). -/
theorem srcCol_eq (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.srcCol P i z = if i ∈ D.exc P then 0 else ((D.α : ℂ)⁻¹) •
      (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i z) -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.ψ k y : ℂ))
          (freeGradC k (Complex.exp (2 * z)) (D.src i z)) -
        mulL2C (fun y => (laplR P.ψ y : ℂ)) (D.field i z)) := by
  have hs := re_exp_two_mul_pos hD hz
  apply freeResC_injective hs
  rw [freeResC_srcCol hD hC hz i]
  split_ifs with hi
  · rw [RealFormData.col, ite_eq_left hi, map_zero]
  · rw [RealFormData.col, ite_eq_right hi, map_smul, RealFormData.field,
      freeResC_leibniz hC.ψ_smooth (abs_le_one_of_mem hC.ψ_mem) hC.ψ_deriv hs]

/-- `∂_j w_i = α⁻¹(ψ ∂_j u_i + ∂_jψ u_i)` on the band rectangle for the retained columns,
`0` for the excess ones. -/
theorem freeGradC_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (j : Fin 2) (i : Fin N) :
    freeGradC j (Complex.exp (2 * z)) (D.srcCol P i z) = if i ∈ D.exc P then 0 else
      ((D.α : ℂ)⁻¹) •
        (mulL2C (fun y => (P.ψ y : ℂ)) (freeGradC j (Complex.exp (2 * z)) (D.src i z)) +
          mulL2C (fun y => (partialR P.ψ j y : ℂ)) (D.field i z)) := by
  have hs := re_exp_two_mul_pos hD hz
  rw [srcCol_eq hD hC hz i]
  split_ifs with hi
  · exact map_zero _
  · rw [map_smul, RealFormData.field,
      freeGradC_leibniz hC.ψ_smooth (abs_le_one_of_mem hC.ψ_mem) hC.ψ_deriv hs]

/-- `G_{A₀}(χh − 2∇χ·∇G(h + Y₀G_{A₀}h) − Δχ G_{A₀}h) = χ G_{A₀}h`: by the Leibniz rule for
`G φ = G_{A₀}h`, `φ = h + Y₀ G_{A₀}h`, and the second resolvent identity. -/
private theorem GA₀_leibniz (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (h : L2C) :
    D.GA₀ z (mulL2C (fun y => (P.χ y : ℂ)) h -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ))
          (freeGradC k (Complex.exp (2 * z))
            (h + mulL2C (fun y => (D.Y₀ y : ℂ)) (D.GA₀ z h))) -
        mulL2C (fun y => (laplR P.χ y : ℂ)) (D.GA₀ z h)) =
      mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ z h) := by
  have hs := re_exp_two_mul_pos hD hz
  obtain ⟨b, hb⟩ := hD.bddAbove_Y₀
  have hY : ∀ y, ‖(D.Y₀ y : ℂ)‖ ≤ b := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD.Y₀_nonneg y)]
    exact hb ⟨y, rfl⟩
  have hYm : Measurable fun y => (D.Y₀ y : ℂ) :=
    Complex.measurable_ofReal.comp hD.measurable_Y₀
  have hχm : Measurable fun y => (P.χ y : ℂ) := measurable_ofReal_comp hC.χ_smooth.continuous
  have hχb : ∀ y, ‖(P.χ y : ℂ)‖ ≤ 1 := norm_ofReal_comp_le (abs_le_one_of_mem hC.χ_mem)
  have hcomm : mulL2C (fun y => (P.χ y : ℂ)) ∘L mulL2C (fun y => (D.Y₀ y : ℂ)) =
      mulL2C (fun y => (D.Y₀ y : ℂ)) ∘L mulL2C (fun y => (P.χ y : ℂ)) := by
    rw [mulL2C_comp_mulL2C hχm hχb hYm hY, mulL2C_comp_mulL2C hYm hY hχm hχb]
    congr 1
    funext ξ
    ring
  simp only [RealFormData.GA₀]
  have hφ := resolvent_aux'
    (potResC_sub_freeResC' hD.measurable_Y₀ hD.Y₀_nonneg hD.bddAbove_Y₀ hU) h
  have hL := freeResC_leibniz hC.χ_smooth (abs_le_one_of_mem hC.χ_mem) hC.χ_deriv hs
    (h + mulL2C (fun y => (D.Y₀ y : ℂ)) (potResC D.Y₀ (Complex.exp (2 * z)) h))
  rw [hφ] at hL
  refine resolvent_aux (potResC_sub_freeResC hD.measurable_Y₀ hD.Y₀_nonneg hD.bddAbove_Y₀ hU)
    hcomm ?_ hL
  rw [map_add (mulL2C fun y => (P.χ y : ℂ)) h]
  abel

/-- `G_{A₀} B_i = √(2π) χ G_{A₀} h_i` on the band rectangle when `1 − K_{Y₀}(e^{2z})` is
invertible (line 1647): `B_i` is a genuine preimage. -/
theorem GA₀_Bcol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (i : Fin N) :
    D.GA₀ z (D.Bcol P i z) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ z (D.srcCol P i z)) := by
  have hex : ∃ b, D.GA₀ z b = mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ z (D.srcCol P i z)) :=
    ⟨_, GA₀_leibniz hD hC hz hU (D.srcCol P i z)⟩
  rw [RealFormData.Bcol, map_smul, preimC, dite_eq_left hex, hex.choose_spec]

/-- `B_i/√(2π) = χ h_i − 2 ∇χ · ∇(G φ) − Δχ G_{A₀} h_i`, `φ = h_i + Y₀ G_{A₀} h_i` (so
`G φ = G_{A₀} h_i`), on the band rectangle when `1 − K_{Y₀}(e^{2z})` is invertible (lines 1647,
1661). -/
theorem Bcol_eq (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (i : Fin N) :
    D.Bcol P i z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      (mulL2C (fun y => (P.χ y : ℂ)) (D.srcCol P i z) -
        (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ))
          (freeGradC k (Complex.exp (2 * z))
            (D.srcCol P i z + mulL2C (fun y => (D.Y₀ y : ℂ)) (D.GA₀ z (D.srcCol P i z)))) -
        mulL2C (fun y => (laplR P.χ y : ℂ)) (D.GA₀ z (D.srcCol P i z))) := by
  have hβ := GA₀_leibniz hD hC hz hU (D.srcCol P i z)
  have hex : ∃ b, D.GA₀ z b = mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ z (D.srcCol P i z)) :=
    ⟨_, hβ⟩
  rw [RealFormData.Bcol, preimC, dite_eq_left hex]
  congr 1
  exact potResC_injective D.Y₀ (re_exp_two_mul_pos hD hz) hU (hex.choose_spec.trans hβ.symm)

end RealFormData

end LTSmallExp.Comparison
