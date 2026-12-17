import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Cut.Fields.Group.StageFields
import LTFixedRank.Cut.Fields.Group.GroupRows

/-!
# `(retainF)` for the new fields of a group (interface)

Paper, Section 4.2. In `k_j` units the field is bounded on the preceding exterior (`F_j² ≤ V^γ`, the screened equation and Hölder); multiplying the screened equation `F = Γ^W_{k_j}(V 𝟙_Ω F)` by `min(M, e^{k_j dist(x, I_j)/4})`, the source rows are bounded and the remaining weighted rows (seeds of weaker sites, residual by weighted Hölder with `‖e^{u|·|/4} G_u‖_Q ≤ C Q u^{-2/Q}`) total strictly less than one; absorb and let `M → ∞`. Consumed by `group_fields` (`Cut/Fields/Group.lean`).
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- `(retainF)` for the new fields: the screened integral equation on the exterior, the weighted
rows of the seeds and of the residual, and absorption of the weighted supremum. -/
theorem group_retainF (hj : 2 ≤ j) (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b ≤ j)
    (hz : b < j → T.ZeroGap b) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1))
    (Sel : GroupSeeds T S b) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Sel.X n l‖ / 4)) := by
  classical
  set d := b + 1 - S.a with hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  obtain ⟨Cw, hCw, Cs, hCs, hstage⟩ := stage_fields hj S hbj hmin
  set δ : ℝ := 1 / (16 * d)
  have hδ : 0 < δ := by positivity
  obtain ⟨B₁, hB₁, hrows⟩ := group_rows Sel hCw hδ
  refine ⟨4 * d * Cs * B₁, ?_⟩
  filter_upwards [hstage, hrows] with n hsn hrn
  intro i hai hib
  obtain ⟨hγ1, hst⟩ := hsn
  obtain ⟨-, hlow, -, hscr, hsup⟩ := hst i hai hib
  have hj1 : 1 ≤ j := by omega
  set k := T.k n S.a
  have hk : 0 < k := stepK_pos T hj1 n S.one_le_a S.a_le_j
  set κ := (T.el n).κ i
  have hκ : 0 < κ := (T.el n).κ_pos i
  have hγ := T.γ_pos n
  set u := κ / k
  have hu : exp (-(Cw / T.γ n)) ≤ u := by
    rw [le_div_iff₀ hk, mul_comm]; exact hlow
  have hR := hrn u hu
  set src : Fin d → Prop := fun l => δ < 1 + 2 * T.γ n * log (Sel.sel.P n l / u)
  set Yp : Fin d → Plane → ℝ := fun l =>
    if src l then rescale k⁻¹ 0 (Sel.annPiece n l) else 0
  set Zk : Plane → ℝ := Sel.unusedPiece n + (∑ l, Sel.outPiece n l +
    ∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l)
  set Zp := rescale k⁻¹ 0 Zk
  set r : Fin d → ℝ := fun l => if src l then Sel.R n l else 0
  have hYm : ∀ l, Measurable (Yp l) := fun l => by
    simp only [Yp]; split_ifs
    · exact Bootstrap.measurable_rescale (Sel.measurable_annPiece n l)
    · exact measurable_const
  have hY0 : ∀ l y, 0 ≤ Yp l y := fun l y => by
    simp only [Yp]; split_ifs
    · exact Bootstrap.rescale_nonneg (Sel.annPiece_nonneg n l) y
    · exact le_rfl
  have hite_m : ∀ l, Measurable (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) :=
    fun l => by split_ifs; exacts [measurable_const, Sel.measurable_annPiece n l]
  have hite_0 : ∀ l y, 0 ≤ (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) y :=
    fun l y => by split_ifs; exacts [le_rfl, Sel.annPiece_nonneg n l y]
  have hout_0 : ∀ y, 0 ≤ (∑ l, Sel.outPiece n l) y := fun y => by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => Sel.outPiece_nonneg n l y
  have hite_s0 : ∀ y, 0 ≤ (∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l) y :=
    fun y => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => hite_0 l y
  have hsumM : ∀ {W : Fin d → Plane → ℝ}, (∀ l, Measurable (W l)) →
      Measurable (∑ l, W l) := fun {W} h => by
    convert Finset.measurable_sum Finset.univ (fun l _ => h l) using 1
    ext y; simp [Finset.sum_apply]
  have hZkm : Measurable Zk :=
    (Sel.measurable_unusedPiece n).add ((hsumM fun l =>
      Sel.measurable_outPiece n l).add (hsumM hite_m))
  have hZk0 : ∀ y, 0 ≤ Zk y := fun y =>
    add_nonneg (Sel.unusedPiece_nonneg n y) (add_nonneg (hout_0 y) (hite_s0 y))
  have hZm : Measurable Zp := Bootstrap.measurable_rescale hZkm
  have hZ0 : ∀ y, 0 ≤ Zp y := Bootstrap.rescale_nonneg hZk0
  have hV0 : ∀ y, 0 ≤ T.V n y := (T.opt n).admissible.2.1
  have hdec : ∀ y ∈ S.Ω n, T.V n y ≤ ∑ l, Yp l y + Zp y := by
    intro y hy
    refine le_of_eq ?_
    have hV : T.V n y = k ^ 2 * stageExterior T S n (k • y) := by
      simp only [stageExterior, rescale, zero_add]
      rw [show T.k n S.a = k from rfl, smul_smul, inv_mul_cancel₀ hk.ne', one_smul,
        Set.indicator_of_mem hy]
      field_simp
    have hYp : ∀ l, Yp l y = k ^ 2 * (if src l then Sel.annPiece n l (k • y) else 0) := by
      intro l; simp only [Yp]; split_ifs
      · rw [Bootstrap.rescale_inv_apply]
      · simp
    rw [hV, Finset.sum_congr rfl (fun l _ => hYp l), ← Finset.mul_sum]
    simp only [Zp]
    rw [Bootstrap.rescale_inv_apply, ← mul_add]
    congr 1
    have : ∀ l, Sel.annPiece n l (k • y) = (if src l then Sel.annPiece n l (k • y) else 0) +
        (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) (k • y) := fun l => by
      split_ifs <;> simp
    rw [Sel.stageExterior_decomp n (k • y), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib]
    simp only [Zk, Pi.add_apply, Finset.sum_apply]
    ring
  have hYsupp : ∀ l y, Yp l y ≠ 0 → ‖y - Sel.X n l‖ ≤ r l := by
    intro l y hy
    simp only [Yp] at hy
    split_ifs at hy with hs
    · simp only [r, hs, ite_true]
      rw [Bootstrap.rescale_inv_apply] at hy
      have hmem : k • y ∈ Sel.annSet n l ∩ Sel.sel.E n l := by
        by_contra h
        exact hy (by simp [GroupSeeds.annPiece, Set.indicator_of_notMem h])
      have h2 := hmem.1.2
      have hP := Sel.sel.P_pos n l
      have he : Sel.sel.P n l • (k • y - Sel.sel.x n l) - 0 =
          (Sel.sel.P n l * k) • (y - Sel.X n l) := by
        simp only [GroupSeeds.X, sub_zero, smul_sub, smul_smul, mul_assoc]
        rw [show T.k n S.a = k from rfl, mul_inv_cancel₀ hk.ne', mul_one]
      rw [he, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      rw [GroupSeeds.R, le_div_iff₀ (by positivity), mul_comm]
      exact h2
    · exact absurd rfl hy
  have hr : ∀ l, κ * r l ≤ 1 := by
    intro l
    simp only [r]
    split_ifs with hs
    · have := hR 0 |>.2.2.1 l hs
      have hP := Sel.sel.P_pos n l
      calc κ * Sel.R n l = u * (refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) /
            Sel.sel.P n l) := by
            simp only [GroupSeeds.R, u]; rw [show T.k n S.a = k from rfl]; field_simp
        _ ≤ 1 := this
    · simp
  have hrowY : ∀ l x, ∫⁻ y, Bootstrap.rowInt κ (Yp l) x y ≤ ENNReal.ofReal B₁ := by
    intro l x
    simp only [Yp]
    split_ifs
    · rw [Bootstrap.lintegral_rowInt_rescale hk (Bootstrap.measurable_rescale
        (Sel.measurable_annPiece n l)) 0 x, Bootstrap.rescale_rescale_inv hk, sub_zero]
      exact (hR (k • x)).1 l
    · rw [Bootstrap.lintegral_rowInt_zero]; exact bot_le
  have hrowZ : ∀ x, ∫⁻ y in S.Ω n, Bootstrap.rowInt κ Zp x y ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [Bootstrap.lintegral_rowInt_rescale hk hZm 0 x, Bootstrap.rescale_rescale_inv hk,
      sub_zero]
    obtain ⟨-, hweak, -, hout, hun⟩ := hR (k • x)
    simp only [Zk]
    rw [Bootstrap.lintegral_rowInt_add (W₂ := ∑ l, Sel.outPiece n l +
        ∑ l, if src l then (0 : Plane → ℝ) else Sel.annPiece n l)
      (Sel.measurable_unusedPiece n) (Sel.unusedPiece_nonneg n)
      (fun y => add_nonneg (hout_0 y) (hite_s0 y)),
      Bootstrap.lintegral_rowInt_add (hsumM fun l => Sel.measurable_outPiece n l) hout_0
        hite_s0,
      Bootstrap.lintegral_rowInt_sum _ (Sel.measurable_outPiece n) (Sel.outPiece_nonneg n),
      Bootstrap.lintegral_rowInt_sum _ hite_m hite_0]
    have hite : ∀ l, ∫⁻ y, Bootstrap.rowInt u
        (if src l then (0 : Plane → ℝ) else Sel.annPiece n l) (k • x) y ≤
        ENNReal.ofReal ((1 + δ) * δ + δ) := by
      intro l
      split_ifs with hs
      · rw [Bootstrap.lintegral_rowInt_zero]; exact bot_le
      · exact hweak l (not_lt.1 hs)
    calc _ ≤ ENNReal.ofReal δ + (∑ _l : Fin d, ENNReal.ofReal δ +
          ∑ _l : Fin d, ENNReal.ofReal ((1 + δ) * δ + δ)) := by
          gcongr with l _ l _
          · exact hout l
          · exact hite l
      _ = ENNReal.ofReal (δ + (d * δ + d * ((1 + δ) * δ + δ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le),
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add hδ.le (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdδ : (d : ℝ) * δ = 1 / 16 := by simp only [δ]; field_simp
          have hδ1 : δ ≤ 1 / 16 := by
            simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          nlinarith
  have hgood : ∀ᵐ x ∂volume, x ∈ S.Ω n → |elField (T.el n) i x| ≤ Cs * κ ^ T.γ n ∧
      ENNReal.ofReal |elField (T.el n) i x| ≤
        ∫⁻ y in S.Ω n, ENNReal.ofReal (freeKernel κ (x - y) * T.V n y *
          |elField (T.el n) i y|) := by
    filter_upwards [hscr, hsup] with x h1 h2 hx using ⟨h2 hx, h1 hx⟩
  have hboot := Bootstrap.bootstrap (S.Ω_meas n) (F := elField (T.el n) i) (V := T.V n)
    (Sel.X n) r hκ (by positivity) hB₁ hZm hYm hY0 hZ0 hV0 hdec hYsupp hr hrowY hrowZ hgood
  filter_upwards [hboot] with x hx hxΩ
  refine (hx hxΩ).trans (le_of_eq ?_)
  simp only [Bootstrap.expSum, Fintype.card_fin]
  ring

end LTFixedRank
