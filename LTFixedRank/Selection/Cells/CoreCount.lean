import LTFixedRank.Selection.Cells.CoreBounds

/-!
# The counts after removing the inner disc

Paper, Section 2.1: shell removal, compression off `√Z_in`, the neutral and mixed blocks, and
codimension-one interlacing move `n - 1` count eigenvalues to the outer part. With
`‖B_Z(K)‖ ≤ α` (from the drop lemma), `‖B_{Z_shell}(σ)‖ ≤ τ` and the block error `δ ≤ D`,
`α + D < 1 - τ` gives `λ_{n-1}(B_{Z 1_{|x|>R}}(σ)) ≥ 1 - τ - D`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Cells

variable {γ : ℝ} {Z : Plane → ℝ}

theorem core_count (hγ : 0 < γ) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) {R K σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hσK : σ ≤ K) {n : ℕ} (hn : 2 ≤ n) (heig : 1 ≤ eig (bsMul Z σ) n)
    (hmI : ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x) ≠ ⊤)
    (hwO : ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2) ≠ ⊤)
    {α τ D : ℝ} (hα : ‖bsMul Z K‖ ≤ α) (hτ : ‖bsMul ((dyShell R).indicator Z) σ‖ ≤ τ)
    (hD : (K * R / π) * (∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x)).toReal +
          2 * (R / π) * √((∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x)).toReal) *
            √((∫⁻ x, ENNReal.ofReal
              ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2)).toReal) ≤ D)
    (hgap : α + D < 1 - τ) :
    1 - τ - D ≤ eig (bsMul ((closedBall (0 : Plane) R)ᶜ.indicator Z) σ) (n - 1) := by
  set In : Set Plane := closedBall 0 R with hIn
  set Out : Set Plane := (closedBall 0 (2 * R))ᶜ with hOut
  set Sh : Set Plane := dyShell R
  have hInm : MeasurableSet In := measurableSet_closedBall
  have hOutm : MeasurableSet Out := measurableSet_closedBall.compl
  have hShm : MeasurableSet Sh := measurableSet_dyShell R
  set Zin := In.indicator Z
  set Zout := Out.indicator Z
  set Zsh := Sh.indicator Z
  have hK : 0 < K := lt_of_lt_of_le hσ hσK
  have ind_m : ∀ {A : Set Plane}, MeasurableSet A → Measurable (A.indicator Z) := fun hA =>
    hZm.indicator hA
  have ind_0 : ∀ (A : Set Plane) x, 0 ≤ A.indicator Z x := fun A x =>
    Set.indicator_nonneg (fun y _ => hZ0 y) x
  have ind_p : ∀ {A : Set Plane}, MeasurableSet A →
      MemLp (A.indicator Z) (ENNReal.ofReal (1 + γ)) := fun hA =>
    hZp.indicator hA.nullMeasurableSet
  -- the partition `Z = Z_in + Z_out + Z_shell`
  have hpart : (fun x => (fun x => Zin x + Zout x) x + Zsh x) = Z := by
    ext x
    simp only [Zin, Zout, Zsh, Sh, dyShell, In, Out, Set.indicator_apply, mem_closedBall,
      dist_zero_right, Set.mem_compl_iff, not_le, Set.mem_setOf_eq]
    by_cases h1 : ‖x‖ ≤ R
    · have h2 : ¬ 2 * R < ‖x‖ := by linarith
      have h3 : ¬ (R < ‖x‖ ∧ ‖x‖ ≤ 2 * R) := fun h => by linarith [h.1]
      simp [h1, h2, h3]
    · push Not at h1
      by_cases h2 : 2 * R < ‖x‖
      · have h3 : ¬ (R < ‖x‖ ∧ ‖x‖ ≤ 2 * R) := fun h => by linarith [h.2]
        simp [not_le.2 h1, h2, h3]
      · push Not at h2
        simp [not_le.2 h1, not_lt.2 h2, h1, h2]
  have hZ'm : Measurable fun x => Zin x + Zout x := (ind_m hInm).add (ind_m hOutm)
  have hZ'0 : ∀ x, 0 ≤ Zin x + Zout x := fun x => add_nonneg (ind_0 _ x) (ind_0 _ x)
  have hZ'p : MemLp (fun x => Zin x + Zout x) (ENNReal.ofReal (1 + γ)) :=
    (ind_p hInm).add (ind_p hOutm)
  -- shell removal
  have hshell := eig_bsMul_add_le hγ hZ'm hZ'0 hZ'p (ind_m hShm) (ind_0 Sh) (ind_p hShm) hσ
    (by omega : 1 ≤ n)
  rw [hpart] at hshell
  have hT : 1 - τ ≤ eig (bsMul (fun x => Zin x + Zout x) σ) n := by linarith
  -- the block argument
  have hsI : MemLp (fun x => √(Zin x)) 2 := by
    refine (memLp_two_iff_integrable_sq_norm (ind_m hInm).sqrt.aestronglyMeasurable).2 ?_
    have hint : Integrable Zin := by
      refine ⟨(ind_m hInm).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (ind_0 In))]
      exact lt_top_iff_ne_top.2 hmI
    refine hint.congr (Eventually.of_forall fun x => ?_)
    show Zin x = ‖√(Zin x)‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ind_0 In x)]
  set w : L2 := hsI.toLp _
  have hw : ∀ f : L2, ⟪w, f⟫ = ∫ x, √(Zin x) * f x := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hsI] with x hx
    simp [hx, w, mul_comm]
  set α' := ‖bsMul Zin K‖
  set δ := (K * R / π) * (∫⁻ x, ENNReal.ofReal (Zin x)).toReal +
    2 * (R / π) * √((∫⁻ x, ENNReal.ofReal (Zin x)).toReal) *
      √((∫⁻ x, ENNReal.ofReal (Zout x / ‖x‖ ^ 2)).toReal)
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ K * R / π := by positivity
    positivity
  have hα' : α' ≤ α :=
    (norm_bsMul_mono hγ hZm hZ0 hZp (ind_m hInm) (ind_p hInm) (ind_0 In)
      (fun x => Set.indicator_le_self' (fun y _ => hZ0 y) x) hK).trans hα
  have hbOut := isBoundedKernel_bsKernel hγ (ind_m hOutm) (ind_0 Out) (ind_p hOutm) hσ
  have hblock := eig_pred_le_of_split (T := bsMul (fun x => Zin x + Zout x) σ)
    (T' := bsMul Zout σ) (P := indL2 Out hOutm) w (norm_nonneg _) hδ0
    (fun f => qform_restrict hbOut hOutm (fun x y h => by
      rcases h with h | h <;> simp [bsKernel, Zout, h]) f)
    (norm_indL2_le Out hOutm)
    (fun f hf => split_bound hγ hZm hZ0 hZp hR hσ hσK hmI hwO f (by rw [← hw]; exact hf))
    hn (by linarith)
  have hmono := eig_bsMul_mono' hγ (ind_m hInm.compl) (ind_0 Inᶜ) (ind_p hInm.compl)
    (ind_p hOutm) (ind_0 Out) (fun x => by
      by_cases hx : x ∈ Out
      · have : x ∈ Inᶜ := fun h => Set.disjoint_left.1 (by
          rw [Set.disjoint_iff]; intro y ⟨hy1, hy2⟩; apply hy2
          simp only [hIn, mem_closedBall, dist_zero_right] at hy1 ⊢; linarith) h hx
        simp [Zout, hx, this]
      · simp only [Zout, Set.indicator_of_notMem hx]; exact ind_0 _ x) hσ (n - 1)
  have : δ ≤ D := hD
  linarith

end Cells

end LTFixedRank
