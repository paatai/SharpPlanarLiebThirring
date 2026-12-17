import LTFixedRank.Cut.Fields.Group.SiteRow
import LTFixedRank.Cut.Fields.Group.Residual
import LTFixedRank.Cut.Fields.Group.Pieces
import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Cut.NextExterior.Window
import LTFixedRank.Selection.Cells.Rescale
import LTFixedRank.Spectral.BSKernel

/-!
# Weighted rows of the pieces of the stage exterior, in units of `k_a`

The exterior `Y = stageExterior T S n` splits into the unused part, and for every site `l` its
annular part (the cell `E_l` inside the one-scale annulus `x_l + P_l⁻¹ A_l`) and the rest of the
cell. At every testing momentum `u ≥ e^{-C_w/γ}`, eventually along `𝔘` and uniformly in the base
point: the annular rows are bounded; with `q_l = 2γ log(P_l/u)`, a site with `1 + q_l ≤ δ₀` has a
small annular row, and a site with `1 + q_l > δ₀` has `u ρ e^{v_l/γ}/P_l ≤ 1`; the unused part and
the rests of the cells have small rows.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ}

namespace GroupSeeds

/-- The one-scale annulus of site `l` in units of `k_a`. -/
def annSet (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Set Plane :=
  Cells.unscaleSet (Sel.sel.P n l) (Sel.sel.x n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)

/-- The annular part of the cell of site `l`. -/
def annPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  (Sel.annSet n l ∩ Sel.sel.E n l).indicator (stageExterior T S n)

/-- The rest of the cell of site `l`. -/
def outPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  ((Sel.annSet n l)ᶜ ∩ Sel.sel.E n l).indicator (stageExterior T S n)

/-- The unused part of the exterior. -/
def unusedPiece (Sel : GroupSeeds T S b) (n : ℕ) : Plane → ℝ :=
  (⋃ l, Sel.sel.E n l)ᶜ.indicator (stageExterior T S n)

theorem measurable_stageExterior (n : ℕ) : Measurable (stageExterior T S n) :=
  Bootstrap.measurable_rescale (((T.opt n).admissible.1).indicator (S.Ω_meas n))

theorem stageExterior_nonneg' (n : ℕ) (y : Plane) : 0 ≤ stageExterior T S n y :=
  Bootstrap.rescale_nonneg (fun z => Set.indicator_nonneg
    (fun w _ => (T.opt n).admissible.2.1 w) z) y

theorem measurableSet_annSet (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    MeasurableSet (Sel.annSet n l) := by
  have hA : MeasurableSet (cellAnnulus (T.γ n) (Sel.sel.v n l) 0) := by
    simp only [cellAnnulus]
    exact (measurableSet_le measurable_const (measurable_id.sub_const _).norm).inter
      (measurableSet_le (measurable_id.sub_const _).norm measurable_const)
  exact (((measurable_id.sub_const (Sel.sel.x n l)).const_smul (Sel.sel.P n l))) hA

theorem measurable_annPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    Measurable (Sel.annPiece n l) :=
  (measurable_stageExterior n).indicator
    ((Sel.measurableSet_annSet n l).inter (Sel.sel.measurable n l))

theorem measurable_outPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    Measurable (Sel.outPiece n l) :=
  (measurable_stageExterior n).indicator
    ((Sel.measurableSet_annSet n l).compl.inter (Sel.sel.measurable n l))

theorem measurable_unusedPiece (Sel : GroupSeeds T S b) (n : ℕ) :
    Measurable (Sel.unusedPiece n) :=
  (measurable_stageExterior n).indicator
    (MeasurableSet.iUnion fun l => Sel.sel.measurable n l).compl

theorem annPiece_nonneg (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) (y : Plane) :
    0 ≤ Sel.annPiece n l y :=
  Set.indicator_nonneg (fun z _ => stageExterior_nonneg' n z) y

theorem outPiece_nonneg (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) (y : Plane) :
    0 ≤ Sel.outPiece n l y :=
  Set.indicator_nonneg (fun z _ => stageExterior_nonneg' n z) y

theorem unusedPiece_nonneg (Sel : GroupSeeds T S b) (n : ℕ) (y : Plane) :
    0 ≤ Sel.unusedPiece n y :=
  Set.indicator_nonneg (fun z _ => stageExterior_nonneg' n z) y

/-- `Y = Y 𝟙_{unused} + Σ_l (Y 𝟙_{E_l ∩ A_l} + Y 𝟙_{E_l \ A_l})`. -/
theorem stageExterior_decomp (Sel : GroupSeeds T S b) (n : ℕ) (y : Plane) :
    stageExterior T S n y =
      Sel.unusedPiece n y + ∑ l, (Sel.annPiece n l y + Sel.outPiece n l y) := by
  classical
  have hsplit : ∀ l, Sel.annPiece n l y + Sel.outPiece n l y =
      (Sel.sel.E n l).indicator (stageExterior T S n) y := by
    intro l
    simp only [annPiece, outPiece, Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff]
    split_ifs <;> simp_all
  simp_rw [hsplit]
  by_cases hy : ∃ l, y ∈ Sel.sel.E n l
  · obtain ⟨l₀, hl₀⟩ := hy
    have hU : Sel.unusedPiece n y = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_iUnion.2 ⟨l₀, hl₀⟩)) _
    rw [hU, zero_add, Finset.sum_eq_single l₀ (fun l _ hl => Set.indicator_of_notMem
      (fun h => Set.disjoint_left.1 (Sel.sel.disjoint n hl) h hl₀) _)
      (fun h => absurd (Finset.mem_univ l₀) h), Set.indicator_of_mem hl₀]
  · push Not at hy
    have hU : Sel.unusedPiece n y = stageExterior T S n y :=
      Set.indicator_of_mem (fun h => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h; exact hy l hl) _
    rw [hU, Finset.sum_eq_zero (fun l _ => Set.indicator_of_notMem (hy l) _), add_zero]

private theorem integrable_rescale_pow_gr {γ : ℝ} {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hint : Integrable fun x => V x ^ Exps.p γ) {k : ℝ} (hk : k ≠ 0) (a : Plane) :
    Integrable fun x => rescale k a V x ^ Exps.p γ := by
  have h1 : Integrable fun x => V (a + k⁻¹ • x) ^ Exps.p γ :=
    (hint.comp_add_left a).comp_smul (inv_ne_zero hk)
  refine (h1.const_mul ((k⁻¹ ^ 2) ^ Exps.p γ)).congr (Eventually.of_forall fun x => ?_)
  simp only [rescale]
  rw [Real.mul_rpow (by positivity) (hV0 _)]

theorem integrable_stageExterior_pow (n : ℕ) :
    Integrable fun y => stageExterior T S n y ^ Exps.p (T.γ n) := by
  have hV0 : ∀ x, 0 ≤ (S.Ω n).indicator (T.V n) x :=
    fun x => Set.indicator_nonneg (fun w _ => (T.opt n).admissible.2.1 w) x
  have hint : Integrable fun x => (S.Ω n).indicator (T.V n) x ^ Exps.p (T.γ n) := by
    have h := (integrable_rpow_p_of_memLp (T.γ_pos n) (T.opt n).admissible.2.1
      (T.opt n).admissible.2.2.1).indicator (S.Ω_meas n)
    refine h.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S.Ω n
    · simp [Set.indicator_of_mem hx, OptSeq.V]
    · simp only [Set.indicator_of_notMem hx]
      rw [Real.zero_rpow (by unfold Exps.p; linarith [T.γ_pos n])]
  have hj1 : 1 ≤ j := le_trans S.one_le_a S.a_le_j
  exact integrable_rescale_pow_gr hV0 hint (stepK_pos T hj1 n S.one_le_a S.a_le_j).ne' 0

/-- The rescaled cell of site `l` in its native coordinates. -/
def cellZ (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  rescale (Sel.sel.P n l) (Sel.sel.x n l) ((Sel.sel.E n l).indicator (stageExterior T S n))

theorem rescale_annPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    rescale (Sel.sel.P n l) (Sel.sel.x n l) (Sel.annPiece n l) =
      (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (Sel.cellZ n l) := by
  rw [cellZ, Cells.indicator_rescale (Sel.sel.P_pos n l), Set.indicator_indicator]
  rfl

theorem rescale_outPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    rescale (Sel.sel.P n l) (Sel.sel.x n l) (Sel.outPiece n l) =
      (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ.indicator (Sel.cellZ n l) := by
  rw [cellZ, Cells.indicator_rescale (Sel.sel.P_pos n l), Set.indicator_indicator]
  rfl

theorem potInt_outPiece (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    potInt (T.γ n) (Sel.outPiece n l) Set.univ =
      Sel.sel.P n l ^ Exps.r (T.γ n) *
        potInt (T.γ n) (Sel.cellZ n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ := by
  have hγ := T.γ_pos n
  have hP := Sel.sel.P_pos n l
  have hA : MeasurableSet (cellAnnulus (T.γ n) (Sel.sel.v n l) 0) := by
    simp only [cellAnnulus]
    exact (measurableSet_le measurable_const (measurable_id.sub_const _).norm).inter
      (measurableSet_le (measurable_id.sub_const _).norm measurable_const)
  rw [← Cells.potInt_indicator hγ hA.compl, ← rescale_outPiece,
    Cells.potInt_rescale hP _ (Sel.outPiece_nonneg n l), ← mul_assoc,
    ← Real.rpow_add hP, add_neg_cancel, Real.rpow_zero, one_mul]

end GroupSeeds

open GroupSeeds Bootstrap in
/-- The weighted rows of the pieces of the stage exterior, in units of `k_a`. -/
theorem group_rows (Sel : GroupSeeds T S b) {Cw : ℝ} (hCw : 0 ≤ Cw) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u : ℝ, exp (-(Cw / T.γ n)) ≤ u →
      ∀ ξ : Plane,
      (∀ l, ∫⁻ y, rowInt u (Sel.annPiece n l) ξ y ≤ ENNReal.ofReal B₁) ∧
      (∀ l, 1 + 2 * T.γ n * log (Sel.sel.P n l / u) ≤ δ →
        ∫⁻ y, rowInt u (Sel.annPiece n l) ξ y ≤ ENNReal.ofReal ((1 + δ) * δ + δ)) ∧
      (∀ l, δ < 1 + 2 * T.γ n * log (Sel.sel.P n l / u) →
        u * (refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) ≤ 1) ∧
      (∀ l, ∫⁻ y, rowInt u (Sel.outPiece n l) ξ y ≤ ENNReal.ofReal δ) ∧
      ∫⁻ y, rowInt u (Sel.unusedPiece n) ξ y ≤ ENNReal.ofReal δ := by
  obtain ⟨cL, hcL, hL⟩ := L1_lower
  obtain ⟨η, hη, hsmall⟩ := row_small Cw hCw δ hδ
  set B₁ := (1 + δ) * (1 + log 2 + 2 * Cw) + δ
  have hB₁ : 0 ≤ B₁ := by
    have : 0 ≤ log 2 := log_nonneg (by norm_num)
    positivity
  refine ⟨B₁, hB₁, ?_⟩
  have hsite : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ w > 0, ∀ ξ : Plane,
      ∫⁻ ζ, rowInt w ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (Sel.cellZ n l)) ξ ζ ≤
        ENNReal.ofReal ((1 + δ) * max 0 (1 + 2 * T.γ n * log w⁻¹) + δ) := fun l =>
    site_row T.γ_pos T.γ_lim (Z := fun n => Sel.cellZ n l)
      (fun n => measurable_rescale ((measurable_stageExterior n).indicator
        (Sel.sel.measurable n l)))
      (fun n z => rescale_nonneg (fun y => Set.indicator_nonneg
        (fun w _ => stageExterior_nonneg' n w) y) z)
      (Sel.sel.one_scale l) δ hδ
  have hj1 : 1 ≤ j := le_trans S.one_le_a S.a_le_j
  have hmom : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), Sel.sel.P n l ^ Exps.r (T.γ n) ≤ 2 := by
    intro l
    filter_upwards [(Sel.sel.momentum l).eventually (gt_mem_nhds one_pos)] with n hn
    have h0 : 0 ≤ groupUnits T S.a n l := by
      unfold groupUnits; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : groupUnits T S.a n l ≤ 1 := by
      unfold groupUnits
      rw [div_le_one (stepK_pos T hj1 n S.one_le_a S.a_le_j)]
      exact stepK_antitone T n S.one_le_a (Nat.le_add_right _ _)
    have h2 : groupUnits T S.a n l ^ Exps.r (T.γ n) ≤ 1 :=
      Real.rpow_le_one h0 h1 (by simp [Exps.r]; linarith [T.γ_pos n])
    linarith
  have hv : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), Sel.sel.v n l ≤ δ / 2 := fun l =>
    ((Sel.sel.one_scale l).v_lim).eventually (ge_mem_nhds (by positivity))
  have hout : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ),
      price (T.γ n) (Sel.cellZ n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ≤ η * cL / 2 :=
    fun l => ((Sel.sel.one_scale l).price_out).eventually (ge_mem_nhds (by positivity))
  have hun : ∀ᶠ n in (𝔘 : Filter ℕ),
      price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ ≤ η * cL :=
    Sel.sel.price_unused.eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_all.2 hsite, eventually_all.2 hmom, eventually_all.2 hv,
    eventually_all.2 hout, hun, eventually_γ_le_one T] with n hsn hmn hvn hon hunn hγ1
  intro u hu ξ
  have hγ := T.γ_pos n
  have hu0 : 0 < u := (exp_pos _).trans_le hu
  have hlogu : -(Cw / T.γ n) ≤ log u := by
    rw [← log_exp (-(Cw / T.γ n))]; exact log_le_log (exp_pos _) hu
  have hL1 : cL / T.γ n ≤ L1 (T.γ n) := hL _ hγ hγ1
  have hL1pos : 0 < L1 (T.γ n) := (by positivity : 0 < cL / T.γ n).trans_le hL1
  -- potInt from a price bound
  have hpot : ∀ {W : Plane → ℝ} {A : Set Plane} {c : ℝ}, 0 ≤ c →
      price (T.γ n) W A ≤ c * cL → potInt (T.γ n) W A ≤ c * T.γ n := by
    intro W A c hc h
    rw [price] at h
    have : potInt (T.γ n) W A ≤ c * cL / L1 (T.γ n) := by
      rw [le_div_iff₀ hL1pos]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ hL1pos]
    calc c * cL = c * T.γ n * (cL / T.γ n) := by field_simp
      _ ≤ c * T.γ n * L1 (T.γ n) := by gcongr
  have hann : ∀ l, ∫⁻ y, rowInt u (Sel.annPiece n l) ξ y ≤
      ENNReal.ofReal ((1 + δ) * max 0 (1 + 2 * T.γ n * log (Sel.sel.P n l / u)) + δ) := by
    intro l
    have hP := Sel.sel.P_pos n l
    rw [lintegral_rowInt_rescale hP (Sel.measurable_annPiece n l) (Sel.sel.x n l) ξ,
      rescale_annPiece]
    have := hsn l (u / Sel.sel.P n l) (div_pos hu0 hP) (Sel.sel.P n l • (ξ - Sel.sel.x n l))
    rwa [inv_div] at this
  have hupper : ∀ l, 1 + 2 * T.γ n * log (Sel.sel.P n l / u) ≤ 1 + log 2 + 2 * Cw := by
    intro l
    have hP := Sel.sel.P_pos n l
    have h1 : 2 * T.γ n * log (Sel.sel.P n l) ≤ log 2 := by
      rw [← Real.log_rpow hP]
      exact log_le_log (Real.rpow_pos_of_pos hP _) (by simpa [Exps.r] using hmn l)
    have h2 : -(2 * T.γ n * log u) ≤ 2 * Cw := by
      have := mul_le_mul_of_nonneg_left hlogu (by positivity : 0 ≤ 2 * T.γ n)
      have e : 2 * T.γ n * -(Cw / T.γ n) = -(2 * Cw) := by field_simp
      linarith
    rw [log_div hP.ne' hu0.ne']
    nlinarith
  refine ⟨fun l => (hann l).trans (ENNReal.ofReal_le_ofReal ?_), fun l hl => (hann l).trans
    (ENNReal.ofReal_le_ofReal ?_), fun l hl => ?_, fun l => ?_, ?_⟩
  · have : max 0 (1 + 2 * T.γ n * log (Sel.sel.P n l / u)) ≤ 1 + log 2 + 2 * Cw :=
      max_le (by have := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith) (hupper l)
    simp only [B₁]; gcongr
  · have := max_le hδ.le hl
    gcongr
  · have hP := Sel.sel.P_pos n l
    have hvl := hvn l
    rw [log_div hP.ne' hu0.ne'] at hl
    calc u * (refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l)
        = exp (log u) * (exp (-(1 / (2 * T.γ n))) * exp (Sel.sel.v n l / T.γ n) /
            exp (log (Sel.sel.P n l))) := by rw [exp_log hu0, exp_log hP, refRadius]
      _ = exp ((2 * T.γ n * log u - 1 + 2 * Sel.sel.v n l - 2 * T.γ n * log (Sel.sel.P n l)) /
            (2 * T.γ n)) := by
          rw [← exp_add, ← exp_sub, ← exp_add]; congr 1; field_simp; ring
      _ ≤ exp 0 := exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      _ = 1 := exp_zero
  · have hP := Sel.sel.P_pos n l
    have hint : Integrable fun y => Sel.outPiece n l y ^ (1 + T.γ n) := by
      refine (integrable_stageExterior_pow (S := S) n).mono
        ((Sel.measurable_outPiece n l).pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Sel.outPiece_nonneg n l y) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (stageExterior_nonneg' n y) _)]
      refine Real.rpow_le_rpow (Sel.outPiece_nonneg n l y) ?_ (by linarith)
      exact Set.indicator_le_self' (fun z _ => stageExterior_nonneg' n z) y
    refine hsmall (T.γ n) u hγ hγ1 hu _ (Sel.measurable_outPiece n l)
      (Sel.outPiece_nonneg n l) hint ?_ ξ
    have h1 := hpot (W := Sel.cellZ n l) (A := (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ)
      (by positivity : (0 : ℝ) ≤ η / 2) (by have := hon l; linarith)
    have h0 : 0 ≤ potInt (T.γ n) (Sel.cellZ n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun y => Real.rpow_nonneg
        (rescale_nonneg (fun y => Set.indicator_nonneg
          (fun w _ => stageExterior_nonneg' n w) y) y) _)
    have h2 := potInt_outPiece Sel n l
    simp only [potInt, Measure.restrict_univ, Exps.p] at h2
    rw [h2]
    calc Sel.sel.P n l ^ Exps.r (T.γ n) * potInt (T.γ n) (Sel.cellZ n l)
          (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ≤ 2 * (η / 2 * T.γ n) := by
          gcongr
          exact hmn l
      _ = η * T.γ n := by ring
  · have hint : Integrable fun y => Sel.unusedPiece n y ^ (1 + T.γ n) := by
      refine (integrable_stageExterior_pow (S := S) n).mono
        ((Sel.measurable_unusedPiece n).pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Sel.unusedPiece_nonneg n y) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (stageExterior_nonneg' n y) _)]
      refine Real.rpow_le_rpow (Sel.unusedPiece_nonneg n y) ?_ (by linarith)
      exact Set.indicator_le_self' (fun z _ => stageExterior_nonneg' n z) y
    refine hsmall (T.γ n) u hγ hγ1 hu _ (Sel.measurable_unusedPiece n)
      (Sel.unusedPiece_nonneg n) hint ?_ ξ
    have h1 := hpot (by positivity : (0 : ℝ) ≤ η) hunn
    have h2 := Cells.potInt_indicator hγ
      (MeasurableSet.iUnion fun l => Sel.sel.measurable n l).compl (stageExterior T S n)
    simp only [potInt, Measure.restrict_univ, Exps.p] at h2 h1
    change ∫ y, Sel.unusedPiece n y ^ (1 + T.γ n) ≤ η * T.γ n
    rw [unusedPiece, h2]
    exact h1


open GroupSeeds Bootstrap in
/-- The annular rows of the sites in units of `k_a`: the general bound, and smallness far from
the annulus. -/
theorem group_rows_far (Sel : GroupSeeds T S b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u : ℝ, 0 < u → ∀ ξ : Plane, ∀ l,
      (∫⁻ y, rowInt u (Sel.annPiece n l) ξ y ≤
        ENNReal.ofReal ((1 + δ) * max 0 (1 + 2 * T.γ n * log (Sel.sel.P n l / u)) + δ)) ∧
      (1 ≤ u * (‖ξ - Sel.sel.x n l‖ -
          refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) →
        ∫⁻ y, rowInt u (Sel.annPiece n l) ξ y ≤ ENNReal.ofReal δ) := by
  have hZm : ∀ l n, Measurable (Sel.cellZ n l) := fun l n =>
    measurable_rescale ((measurable_stageExterior n).indicator (Sel.sel.measurable n l))
  have hZ0 : ∀ l n z, 0 ≤ Sel.cellZ n l z := fun l n z =>
    rescale_nonneg (fun y => Set.indicator_nonneg (fun w _ => stageExterior_nonneg' n w) y) z
  have hsite : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ w > 0, ∀ ξ : Plane,
      ∫⁻ ζ, rowInt w ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (Sel.cellZ n l)) ξ ζ ≤
        ENNReal.ofReal ((1 + δ) * max 0 (1 + 2 * T.γ n * log w⁻¹) + δ) := fun l =>
    site_row T.γ_pos T.γ_lim (Z := fun n => Sel.cellZ n l) (hZm l) (hZ0 l)
      (Sel.sel.one_scale l) δ hδ
  have hfar : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ w > 0, ∀ ξ : Plane,
      1 ≤ w * (‖ξ‖ - refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n)) →
      ∫⁻ ζ, rowInt w ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (Sel.cellZ n l)) ξ ζ ≤
        ENNReal.ofReal δ := fun l =>
    site_row_far T.γ_pos T.γ_lim (Z := fun n => Sel.cellZ n l) (hZm l) (hZ0 l)
      (Sel.sel.one_scale l) δ hδ
  filter_upwards [eventually_all.2 hsite, eventually_all.2 hfar] with n hsn hfn u hu ξ l
  have hP := Sel.sel.P_pos n l
  have hrw : ∫⁻ y, rowInt u (Sel.annPiece n l) ξ y = ∫⁻ ζ, rowInt (u / Sel.sel.P n l)
      ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (Sel.cellZ n l))
      (Sel.sel.P n l • (ξ - Sel.sel.x n l)) ζ := by
    rw [lintegral_rowInt_rescale hP (Sel.measurable_annPiece n l) (Sel.sel.x n l) ξ,
      rescale_annPiece]
  rw [hrw]
  refine ⟨?_, fun h => hfn l _ (div_pos hu hP) _ ?_⟩
  · have := hsn l (u / Sel.sel.P n l) (div_pos hu hP) (Sel.sel.P n l • (ξ - Sel.sel.x n l))
    rwa [inv_div] at this
  · rw [norm_smul, Real.norm_of_nonneg hP.le]
    calc 1 ≤ u * (‖ξ - Sel.sel.x n l‖ -
          refRadius (T.γ n) * exp (Sel.sel.v n l / T.γ n) / Sel.sel.P n l) := h
      _ = _ := by field_simp

end LTFixedRank
