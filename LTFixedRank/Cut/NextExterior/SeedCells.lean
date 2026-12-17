import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Selection.Concentration

/-!
# The cells of the new sites of a transition

For the seeds `Sel : GroupSeeds T S b` of the group `a = S.a, …, b`, the new site `l` has
centre `Sel.X n l = k_a⁻¹ x_l` and native momentum `k_b`. Its cell `seedCell` is the annular
one-scale piece of the selected cell (in physical units), `seedInner` the rest of the cell inside
the outer one-scale radius, and `seedRho` the reference radius in units of `k_b`.

`seed_cells`: the `PoleCells` data of the new sites. With `N = P_l k_a` and native coordinates
`X = N (x - X_l) = P_l (k_a x - x_l)`, the cell is `N² · 𝟙_ann Z(X)` with `Z` the one-scale piece
(`seedCell_eq`), so mass, pair moment and support come from `OneScale`; the price and `Lᵖ`
bounds change units from `N` to `k_b` with factors bounded through the window.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

/-- The cell of a new site: the annular one-scale piece of the selected cell. -/
def seedCell {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) (n : ℕ)
    (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
    Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0}).indicator (T.V n)

/-- The rest of the selected cell inside the outer one-scale radius. -/
def seedInner {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) (n : ℕ)
    (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
    Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∉ cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∧
    ‖x - Sel.X n l‖ ≤ Sel.R n l}).indicator (T.V n)

/-- The reference radius of a new site in units of `k_b`. -/
def seedRho {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) (n : ℕ)
    (l : Fin (b + 1 - S.a)) : ℝ :=
  refRadius (T.γ n) * T.k n b / (Sel.sel.P n l * T.k n S.a)

namespace SeedCells

variable {T : OptSeq j}

theorem k_pos' (T : OptSeq j) (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : 0 < T.k n i := by
  have hγ := T.γ_pos n
  have hV := (T.opt n).admissible
  have hpos : 0 < kSq (T.V n) i :=
    lt_of_lt_of_le (T.opt n).top_pos (kSq_antitone _ hij)
  have htop := kSq_ne_top hγ hV hi
  unfold OptSeq.k momentum
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' htop)

theorem k_anti' (T : OptSeq j) (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have hγ := T.γ_pos n
  have htop : kSq (T.V n) i ≠ ⊤ := kSq_ne_top hγ (T.opt n).admissible hi
  unfold OptSeq.k momentum
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono htop (kSq_antitone _ hii'))

/-- The one-scale piece of site `l` in native coordinates. -/
def piece {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) (n : ℕ)
    (l : Fin (b + 1 - S.a)) : Plane → ℝ :=
  rescale (Sel.sel.P n l) (Sel.sel.x n l) ((Sel.sel.E n l).indicator (stageExterior T S n))

/-- The outer native radius `ρ e^{v/γ}`. -/
def outR {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) (n : ℕ)
    (l : Fin (b + 1 - S.a)) : ℝ :=
  refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n)

variable {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b)

theorem ka_pos (n : ℕ) : 0 < T.k n S.a := k_pos' T n S.one_le_a S.a_le_j

theorem native_eq (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane) :
    (Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l) =
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) := by
  have hk := (ka_pos (S := S) n).ne'
  simp only [GroupSeeds.X, smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hk, mul_one]

theorem piece_apply (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane) :
    piece Sel n l (Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l)) =
      (Sel.sel.P n l * T.k n S.a)⁻¹ ^ 2 *
        ({y | T.k n S.a • y ∈ Sel.sel.E n l} ∩ S.Ω n).indicator (T.V n) x := by
  have hk := (ka_pos (S := S) n).ne'
  have hP := (Sel.sel.P_pos n l).ne'
  have e1 : Sel.sel.x n l + (Sel.sel.P n l)⁻¹ • Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) =
      T.k n S.a • x := by
    rw [smul_smul, inv_mul_cancel₀ hP, one_smul]; abel
  have e2 : (0 : Plane) + (T.k n S.a)⁻¹ • T.k n S.a • x = x := by
    rw [zero_add, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hdef : piece Sel n l (Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l)) =
      (Sel.sel.P n l)⁻¹ ^ 2 * (Sel.sel.E n l).indicator
        (fun ξ => (T.k n S.a)⁻¹ ^ 2 * (S.Ω n).indicator (T.V n) (0 + (T.k n S.a)⁻¹ • ξ))
        (Sel.sel.x n l + (Sel.sel.P n l)⁻¹ • Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l)) :=
    rfl
  rw [hdef, e1]
  by_cases h1 : T.k n S.a • x ∈ Sel.sel.E n l <;> by_cases h2 : x ∈ S.Ω n
  · simp only [Set.indicator_of_mem h1, e2, Set.indicator_of_mem h2,
      Set.indicator_of_mem (show x ∈ {y | T.k n S.a • y ∈ Sel.sel.E n l} ∩ S.Ω n from ⟨h1, h2⟩)]
    rw [mul_inv, mul_pow]; ring
  · rw [Set.indicator_of_mem h1]
    simp only [e2, Set.indicator_of_notMem h2, mul_zero]
    rw [Set.indicator_of_notMem (s := {y | T.k n S.a • y ∈ Sel.sel.E n l} ∩ S.Ω n)
      (fun h => h2 h.2), mul_zero]
  · simp [h1]
  · simp [h1]

/-- The cell in native coordinates: `seedCell x = N² 𝟙_ann Z(N (x - X_l))`. -/
theorem seedCell_eq (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane) :
    seedCell Sel n l x = (Sel.sel.P n l * T.k n S.a) ^ 2 *
      (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l)
        ((Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l)) := by
  have hN : (Sel.sel.P n l * T.k n S.a) ≠ 0 :=
    (mul_pos (Sel.sel.P_pos n l) (ka_pos (S := S) n)).ne'
  rw [native_eq]
  by_cases ha : Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈
      cellAnnulus (T.γ n) (Sel.sel.v n l) 0 <;>
    by_cases h1 : T.k n S.a • x ∈ Sel.sel.E n l <;> by_cases h2 : x ∈ S.Ω n <;>
    simp [seedCell, ha, h1, h2, piece_apply] <;>
    field_simp [(Sel.sel.P_pos n l).ne', (ka_pos (S := S) n).ne']

/-- The inner rest in native coordinates. -/
theorem seedInner_eq (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane) :
    seedInner Sel n l x = (Sel.sel.P n l * T.k n S.a) ^ 2 *
      ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ∩ closedBall 0 (outR Sel n l)).indicator
        (piece Sel n l) ((Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l)) := by
  have hNpos : 0 < Sel.sel.P n l * T.k n S.a := mul_pos (Sel.sel.P_pos n l) (ka_pos (S := S) n)
  have hN := hNpos.ne'
  have hball : ‖x - Sel.X n l‖ ≤ Sel.R n l ↔
      (Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l) ∈ closedBall (0 : Plane) (outR Sel n l) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos,
      GroupSeeds.R, outR, ← le_div_iff₀' hNpos]
  rw [native_eq] at hball ⊢
  by_cases ha : Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈
      cellAnnulus (T.γ n) (Sel.sel.v n l) 0 <;>
    by_cases hb : ‖x - Sel.X n l‖ ≤ Sel.R n l <;>
    by_cases h1 : T.k n S.a • x ∈ Sel.sel.E n l <;> by_cases h2 : x ∈ S.Ω n <;>
    simp [seedInner, ha, hb, h1, h2, piece_apply, ← hball] <;>
    field_simp [(Sel.sel.P_pos n l).ne', (ka_pos (S := S) n).ne']

/-! ### Change of variables to native coordinates -/

theorem lintegral_comp_affine {s : ℝ} (hs : 0 < s) (x₀ : Plane) (F : Plane → ℝ≥0∞) :
    ∫⁻ x, F (s • (x - x₀)) = ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ X, F X := by
  rw [lintegral_sub_right_eq_self (fun y => F (s • y)) x₀]
  set e := (Homeomorph.smulOfNeZero (α := Plane) s hs.ne').toMeasurableEquiv
  have h1 : ∫⁻ y, F (s • y) = ∫⁻ y, F y ∂(Measure.map (s • ·) volume) :=
    (lintegral_map_equiv F e).symm
  rw [h1, Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)]

theorem lintegral_scaled {s : ℝ} (hs : 0 < s) (x₀ : Plane) {g : Plane → ℝ} (_hg : ∀ X, 0 ≤ g X)
    (w : Plane → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (s ^ 2 * g (s • (x - x₀))) * w (s • (x - x₀)) =
      ∫⁻ X, ENNReal.ofReal (g X) * w X := by
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s ^ 2), mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_affine hs x₀ (fun X => ENNReal.ofReal (g X) * w X), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

theorem lintegral_scaled_pow {s : ℝ} (hs : 0 < s) (x₀ : Plane) {g : Plane → ℝ}
    (hg : ∀ X, 0 ≤ g X) {q : ℝ} (_hq : 0 ≤ q) :
    ∫⁻ x, ENNReal.ofReal ((s ^ 2 * g (s • (x - x₀))) ^ q) =
      ENNReal.ofReal ((s ^ 2) ^ q * (s ^ 2)⁻¹) * ∫⁻ X, ENNReal.ofReal (g X ^ q) := by
  simp_rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ s ^ 2) (hg _),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (s ^ 2) ^ q)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_affine hs x₀ (fun X => ENNReal.ofReal (g X ^ q)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

theorem lintegral_scaled_pair {s : ℝ} (hs : 0 < s) (x₀ : Plane) {g : Plane → ℝ}
    (hg : ∀ X, 0 ≤ g X) (w : Plane → Plane → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (s ^ 2 * g (s • (x - x₀))) *
        ENNReal.ofReal (s ^ 2 * g (s • (y - x₀))) * w (s • (x - x₀)) (s • (y - x₀)) =
      ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (g X) * ENNReal.ofReal (g Y) * w X Y := by
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (s ^ 2 * g (s • (x - x₀))) *
      ENNReal.ofReal (s ^ 2 * g (s • (y - x₀))) * w (s • (x - x₀)) (s • (y - x₀)) =
      ENNReal.ofReal (s ^ 2 * g (s • (x - x₀))) *
        ∫⁻ Y, ENNReal.ofReal (g Y) * w (s • (x - x₀)) Y := by
    intro x
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_scaled hs x₀ hg (fun Y => w (s • (x - x₀)) Y)
  simp_rw [hin]
  rw [lintegral_scaled hs x₀ hg (fun X => ∫⁻ Y, ENNReal.ofReal (g Y) * w X Y)]
  refine lintegral_congr fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [mul_assoc]

/-! ### Measurability and integrability -/

variable {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b)

theorem measurableSet_cellAnnulus (γ v : ℝ) (x₀ : Plane) : MeasurableSet (cellAnnulus γ v x₀) := by
  unfold cellAnnulus
  exact (measurableSet_le measurable_const (measurable_id.sub measurable_const).norm).inter
    (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const)

theorem measurableSet_seedCell (n : ℕ) (l : Fin (b + 1 - S.a)) :
    MeasurableSet (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0}) := by
  refine (S.Ω_meas n).inter ?_
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_const_smul _) (Sel.sel.measurable n l)
  · exact ((measurable_const_smul _).comp ((measurable_const_smul _).sub measurable_const))
      (measurableSet_cellAnnulus _ _ _)

theorem measurableSet_seedInner (n : ℕ) (l : Fin (b + 1 - S.a)) :
    MeasurableSet (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∉ cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∧
      ‖x - Sel.X n l‖ ≤ Sel.R n l}) := by
  refine (S.Ω_meas n).inter ?_
  rw [Set.ofPred_and, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (measurable_const_smul _) (Sel.sel.measurable n l)
  · have hf : Measurable fun x : Plane => Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) :=
      (measurable_const_smul _).comp ((measurable_const_smul _).sub measurable_const)
    exact (measurableSet_cellAnnulus (T.γ n) (Sel.sel.v n l) 0).compl.preimage hf
  · exact measurableSet_le (measurable_id.sub measurable_const).norm measurable_const

theorem seedCell_support (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane) (hx : seedCell Sel n l x ≠ 0) :
    ‖x - Sel.X n l‖ ≤ Sel.R n l := by
  have hNpos : 0 < Sel.sel.P n l * T.k n S.a := mul_pos (Sel.sel.P_pos n l) (ka_pos (S := S) n)
  have hmem : x ∈ S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0} := by
    by_contra h; exact hx (Set.indicator_of_notMem h _)
  have h2 := hmem.2.2.2
  rw [← native_eq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos] at h2
  rw [GroupSeeds.R, le_div_iff₀' hNpos]
  exact h2

theorem seedInner_support (n : ℕ) (l : Fin (b + 1 - S.a)) (x : Plane)
    (hx : seedInner Sel n l x ≠ 0) : ‖x - Sel.X n l‖ ≤ Sel.R n l := by
  have hmem : x ∈ S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
      Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∉ cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∧
      ‖x - Sel.X n l‖ ≤ Sel.R n l} := by
    by_contra h; exact hx (Set.indicator_of_notMem h _)
  exact hmem.2.2.2

theorem integrable_of_support {γ : ℝ} (hγ : 0 < γ) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal (1 + γ))) {c : Plane} {R : ℝ}
    (hs : ∀ x, f x ≠ 0 → ‖x - c‖ ≤ R) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict (closedBall c R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hon : IntegrableOn f (closedBall c R) :=
    (hf.restrict _).integrable (ENNReal.one_le_ofReal.2 (by linarith))
  have heq : (closedBall c R).indicator f = f := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · exact Set.indicator_of_mem (by rw [mem_closedBall, dist_eq_norm]; exact hs x hx) f
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_closedBall).2 hon

theorem seedCell_basic (n : ℕ) (l : Fin (b + 1 - S.a)) :
    Measurable (seedCell Sel n l) ∧ (∀ x, 0 ≤ seedCell Sel n l x) ∧
      MemLp (seedCell Sel n l) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (seedCell Sel n l) := by
  obtain ⟨hVm, hV0, hVp, -⟩ := (T.opt n).admissible
  have hp : MemLp (seedCell Sel n l) (ENNReal.ofReal (1 + T.γ n)) :=
    hVp.indicator (measurableSet_seedCell Sel n l).nullMeasurableSet
  refine ⟨hVm.indicator (measurableSet_seedCell Sel n l), fun x => ?_, hp,
    integrable_of_support (T.γ_pos n) hp (seedCell_support Sel n l)⟩
  exact Set.indicator_nonneg (fun y _ => hV0 y) x

theorem seedInner_basic (n : ℕ) (l : Fin (b + 1 - S.a)) :
    Measurable (seedInner Sel n l) ∧ (∀ x, 0 ≤ seedInner Sel n l x) ∧
      MemLp (seedInner Sel n l) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (seedInner Sel n l) := by
  obtain ⟨hVm, hV0, hVp, -⟩ := (T.opt n).admissible
  have hp : MemLp (seedInner Sel n l) (ENNReal.ofReal (1 + T.γ n)) :=
    hVp.indicator (measurableSet_seedInner Sel n l).nullMeasurableSet
  refine ⟨hVm.indicator (measurableSet_seedInner Sel n l), fun x => ?_, hp,
    integrable_of_support (T.γ_pos n) hp (seedInner_support Sel n l)⟩
  exact Set.indicator_nonneg (fun y _ => hV0 y) x

/-! ### Real bookkeeping of the units -/

/-- The constant bounding `|γ log P|`. -/
def CP (Cw : ℝ) : ℝ := (|Real.log (Real.exp (-(2 * Cw)) / 2)| + 1) / 2

theorem CP_nonneg (Cw : ℝ) : 0 ≤ CP Cw := by unfold CP; positivity

theorem ratio_bounds {γ ka kb kal P Cw : ℝ} (hγ : 0 < γ) (hka : 0 < ka) (hkb : 0 < kb)
    (hP : 0 < P) (hwin : ka * Real.exp (-(Cw / γ)) ≤ kb) (hkbl : kb ≤ kal) (hkal : kal ≤ ka)
    (hmom : |P ^ (2 * γ) - (kal / ka) ^ (2 * γ)| ≤ Real.exp (-(2 * Cw)) / 2) :
    -Cw ≤ γ * Real.log (kb / ka) ∧ γ * Real.log (kb / ka) ≤ 0 ∧ |γ * Real.log P| ≤ CP Cw := by
  have hkal0 : 0 < kal := hkb.trans_le hkbl
  have hLb1 : -Cw ≤ γ * Real.log (kb / ka) := by
    have : Real.exp (-(Cw / γ)) ≤ kb / ka := by rw [le_div_iff₀ hka]; linarith
    have h := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at h
    have : -(Cw / γ) * γ = -Cw := by field_simp
    nlinarith
  have hLb2 : γ * Real.log (kb / ka) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγ.le (Real.log_nonpos (by positivity)
      (by rw [div_le_one hka]; linarith))
  refine ⟨hLb1, hLb2, ?_⟩
  set c₀ := Real.exp (-(2 * Cw))
  have hc₀ : 0 < c₀ := Real.exp_pos _
  -- `a^{2γ} ∈ [c₀, 1]`
  have ha1 : (kal / ka) ^ (2 * γ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one hka]; exact hkal) (by positivity)
  have ha0 : c₀ ≤ (kal / ka) ^ (2 * γ) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.2
    have h1 : Real.log (kb / ka) ≤ Real.log (kal / ka) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hkbl hka.le)
    nlinarith
  have hP1 : c₀ / 2 ≤ P ^ (2 * γ) := by
    have := (abs_le.1 hmom).1; linarith
  have hP2 : P ^ (2 * γ) ≤ 3 / 2 := by
    have := (abs_le.1 hmom).2
    have hCw : 0 ≤ Cw := by linarith
    have : c₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hlog : Real.log (P ^ (2 * γ)) = 2 * (γ * Real.log P) := by
    rw [Real.log_rpow hP]; ring
  have hl1 : Real.log (c₀ / 2) ≤ 2 * (γ * Real.log P) := by
    rw [← hlog]; exact Real.log_le_log (by positivity) hP1
  have hl2 : 2 * (γ * Real.log P) ≤ 1 := by
    rw [← hlog]
    calc Real.log (P ^ (2 * γ)) ≤ P ^ (2 * γ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 1 := by linarith
  unfold CP
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (c₀ / 2)); linarith
  · have := abs_nonneg (Real.log (c₀ / 2)); linarith

theorem gamma_log_two_add_le {γ t : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ht : 0 < t) :
    γ * Real.log (2 + t) ≤ Real.log 3 + max 0 (γ * Real.log t) := by
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rcases le_total t 1 with h | h
  · have : Real.log (2 + t) ≤ Real.log 3 := Real.log_le_log (by positivity) (by linarith)
    have : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
    nlinarith [le_max_left 0 (γ * Real.log t)]
  · have h1 : Real.log (2 + t) ≤ Real.log 3 + Real.log t := by
      rw [← Real.log_mul (by norm_num) ht.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h2 : 0 ≤ Real.log t := Real.log_nonneg h
    have h3 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
    nlinarith [le_max_right 0 (γ * Real.log t)]

/-- `(εγ)^{1+γ} ≥ ε² e⁻¹ γ` for `0 < ε, γ ≤ 1`. -/
theorem rpow_p_ge {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ε ^ 2 * Real.exp (-1) * γ ≤ (ε * γ) ^ (1 + γ) := by
  rw [Real.mul_rpow hε.le hγ.le, Real.rpow_add hγ, Real.rpow_one]
  have h1 : ε ^ 2 ≤ ε ^ (1 + γ) := by
    rw [show ε ^ 2 = ε ^ ((2 : ℕ) : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; linarith)
  have h2 : Real.exp (-1) ≤ γ ^ γ := by
    rw [Real.rpow_def_of_pos hγ]
    apply Real.exp_le_exp.2
    have := Real.one_sub_inv_le_log_of_pos hγ
    have : γ * (1 - γ⁻¹) = γ - 1 := by field_simp
    nlinarith
  have hpos : 0 ≤ γ ^ γ := Real.rpow_nonneg hγ.le _
  calc ε ^ 2 * Real.exp (-1) * γ ≤ ε ^ (1 + γ) * γ ^ γ * γ := by gcongr
    _ = _ := by ring

/-! ### The clauses at a fixed index -/

variable {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b)

theorem piece_nonneg (n : ℕ) (l : Fin (b + 1 - S.a)) (X : Plane) : 0 ≤ piece Sel n l X := by
  obtain ⟨-, hV0, -, -⟩ := (T.opt n).admissible
  unfold piece rescale stageExterior
  refine mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun ξ _ => ?_) _)
  unfold rescale
  exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ => hV0 y) _)

theorem N_pos (n : ℕ) (l : Fin (b + 1 - S.a)) : 0 < Sel.sel.P n l * T.k n S.a :=
  mul_pos (Sel.sel.P_pos n l) (ka_pos (S := S) n)

theorem lintegral_ofReal_indicator {A : Set Plane} (hA : MeasurableSet A) (f : Plane → ℝ) :
    ∫⁻ X, ENNReal.ofReal (A.indicator f X) = ∫⁻ X in A, ENNReal.ofReal (f X) := by
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun X => ?_
  by_cases hX : X ∈ A <;> simp [hX]

/-- The mass of the cell is the annular mass of the one-scale piece. -/
theorem lintegral_seedCell (n : ℕ) (l : Fin (b + 1 - S.a)) :
    ∫⁻ x, ENNReal.ofReal (seedCell Sel n l x) =
      ∫⁻ X in cellAnnulus (T.γ n) (Sel.sel.v n l) 0, ENNReal.ofReal (piece Sel n l X) := by
  have h := lintegral_scaled (N_pos Sel n l) (Sel.X n l)
    (g := (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l))
    (fun X => Set.indicator_nonneg (fun Y _ => piece_nonneg Sel n l Y) X) (fun _ => 1)
  simp only [mul_one] at h
  simp_rw [seedCell_eq Sel n l]
  rw [h, lintegral_ofReal_indicator (measurableSet_cellAnnulus _ _ _)]

/-- The pair moment of the cell is the annular pair moment of the one-scale piece. -/
theorem pair_seedCell (n : ℕ) (l : Fin (b + 1 - S.a)) (hkb : 0 < T.k n b) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (seedCell Sel n l x * seedCell Sel n l y *
      Real.log (T.k n b * ‖x - y‖ / seedRho Sel n l) ^ 2) =
    ∫⁻ X in cellAnnulus (T.γ n) (Sel.sel.v n l) 0, ∫⁻ Y in cellAnnulus (T.γ n) (Sel.sel.v n l) 0,
      ENNReal.ofReal (piece Sel n l X * piece Sel n l Y *
        Real.log (‖X - Y‖ / refRadius (T.γ n)) ^ 2) := by
  classical
  have hN := N_pos Sel n l
  have hA := measurableSet_cellAnnulus (T.γ n) (Sel.sel.v n l) 0
  have hg : ∀ X, 0 ≤ (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l) X :=
    fun X => Set.indicator_nonneg (fun Y _ => piece_nonneg Sel n l Y) X
  have hlog : ∀ x y, T.k n b * ‖x - y‖ / seedRho Sel n l =
      ‖(Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l) - (Sel.sel.P n l * T.k n S.a) • (y - Sel.X n l)‖ /
        refRadius (T.γ n) := by
    intro x y
    have hρ : 0 < refRadius (T.γ n) := Real.exp_pos _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hN, seedRho]
    field_simp
  have hpt : ∀ x y, ENNReal.ofReal (seedCell Sel n l x * seedCell Sel n l y *
      Real.log (T.k n b * ‖x - y‖ / seedRho Sel n l) ^ 2) =
      ENNReal.ofReal ((Sel.sel.P n l * T.k n S.a) ^ 2 *
          (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l)
            ((Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l))) *
        ENNReal.ofReal ((Sel.sel.P n l * T.k n S.a) ^ 2 *
          (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l)
            ((Sel.sel.P n l * T.k n S.a) • (y - Sel.X n l))) *
        (fun X Y => ENNReal.ofReal (Real.log (‖X - Y‖ / refRadius (T.γ n)) ^ 2))
          ((Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l))
          ((Sel.sel.P n l * T.k n S.a) • (y - Sel.X n l)) := by
    intro x y
    have h1 := hg ((Sel.sel.P n l * T.k n S.a) • (x - Sel.X n l))
    have h2 := hg ((Sel.sel.P n l * T.k n S.a) • (y - Sel.X n l))
    rw [seedCell_eq, seedCell_eq, hlog, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt]
  refine Eq.trans (lintegral_scaled_pair hN (Sel.X n l) hg
    (fun X Y => ENNReal.ofReal (Real.log (‖X - Y‖ / refRadius (T.γ n)) ^ 2))) ?_
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun X => ?_
  by_cases hX : X ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0
  · simp only [Set.indicator_of_mem hX]
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun Y => ?_
    by_cases hY : Y ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0
    · simp only [Set.indicator_of_mem hY]
      rw [← ENNReal.ofReal_mul (piece_nonneg Sel n l X),
        ← ENNReal.ofReal_mul (mul_nonneg (piece_nonneg Sel n l X) (piece_nonneg Sel n l Y))]
    · simp [Set.indicator_of_notMem hY]
  · simp [Set.indicator_of_notMem hX]

theorem measurable_rescale' {f : Plane → ℝ} (hf : Measurable f) (s : ℝ) (x₀ : Plane) :
    Measurable (rescale s x₀ f) :=
  measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_nonneg' {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) (x₀ : Plane) (x : Plane) :
    0 ≤ rescale s x₀ f x := mul_nonneg (sq_nonneg _) (hf _)

theorem piece_measurable (n : ℕ) (l : Fin (b + 1 - S.a)) : Measurable (piece Sel n l) := by
  obtain ⟨hVm, -, -, -⟩ := (T.opt n).admissible
  exact measurable_rescale' ((measurable_rescale' (hVm.indicator (S.Ω_meas n)) _ _).indicator
    (Sel.sel.measurable n l)) _ _

theorem piece_memLp (n : ℕ) (l : Fin (b + 1 - S.a)) :
    MemLp (piece Sel n l) (ENNReal.ofReal (1 + T.γ n)) := by
  obtain ⟨hVm, hV0, hVp, -⟩ := (T.opt n).admissible
  have hγ := T.γ_pos n
  have hΩ0 : ∀ x, 0 ≤ (S.Ω n).indicator (T.V n) x := Set.indicator_nonneg fun y _ => hV0 y
  have hY := Cells.memLp_rescale hγ (ka_pos (S := S) n) 0 (hVm.indicator (S.Ω_meas n)) hΩ0
    (hVp.indicator (S.Ω_meas n).nullMeasurableSet)
  have hY0 : ∀ x, 0 ≤ stageExterior T S n x := rescale_nonneg' hΩ0 _ _
  exact Cells.memLp_rescale hγ (Sel.sel.P_pos n l) _
    ((measurable_rescale' (hVm.indicator (S.Ω_meas n)) _ _).indicator (Sel.sel.measurable n l))
    (Set.indicator_nonneg fun y _ => hY0 y)
    (hY.indicator (Sel.sel.measurable n l).nullMeasurableSet)

theorem integrable_piece_rpow (n : ℕ) (l : Fin (b + 1 - S.a)) :
    Integrable fun X => piece Sel n l X ^ Exps.p (T.γ n) :=
  integrable_rpow_p_of_memLp (T.γ_pos n) (piece_nonneg Sel n l) (piece_memLp Sel n l)

theorem seedCell_eq_rescale (n : ℕ) (l : Fin (b + 1 - S.a)) :
    seedCell Sel n l = rescale (Sel.sel.P n l * T.k n S.a)⁻¹
      (-((Sel.sel.P n l * T.k n S.a) • Sel.X n l))
      ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l)) := by
  funext x
  rw [seedCell_eq, rescale, inv_inv, smul_sub, neg_add_eq_sub]

theorem seedInner_eq_rescale (n : ℕ) (l : Fin (b + 1 - S.a)) :
    seedInner Sel n l = rescale (Sel.sel.P n l * T.k n S.a)⁻¹
      (-((Sel.sel.P n l * T.k n S.a) • Sel.X n l))
      (((cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ∩ closedBall 0 (outR Sel n l)).indicator
        (piece Sel n l)) := by
  funext x
  rw [seedInner_eq, rescale, inv_inv, smul_sub, neg_add_eq_sub]

theorem rpow_mul_rpow_neg {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ r * y ^ (-r) = (x / y) ^ r := by
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, Real.div_rpow hx.le hy.le]

/-- The price of the cell in units `k_b` is at most `(k_a/k_b)^r` times the price of the
selected cell. -/
theorem price_seedCell_le (n : ℕ) (l : Fin (b + 1 - S.a)) (hkb : 0 < T.k n b) :
    price (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedCell Sel n l)) Set.univ ≤
      (T.k n S.a / T.k n b) ^ Exps.r (T.γ n) *
        price (T.γ n) (stageExterior T S n) (Sel.sel.E n l) := by
  have hγ := T.γ_pos n
  have hN := N_pos Sel n l
  have hka := ka_pos (S := S) n
  have hP := Sel.sel.P_pos n l
  have hc0 : ∀ x, 0 ≤ seedCell Sel n l x := (seedCell_basic Sel n l).2.1
  have hA0 : ∀ X, 0 ≤ (cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l) X :=
    fun X => Set.indicator_nonneg (fun Y _ => piece_nonneg Sel n l Y) X
  have hY0 : ∀ x, 0 ≤ stageExterior T S n x := fun x => rescale_nonneg'
    (Set.indicator_nonneg fun y _ => ((T.opt n).admissible.2.1 y)) _ _ x
  rw [Cells.price_rescale hkb _ hc0]
  simp only [price]
  have h1 : potInt (T.γ n) (seedCell Sel n l) Set.univ =
      (Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) *
        potInt (T.γ n) ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l))
          Set.univ := by
    rw [seedCell_eq_rescale, Cells.potInt_rescale (inv_pos.2 hN) _ hA0, Real.inv_rpow hN.le,
      Real.rpow_neg hN.le, inv_inv]
  have h2 : potInt (T.γ n) ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l))
      Set.univ ≤ potInt (T.γ n) (piece Sel n l) Set.univ :=
    Cells.potInt_mono hγ hA0 (fun X => by
      by_cases hX : X ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0
      · rw [Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem hX]; exact piece_nonneg Sel n l X)
      (integrable_piece_rpow Sel n l) _
  have h3 : potInt (T.γ n) (piece Sel n l) Set.univ =
      (Sel.sel.P n l) ^ (-Exps.r (T.γ n)) * potInt (T.γ n) (stageExterior T S n) (Sel.sel.E n l) := by
    rw [piece, Cells.potInt_rescale hP _ (Set.indicator_nonneg fun y _ => hY0 y),
      Cells.potInt_indicator' hγ _ (Sel.sel.measurable n l), Set.univ_inter]
  have hL := (ENNReal.toReal_nonneg : 0 ≤ (L 1 (T.γ n)).toReal)
  rw [h1]
  calc T.k n b ^ (-Exps.r (T.γ n)) * (L1 (T.γ n) * ((Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) *
        potInt (T.γ n) ((cellAnnulus (T.γ n) (Sel.sel.v n l) 0).indicator (piece Sel n l)) Set.univ))
      ≤ T.k n b ^ (-Exps.r (T.γ n)) * (L1 (T.γ n) * ((Sel.sel.P n l * T.k n S.a) ^ Exps.r (T.γ n) *
        ((Sel.sel.P n l) ^ (-Exps.r (T.γ n)) *
          potInt (T.γ n) (stageExterior T S n) (Sel.sel.E n l)))) := by
        rw [← h3]
        gcongr
    _ = (T.k n S.a / T.k n b) ^ Exps.r (T.γ n) *
        (L1 (T.γ n) * potInt (T.γ n) (stageExterior T S n) (Sel.sel.E n l)) := by
        rw [← rpow_mul_rpow_neg hka hkb, Real.mul_rpow hP.le hka.le, Real.rpow_neg hP.le]
        field_simp

/-- The `Lᵖ` integral of the inner rest in units `k_b`. -/
theorem potInt_seedInner_le (n : ℕ) (l : Fin (b + 1 - S.a)) (hkb : 0 < T.k n b) :
    potInt (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedInner Sel n l)) Set.univ ≤
      ((Sel.sel.P n l * T.k n S.a) / T.k n b) ^ Exps.r (T.γ n) *
        potInt (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ := by
  have hγ := T.γ_pos n
  have hN := N_pos Sel n l
  have hi0 : ∀ x, 0 ≤ seedInner Sel n l x := (seedInner_basic Sel n l).2.1
  set B := (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ∩ closedBall (0 : Plane) (outR Sel n l)
  have hBm : MeasurableSet B :=
    (measurableSet_cellAnnulus _ _ _).compl.inter measurableSet_closedBall
  have hB0 : ∀ X, 0 ≤ B.indicator (piece Sel n l) X :=
    fun X => Set.indicator_nonneg (fun Y _ => piece_nonneg Sel n l Y) X
  rw [Cells.potInt_rescale hkb _ hi0, seedInner_eq_rescale, Cells.potInt_rescale (inv_pos.2 hN) _ hB0,
    Real.inv_rpow hN.le, Real.rpow_neg hN.le, inv_inv, Cells.potInt_indicator' hγ _ hBm,
    Set.univ_inter, ← mul_assoc, mul_comm (T.k n b ^ _), rpow_mul_rpow_neg hN hkb]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine setIntegral_mono_set (integrable_piece_rpow Sel n l).integrableOn
    (Eventually.of_forall fun X => Real.rpow_nonneg (piece_nonneg Sel n l X) _)
    (Eventually.of_forall Set.inter_subset_left)

/-- The mass of the inner rest is the mass of the off-annulus piece inside the outer radius,
bounded by Hölder. -/
theorem lintegral_seedInner_le (n : ℕ) (l : Fin (b + 1 - S.a)) :
    ∫⁻ x, ENNReal.ofReal (seedInner Sel n l x) ≤
      ENNReal.ofReal (potInt (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ) ^
          (1 / Exps.p (T.γ n)) *
        volume (closedBall (0 : Plane) (outR Sel n l)) ^ (1 / Exps.Q (T.γ n)) := by
  have hγ := T.γ_pos n
  set A := (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ
  have hAm : MeasurableSet A := (measurableSet_cellAnnulus _ _ _).compl
  set B := closedBall (0 : Plane) (outR Sel n l)
  have hg0 : ∀ X, 0 ≤ (A ∩ B).indicator (piece Sel n l) X :=
    fun X => Set.indicator_nonneg (fun Y _ => piece_nonneg Sel n l Y) X
  have h1 := lintegral_scaled (N_pos Sel n l) (Sel.X n l) hg0 (fun _ => 1)
  simp only [mul_one] at h1
  simp_rw [seedInner_eq Sel n l]
  rw [h1]
  have hpt : ∀ X, ENNReal.ofReal ((A ∩ B).indicator (piece Sel n l) X) =
      ENNReal.ofReal (A.indicator (piece Sel n l) X) * B.indicator (fun _ => 1) X := by
    intro X
    by_cases hA : X ∈ A <;> by_cases hB : X ∈ B <;> simp [hA, hB, Set.indicator_apply]
  simp_rw [hpt]
  have hfm : AEMeasurable fun X => ENNReal.ofReal (A.indicator (piece Sel n l) X) :=
    ((piece_measurable Sel n l).indicator hAm).ennreal_ofReal.aemeasurable
  have hgm : AEMeasurable fun X => B.indicator (fun _ => (1 : ℝ≥0∞)) X :=
    (measurable_const.indicator measurableSet_closedBall).aemeasurable
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ) hfm hgm).trans
    (le_of_eq ?_)
  congr 2
  · rw [potInt, ofReal_integral_eq_lintegral_ofReal (integrable_piece_rpow Sel n l).integrableOn
      (Eventually.of_forall fun X => Real.rpow_nonneg (piece_nonneg Sel n l X) _),
      ← lintegral_indicator hAm]
    refine lintegral_congr fun X => ?_
    by_cases hX : X ∈ A
    · simp [hX, ENNReal.ofReal_rpow_of_nonneg (piece_nonneg Sel n l X) (Exps.p_pos hγ).le]
    · simp [hX, ENNReal.zero_rpow_of_pos (Exps.p_pos hγ)]
  · rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_congr fun X => ?_
    by_cases hX : X ∈ B
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (show X ∈ closedBall (0 : Plane) (outR Sel n l) from hX)]
      simp
    · rw [Set.indicator_of_notMem hX,
        Set.indicator_of_notMem (show X ∉ closedBall (0 : Plane) (outR Sel n l) from hX),
        ENNReal.zero_rpow_of_pos (Exps.Q_pos hγ)]

/-- `γ log(k_b R) = γ log(k_b/k_a) - γ log P + v - 1/2`. -/
theorem gamma_log_kbR (n : ℕ) (l : Fin (b + 1 - S.a)) (hkb : 0 < T.k n b) :
    T.γ n * Real.log (T.k n b * Sel.R n l) =
      T.γ n * Real.log (T.k n b / T.k n S.a) - T.γ n * Real.log (Sel.sel.P n l) +
        Sel.sel.v n l - 1 / 2 := by
  have hγ := (T.γ_pos n).ne'
  have hka := ka_pos (S := S) n
  have hP := Sel.sel.P_pos n l
  rw [GroupSeeds.R, refRadius, show T.k n b * (Real.exp (-(1 / (2 * T.γ n))) *
      Real.exp (Sel.sel.v n l / T.γ n) / (Sel.sel.P n l * T.k n S.a)) =
      (T.k n b / T.k n S.a) / Sel.sel.P n l *
        Real.exp (-(1 / (2 * T.γ n)) + Sel.sel.v n l / T.γ n) by
      rw [Real.exp_add]; field_simp,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div (by positivity) hP.ne']
  field_simp
  ring

/-- `γ log ρ_l = -1/2 + γ log(k_b/k_a) - γ log P`. -/
theorem gamma_log_seedRho (n : ℕ) (l : Fin (b + 1 - S.a)) (hkb : 0 < T.k n b) :
    T.γ n * Real.log (seedRho Sel n l) =
      -(1 / 2) + T.γ n * Real.log (T.k n b / T.k n S.a) - T.γ n * Real.log (Sel.sel.P n l) := by
  have hγ := (T.γ_pos n).ne'
  have hka := ka_pos (S := S) n
  have hP := Sel.sel.P_pos n l
  rw [seedRho, refRadius, show Real.exp (-(1 / (2 * T.γ n))) * T.k n b /
      (Sel.sel.P n l * T.k n S.a) = Real.exp (-(1 / (2 * T.γ n))) *
        ((T.k n b / T.k n S.a) / Sel.sel.P n l) by field_simp,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_div (by positivity) hP.ne']
  field_simp
  ring


theorem rpow_inv_p_le {q ε γ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (h : q ≤ ε ^ 2 * Real.exp (-1) * γ) : q ^ (1 / (1 + γ)) ≤ ε * γ := by
  have h1 := h.trans (rpow_p_ge hε hε1 hγ hγ1)
  calc q ^ (1 / (1 + γ)) ≤ ((ε * γ) ^ (1 + γ)) ^ (1 / (1 + γ)) :=
        Real.rpow_le_rpow hq h1 (by positivity)
    _ = ε * γ := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]

/-- The off-annulus `Lᵖ` integral from the vanishing price outside the annulus. -/
theorem potInt_off_le {γ δ cL : ℝ} (hγ : 0 < γ) (hcL : 0 < cL) (hL : cL / γ ≤ L1 γ)
    {V : Plane → ℝ} {A : Set Plane} (hA : MeasurableSet A) (hV0 : ∀ x, 0 ≤ V x)
    (hp : price γ V A < δ) : potInt γ V A ≤ δ * γ / cL := by
  have hL0 : 0 < L1 γ := lt_of_lt_of_le (by positivity) hL
  have hpos : 0 ≤ potInt γ V A := setIntegral_nonneg hA fun x _ => Real.rpow_nonneg (hV0 x) _
  have h1 : potInt γ V A < δ / L1 γ := by
    rw [lt_div_iff₀ hL0, mul_comm]; exact hp
  have hδ : 0 ≤ δ := le_of_lt (lt_of_le_of_lt (mul_nonneg hL0.le hpos) hp)
  refine h1.le.trans ?_
  rw [div_le_div_iff₀ hL0 hcL]
  rw [div_le_iff₀ hγ] at hL
  nlinarith

/-- The good indices: `γ ≤ 1`, `v_l ≤ 1/4`, and the units `k_b/k_a` and `P_l` under control. -/
theorem good_event (hab : S.a ≤ b) (hbj : b ≤ j) {Cw : ℝ}
    (hw : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 ∧ 0 < T.k n b ∧ ∀ l : Fin (b + 1 - S.a),
      Sel.sel.v n l ≤ 1 / 4 ∧ -max Cw 0 ≤ T.γ n * Real.log (T.k n b / T.k n S.a) ∧
        T.γ n * Real.log (T.k n b / T.k n S.a) ≤ 0 ∧
        |T.γ n * Real.log (Sel.sel.P n l)| ≤ CP (max Cw 0) := by
  have hb1 : 1 ≤ b := S.one_le_a.trans hab
  have hc : 0 < Real.exp (-(2 * max Cw 0)) / 2 := by positivity
  filter_upwards [T.γ_lim.eventually (gt_mem_nhds one_pos), hw,
    Filter.eventually_all.2 fun l => (Sel.sel.one_scale l).v_lim.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    Filter.eventually_all.2 fun l => isO1_iff.1 (Sel.sel.momentum l) _ hc] with n hγ1 hwn hv hm
  have hγ := T.γ_pos n
  have hka := ka_pos (S := S) n
  have hkb : 0 < T.k n b := k_pos' T n hb1 hbj
  refine ⟨hγ1.le, hkb, fun l => ?_⟩
  have ha1 := S.one_le_a
  have hl : S.a + (l : ℕ) ≤ b := by have := l.2; omega
  have hkbl : T.k n b ≤ T.k n (S.a + l) := k_anti' T n (by omega) hl
  have hkal : T.k n (S.a + l) ≤ T.k n S.a := k_anti' T n S.one_le_a (by omega)
  have hwb := (hwn b (Finset.mem_Icc.2 ⟨hab, le_rfl⟩)).1
  have hwin : T.k n S.a * Real.exp (-(max Cw 0 / T.γ n)) ≤ T.k n b := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hka.le) hwb
    have : Cw / T.γ n ≤ max Cw 0 / T.γ n := div_le_div_of_nonneg_right (le_max_left _ _) hγ.le
    linarith
  have hml := hm l
  simp only [Exps.r, groupUnits] at hml
  obtain ⟨h1, h2, h3⟩ := ratio_bounds hγ hka hkb (Sel.sel.P_pos n l) hwin hkbl hkal hml.le
  exact ⟨(hv l).le, h1, h2, h3⟩

end SeedCells

open SeedCells in
theorem seed_cells (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b : ℕ} (hab : S.a ≤ b)
    (hbj : b ≤ j) (Sel : GroupSeeds T S b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    (∀ n l, Measurable (seedCell Sel n l) ∧ (∀ x, 0 ≤ seedCell Sel n l x) ∧
      MemLp (seedCell Sel n l) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (seedCell Sel n l)) ∧
    (∀ n l, Measurable (seedInner Sel n l) ∧ (∀ x, 0 ≤ seedInner Sel n l x) ∧
      MemLp (seedInner Sel n l) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (seedInner Sel n l)) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      ENNReal.ofReal (c * T.γ n) ≤ ∫⁻ x, ENNReal.ofReal (seedCell Sel n l x) ∧
      ∫⁻ x, ENNReal.ofReal (seedCell Sel n l x) ≤ ENNReal.ofReal (C * T.γ n)) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      price (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedCell Sel n l)) Set.univ ≤ C) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, seedCell Sel n l x ≠ 0 →
      T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖) ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (seedCell Sel n l x *
      seedCell Sel n l y * Real.log (T.k n b * ‖x - y‖ / seedRho Sel n l) ^ 2) ≤ ENNReal.ofReal ε) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, T.γ n * |Real.log (seedRho Sel n l)| ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      lpNorm (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedInner Sel n l)) ≤ ε * T.γ n) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∫⁻ x, ENNReal.ofReal (seedInner Sel n l x *
      (1 + T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖)) ^ 2) ≤ ENNReal.ofReal (ε * T.γ n)) := by
  obtain ⟨Cw, hw⟩ := hwin
  have hgood := good_event Sel hab hbj hw
  set Cw' := max Cw 0
  have hCw' : 0 ≤ Cw' := le_max_right _ _
  have hCP := CP_nonneg Cw'
  obtain ⟨cL, hcL, hL1⟩ := L1_lower
  -- support bound for points within the outer radius
  have hsuppR : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, ‖x - Sel.X n l‖ ≤ Sel.R n l →
      T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖) ≤ Real.log 3 + CP Cw' := by
    filter_upwards [hgood] with n ⟨hγ1, hkb, hl⟩ l x hx
    obtain ⟨hv, h1, h2, h3⟩ := hl l
    have hγ := T.γ_pos n
    have hR : 0 < Sel.R n l := by
      unfold GroupSeeds.R refRadius
      have := Sel.sel.P_pos n l; have := ka_pos (S := S) n; positivity
    have hmono : Real.log (2 + T.k n b * ‖x - Sel.X n l‖) ≤ Real.log (2 + T.k n b * Sel.R n l) :=
      Real.log_le_log (by positivity) (by gcongr)
    refine (mul_le_mul_of_nonneg_left hmono hγ.le).trans ?_
    refine (gamma_log_two_add_le hγ hγ1 (by positivity)).trans ?_
    rw [gamma_log_kbR Sel n l hkb]
    have := (abs_le.1 h3).1
    refine add_le_add le_rfl (max_le hCP ?_)
    linarith
  refine ⟨fun n l => seedCell_basic Sel n l, fun n l => seedInner_basic Sel n l, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- mass
    refine ⟨2 * Real.pi, 6 * Real.pi, by positivity, ?_⟩
    filter_upwards [Filter.eventually_all.2 fun l =>
      isO1_iff.1 (Sel.sel.one_scale l).mass_ann (1 / 2) (by norm_num)] with n hn l
    have hγ := T.γ_pos n
    have hm0 : |mass (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0) /
        (4 * Real.pi * T.γ n) - 1| < 1 / 2 := hn l
    have hm := abs_lt.1 hm0
    have hmass : ∫⁻ x, ENNReal.ofReal (seedCell Sel n l x) =
        ENNReal.ofReal (mass (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)) := by
      rw [lintegral_seedCell]
      simp only [mass]
      have hint : IntegrableOn (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0) :=
        (Sel.sel.one_scale l).int_ann n
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun X => piece_nonneg Sel n l X)]
    rw [hmass]
    set m := mass (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)
    have hd : 0 < 4 * Real.pi * T.γ n := by positivity
    have hm1 : 1 / 2 < m / (4 * Real.pi * T.γ n) := by linarith [hm.1]
    have hm2 : m / (4 * Real.pi * T.γ n) < 3 / 2 := by linarith [hm.2]
    rw [lt_div_iff₀ hd] at hm1
    rw [div_lt_iff₀ hd] at hm2
    exact ⟨ENNReal.ofReal_le_ofReal (by nlinarith), ENNReal.ofReal_le_ofReal (by nlinarith)⟩
  · -- price
    refine ⟨Real.exp (2 * Cw') * 2, ?_⟩
    filter_upwards [hgood, Filter.eventually_all.2 fun l =>
      isO1_iff.1 (Sel.sel.price_cell l) 1 one_pos] with n ⟨hγ1, hkb, hl⟩ hp l
    obtain ⟨hv, h1, h2, h3⟩ := hl l
    have hγ := T.γ_pos n
    have hka := ka_pos (S := S) n
    refine (price_seedCell_le Sel n l hkb).trans ?_
    have hr : (T.k n S.a / T.k n b) ^ Exps.r (T.γ n) ≤ Real.exp (2 * Cw') := by
      rw [Real.rpow_def_of_pos (by positivity), Exps.r, Real.log_div hka.ne' hkb.ne']
      apply Real.exp_le_exp.2
      rw [Real.log_div hkb.ne' hka.ne'] at h1
      nlinarith
    have hpr : price (T.γ n) (stageExterior T S n) (Sel.sel.E n l) ≤ 2 := by
      have := (abs_lt.1 (hp l)).2
      have ha1' := S.one_le_a
      have hl' : S.a + (l : ℕ) ≤ b := by have := l.2; omega
      have ha1 : groupUnits T S.a n l ^ Exps.r (T.γ n) ≤ 1 := by
        refine Real.rpow_le_one (div_nonneg (k_pos' T n (by omega) (by omega)).le hka.le) ?_
          (by unfold Exps.r; positivity)
        rw [groupUnits, div_le_one hka]; exact k_anti' T n S.one_le_a (by omega)
      linarith
    have hp0 : 0 ≤ price (T.γ n) (stageExterior T S n) (Sel.sel.E n l) :=
      mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg (Sel.sel.measurable n l) fun x _ =>
        Real.rpow_nonneg (rescale_nonneg' (Set.indicator_nonneg fun y _ =>
          ((T.opt n).admissible.2.1 y)) _ _ x) _)
    calc _ ≤ Real.exp (2 * Cw') * price (T.γ n) (stageExterior T S n) (Sel.sel.E n l) :=
          mul_le_mul_of_nonneg_right hr hp0
      _ ≤ Real.exp (2 * Cw') * 2 := mul_le_mul_of_nonneg_left hpr (Real.exp_pos _).le
  · -- support
    refine ⟨Real.log 3 + CP Cw', ?_⟩
    filter_upwards [hsuppR] with n h l x hx using h l x (seedCell_support Sel n l x hx)
  · -- pair moment
    intro ε hε
    filter_upwards [hgood, Filter.eventually_all.2 fun l =>
      (Sel.sel.one_scale l).log_pair ε hε] with n ⟨_, hkb, _⟩ hn l
    rw [pair_seedCell Sel n l hkb]
    exact hn l
  · -- reference radius
    refine ⟨1 / 2 + Cw' + CP Cw', ?_⟩
    filter_upwards [hgood] with n ⟨hγ1, hkb, hl⟩ l
    obtain ⟨hv, h1, h2, h3⟩ := hl l
    have hγ := T.γ_pos n
    rw [show T.γ n * |Real.log (seedRho Sel n l)| = |T.γ n * Real.log (seedRho Sel n l)| by
      rw [abs_mul, abs_of_pos hγ], gamma_log_seedRho Sel n l hkb]
    have := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith
  · -- the `Lᵖ` norm of the inner rest
    intro ε hε
    set ε' := min ε 1
    have hε' : 0 < ε' := lt_min hε one_pos
    set K₁ := Real.exp (2 * CP Cw' + 2 * Cw')
    set δ := cL * ε' ^ 2 * Real.exp (-1) / K₁
    have hδ : 0 < δ := by positivity
    filter_upwards [hgood, Filter.eventually_all.2 fun l =>
      isO1_iff.1 (Sel.sel.one_scale l).price_out δ hδ] with n ⟨hγ1, hkb, hl⟩ hpo l
    obtain ⟨hv, h1, h2, h3⟩ := hl l
    have hγ := T.γ_pos n
    have hka := ka_pos (S := S) n
    have hP := Sel.sel.P_pos n l
    have hpo' : price (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ < δ :=
      (abs_lt.1 (hpo l)).2
    have hoff := potInt_off_le hγ hcL (hL1 _ hγ hγ1) (measurableSet_cellAnnulus _ _ _).compl
      (piece_nonneg Sel n l) hpo'
    have hratio : ((Sel.sel.P n l * T.k n S.a) / T.k n b) ^ Exps.r (T.γ n) ≤ K₁ := by
      rw [Real.rpow_def_of_pos (by positivity), Exps.r, Real.log_div (by positivity) hkb.ne',
        Real.log_mul hP.ne' hka.ne']
      apply Real.exp_le_exp.2
      rw [Real.log_div hkb.ne' hka.ne'] at h1
      have := (abs_le.1 h3).2
      nlinarith
    have hpot := potInt_seedInner_le Sel n l hkb
    have hpos : 0 ≤ potInt (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedInner Sel n l)) Set.univ :=
      setIntegral_nonneg MeasurableSet.univ fun x _ =>
        Real.rpow_nonneg (rescale_nonneg' (seedInner_basic Sel n l).2.1 _ _ x) _
    have hoff0 : 0 ≤ potInt (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ :=
      setIntegral_nonneg (measurableSet_cellAnnulus _ _ _).compl fun x _ =>
        Real.rpow_nonneg (piece_nonneg Sel n l x) _
    have hbound : potInt (T.γ n) (rescale (T.k n b) (Sel.X n l) (seedInner Sel n l)) Set.univ ≤
        ε' ^ 2 * Real.exp (-1) * T.γ n := by
      refine hpot.trans ((mul_le_mul hratio hoff hoff0 (Real.exp_pos _).le).trans (le_of_eq ?_))
      have hK₁ : K₁ ≠ 0 := (Real.exp_pos _).ne'
      simp only [δ]; field_simp [hK₁]
    have := rpow_inv_p_le hpos hε' (min_le_right _ _) hγ hγ1 hbound
    simp only [lpNorm, Exps.p]
    exact this.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hγ.le)
  · -- the logarithmic moment of the inner rest
    intro ε hε
    set Mv := volume (closedBall (0 : Plane) 1)
    have hMv : Mv ≠ ⊤ := measure_closedBall_lt_top.ne
    set Mr := max 1 Mv.toReal
    have hMr : 1 ≤ Mr := le_max_left _ _
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    set K₂ := (1 + Real.log 3 + CP Cw') ^ 2
    have hK₂ : 0 < K₂ := by positivity
    set ε'' := min 1 (ε / (K₂ * Mr))
    have hε'' : 0 < ε'' := lt_min one_pos (by positivity)
    set δ := cL * ε'' ^ 2 * Real.exp (-1)
    have hδ : 0 < δ := by positivity
    filter_upwards [hgood, hsuppR, Filter.eventually_all.2 fun l =>
      isO1_iff.1 (Sel.sel.one_scale l).price_out δ hδ] with n ⟨hγ1, hkb, hl⟩ hs hpo l
    obtain ⟨hv, -, -, -⟩ := hl l
    have hγ := T.γ_pos n
    have hpo' : price (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ < δ :=
      (abs_lt.1 (hpo l)).2
    have hoff := potInt_off_le hγ hcL (hL1 _ hγ hγ1) (measurableSet_cellAnnulus _ _ _).compl
      (piece_nonneg Sel n l) hpo'
    have hoff0 : 0 ≤ potInt (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ :=
      setIntegral_nonneg (measurableSet_cellAnnulus _ _ _).compl fun x _ =>
        Real.rpow_nonneg (piece_nonneg Sel n l x) _
    have hoff' : potInt (T.γ n) (piece Sel n l) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ ≤
        ε'' ^ 2 * Real.exp (-1) * T.γ n := by
      refine hoff.trans (le_of_eq ?_); simp only [δ]; field_simp
    have hq : ENNReal.ofReal (potInt (T.γ n) (piece Sel n l)
        (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ) ^ (1 / Exps.p (T.γ n)) ≤
        ENNReal.ofReal (ε'' * T.γ n) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hoff0 (by have := Exps.p_pos hγ; positivity)]
      exact ENNReal.ofReal_le_ofReal (rpow_inv_p_le hoff0 hε'' (min_le_left _ _) hγ hγ1 hoff')
    have houtR : outR Sel n l ≤ 1 := by
      unfold outR refRadius
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.2
      have : Sel.sel.v n l / T.γ n ≤ 1 / (2 * T.γ n) := by
        rw [div_le_div_iff₀ hγ (by positivity)]; nlinarith
      linarith
    have hvol : volume (closedBall (0 : Plane) (outR Sel n l)) ^ (1 / Exps.Q (T.γ n)) ≤
        ENNReal.ofReal Mr := by
      have h1 : volume (closedBall (0 : Plane) (outR Sel n l)) ≤ ENNReal.ofReal Mr :=
        (measure_mono (closedBall_subset_closedBall houtR)).trans
          ((ENNReal.ofReal_toReal hMv).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      have hQ : 0 ≤ 1 / Exps.Q (T.γ n) := by have := Exps.Q_pos hγ; positivity
      refine (ENNReal.rpow_le_rpow h1 hQ).trans ?_
      have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Mr := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hMr
      have h3 : 1 / Exps.Q (T.γ n) ≤ 1 := by
        rw [div_le_one (Exps.Q_pos hγ)]; exact (Exps.one_lt_Q hγ).le
      calc ENNReal.ofReal Mr ^ (1 / Exps.Q (T.γ n)) ≤ ENNReal.ofReal Mr ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le h2 h3
        _ = ENNReal.ofReal Mr := ENNReal.rpow_one _
    have hpt : ∀ x, ENNReal.ofReal (seedInner Sel n l x *
        (1 + T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖)) ^ 2) ≤
        ENNReal.ofReal K₂ * ENNReal.ofReal (seedInner Sel n l x) := by
      intro x
      by_cases h0 : seedInner Sel n l x = 0
      · simp [h0]
      have hsx := hs l x (seedInner_support Sel n l x h0)
      have hlog0 : 0 ≤ T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖) :=
        mul_nonneg hγ.le (Real.log_nonneg (by have := norm_nonneg (x - Sel.X n l); nlinarith))
      have hw : (1 + T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖)) ^ 2 ≤ K₂ :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [← ENNReal.ofReal_mul hK₂.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (seedInner_basic Sel n l).2.1 x
      nlinarith
    calc ∫⁻ x, ENNReal.ofReal (seedInner Sel n l x *
          (1 + T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n l‖)) ^ 2)
        ≤ ∫⁻ x, ENNReal.ofReal K₂ * ENNReal.ofReal (seedInner Sel n l x) := lintegral_mono hpt
      _ = ENNReal.ofReal K₂ * ∫⁻ x, ENNReal.ofReal (seedInner Sel n l x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K₂ * (ENNReal.ofReal (ε'' * T.γ n) * ENNReal.ofReal Mr) := by
          gcongr
          exact (lintegral_seedInner_le Sel n l).trans (mul_le_mul' hq hvol)
      _ = ENNReal.ofReal (K₂ * (ε'' * T.γ n * Mr)) := by
          rw [ENNReal.ofReal_mul hK₂.le, ENNReal.ofReal_mul (p := ε'' * T.γ n) (by positivity)]
      _ ≤ ENNReal.ofReal (ε * T.γ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ε'' ≤ ε / (K₂ * Mr) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at h1
          have hMr0 : 0 < Mr := by linarith
          calc K₂ * (ε'' * T.γ n * Mr) = ε'' * (K₂ * Mr) * T.γ n := by ring
            _ ≤ ε * T.γ n := mul_le_mul_of_nonneg_right h1 hγ.le

end LTFixedRank
