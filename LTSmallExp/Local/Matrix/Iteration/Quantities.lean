import LTSmallExp.Local.Matrix.Iteration.Defs
import LTSmallExp.Trace.Gap
import LTSmallExp.Selection.Packing

/-!
# The quantities of the iteration: monotonicity and a crude bound (paper, lines 708–711)

Plan: `docs/blueprint/local-iteration.md` §1.

* `staticNeg_mono`: `D` is monotone in the collection (the zero sums on `I ⊆ I'` form a subspace of
  those on `I'`);
* `excessInt_mono`: `P` is monotone in the collection (`Trace.traceGap_comp_le`), and
  `excessInt_nonneg`;
* `iterQ_mono`, `iterQ_nonneg`;
* `iterQ_le`: `Q_R ≤ e^{10T}` for `R ≤ e^T`: by packing `|J(4R)| ≤ C e^{2T}`, `D ≤ |J(4R)|`,
  `H(z) ≤ Σ_{ij} |M^c(z)_ij| ≤ 60T |J(4R)|²` for `z ≥ -25T`, and `H(z) = 0` for `z ≥ 60T` (the
  form of `M^c(z)` is then negative: diagonal `-60T`, off-diagonal entries `≤ 2e^{-60T}/c_sep`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)
open LTFixedRank (besselK0)

variable {m : ℕ}

/-- The sites are distinct. -/
theorem Hyp.sites_injective {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    {Z : Plane → ℝ} {x : Fin m → Plane} (H : Hyp g ν b csep n Cs lam ε Z m x) (hcsep : 0 < csep) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have := H.cores.sep i j hne
  rw [hij, dist_self] at this
  linarith

theorem staticNeg_mono (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) {I I' : Finset (Fin m)}
    (h : I ⊆ I') : staticNeg g b Z x I ≤ staticNeg g b Z x I' := by
  have heq : staticForm g b Z x I = (staticForm g b Z x I').compl₁₂
      (Submodule.inclusion (zeroSumOn_mono h)) (Submodule.inclusion (zeroSumOn_mono h)) := by
    ext u v; rfl
  have hle : LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x I) ≤
      LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x I') := by
    rw [heq]
    exact LTFixedRank.formIndex_comp_le _ (Submodule.inclusion_injective _)
  have hfin : LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x I') ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) LTFixedRank.formIndex_le_finrank
  unfold staticNeg
  exact_mod_cast ENat.toNat_le_toNat hle hfin

/-- `e^{ρz} H(z)` is integrable on every half-line `(a, ∞)`: `H` is continuous and vanishes for
large `z`. -/
theorem integrableOn_exp_mul_traceGap {κ : Type*} [Fintype κ] [DecidableEq κ] {x : κ → Plane}
    (hx : Function.Injective x) (s : κ → ℝ) {U : ℝ} (hU : 0 < U) (ρ a : ℝ) :
    IntegrableOn (fun z => Real.exp (ρ * z) * Trace.traceGap U s x z) (Set.Ioi a) := by
  obtain ⟨Z₁, hZ₁⟩ := Trace.eventually_traceGap_eq_zero hx s hU
  have hcont : Continuous fun z => Real.exp (ρ * z) * Trace.traceGap U s x z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Trace.continuous_traceGap U s x)
  have h1 : IntegrableOn (fun z => Real.exp (ρ * z) * Trace.traceGap U s x z)
      (Set.Icc a (max a Z₁)) := hcont.integrableOn_Icc
  have h2 : IntegrableOn (fun z => Real.exp (ρ * z) * Trace.traceGap U s x z)
      (Set.Ioi (max a Z₁)) := by
    refine integrableOn_zero.congr_fun (fun z hz => ?_) measurableSet_Ioi
    rw [(hZ₁ z ((le_max_right a Z₁).trans (le_of_lt hz))).1, mul_zero]
  refine (h1.union h2).mono_set fun z hz => ?_
  by_cases h : z ≤ max a Z₁
  · exact Or.inl ⟨le_of_lt hz, h⟩
  · exact Or.inr (lt_of_not_ge h)

theorem excess_nonneg (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m))
    (z : ℝ) : 0 ≤ excess g b Z x I z :=
  Trace.traceGap_nonneg _ _ _ _

theorem excessInt_nonneg (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    0 ≤ excessInt g b Z x I :=
  setIntegral_nonneg measurableSet_Ioi fun z _ =>
    mul_nonneg (Real.exp_pos _).le (excess_nonneg g b Z x I z)

theorem excess_mono (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) {I I' : Finset (Fin m)}
    (h : I ⊆ I') (z : ℝ) : excess g b Z x I z ≤ excess g b Z x I' z := by
  have hf : Function.Injective (fun i : I => (⟨i.1, h i.2⟩ : I')) :=
    fun i j hij => Subtype.ext (congrArg Subtype.val hij :)
  exact Trace.traceGap_comp_le hf _ (fun i : I' => raisedMark g b Z x i) (fun i : I' => x i) z

theorem integrableOn_excess {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) (I : Finset (Fin m)) (ρ a : ℝ) :
    IntegrableOn (fun z => Real.exp (ρ * z) * excess g b Z x I z) (Set.Ioi a) :=
  integrableOn_exp_mul_traceGap (fun i j hij => Subtype.ext (hx hij)) _
    (by have := Scales.T_pos hg; positivity) ρ a

theorem excessInt_mono {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) {I I' : Finset (Fin m)} (h : I ⊆ I') :
    excessInt g b Z x I ≤ excessInt g b Z x I' :=
  setIntegral_mono (integrableOn_excess hg b Z hx I _ _) (integrableOn_excess hg b Z hx I' _ _)
    fun z => mul_le_mul_of_nonneg_left (excess_mono g b Z x h z) (Real.exp_pos _).le

theorem iterQ_nonneg {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (c : Plane)
    (R : ℝ) : 0 ≤ iterQ g b Z x c R :=
  add_nonneg (staticNeg_nonneg _ _ _ _ _)
    (mul_nonneg (div_nonneg hg.le (Scales.T_pos hg).le) (excessInt_nonneg _ _ _ _ _))

theorem sitesNear_mono (x : Fin m → Plane) (c : Plane) {u u' : ℝ} (h : u ≤ u') :
    sitesNear x c u ⊆ sitesNear x c u' := fun i hi => by
  simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans h

theorem iterQ_mono {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) (c : Plane) {R R' : ℝ} (h : R ≤ R') :
    iterQ g b Z x c R ≤ iterQ g b Z x c R' := by
  have hJ := sitesNear_mono x c (by linarith : 4 * R ≤ 4 * R')
  exact add_le_add (staticNeg_mono g b Z x hJ) (mul_le_mul_of_nonneg_left
    (excessInt_mono hg b Z hx hJ) (div_nonneg hg.le (Scales.T_pos hg).le))

/-- `(g/T) P(4R) ≤ Q_R`. -/
theorem excessInt_le_iterQ {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (c : Plane) (R : ℝ) :
    excessInt g b Z x (sitesNear x c (4 * R)) ≤ Scales.T g / g * iterQ g b Z x c R := by
  have hT := Scales.T_pos hg
  rw [iterQ, mul_add, ← mul_assoc, div_mul_div_cancel₀ hg.ne', div_self hT.ne', one_mul]
  have := staticNeg_nonneg g b Z x (sitesNear x c (4 * R))
  have : 0 ≤ Scales.T g / g * staticNeg g b Z x (sitesNear x c (4 * R)) := by positivity
  linarith

/-- `D(4R) ≤ Q_R`. -/
theorem staticNeg_le_iterQ {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (c : Plane) (R : ℝ) : staticNeg g b Z x (sitesNear x c (4 * R)) ≤ iterQ g b Z x c R := by
  have : 0 ≤ g / Scales.T g * excessInt g b Z x (sitesNear x c (4 * R)) :=
    mul_nonneg (div_nonneg hg.le (Scales.T_pos hg).le) (excessInt_nonneg _ _ _ _ _)
  rw [iterQ]
  linarith

/-! ### The crude bound -/

section Crude

variable {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- The marks are `≤ 0` (`p_i ≤ 1`). -/
theorem Hyp.markAt_nonpos (H : Hyp g ν b csep n Cs lam ε Z m x) (i : Fin m) :
    markAt g b Z x i ≤ 0 :=
  Real.log_nonpos (H.cores.pole_pos i).le (H.cores.pole_le_one i)

theorem Hyp.raisedMark_nonpos (H : Hyp g ν b csep n Cs lam ε Z m x) (hg : 0 < g) (i : Fin m) :
    raisedMark g b Z x i ≤ 0 :=
  max_le (H.markAt_nonpos i) (by have := Scales.T_pos hg; linarith)

/-- Packing: `|J(u)| ≤ (2u/c_sep + 1)²`. -/
theorem Hyp.card_sitesNear_le (H : Hyp g ν b csep n Cs lam ε Z m x) (hcsep : 0 < csep)
    (c : Plane) (u : ℝ) : ((sitesNear x c u).card : ℝ) ≤ (2 * u / csep + 1) ^ 2 :=
  Selection.card_le_of_separated _ x c hcsep (fun _ hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ hij => H.cores.sep i j hij)

/-- `|J(4R)| ≤ (8/c_sep + 1)² e^{2T}` for `R ≤ e^T`. -/
theorem Hyp.card_sitesNear_le_exp (H : Hyp g ν b csep n Cs lam ε Z m x) (hcsep : 0 < csep)
    (hg : 0 < g) (c : Plane) {R : ℝ} (hR : R ≤ Real.exp (Scales.T g)) :
    ((sitesNear x c (4 * R)).card : ℝ) ≤ (8 / csep + 1) ^ 2 * Real.exp (2 * Scales.T g) := by
  have h1 : (sitesNear x c (4 * R)).card ≤ (sitesNear x c (4 * Real.exp (Scales.T g))).card :=
    Finset.card_le_card (sitesNear_mono x c (by linarith))
  have h2 := H.card_sitesNear_le hcsep c (4 * Real.exp (Scales.T g))
  have hT1 : 1 ≤ Real.exp (Scales.T g) := Real.one_le_exp (Scales.T_pos hg).le
  have h3 : 2 * (4 * Real.exp (Scales.T g)) / csep + 1 ≤
      (8 / csep + 1) * Real.exp (Scales.T g) := by
    have : 2 * (4 * Real.exp (Scales.T g)) / csep = 8 / csep * Real.exp (Scales.T g) := by ring
    rw [this, add_mul, one_mul]
    linarith
  calc ((sitesNear x c (4 * R)).card : ℝ)
      ≤ (sitesNear x c (4 * Real.exp (Scales.T g))).card := by exact_mod_cast h1
    _ ≤ (2 * (4 * Real.exp (Scales.T g)) / csep + 1) ^ 2 := h2
    _ ≤ ((8 / csep + 1) * Real.exp (Scales.T g)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = (8 / csep + 1) ^ 2 * Real.exp (2 * Scales.T g) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, two_mul]

/-- The zero sums on `I` have dimension `≤ |I|`. -/
theorem finrank_zeroSumOn_le (I : Finset (Fin m)) :
    Module.finrank ℝ (zeroSumOn I) ≤ I.card := by
  let f : zeroSumOn I →ₗ[ℝ] (I → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : I → Fin m) ∘ₗ (zeroSumOn I).subtype
  have hf : Function.Injective f := by
    intro v w hvw
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · simpa [f, LinearMap.funLeft_apply] using congrFun hvw ⟨i, hi⟩
    · rw [v.2.1 i hi, w.2.1 i hi]
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hf

theorem staticNeg_le_card (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    staticNeg g b Z x I ≤ I.card := by
  unfold staticNeg
  exact_mod_cast ENat.toNat_le_of_le_natCast (LTFixedRank.formIndex_le_finrank.trans
    (by exact_mod_cast finrank_zeroSumOn_le I))

/-- `tr X₊ ≤ Σ_{ij} |X_ij|`. -/
theorem posTrace_le_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ ℝ}
    (hX : X.IsHermitian) : Trace.posTrace X ≤ ∑ i, ∑ j, |X i j| := by
  have h := Trace.posTrace_sub_le hX Matrix.isHermitian_zero
  have h0 : Trace.posTrace (0 : Matrix κ κ ℝ) = 0 :=
    Trace.posTrace_eq_zero_of_quadForm_nonpos Matrix.isHermitian_zero (fun v => by simp)
  simpa [h0] using h

/-- `H_I(z) ≤ 60T |I|²` for `z ≥ -25T`, once `25T + |log c_sep| + 2 ≤ 60T`: the entries of
`M^c(z)` are bounded by `60T`. -/
theorem Hyp.excess_le (H : Hyp g ν b csep n Cs lam ε Z m x) (hg : 0 < g) (hcsep : 0 < csep)
    (hT : 25 * Scales.T g + |Real.log csep| + 2 ≤ 60 * Scales.T g) (I : Finset (Fin m))
    {z : ℝ} (hz : -(25 * Scales.T g) ≤ z) :
    excess g b Z x I z ≤ (I.card : ℝ) ^ 2 * (60 * Scales.T g) := by
  have hTpos := Scales.T_pos hg
  rw [excess_eq]
  set s : I → ℝ := fun i => raisedMark g b Z x i with hs
  set y : I → Plane := fun i => x i with hy
  unfold Trace.traceGap
  have hsum : 0 ≤ ∑ i, max (Trace.clipDiag (30 * Scales.T g) s z i) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have hentry : ∀ i j, |Trace.clipMatrix (30 * Scales.T g) s y z i j| ≤ 60 * Scales.T g := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Trace.clipMatrix, Trace.yukawaMatrix_apply_self, Trace.clipDiag, abs_le]
      have := H.raisedMark_nonpos hg i
      constructor
      · linarith [le_max_right (s i - z) (-(2 * (30 * Scales.T g)))]
      · exact max_le (by simp only [hs]; linarith) (by linarith)
    · rw [Trace.clipMatrix, Trace.yukawaMatrix_apply_of_ne _ _ _ hij,
        abs_of_nonneg (LTFixedRank.besselK0_nonneg _)]
      have hD : csep ≤ ‖y i - y j‖ := by
        rw [← dist_eq_norm]
        exact H.cores.sep _ _ fun h => hij (Subtype.ext h)
      have hDpos : 0 < ‖y i - y j‖ := hcsep.trans_le hD
      have ht : 0 < Real.exp z * ‖y i - y j‖ := by positivity
      have h1 := LTFixedRank.abs_besselK0_sub_logPlus_le ht
      have h2 : Real.log (Real.exp z * ‖y i - y j‖)⁻¹ ≤ 25 * Scales.T g + |Real.log csep| := by
        rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp]
        have := Real.log_le_log hcsep hD
        have := neg_abs_le (Real.log csep)
        linarith
      have h3 : max 0 (Real.log (Real.exp z * ‖y i - y j‖)⁻¹) ≤
          25 * Scales.T g + |Real.log csep| :=
        max_le (by positivity) h2
      have := (abs_le.1 h1).2
      linarith
  calc Trace.posTrace (Trace.clipMatrix (30 * Scales.T g) s y z) -
        ∑ i, max (Trace.clipDiag (30 * Scales.T g) s z i) 0
      ≤ Trace.posTrace (Trace.clipMatrix (30 * Scales.T g) s y z) := by linarith
    _ ≤ ∑ i, ∑ j, |Trace.clipMatrix (30 * Scales.T g) s y z i j| :=
      posTrace_le_sum_abs (Trace.clipMatrix_isHermitian _ _ _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, 60 * Scales.T g :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (I.card : ℝ) ^ 2 * (60 * Scales.T g) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- `H_I(z) = 0` for `z ≥ 60T` if the off-diagonal entries of `M(e^z)` are `≤ 60T/(|I| + 1)`. -/
theorem Hyp.excess_eq_zero (H : Hyp g ν b csep n Cs lam ε Z m x) (hg : 0 < g)
    (I : Finset (Fin m)) {z : ℝ} (hz : 60 * Scales.T g ≤ z)
    (hK : ∀ i j : I, i ≠ j →
      besselK0 (Real.exp z * ‖x i - x j‖) ≤ 60 * Scales.T g / (I.card + 1)) :
    excess g b Z x I z = 0 := by
  have hTpos := Scales.T_pos hg
  rw [excess_eq]
  set s : I → ℝ := fun i => raisedMark g b Z x i with hs
  have hdiag : ∀ i, Trace.clipDiag (30 * Scales.T g) s z i = -(2 * (30 * Scales.T g)) :=
    fun i => by
      have := H.raisedMark_nonpos hg i
      exact max_eq_right (by simp only [hs]; linarith)
  unfold Trace.traceGap
  have h1 : Trace.posTrace (Trace.clipMatrix (30 * Scales.T g) s (fun i : I => x i) z) = 0 := by
    refine Trace.posTrace_eq_zero_of_quadForm_nonpos (Trace.clipMatrix_isHermitian _ _ _ _)
      fun v => Trace.quadForm_yukawa_nonpos (by positivity) (fun i => (hdiag i).le)
        (fun i j hij => ?_) v
    rw [Fintype.card_coe]
    calc besselK0 (Real.exp z * ‖x i - x j‖) ≤ 60 * Scales.T g / (I.card + 1) := hK i j hij
      _ = 2 * (30 * Scales.T g) / (I.card + 1) := by ring
  rw [h1, Finset.sum_eq_zero fun i _ => by rw [hdiag i]; exact max_eq_right (by linarith)]
  simp

/-- `P(I) ≤ 85T M` if `e^{rz} H_I(z) ≤ M` on `(-25T, 60T]` and `H_I = 0` above `60T`. -/
theorem excessInt_le_of_bound (b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m))
    {M : ℝ} (hT : 0 ≤ Scales.T g)
    (hM : ∀ z, -(25 * Scales.T g) < z → z ≤ 60 * Scales.T g →
      Real.exp (r g * z) * excess g b Z x I z ≤ M)
    (h0 : ∀ z, 60 * Scales.T g < z → excess g b Z x I z = 0) :
    excessInt g b Z x I ≤ M * (85 * Scales.T g) := by
  unfold excessInt
  have hsplit : ∫ z in Set.Ioi (-(25 * Scales.T g)), Real.exp (r g * z) * excess g b Z x I z =
      ∫ z in Set.Ioc (-(25 * Scales.T g)) (60 * Scales.T g),
        Real.exp (r g * z) * excess g b Z x I z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun z hz => by
        have h60 : 60 * Scales.T g < z := by
          rcases hz with ⟨hz1, hz2⟩
          by_contra h
          exact hz2 ⟨hz1, not_lt.1 h⟩
        rw [h0 z h60, mul_zero]
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Ioc (-(25 * Scales.T g)) (60 * Scales.T g))
    (f := fun z => Real.exp (r g * z) * excess g b Z x I z) measure_Ioc_lt_top
    (fun z hz => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (excess_nonneg _ _ _ _ _ _))]
      exact hM z hz.1 hz.2)
  rw [Real.volume_real_Ioc_of_le (by linarith)] at hnorm
  rw [hsplit]
  calc ∫ z in Set.Ioc (-(25 * Scales.T g)) (60 * Scales.T g),
        Real.exp (r g * z) * excess g b Z x I z
      ≤ ‖∫ z in Set.Ioc (-(25 * Scales.T g)) (60 * Scales.T g),
        Real.exp (r g * z) * excess g b Z x I z‖ := Real.le_norm_self _
    _ ≤ M * (60 * Scales.T g - -(25 * Scales.T g)) := hnorm
    _ = M * (85 * Scales.T g) := by ring

end Crude

/-- `Q_R ≤ e^{10T}` for `R ≤ e^T` (line 711): `|J(4R)| ≤ C e^{2T}` (packing), `D(4R) ≤ |J(4R)|`,
`H ≤ 60T |J(4R)|²` on `(-25T, 60T]` and `H = 0` above `60T`, so `(g/T) P(4R) ≤ 16 |J(4R)|²`. -/
theorem iterQ_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ ν : ℝ, ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
      Hyp g ν b csep n Cs lam ε Z m x →
      ∀ (c : Plane) (R : ℝ), R ≤ Real.exp (Scales.T g) →
        iterQ g b Z x c R ≤ Real.exp (10 * Scales.T g) := by
  intro b csep hb hcsep ν
  set K : ℝ := (8 / csep + 1) ^ 2 with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ 8 / csep + 1 := by have := div_pos (by norm_num : (0 : ℝ) < 8) hcsep; linarith
    nlinarith
  set T₁ : ℝ := max (max 1 ((|Real.log csep| + 2) / 35))
    (max (Real.log (4 * K / csep)) (Real.log (16 * K ^ 2))) with hT₁
  filter_upwards [Scales.tendsto_T.eventually_ge_atTop T₁,
    Scales.tendsto_g_mul_T_pow_ten.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
    self_mem_nhdsWithin] with g hT hgT (hg : 0 < g) n Cs lam ε Z m x H c R hR
  set T := Scales.T g with hTdef
  have hT1 : 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : (|Real.log csep| + 2) / 35 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : Real.log (4 * K / csep) ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT4 : Real.log (16 * K ^ 2) ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hgT' : g * T ≤ 1 / 1000 := by
    have h1 : T ≤ T ^ 10 := le_self_pow₀ hT1 (by norm_num)
    have h2 : g * T ≤ g * T ^ 10 := mul_le_mul_of_nonneg_left h1 hg.le
    have h3 : g * T ^ 10 ≤ 1 / 1000 := hgT
    linarith
  have hE3 : 4 * K / csep ≤ Real.exp T := by
    rw [← Real.exp_log (by positivity : 0 < 4 * K / csep)]
    exact Real.exp_le_exp.2 hT3
  have hE4 : 16 * K ^ 2 ≤ Real.exp T := by
    rw [← Real.exp_log (by positivity : 0 < 16 * K ^ 2)]
    exact Real.exp_le_exp.2 hT4
  have hexp : ∀ a b : ℝ, Real.exp (a * T) * Real.exp (b * T) = Real.exp ((a + b) * T) :=
    fun a b => by rw [← Real.exp_add]; ring_nf
  set I := sitesNear x c (4 * R) with hI
  have hx := H.sites_injective hcsep
  have hcard : (I.card : ℝ) ≤ K * Real.exp (2 * T) := H.card_sitesNear_le_exp hcsep hg c hR
  have hcard0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hzero : ∀ z, 60 * T < z → excess g b Z x I z = 0 := by
    intro z hz
    refine H.excess_eq_zero hg I hz.le fun i j hij => ?_
    have hD : csep ≤ ‖x i - x j‖ := by
      rw [← dist_eq_norm]
      exact H.cores.sep _ _ fun h => hij (Subtype.ext h)
    have hpos : 0 < Real.exp (60 * T) * csep := by positivity
    have ht : Real.exp (60 * T) * csep ≤ Real.exp z * ‖x i - x j‖ :=
      mul_le_mul (Real.exp_le_exp.2 hz.le) hD hcsep.le (Real.exp_pos _).le
    have hA : 4 * K * Real.exp (2 * T) ≤ csep * Real.exp (3 * T) := by
      have h1 : 4 * K ≤ csep * Real.exp T := by
        have := (div_le_iff₀ hcsep).1 hE3
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * T)).le
      have h3 : Real.exp T * Real.exp (2 * T) = Real.exp (3 * T) := by
        rw [← Real.exp_add]; ring_nf
      calc 4 * K * Real.exp (2 * T) ≤ csep * Real.exp T * Real.exp (2 * T) := h2
        _ = csep * Real.exp (3 * T) := by rw [mul_assoc, h3]
    have hB : Real.exp (3 * T) ≤ Real.exp (60 * T) := Real.exp_le_exp.2 (by linarith)
    calc besselK0 (Real.exp z * ‖x i - x j‖) ≤ besselK0 (Real.exp (60 * T) * csep) :=
          LTFixedRank.besselK0_antitoneOn hpos (hpos.trans_le ht) ht
      _ ≤ Real.log (1 + 2 / (Real.exp (60 * T) * csep)) := LTFixedRank.besselK0_le_log hpos
      _ ≤ 2 / (Real.exp (60 * T) * csep) := by
          have := Real.log_le_sub_one_of_pos
            (by positivity : 0 < 1 + 2 / (Real.exp (60 * T) * csep))
          linarith
      _ ≤ 60 * T / (I.card + 1) := by
          rw [div_le_div_iff₀ hpos (by positivity)]
          have h1 : (I.card : ℝ) + 1 ≤ 2 * K * Real.exp (2 * T) := by
            have : 1 ≤ K * Real.exp (2 * T) :=
              one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_exp (by linarith))
            linarith
          have h2 : csep * Real.exp (60 * T) ≤ 60 * T * (Real.exp (60 * T) * csep) := by
            have : 0 ≤ csep * Real.exp (60 * T) := by positivity
            nlinarith
          nlinarith
  have hbound : ∀ z, -(25 * T) < z → z ≤ 60 * T →
      Real.exp (r g * z) * excess g b Z x I z ≤ 3 * ((I.card : ℝ) ^ 2 * (60 * T)) := by
    intro z hz1 hz2
    have h1 : Real.exp (r g * z) ≤ 3 := by
      have : r g * z ≤ 1 := by
        simp only [LTFixedRank.Exps.r]
        nlinarith
      exact (Real.exp_le_exp.2 this).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h2 := H.excess_le hg hcsep (by linarith) I hz1.le
    have h3 := excess_nonneg g b Z x I z
    calc Real.exp (r g * z) * excess g b Z x I z ≤ 3 * excess g b Z x I z :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ 3 * ((I.card : ℝ) ^ 2 * (60 * T)) := by linarith
  have hP := excessInt_le_of_bound b Z x I (by linarith) hbound hzero
  have hD := staticNeg_le_card g b Z x I
  have hgTP : g / T * excessInt g b Z x I ≤ 16 * (I.card : ℝ) ^ 2 := by
    calc g / T * excessInt g b Z x I
        ≤ g / T * (3 * ((I.card : ℝ) ^ 2 * (60 * T)) * (85 * T)) :=
          mul_le_mul_of_nonneg_left hP (div_nonneg hg.le (by linarith))
      _ = 15300 * (g * T) * (I.card : ℝ) ^ 2 := by field_simp; ring
      _ ≤ 15300 * (1 / 1000) * (I.card : ℝ) ^ 2 := by gcongr
      _ ≤ 16 * (I.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (I.card : ℝ)]
  have hKe : K ≤ Real.exp T := by nlinarith
  have hc1 : (I.card : ℝ) ≤ Real.exp (3 * T) := by
    have h1 : K * Real.exp (2 * T) ≤ Real.exp T * Real.exp (2 * T) :=
      mul_le_mul_of_nonneg_right hKe (Real.exp_pos _).le
    have h2 := hexp 1 2
    rw [one_mul] at h2
    norm_num at h2
    linarith
  have hc2 : 16 * (I.card : ℝ) ^ 2 ≤ Real.exp (5 * T) := by
    have h1 : (I.card : ℝ) ^ 2 ≤ (K * Real.exp (2 * T)) ^ 2 := pow_le_pow_left₀ hcard0 hcard 2
    have h2 : (K * Real.exp (2 * T)) ^ 2 = K ^ 2 * Real.exp (4 * T) := by
      rw [mul_pow, sq (Real.exp _), hexp]; norm_num
    have h3 : 16 * K ^ 2 * Real.exp (4 * T) ≤ Real.exp T * Real.exp (4 * T) :=
      mul_le_mul_of_nonneg_right hE4 (Real.exp_pos _).le
    have h4 := hexp 1 4
    rw [one_mul] at h4
    norm_num at h4
    nlinarith
  have h5 : Real.exp (3 * T) + Real.exp (5 * T) ≤ Real.exp (10 * T) := by
    have h1 : Real.exp (3 * T) ≤ Real.exp (5 * T) := Real.exp_le_exp.2 (by linarith)
    have h2 : 2 ≤ Real.exp (5 * T) := by linarith [Real.add_one_le_exp (5 * T)]
    have h3 := hexp 5 5
    norm_num at h3
    nlinarith [Real.exp_pos (5 * T)]
  rw [iterQ]
  linarith

end LTSmallExp.Local
