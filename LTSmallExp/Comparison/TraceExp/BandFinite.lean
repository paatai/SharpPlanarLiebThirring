import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTSmallExp.Comparison.TraceExp.PompeiuInt

/-!
# Bounds behind the finiteness of the band suprema

(paper, lines 1669–1672, 1777–1800.) Elementary bounds used to show that the suprema `Sq` and
`b` of the trace input are finite for the band data: `‖A‖_{𝔖_s}^s ≤ N ‖A‖^s`,
`‖A‖^s ≤ ‖A‖_{𝔖_s}^s`, `‖A‖ ≤ N max |A_ij|`; `Y₀` is integrable and the right side `colBound`
of (col) is bounded uniformly in `z`, since `L ≤ 1` and there are finitely many bad squares.
Also: a bounded measurable potential is locally integrable.
-/

open MeasureTheory Matrix Set Metric Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- `‖A‖_{𝔖_s}^s ≤ N ‖A‖^s` for `s ≥ 0`. -/
theorem schattenPow_le_card_mul {s : ℝ} (hs : 0 ≤ s) (A : Matrix (Fin N) (Fin N) ℂ) :
    schattenPow s A ≤ N * specNorm A ^ s := by
  unfold schattenPow
  calc ∑ k ∈ Finset.range (Fintype.card (Fin N)), singularValue A k ^ s
      ≤ ∑ _k ∈ Finset.range (Fintype.card (Fin N)), specNorm A ^ s :=
        Finset.sum_le_sum fun k _ =>
          Real.rpow_le_rpow (singularValue_nonneg A k) (singularValue_le_specNorm A k) hs
    _ = N * specNorm A ^ s := by
        simp only [Finset.sum_const, Finset.card_range, Fintype.card_fin, nsmul_eq_mul]

/-- `‖A‖^s ≤ ‖A‖_{𝔖_s}^s` for `s > 0`: the largest singular value is one of the terms. -/
theorem specNorm_rpow_le_schattenPow {s : ℝ} (hs : 0 < s) (A : Matrix (Fin N) (Fin N) ℂ) :
    specNorm A ^ s ≤ schattenPow s A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [specNorm, singularValue_of_le A (by simp), Real.zero_rpow hs.ne']
    exact schattenPow_nonneg s A
  · unfold schattenPow specNorm
    exact Finset.single_le_sum (f := fun k => singularValue A k ^ s)
      (fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) s)
      (Finset.mem_range.2 (by simpa using hN))

/-- `‖A‖ ≤ ‖A‖_{𝔖₁}`. -/
theorem specNorm_le_schattenPow_one (A : Matrix (Fin N) (Fin N) ℂ) :
    specNorm A ≤ schattenPow 1 A := by
  simpa only [Real.rpow_one] using specNorm_rpow_le_schattenPow one_pos A

/-- `‖A‖ ≤ N c` if all entries satisfy `|A_ij| ≤ c`, since `‖A‖² ≤ ‖A‖²_{HS}`. -/
theorem specNorm_le_card_mul_of_norm_le {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A i j‖ ≤ c) : specNorm A ≤ N * c := by
  have h1 := specNorm_rpow_le_schattenPow two_pos A
  rw [Real.rpow_two, schattenPow_two] at h1
  have h2 : hsNormSq A ≤ (N * c) ^ 2 := by
    unfold hsNormSq
    calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin N, ∑ _j : Fin N, c ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = (N * c) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact (pow_le_pow_iff_left₀ (specNorm_nonneg A) (by positivity) two_ne_zero).1 (h1.trans h2)

/-- `‖A‖_{𝔖_s} ≤ (N B^s)^{1/s}` if `‖A‖ ≤ B`, for `s > 0`. -/
theorem schattenNorm_le_of_specNorm_le {s : ℝ} (hs : 0 < s) {A : Matrix (Fin N) (Fin N) ℂ}
    {B : ℝ} (hB : specNorm A ≤ B) : schattenNorm s A ≤ (N * B ^ s) ^ (1 / s) := by
  unfold schattenNorm
  refine Real.rpow_le_rpow (schattenPow_nonneg s A)
    ((schattenPow_le_card_mul hs.le A).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (specNorm_nonneg A) hB hs.le)
    (Nat.cast_nonneg N)

/-- `L(v) ≤ 1` for `v ≥ 0`. -/
theorem Lfun_le_one {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ 1 := by
  unfold Lfun
  refine div_le_one_of_le₀ ((Real.exp_le_one_iff.2 (by linarith)).trans ?_) (Real.sqrt_nonneg _)
  exact Real.one_le_sqrt.2 (by linarith)

/-- A measurable potential bounded by a constant is locally integrable. -/
theorem locallyIntegrable_of_abs_le {V : Plane → ℝ} (hV : Measurable V) {M : ℝ}
    (h : ∀ y, |V y| ≤ M) : LocallyIntegrable V :=
  (locallyIntegrable_const M).mono hV.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h y).trans (le_abs_self M))

namespace RealFormData.Hyp

variable {D : RealFormData N} {Cu : ℝ}

/-- `Y₀` is integrable: it is measurable, bounded and vanishes off `supp R ∪ supp Z_κ`, since
`Y₀ ≤ X_κ ≤ 8R + 4Z_κ`. -/
theorem integrable_Y₀ (h : D.Hyp Cu) : Integrable D.Y₀ := by
  obtain ⟨M, hM⟩ := bddAbove_Y₀ h
  set S := tsupport D.R ∪ tsupport D.Z with hS
  have hSc : IsCompact S := IsCompact.union h.R_compact h.Z_compact
  have hint : Integrable (S.indicator fun _ => M) :=
    (integrableOn_const hSc.measure_lt_top.ne).integrable_indicator hSc.measurableSet
  refine hint.mono' (measurable_Y₀ h).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Y₀_nonneg h y)]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact hM (mem_range_self y)
  · rw [indicator_of_notMem hy]
    have hR : D.R y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (Or.inl h')
    have hZ : D.Z y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (Or.inr h')
    linarith [Y₀_le_Xκ h y, Xκ_le h y]

/-- The right side of (col) (lines 1669–1672) is bounded uniformly in `z`: `L ≤ 1`, `Y₀` is
integrable and there are finitely many bad squares. -/
theorem exists_colBound_le (h : D.Hyp Cu) (i : Fin N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, D.colBound i z ≤ B := by
  set T := {n : Fin 2 → ℤ // n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)} with hT
  have hfin : Finite T :=
    Set.Finite.to_subtype (s := {n | n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)})
      (h.bad_finite.subset fun n hn => hn.1)
  let _ : Fintype T := Fintype.ofFinite T
  refine ⟨(∫ y, D.Y₀ y) + Fintype.card T,
    add_nonneg (integral_nonneg (Y₀_nonneg h)) (Nat.cast_nonneg _), fun z => ?_⟩
  have hL : ∀ v, 0 ≤ v → Lfun v ^ 2 ≤ 1 := fun v hv => by
    have h1 := Lfun_le_one hv
    have h2 := Lfun_nonneg v
    nlinarith
  have hρ : 0 ≤ bandRho z := Real.sqrt_nonneg _
  unfold ExtData.colBound
  refine add_le_add ?_ ?_
  · calc (∫ y in {y | D.K / 8 ≤ dist y (D.x i)}, D.Y₀ y * Lfun (bandRho z * dist y (D.x i)) ^ 2)
        ≤ ∫ y in {y | D.K / 8 ≤ dist y (D.x i)}, D.Y₀ y :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun y => mul_nonneg (Y₀_nonneg h y) (sq_nonneg _))
            (integrable_Y₀ h).integrableOn (Eventually.of_forall fun y => by
              have h1 := hL (bandRho z * dist y (D.x i)) (mul_nonneg hρ dist_nonneg)
              have h2 := Y₀_nonneg h y
              show D.Y₀ y * Lfun (bandRho z * dist y (D.x i)) ^ 2 ≤ D.Y₀ y
              nlinarith)
      _ ≤ ∫ y, D.Y₀ y :=
          setIntegral_le_integral (integrable_Y₀ h) (Eventually.of_forall (Y₀_nonneg h))
  · rw [tsum_fintype]
    calc ∑ n : T, Lfun (bandRho z * infDist (D.x i) (unitSquare n.1)) ^ 2
        ≤ ∑ _n : T, (1 : ℝ) := Finset.sum_le_sum fun n _ => hL _ (mul_nonneg hρ infDist_nonneg)
      _ = Fintype.card T := by simp

end RealFormData.Hyp

end LTSmallExp.Comparison
