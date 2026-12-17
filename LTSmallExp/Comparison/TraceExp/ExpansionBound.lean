import LTSmallExp.Comparison.TraceExp.ExpansionAux

/-!
# Section 10: the Schatten estimates of the trace expansion

(paper, lines 1811–1822.) With `G = D⁻¹`, `‖G‖ ≤ u = 1/y`, `‖D_t⁻¹‖ ≤ 2u`, `‖R‖ ≤ C₀u` and
`‖R‖_{𝔖_{3/2}} ≤ bu`:
* `|tr(GQGR)| ≤ 2‖GQG‖_{𝔖₃}‖R‖_{𝔖_{3/2}} ≤ 2u³‖Q‖_{𝔖₃} b ≤ 2u³(‖Q‖³_{𝔖₃} + b^{3/2})`;
* `|tr(GRGR)| ≤ ‖GR‖²_{HS} ≤ u²‖R‖^{1/2}‖R‖^{3/2}_{𝔖_{3/2}} ≤ C₀^{1/2} b^{3/2} u⁴`;
* `|tr(GHGHD_t⁻¹H)| ≤ 3‖GH‖²_{𝔖₃}‖D_t⁻¹H‖_{𝔖₃} ≤ 6u³‖H‖³_{𝔖₃}` and
  `‖H‖³_{𝔖₃} ≤ 8(‖Q‖³_{𝔖₃} + ‖R‖^{3/2}‖R‖^{3/2}_{𝔖_{3/2}}) ≤ 8(‖Q‖³_{𝔖₃} + C₀^{3/2}b^{3/2}u³)`.
-/

open Matrix Complex Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

theorem schattenNorm_nonneg (s : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ schattenNorm s A :=
  Real.rpow_nonneg (schattenPow_nonneg s A) _

theorem schattenNorm_rpow {s : ℝ} (hs : s ≠ 0) (A : Matrix (Fin N) (Fin N) ℂ) :
    schattenNorm s A ^ s = schattenPow s A := by
  rw [schattenNorm, one_div, Real.rpow_inv_rpow (schattenPow_nonneg s A) hs]

theorem schattenPow_le_of_schattenNorm_le {s c : ℝ} (hs : 0 < s) {A : Matrix (Fin N) (Fin N) ℂ}
    (h : schattenNorm s A ≤ c) : schattenPow s A ≤ c ^ s := by
  rw [← schattenNorm_rpow hs.ne' A]
  exact Real.rpow_le_rpow (schattenNorm_nonneg s A) h hs.le

/-- `‖XA‖_{𝔖_p}^p ≤ ‖X‖^p ‖A‖_{𝔖_p}^p` (Weyl, `σ_k(XA) ≤ σ_0(X)σ_k(A)`). -/
theorem schattenPow_mul_le_specNorm {p : ℝ} (hp : 0 < p) (X A : Matrix (Fin N) (Fin N) ℂ) :
    schattenPow p (X * A) ≤ specNorm X ^ p * schattenPow p A := by
  unfold schattenPow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := singularValue_mul_le X A 0 k
  rw [zero_add] at h
  rw [← Real.mul_rpow (specNorm_nonneg X) (singularValue_nonneg A k)]
  exact Real.rpow_le_rpow (singularValue_nonneg _ _) h hp.le

/-- `‖XA‖_{𝔖₃} ≤ ‖X‖ ‖A‖_{𝔖₃}`. -/
theorem schattenNorm_three_mul_le (X A : Matrix (Fin N) (Fin N) ℂ) :
    schattenNorm 3 (X * A) ≤ specNorm X * schattenNorm 3 A := by
  unfold schattenNorm
  calc schattenPow 3 (X * A) ^ (1 / 3 : ℝ)
      ≤ (specNorm X ^ (3 : ℝ) * schattenPow 3 A) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (schattenPow_nonneg _ _) (schattenPow_mul_le_specNorm (by norm_num) X A)
          (by norm_num)
    _ = specNorm X * schattenPow 3 A ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (specNorm_nonneg X) _) (schattenPow_nonneg _ _),
          ← Real.rpow_mul (specNorm_nonneg X)]
        norm_num

theorem rpow_add_mul_self {u r s : ℝ} (hu : 0 ≤ u) (hrs : r + s ≠ 0) :
    u ^ r * u ^ s = u ^ (r + s) :=
  (Real.rpow_add' hu hrs).symm

/-- `‖R‖³_{𝔖₃} ≤ C₀^{3/2} b^{3/2} u³`. -/
theorem schattenPow_three_le_of {R : Matrix (Fin N) (Fin N) ℂ} {C₀ b u : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hRs : specNorm R ≤ C₀ * u)
    (hR32 : schattenNorm (3 / 2) R ≤ b * u) :
    schattenPow 3 R ≤ C₀ ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * u ^ 3 := by
  have h1 := schattenPow_le_specNorm_mul_three_halves (by norm_num : (3 / 2 : ℝ) ≤ 3) R
  have h2 := schattenPow_le_of_schattenNorm_le (by norm_num : (0 : ℝ) < 3 / 2) hR32
  have h3 : specNorm R ^ (3 - 3 / 2 : ℝ) ≤ (C₀ * u) ^ (3 - 3 / 2 : ℝ) :=
    Real.rpow_le_rpow (specNorm_nonneg R) hRs (by norm_num)
  calc schattenPow 3 R ≤ specNorm R ^ (3 - 3 / 2 : ℝ) * schattenPow (3 / 2) R := h1
    _ ≤ (C₀ * u) ^ (3 - 3 / 2 : ℝ) * (b * u) ^ (3 / 2 : ℝ) :=
        mul_le_mul h3 h2 (schattenPow_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
    _ = C₀ ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * (u ^ (3 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) := by
        rw [Real.mul_rpow hC₀ hu, Real.mul_rpow hb hu, show (3 - 3 / 2 : ℝ) = 3 / 2 by norm_num]
        ring
    _ = C₀ ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * u ^ 3 := by
        rw [rpow_add_mul_self hu (by norm_num), show (3 / 2 + 3 / 2 : ℝ) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]

/-- The cross term: `|tr(GQGR)| ≤ 2u³(‖Q‖³_{𝔖₃} + b^{3/2})`. -/
theorem norm_trace_cross_le {G Q R : Matrix (Fin N) (Fin N) ℂ} {u b : ℝ} (hu : 0 ≤ u)
    (hb : 0 ≤ b) (hG : specNorm G ≤ u) (hR : schattenNorm (3 / 2) R ≤ b * u) :
    ‖(G * Q * G * R).trace‖ ≤ 2 * u ^ 3 * (schattenPow 3 Q + b ^ (3 / 2 : ℝ)) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h1 := norm_trace_mul_le_schatten hpq (G * Q * G) R
  obtain ⟨q, hq⟩ : ∃ q, q = schattenPow 3 Q ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg (schattenPow_nonneg _ _) _
  have hG0 := specNorm_nonneg G
  have h2 : schattenNorm 3 (G * Q * G) ≤ u * u * q := by
    have h := schattenPow_mul_mul_le (by norm_num : (0 : ℝ) < 3) G Q G
    unfold schattenNorm
    calc schattenPow 3 (G * Q * G) ^ (1 / 3 : ℝ)
        ≤ ((specNorm G * specNorm G) ^ (3 : ℝ) * schattenPow 3 Q) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (schattenPow_nonneg _ _) h (by norm_num)
      _ = specNorm G * specNorm G * q := by
          rw [hq, Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hG0 hG0) _)
            (schattenPow_nonneg _ _), ← Real.rpow_mul (mul_nonneg hG0 hG0)]
          norm_num
      _ ≤ u * u * q := mul_le_mul_of_nonneg_right (mul_le_mul hG hG hG0 hu) hq0
  have hyoung := Real.young_inequality_of_nonneg hq0 hb hpq
  have hq3 : q ^ (3 : ℝ) = schattenPow 3 Q := by
    rw [hq, ← Real.rpow_mul (schattenPow_nonneg _ _)]
    norm_num
  rw [hq3] at hyoung
  have hb32 : 0 ≤ b ^ (3 / 2 : ℝ) := Real.rpow_nonneg hb _
  have hP : 0 ≤ schattenPow 3 Q := schattenPow_nonneg _ _
  have hu3 : 0 ≤ 2 * u ^ 3 := by positivity
  calc ‖(G * Q * G * R).trace‖ ≤ 2 * schattenNorm 3 (G * Q * G) * schattenNorm (3 / 2) R := h1
    _ ≤ 2 * (u * u * q) * (b * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hR (schattenNorm_nonneg _ _)
          (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hu hu) hq0))
    _ = 2 * u ^ 3 * (q * b) := by ring
    _ ≤ 2 * u ^ 3 * (schattenPow 3 Q / 3 + b ^ (3 / 2 : ℝ) / (3 / 2)) :=
        mul_le_mul_of_nonneg_left hyoung hu3
    _ ≤ 2 * u ^ 3 * (schattenPow 3 Q + b ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hu3

/-- The quadratic remainder: `|tr(GRGR)| ≤ C₀^{1/2} b^{3/2} u⁴`. -/
theorem norm_trace_quad_le {G R : Matrix (Fin N) (Fin N) ℂ} {C₀ u b : ℝ} (hC₀ : 0 ≤ C₀)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hG : specNorm G ≤ u) (hRs : specNorm R ≤ C₀ * u)
    (hR32 : schattenNorm (3 / 2) R ≤ b * u) :
    ‖(G * R * G * R).trace‖ ≤ C₀ ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * u ^ 4 := by
  have h1 := norm_trace_mul_le_hs (G * R) (G * R)
  have hassoc : G * R * G * R = (G * R) * (G * R) := by simp only [Matrix.mul_assoc]
  rw [hassoc]
  have hhs := hsNormSq_mul_le G R
  have h2 := schattenPow_le_specNorm_mul_three_halves (by norm_num : (3 / 2 : ℝ) ≤ 2) R
  rw [schattenPow_two] at h2
  have h3 := schattenPow_le_of_schattenNorm_le (by norm_num : (0 : ℝ) < 3 / 2) hR32
  have h4 : specNorm R ^ (2 - 3 / 2 : ℝ) ≤ (C₀ * u) ^ (2 - 3 / 2 : ℝ) :=
    Real.rpow_le_rpow (specNorm_nonneg R) hRs (by norm_num)
  have hsq : Real.sqrt (hsNormSq (G * R)) * Real.sqrt (hsNormSq (G * R)) = hsNormSq (G * R) :=
    Real.mul_self_sqrt (hsNormSq_nonneg _)
  calc ‖((G * R) * (G * R)).trace‖ ≤ hsNormSq (G * R) := hsq ▸ h1
    _ ≤ specNorm G ^ 2 * hsNormSq R := hhs
    _ ≤ u ^ 2 * ((C₀ * u) ^ (2 - 3 / 2 : ℝ) * (b * u) ^ (3 / 2 : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ (specNorm_nonneg G) hG 2)
          (h2.trans (mul_le_mul h4 h3 (schattenPow_nonneg _ _)
            (Real.rpow_nonneg (mul_nonneg hC₀ hu) _)))
          (hsNormSq_nonneg R) (by positivity)
    _ = C₀ ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * (u ^ 2 * (u ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ))) := by
        rw [Real.mul_rpow hC₀ hu, Real.mul_rpow hb hu, show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num]
        ring
    _ = C₀ ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * u ^ 4 := by
        rw [rpow_add_mul_self hu (by norm_num), show (1 / 2 + 3 / 2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
        ring

/-- The cubic remainder: `|tr(GHGHZH)| ≤ 6u³‖H‖³_{𝔖₃}` for `‖G‖ ≤ u`, `‖Z‖ ≤ 2u`. -/
theorem norm_trace_cubic_le {G Z H : Matrix (Fin N) (Fin N) ℂ} {u : ℝ} (hu : 0 ≤ u)
    (hG : specNorm G ≤ u) (hZ : specNorm Z ≤ 2 * u) :
    ‖(G * H * G * H * Z * H).trace‖ ≤ 6 * u ^ 3 * schattenPow 3 H := by
  have hassoc : G * H * G * H * Z * H = (G * H) * (G * H) * (Z * H) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have h1 := norm_trace_mul_mul_le_schatten (G * H) (G * H) (Z * H)
  have hGH := schattenNorm_three_mul_le G H
  have hZH := schattenNorm_three_mul_le Z H
  set h := schattenNorm 3 H with hh
  have h0 : 0 ≤ h := schattenNorm_nonneg _ _
  have hh3 : h ^ 3 = schattenPow 3 H := by
    rw [← schattenNorm_rpow (by norm_num : (3 : ℝ) ≠ 0) H, ← hh]
    norm_num
  have hGH' : schattenNorm 3 (G * H) ≤ u * h := hGH.trans (by gcongr)
  have hZH' : schattenNorm 3 (Z * H) ≤ 2 * u * h := hZH.trans (by gcongr)
  calc ‖((G * H) * (G * H) * (Z * H)).trace‖
      ≤ 3 * schattenNorm 3 (G * H) * schattenNorm 3 (G * H) * schattenNorm 3 (Z * H) := h1
    _ ≤ 3 * (u * h) * (u * h) * (2 * u * h) := by
        have := schattenNorm_nonneg 3 (G * H)
        have := schattenNorm_nonneg 3 (Z * H)
        gcongr
    _ = 6 * u ^ 3 * h ^ 3 := by ring
    _ = 6 * u ^ 3 * schattenPow 3 H := by rw [hh3]

/-- `‖Q + R‖³_{𝔖₃} ≤ 8(‖Q‖³_{𝔖₃} + ‖R‖³_{𝔖₃})`. -/
theorem schattenPow_three_add_le (Q R : Matrix (Fin N) (Fin N) ℂ) :
    schattenPow 3 (Q + R) ≤ 8 * (schattenPow 3 Q + schattenPow 3 R) := by
  have h := schattenPow_add_le (by norm_num : (1 : ℝ) ≤ 3) Q R
  have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  rwa [h8] at h

theorem norm_sub_sub_half_le (x y w : ℂ) : ‖x - y - w / 2‖ ≤ ‖x‖ + ‖y‖ + ‖w‖ / 2 := by
  calc ‖x - y - w / 2‖ ≤ ‖x - y‖ + ‖w / 2‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖y‖ + ‖w / 2‖ := by gcongr; exact norm_sub_le _ _
    _ = ‖x‖ + ‖y‖ + ‖w‖ / 2 := by rw [norm_div]; norm_num

/-- Paper, lines 1803–1822: the second order expansion of `traceLog`, with
`K = 50 + 48 C₀^{3/2} + C₀^{1/2}`. -/
theorem traceLog_expansion_bound {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ K : ℝ, 0 < K ∧
    ∀ (N : ℕ) (zm : Fin N → ℝ) (z : ℂ) (Q R : Matrix (Fin N) (Fin N) ℂ) (b : ℝ),
      0 < z.im → z.im ≤ 1 → 0 ≤ b →
      (∀ t ∈ Icc (0 : ℝ) 1, (-imPart (markDiag zm z + (t : ℂ) • (Q + R)) -
        ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) →
      specNorm R ≤ C₀ / z.im → schattenNorm (3 / 2) R ≤ b / z.im →
      ‖traceLog (markDiag zm z) (Q + R) - ((markDiag zm z)⁻¹ * (Q + R)).trace +
          ((markDiag zm z)⁻¹ * Q * (markDiag zm z)⁻¹ * Q).trace / 2‖ ≤
        K * (z.im ^ 6)⁻¹ * (schattenPow 3 Q + b ^ (3 / 2 : ℝ)) := by
  refine ⟨50 + 48 * C₀ ^ (3 / 2 : ℝ) + C₀ ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro N zm z Q R b hy hy1 hb hpsd hRs hR32
  obtain ⟨u, hudef⟩ : ∃ u, u = 1 / z.im := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hy]; linarith
  have hu6 : (z.im ^ 6)⁻¹ = u ^ 6 := by rw [hudef, div_pow, one_pow, one_div]
  have hD : IsUnit (markDiag zm z).det := isUnit_det_markDiag hy.ne'
  have hG : specNorm (markDiag zm z)⁻¹ ≤ u := hudef ▸ specNorm_markDiag_inv_le hy
  have hDt : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (markDiag zm z + (t : ℂ) • (Q + R)).det :=
    fun t ht => isUnit_det_of_imPart hy (hpsd t ht)
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, specNorm (markDiag zm z + (t : ℂ) • (Q + R))⁻¹ ≤ 2 * u := by
    intro t ht
    rw [hudef, mul_one_div]
    exact specNorm_inv_le_of_imPart hy (hpsd t ht)
  have hRs' : specNorm R ≤ C₀ * u := by rw [hudef, mul_one_div]; exact hRs
  have hR32' : schattenNorm (3 / 2) R ≤ b * u := by rw [hudef, mul_one_div]; exact hR32
  rw [hu6]
  generalize markDiag zm z = D at hD hG hDt hGt ⊢
  generalize hHdef : Q + R = H at hDt hGt ⊢
  have hint : IntervalIntegrable (fun t : ℝ => ((D + (t : ℂ) • H)⁻¹ * H).trace)
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_trace_inv_mul fun t ht => (hDt t ?_).ne_zero
    rwa [uIcc_of_le zero_le_one] at ht
  have hexp : ∀ t ∈ uIcc (0 : ℝ) 1,
      (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace =
        ((D + (t : ℂ) • H)⁻¹ * H).trace - (D⁻¹ * H).trace +
          (t : ℂ) * (D⁻¹ * H * D⁻¹ * H).trace := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [trace_inv_mul_expansion (t : ℂ) hD (hDt t ht)]
    ring
  have hI : ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace =
        traceLog D H - (D⁻¹ * H).trace + (D⁻¹ * H * D⁻¹ * H).trace / 2 := by
    have hlin : IntervalIntegrable (fun t : ℝ => (t : ℂ) * (D⁻¹ * H * D⁻¹ * H).trace)
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_congr hexp, intervalIntegral.integral_add
      (hint.sub intervalIntegrable_const) hlin,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, integral_id, traceLog]
    push_cast
    rw [sub_zero, one_smul]
    ring
  have hc : (D⁻¹ * R * D⁻¹ * Q).trace = (D⁻¹ * Q * D⁻¹ * R).trace := by
    rw [show D⁻¹ * R * D⁻¹ * Q = (D⁻¹ * R) * (D⁻¹ * Q) by simp only [Matrix.mul_assoc],
      trace_mul_comm, show (D⁻¹ * Q) * (D⁻¹ * R) = D⁻¹ * Q * D⁻¹ * R by
        simp only [Matrix.mul_assoc]]
  have hsplit : (D⁻¹ * H * D⁻¹ * H).trace = (D⁻¹ * Q * D⁻¹ * Q).trace +
      2 * (D⁻¹ * Q * D⁻¹ * R).trace + (D⁻¹ * R * D⁻¹ * R).trace := by
    rw [← hHdef]
    simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
    rw [hc]
    ring
  have hLHS : traceLog D H - (D⁻¹ * H).trace + (D⁻¹ * Q * D⁻¹ * Q).trace / 2 =
      (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace) -
        (D⁻¹ * Q * D⁻¹ * R).trace - (D⁻¹ * R * D⁻¹ * R).trace / 2 := by
    rw [hI, hsplit]
    ring
  rw [hLHS]
  have hT1 : ‖∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace‖ ≤
        6 * u ^ 3 * schattenPow 3 H := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := 6 * u ^ 3 * schattenPow 3 H)
      (f := fun t : ℝ => (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace) ?_
    · simpa using h
    · intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t| ^ 2 ≤ 1 := by
        rw [abs_of_pos ht.1]
        nlinarith [ht.1, ht.2]
      have h2 := norm_trace_cubic_le (H := H) hu0 hG (hGt t ht')
      calc |t| ^ 2 * ‖(D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace‖
          ≤ 1 * (6 * u ^ 3 * schattenPow 3 H) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 6 * u ^ 3 * schattenPow 3 H := one_mul _
  have hH3 : schattenPow 3 H ≤
      8 * (schattenPow 3 Q + C₀ ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * u ^ 3) := by
    rw [← hHdef]
    have h1 := schattenPow_three_add_le Q R
    have h2 := schattenPow_three_le_of hC₀ hb hu0 hRs' hR32'
    linarith
  have hT2 := norm_trace_cross_le (Q := Q) hu0 hb hG hR32'
  have hT3 := norm_trace_quad_le hC₀ hu0 hb hG hRs' hR32'
  have htri := norm_sub_sub_half_le (∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + (t : ℂ) • H)⁻¹ * H).trace)
    (D⁻¹ * Q * D⁻¹ * R).trace (D⁻¹ * R * D⁻¹ * R).trace
  have hP : 0 ≤ schattenPow 3 Q := schattenPow_nonneg _ _
  have hβ : 0 ≤ b ^ (3 / 2 : ℝ) := Real.rpow_nonneg hb _
  have hc32 : 0 ≤ C₀ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hC₀ _
  have hc12 : 0 ≤ C₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hC₀ _
  have hu3 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu4 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu6' : 0 ≤ u ^ 6 := by positivity
  have h6 : 0 ≤ 6 * u ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hH3 h6, mul_le_mul_of_nonneg_right hu3 hP,
    mul_le_mul_of_nonneg_right hu3 hβ,
    mul_le_mul_of_nonneg_right hu3 (mul_nonneg hc32 hβ),
    mul_le_mul_of_nonneg_right hu4 (mul_nonneg hc12 hβ),
    mul_nonneg (mul_nonneg hc32 hu6') hP, mul_nonneg (mul_nonneg hc12 hu6') hP,
    mul_nonneg hu6' hβ, mul_nonneg (mul_nonneg hc12 hu6') hβ,
    mul_nonneg (mul_nonneg hc32 hu6') hβ]

end LTSmallExp.Comparison
