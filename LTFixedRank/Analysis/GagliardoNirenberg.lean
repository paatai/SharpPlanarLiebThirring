import LTFixedRank.Statement

/-!
# Gagliardo–Nirenberg inequalities on `ℝ²` for test functions

* `sq_integral_le_fderiv`: the Gagliardo–Nirenberg–Sobolev inequality `‖u‖₂ ≤ C ‖∇u‖₁` for
  `C¹` compactly supported `u` on `ℝ²` (Mathlib's `lintegral_pow_le_pow_lintegral_fderiv`).
* `integral_pow_succ_le`: the recursion `∫ f^{2(k+2)} ≤ C (k+2)² ∫ f^{2(k+1)} · ∫ |∇f|²`,
  from the previous inequality applied to `f^{k+2}` and Cauchy–Schwarz.
* `exists_integral_pow_le`: the Gagliardo–Nirenberg inequality for even exponents `q = 2(n+1)`,
  `∫ f^{2(n+1)} ≤ K_n (∫ f²) (∫ |∇f|²)ⁿ`, i.e. `‖f‖_q ≤ C ‖∇f‖₂^{1-2/q} ‖f‖₂^{2/q}`.
* `exists_integral_rpow_le`: the same for every real `2 ≤ q < ∞`, by interpolating between
  `q = 2` and an even exponent.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The Dirichlet energy `∫ |∇f|²`. -/
def gradSq (f : Plane → ℝ) : ℝ :=
  ∫ x, ‖fderiv ℝ f x‖ ^ 2

theorem gradSq_nonneg (f : Plane → ℝ) : 0 ≤ gradSq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem massSq_nonneg (f : Plane → ℝ) : 0 ≤ massSq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

/-- The constant in the Gagliardo–Nirenberg–Sobolev inequality `‖u‖₂² ≤ C ‖∇u‖₁²` on `ℝ²`. -/
def gnsConst : ℝ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure Plane) 2 : ℝ)

theorem gnsConst_nonneg : 0 ≤ gnsConst := NNReal.coe_nonneg _

/-- **Gagliardo–Nirenberg–Sobolev** on `ℝ²`: `∫ u² ≤ C (∫ |∇u|)²`. -/
theorem sq_integral_le_fderiv {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    ∫ x, u x ^ 2 ≤ gnsConst * (∫ x, ‖fderiv ℝ u x‖) ^ 2 := by
  have hp : Real.HolderConjugate (Module.finrank ℝ Plane) 2 := by
    rw [finrank_plane]; exact_mod_cast Real.HolderConjugate.two_two
  have h := lintegral_pow_le_pow_lintegral_fderiv (volume : Measure Plane) hu h2u hp
  have hc : Continuous u := hu.continuous
  have hdc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hsq : HasCompactSupport (fun x => u x ^ 2) := h2u.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hL : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, u x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (Continuous.integrable_of_hasCompactSupport (by fun_prop : Continuous fun x => u x ^ 2) hsq)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hR : ∫⁻ x, ‖fderiv ℝ u x‖ₑ = ENNReal.ofReal (∫ x, ‖fderiv ℝ u x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hdc.norm.integrable_of_hasCompactSupport (h2u.fderiv (𝕜 := ℝ)).norm)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun x => (ofReal_norm _).symm
  rw [hL, hR, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (by norm_num), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe,
    Real.rpow_two] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg gnsConst_nonneg (sq_nonneg _))).1 h

theorem fderiv_pow_norm {f : Plane → ℝ} (hf : Differentiable ℝ f) (k : ℕ) (x : Plane) :
    ‖fderiv ℝ (fun y => f y ^ (k + 1)) x‖ = (k + 1) * (|f x| ^ k * ‖fderiv ℝ f x‖) := by
  rw [((hf x).hasFDerivAt.pow (k + 1)).fderiv, norm_smul, nsmul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_pow, Nat.add_sub_cancel]
  push_cast
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
  ring

theorem integrable_pow {f : Plane → ℝ} (hf : f ∈ testFunctions) (n : ℕ) :
    Integrable (fun x => f x ^ (n + 1)) :=
  (hf.1.continuous.pow _).integrable_of_hasCompactSupport
    (hf.2.comp_left (g := fun t : ℝ => t ^ (n + 1)) (by simp))

theorem integrable_pow_even {f : Plane → ℝ} (hf : f ∈ testFunctions) (n : ℕ) :
    Integrable (fun x => f x ^ (2 * (n + 1))) := by
  simpa [Nat.mul_succ] using integrable_pow hf (2 * n + 1)

/-- Cauchy–Schwarz for `∫ |f|^{k+1} |∇f|`. -/
theorem integral_abs_pow_mul_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (k : ℕ) :
    (∫ x, |f x| ^ (k + 1) * ‖fderiv ℝ f x‖) ^ 2 ≤
      (∫ x, f x ^ (2 * (k + 1))) * gradSq f := by
  have hc : Continuous fun x => |f x| ^ (k + 1) := (hf.1.continuous.abs.pow _)
  have hcs : HasCompactSupport fun x => |f x| ^ (k + 1) :=
    hf.2.comp_left (g := fun t : ℝ => |t| ^ (k + 1)) (by simp)
  have hdc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by decide)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun x => |f x| ^ (k + 1)) (g := fun x => ‖fderiv ℝ f x‖)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hc.memLp_of_hasCompactSupport hcs) (hdc.norm.memLp_of_hasCompactSupport (hf.2.fderiv (𝕜 := ℝ)).norm)
  have e1 : ∀ x, (|f x| ^ (k + 1)) ^ (2 : ℝ) = f x ^ (2 * (k + 1)) := fun x => by
    rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
  have e2 : ∀ x, ‖fderiv ℝ f x‖ ^ (2 : ℝ) = ‖fderiv ℝ f x‖ ^ 2 := fun x => Real.rpow_two _
  simp only [e1, e2] at h
  have hA : 0 ≤ ∫ x, f x ^ (2 * (k + 1)) :=
    integral_nonneg fun x => by rw [pow_mul]; positivity
  have hB := gradSq_nonneg f
  have h0 : 0 ≤ ∫ x, |f x| ^ (k + 1) * ‖fderiv ℝ f x‖ :=
    integral_nonneg fun _ => by positivity
  calc (∫ x, |f x| ^ (k + 1) * ‖fderiv ℝ f x‖) ^ 2
      ≤ ((∫ x, f x ^ (2 * (k + 1))) ^ (1 / 2 : ℝ) * gradSq f ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = (∫ x, f x ^ (2 * (k + 1))) * gradSq f := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (gradSq f ^ _),
          ← Real.rpow_mul hA, ← Real.rpow_mul hB]
        norm_num

/-- The recursion `∫ f^{2(k+2)} ≤ C (k+2)² ∫ f^{2(k+1)} ∫ |∇f|²`. -/
theorem integral_pow_succ_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (k : ℕ) :
    ∫ x, f x ^ (2 * (k + 2)) ≤
      gnsConst * (k + 2) ^ 2 * ((∫ x, f x ^ (2 * (k + 1))) * gradSq f) := by
  have hd : Differentiable ℝ f := hf.1.differentiable (by decide)
  have hu : ContDiff ℝ 1 (fun x => f x ^ (k + 2)) := (hf.1.pow _).of_le (by decide)
  have h2u : HasCompactSupport (fun x => f x ^ (k + 2)) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ (k + 2)) (by simp)
  have h := sq_integral_le_fderiv hu h2u
  have e : ∀ x, ‖fderiv ℝ (fun y => f y ^ (k + 2)) x‖ =
      (k + 2) * (|f x| ^ (k + 1) * ‖fderiv ℝ f x‖) := fun x => by
    rw [fderiv_pow_norm hd (k + 1) x]; push_cast; ring
  simp only [e, integral_const_mul] at h
  have e2 : ∀ x, (f x ^ (k + 2)) ^ 2 = f x ^ (2 * (k + 2)) := fun x => by ring
  simp only [e2] at h
  calc _ ≤ _ := h
    _ = gnsConst * (k + 2) ^ 2 * (∫ x, |f x| ^ (k + 1) * ‖fderiv ℝ f x‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_pow_mul_le hf k)
        (mul_nonneg gnsConst_nonneg (sq_nonneg _))

/-- **Gagliardo–Nirenberg** on `ℝ²` for even exponents `q = 2(n+1)`:
`∫ f^q ≤ K (∫ f²) (∫ |∇f|²)^{q/2 - 1}`. -/
theorem exists_integral_pow_le (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ testFunctions,
    ∫ x, f x ^ (2 * (n + 1)) ≤ K * massSq f * gradSq f ^ n := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun f _ => by simp [massSq]⟩
  | succ n ih =>
    obtain ⟨K, hK, hKf⟩ := ih
    refine ⟨gnsConst * (n + 2) ^ 2 * K, by have := gnsConst_nonneg; positivity, fun f hf => ?_⟩
    have h := integral_pow_succ_le hf n
    have hG := gradSq_nonneg f
    calc _ ≤ _ := h
      _ ≤ gnsConst * (n + 2) ^ 2 * ((K * massSq f * gradSq f ^ n) * gradSq f) := by
          gcongr
          · have := gnsConst_nonneg; positivity
          · exact hKf f hf
      _ = _ := by ring

theorem abs_rpow_eq_interp {q b : ℝ} {n : ℕ} (hb : (q - 2) = 2 * n * b) (hq : q ≠ 0) (t : ℝ) :
    |t| ^ q = (t ^ 2) ^ (1 - b) * (t ^ (2 * (n + 1))) ^ b := by
  have e1 : t ^ 2 = |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
  have e2 : t ^ (2 * (n + 1)) = |t| ^ ((2 * (n + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  rw [e1, e2, ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul (abs_nonneg t),
    ← Real.rpow_add' (abs_nonneg t)]
  · congr 1; push_cast; linarith
  · push_cast; intro h; apply hq; linarith

/-- **Gagliardo–Nirenberg** on `ℝ²` for real `2 ≤ q < ∞`:
`∫ |f|^q ≤ C (∫ f²) (∫ |∇f|²)^{(q-2)/2}`, i.e. `‖f‖_q ≤ C' ‖∇f‖₂^{1-2/q} ‖f‖₂^{2/q}`. -/
theorem exists_integral_rpow_le {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ testFunctions,
    ∫ x, |f x| ^ q ≤ C * massSq f * gradSq f ^ ((q - 2) / 2) := by
  set n := ⌈q / 2⌉₊
  have hn : q / 2 ≤ n := Nat.le_ceil _
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hn
  obtain ⟨K, hK, hKf⟩ := exists_integral_pow_le n
  set b : ℝ := (q - 2) / (2 * n) with hb_def
  have hb0 : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hb1 : b ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hqb : q - 2 = 2 * n * b := by rw [hb_def]; field_simp
  refine ⟨K ^ b, Real.rpow_nonneg hK _, fun f hf => ?_⟩
  have hc : Continuous f := hf.1.continuous
  have hsq : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set Im := ∫ x, f x ^ (2 * (n + 1))
  have hIm : 0 ≤ Im := integral_nonneg fun x => by rw [pow_mul]; positivity
  have hI := massSq_nonneg f
  have hG := gradSq_nonneg f
  have hI1 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) = ENNReal.ofReal (massSq f) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun x => f x ^ 2).integrable_of_hasCompactSupport hsq)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hIm' : ∫⁻ x, ENNReal.ofReal (f x ^ (2 * (n + 1))) = ENNReal.ofReal Im :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_pow_even hf n)
      (Filter.Eventually.of_forall fun x => show 0 ≤ f x ^ (2 * (n + 1)) by
        rw [pow_mul]; positivity)).symm
  have hpt : ∀ x, ENNReal.ofReal (|f x| ^ q) = ENNReal.ofReal (f x ^ 2) ^ (1 - b) *
      ENNReal.ofReal (f x ^ (2 * (n + 1))) ^ b := fun x => by
    rw [abs_rpow_eq_interp hqb (by linarith : (0:ℝ) < q).ne',
      ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by rw [pow_mul]; positivity) hb0]
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun x => ENNReal.ofReal (f x ^ 2)) (g := fun x => ENNReal.ofReal (f x ^ (2 * (n + 1))))
    (hc.pow 2).measurable.ennreal_ofReal.aemeasurable
    (hc.pow _).measurable.ennreal_ofReal.aemeasurable (by linarith : 0 ≤ 1 - b) hb0 (by ring)
  rw [hI1, hIm', ENNReal.ofReal_rpow_of_nonneg hI (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hIm hb0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI _)] at hH
  simp only [← hpt] at hH
  calc ∫ x, |f x| ^ q = (∫⁻ x, ENNReal.ofReal (|f x| ^ q)).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
          (hc.abs.rpow_const fun _ => Or.inr (by linarith)).aestronglyMeasurable
    _ ≤ massSq f ^ (1 - b) * Im ^ b :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hH
    _ ≤ massSq f ^ (1 - b) * (K * massSq f * gradSq f ^ n) ^ b := by
        gcongr
        exact hKf f hf
    _ = K ^ b * massSq f * gradSq f ^ ((q - 2) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK hI,
          ← Real.rpow_natCast (gradSq f), ← Real.rpow_mul hG,
          show (n : ℝ) * b = (q - 2) / 2 by rw [hqb]; ring]
        have : massSq f ^ (1 - b) * massSq f ^ b = massSq f := by
          rw [← Real.rpow_add' hI (by norm_num), sub_add_cancel, Real.rpow_one]
        calc _ = K ^ b * (massSq f ^ (1 - b) * massSq f ^ b) * gradSq f ^ ((q - 2) / 2) := by ring
          _ = _ := by rw [this]

end LTFixedRank
