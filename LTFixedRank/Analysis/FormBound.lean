import LTFixedRank.Analysis.GagliardoNirenberg

/-!
# The form bound for `V ∈ Lᵖ(ℝ²)` and the rank-one Lieb–Thirring inequality

For `γ > 0`, `p = 1 + γ` and measurable `V ≥ 0` with `∫ V^p < ∞`:

* `exists_potTerm_le`: `∫ V f² ≤ ∫ |∇f|² + C_γ (∫ V^p)^{1/γ} ∫ f²` for test functions `f`
  (`(∫ V^p)^{1/γ} = ‖V‖_p^{p'}`). Proof: split `V` at the level `M = (∫ V^p)^{1/γ}`, apply
  Hölder with exponents `((n+1)/n, n+1)`, `n = ⌈1/γ⌉`, to the large part, the even
  Gagliardo–Nirenberg inequality `exists_integral_pow_le`, and Young's inequality.
* `exists_potTerm_le_eps`: the `ε`-form bound (relative bound `0`)
  `∫ V f² ≤ ε ∫ |∇f|² + ε C_γ (∫ V^p / ε^p)^{1/γ} ∫ f²` for every `ε > 0`.
* `energy_ge`: `q_V(f) ≥ -C_γ (∫ V^p)^{1/γ} ∫ f²`.
* `exists_kSq_rpow_le`: `k_j^{2γ} ≤ C_γ ∫ V^p` for all `j ≥ 1`.
* `L_ne_top`: `L_N < ∞` for every `N` and `γ > 0`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem rpow_le_trunc {M v s p : ℝ} (hM : 0 < M) (hv : M ≤ v) (hsp : s ≤ p) :
    v ^ s ≤ M ^ (s - p) * v ^ p := by
  have hv0 : 0 < v := hM.trans_le hv
  calc v ^ s = v ^ (s - p) * v ^ p := by rw [← Real.rpow_add hv0]; ring_nf
    _ ≤ M ^ (s - p) * v ^ p :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hM hv (by linarith))
        (Real.rpow_nonneg hv0.le _)

theorem young_nat (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / ((n : ℝ) + 1)) * y ^ ((n : ℝ) / (n + 1)) ≤ x + y := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / ((n : ℝ) + 1))
    (w₂ := (n : ℝ) / (n + 1)) (p₁ := x) (p₂ := y) (by positivity) (by positivity) hx hy
    (by field_simp; ring)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc _ ≤ _ := h
    _ ≤ 1 * x + 1 * y := by gcongr
    _ = x + y := by ring

theorem rpow_regroup (n : ℕ) {Z A G : ℝ} (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hG : 0 ≤ G) :
    Z ^ ((n : ℝ) / (n + 1)) * (A * G ^ n) ^ (1 / ((n : ℝ) + 1)) =
      (Z ^ n * A) ^ (1 / ((n : ℝ) + 1)) * G ^ ((n : ℝ) / (n + 1)) := by
  rw [Real.mul_rpow hA (by positivity), Real.mul_rpow (by positivity) hA,
    ← Real.rpow_natCast Z, ← Real.rpow_natCast G, ← Real.rpow_mul hZ, ← Real.rpow_mul hG,
    mul_one_div]
  ring

theorem integral_pow_eq_lintegral {f : Plane → ℝ} (hf : f ∈ testFunctions) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ^ ((n : ℝ) + 1) =
      ENNReal.ofReal (∫ x, f x ^ (2 * (n + 1))) := by
  have hi := integrable_pow_even hf n
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => show 0 ≤ f x ^ (2 * (n + 1)) by
      rw [pow_mul]; positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]
  congr 1
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, ← pow_mul]

/-- The truncated Hölder estimate: for `M > 0`, `s = (n+1)/n ≤ p`,
`∫ V f² ≤ M ∫ f² + (M^{s-p} ∫ V^p)^{1/s} (∫ f^{2(n+1)})^{1/(n+1)}`. -/
theorem potTerm_le_trunc {γ : ℝ} {n : ℕ} (hn : 1 ≤ (n : ℝ) * γ)
    {V : Plane → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hP : potentialNorm γ V ≠ ⊤) {M : ℝ} (hM : 0 < M) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ∫ x, V x * f x ^ 2 ≤ M * massSq f +
      (M ^ (((n : ℝ) + 1) / n - (1 + γ)) * (potentialNorm γ V).toReal) ^ ((n : ℝ) / (n + 1)) *
        (∫ x, f x ^ (2 * (n + 1))) ^ (1 / ((n : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h] at hn; linarith
    · exact_mod_cast h
  set s : ℝ := ((n : ℝ) + 1) / n with hs_def
  set p : ℝ := 1 + γ with hp_def
  set a : ℝ := (potentialNorm γ V).toReal
  set Im : ℝ := ∫ x, f x ^ (2 * (n + 1))
  have hs : 0 < s := by positivity
  have hsp : s ≤ p := by
    rw [hs_def, hp_def, div_le_iff₀ hn0]; nlinarith
  have hconj : s.HolderConjugate ((n : ℝ) + 1) := by
    have := Real.HolderConjugate.inv_inv (a := (n : ℝ) / (n + 1)) (b := 1 / ((n : ℝ) + 1))
      (by positivity) (by positivity) (by field_simp)
    simpa [hs_def, inv_div] using this
  have h1s : 1 / s = (n : ℝ) / (n + 1) := by rw [hs_def, one_div_div]
  have hc : Continuous f := hf.1.continuous
  have hsq : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hIm : 0 ≤ Im := integral_nonneg fun x => by rw [pow_mul]; positivity
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hPa : potentialNorm γ V = ENNReal.ofReal a := (ENNReal.ofReal_toReal hP).symm
  set W : Plane → ℝ := fun x => if M < V x then V x else 0 with hW
  have hWm : Measurable W := Measurable.ite (measurableSet_lt measurable_const hVm) hVm
    measurable_const
  have hpt : ∀ x, ENNReal.ofReal (V x * f x ^ 2) ≤
      ENNReal.ofReal (M * f x ^ 2) + ENNReal.ofReal (W x) * ENNReal.ofReal (f x ^ 2) := by
    intro x
    by_cases h : M < V x
    · simp only [hW, h, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hV0 x)]
      exact le_add_self
    · simp only [hW, h, ↓reduceIte, ENNReal.ofReal_zero, zero_mul, add_zero]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (not_lt.1 h) (sq_nonneg _))
  have hWs : ∫⁻ x, ENNReal.ofReal (W x) ^ s ≤
      ENNReal.ofReal (M ^ (s - p)) * potentialNorm γ V := by
    rw [potentialNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases h : M < V x
    · simp only [hW, h, ↓reduceIte]
      rw [ENNReal.ofReal_rpow_of_nonneg (hV0 x) hs.le, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg hM.le _)]
      exact ENNReal.ofReal_le_ofReal (rpow_le_trunc hM h.le hsp)
    · simp only [hW, h, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun x => ENNReal.ofReal (W x)) (g := fun x => ENNReal.ofReal (f x ^ 2))
    hWm.ennreal_ofReal.aemeasurable (hc.pow 2).measurable.ennreal_ofReal.aemeasurable
  simp only [Pi.mul_apply] at hHolder
  rw [integral_pow_eq_lintegral hf n, h1s] at hHolder
  have hMI : ∫⁻ x, ENNReal.ofReal (M * f x ^ 2) = ENNReal.ofReal (M * massSq f) := by
    rw [massSq, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun x => M * f x ^ 2).integrable_of_hasCompactSupport
        (hsq.mul_left))
      (Filter.Eventually.of_forall fun x => by positivity)]
  have hlin : ∫⁻ x, ENNReal.ofReal (V x * f x ^ 2) ≤ ENNReal.ofReal (M * massSq f +
      (M ^ (s - p) * a) ^ ((n : ℝ) / (n + 1)) * Im ^ (1 / ((n : ℝ) + 1))) := by
    calc ∫⁻ x, ENNReal.ofReal (V x * f x ^ 2)
        ≤ ∫⁻ x, (ENNReal.ofReal (M * f x ^ 2) +
            ENNReal.ofReal (W x) * ENNReal.ofReal (f x ^ 2)) := lintegral_mono hpt
      _ = (∫⁻ x, ENNReal.ofReal (M * f x ^ 2)) +
            ∫⁻ x, ENNReal.ofReal (W x) * ENNReal.ofReal (f x ^ 2) :=
          lintegral_add_left
            (by fun_prop : Continuous fun x => M * f x ^ 2).measurable.ennreal_ofReal _
      _ ≤ ENNReal.ofReal (M * massSq f) + (ENNReal.ofReal (M ^ (s - p)) * potentialNorm γ V) ^
            ((n : ℝ) / (n + 1)) * ENNReal.ofReal Im ^ (1 / ((n : ℝ) + 1)) := by
          rw [hMI]
          gcongr
          exact hHolder.trans (by gcongr)
      _ = _ := by
          rw [hPa, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) ha)
              (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hIm (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) ha) _),
            ← ENNReal.ofReal_add (mul_nonneg hM.le (massSq_nonneg f)) (by positivity)]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      mul_nonneg (hV0 x) (sq_nonneg _))
    (hVm.aestronglyMeasurable.mul (hc.pow 2).aestronglyMeasurable)]
  refine ENNReal.toReal_le_of_le_ofReal ?_ hlin
  have := massSq_nonneg f
  positivity

theorem ae_eq_zero_of_potentialNorm_eq_zero {γ : ℝ} {V : Plane → ℝ}
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (h : potentialNorm γ V = 0) :
    ∀ᵐ x, V x = 0 := by
  rw [potentialNorm, lintegral_eq_zero_iff (by fun_prop)] at h
  filter_upwards [h] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  by_contra hne
  have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hV0 x) (Ne.symm hne)) (1 + γ)
  linarith

/-- **Form bound**: `∫ V f² ≤ ∫ |∇f|² + C_γ (∫ V^{1+γ})^{1/γ} ∫ f²`. -/
theorem exists_potTerm_le {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ V : Plane → ℝ, Measurable V → (∀ x, 0 ≤ V x) → potentialNorm γ V ≠ ⊤ →
    ∀ f ∈ testFunctions,
      ∫ x, V x * f x ^ 2 ≤ gradSq f + C * (potentialNorm γ V).toReal ^ (1 / γ) * massSq f := by
  set n := ⌈1 / γ⌉₊
  have hn : 1 ≤ (n : ℝ) * γ := by
    have := Nat.le_ceil (1 / γ)
    rwa [div_le_iff₀ hγ] at this
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn; simp at hn; linarith
    · exact_mod_cast h
  obtain ⟨K, hK, hKf⟩ := exists_integral_pow_le n
  refine ⟨1 + K, by linarith, fun V hVm hV0 hP f hf => ?_⟩
  set a := (potentialNorm γ V).toReal with ha_def
  have hG := gradSq_nonneg f
  have hI := massSq_nonneg f
  rcases (ENNReal.toReal_nonneg (a := potentialNorm γ V)).eq_or_lt with ha | ha
  · have hP0 : potentialNorm γ V = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 ha.symm).resolve_right hP
    have hVae := ae_eq_zero_of_potentialNorm_eq_zero hVm hV0 hP0
    rw [integral_congr_ae (hVae.mono fun x hx => by simp [hx] :
      (fun x => V x * f x ^ 2) =ᵐ[volume] fun _ => (0 : ℝ))]
    simp only [integral_zero]
    have : 0 ≤ a ^ (1 / γ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have : 0 ≤ 1 + K := by linarith
    positivity
  set M := a ^ (1 / γ) with hM_def
  have hM : 0 < M := Real.rpow_pos_of_pos ha _
  have h1 := potTerm_le_trunc hn hVm hV0 hP hM hf
  rw [← ha_def] at h1
  set Z := M ^ (((n : ℝ) + 1) / n - (1 + γ)) * a with hZ_def
  have hZ0 : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hM.le _) ha.le
  have hZn : Z ^ n = M := by
    rw [hZ_def, hM_def, ← Real.rpow_mul ha.le, ← Real.rpow_natCast,
      ← Real.rpow_add_one ha.ne', ← Real.rpow_mul ha.le]
    congr 1
    field_simp
    ring
  set Im := ∫ x, f x ^ (2 * (n + 1))
  have hIm : 0 ≤ Im := integral_nonneg fun x => by rw [pow_mul]; positivity
  have h2 : Z ^ ((n : ℝ) / (n + 1)) * Im ^ (1 / ((n : ℝ) + 1)) ≤ Z ^ n * K * massSq f + gradSq f := by
    calc Z ^ ((n : ℝ) / (n + 1)) * Im ^ (1 / ((n : ℝ) + 1))
        ≤ Z ^ ((n : ℝ) / (n + 1)) * (K * massSq f * gradSq f ^ n) ^ (1 / ((n : ℝ) + 1)) := by
          gcongr
          exact hKf f hf
      _ = (Z ^ n * (K * massSq f)) ^ (1 / ((n : ℝ) + 1)) * gradSq f ^ ((n : ℝ) / (n + 1)) :=
          rpow_regroup n hZ0 (by positivity) hG
      _ = (Z ^ n * K * massSq f) ^ (1 / ((n : ℝ) + 1)) * gradSq f ^ ((n : ℝ) / (n + 1)) := by
          rw [mul_assoc]
      _ ≤ _ := young_nat n (by positivity) hG
  rw [hZn] at h2
  calc ∫ x, V x * f x ^ 2 ≤ _ := h1
    _ ≤ M * massSq f + (M * K * massSq f + gradSq f) := by gcongr
    _ = _ := by ring

theorem potentialNorm_const_mul {γ : ℝ} {c : ℝ} (hc : 0 ≤ c) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) :
    potentialNorm γ (fun x => c * V x) = ENNReal.ofReal (c ^ (1 + γ)) * potentialNorm γ V := by
  rw [potentialNorm, potentialNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [Real.mul_rpow hc (hV0 x), ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]

/-- **`ε`-form bound** (relative form bound `0`). -/
theorem exists_potTerm_le_eps {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ V : Plane → ℝ, Measurable V → (∀ x, 0 ≤ V x) → potentialNorm γ V ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → ∀ f ∈ testFunctions,
      ∫ x, V x * f x ^ 2 ≤ ε * gradSq f +
        ε * C * ((potentialNorm γ V).toReal / ε ^ (1 + γ)) ^ (1 / γ) * massSq f := by
  obtain ⟨C, hC, hCf⟩ := exists_potTerm_le hγ
  refine ⟨C, hC, fun V hVm hV0 hP ε hε f hf => ?_⟩
  have hε' : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hPV := potentialNorm_const_mul (γ := γ) hε' hV0
  have hP' : potentialNorm γ (fun x => ε⁻¹ * V x) ≠ ⊤ := by
    rw [hPV]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  have h := hCf (fun x => ε⁻¹ * V x) (measurable_const.mul hVm)
    (fun x => mul_nonneg hε' (hV0 x)) hP' f hf
  have ha : (potentialNorm γ (fun x => ε⁻¹ * V x)).toReal =
      (potentialNorm γ V).toReal / ε ^ (1 + γ) := by
    rw [hPV, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε' _),
      Real.inv_rpow hε.le, inv_mul_eq_div]
  rw [ha] at h
  have e : ∫ x, ε⁻¹ * V x * f x ^ 2 = ε⁻¹ * ∫ x, V x * f x ^ 2 := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hε.le
  rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this
  linarith

/-- The quadratic form is bounded below: `q_V(f) ≥ -C_γ (∫ V^p)^{1/γ} ∫ f²`. -/
theorem energy_ge {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ V : Plane → ℝ, Measurable V → (∀ x, 0 ≤ V x) → potentialNorm γ V ≠ ⊤ →
    ∀ f ∈ testFunctions,
      -(C * (potentialNorm γ V).toReal ^ (1 / γ) * massSq f) ≤ energy V f := by
  obtain ⟨C, hC, hCf⟩ := exists_potTerm_le hγ
  refine ⟨C, hC, fun V hVm hV0 hP f hf => ?_⟩
  have h := hCf V hVm hV0 hP f hf
  rw [energy]
  change _ ≤ gradSq f - _
  linarith

/-- For `j ≥ 1`, `k_j²` is bounded by any uniform bound on `-q_V(f)/‖f‖²`. -/
theorem kSq_le_ofReal {V : Plane → ℝ} {E : ℝ}
    (h : ∀ f ∈ testFunctions, f ≠ 0 → -(energy V f / massSq f) ≤ E) {j : ℕ} (hj : 1 ≤ j) :
    kSq V j ≤ ENNReal.ofReal E := by
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  have hne : F ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hrank
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hf0
    (ENNReal.ofReal_le_ofReal (h f (hF hf) hf0))))

theorem massSq_pos_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) :
    0 < massSq f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  exact (hf.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) (fun _ => sq_nonneg _)
    (by simpa using hx)

/-- **Rank-one Lieb–Thirring** (for every `j ≥ 1`): `k_j^{2γ} ≤ C_γ ∫ V^{1+γ}`. -/
theorem exists_kSq_rpow_le {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ V : Plane → ℝ, Measurable V → (∀ x, 0 ≤ V x) → ∀ j, 1 ≤ j →
      kSq V j ^ γ ≤ C * potentialNorm γ V := by
  obtain ⟨C, hC, hCf⟩ := exists_potTerm_le hγ
  refine ⟨ENNReal.ofReal (C ^ γ), ENNReal.ofReal_ne_top, fun V hVm hV0 j hj => ?_⟩
  by_cases hP : potentialNorm γ V = ⊤
  · rw [hP, ENNReal.mul_top (by simpa using Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < C) γ)]
    exact le_top
  set a := (potentialNorm γ V).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hE : ∀ f ∈ testFunctions, f ≠ 0 → -(energy V f / massSq f) ≤ C * a ^ (1 / γ) := by
    intro f hf hf0
    have hpos := massSq_pos_of_mem hf hf0
    have h := hCf V hVm hV0 hP f hf
    rw [← neg_div, div_le_iff₀ hpos, energy]
    change -(gradSq f - _) ≤ _
    linarith
  calc kSq V j ^ γ ≤ ENNReal.ofReal (C * a ^ (1 / γ)) ^ γ :=
        ENNReal.rpow_le_rpow (kSq_le_ofReal hE hj) hγ.le
    _ = ENNReal.ofReal (C ^ γ) * potentialNorm γ V := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ.le,
          Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul ha,
          one_div_mul_cancel hγ.ne', Real.rpow_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hP]

/-- `L_N ≤ N · C_γ`. -/
theorem exists_L_le {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N, L N γ ≤ N * C := by
  obtain ⟨C, hC, hCf⟩ := exists_kSq_rpow_le hγ
  refine ⟨C, hC, fun N => iSup₂_le fun V hV => ?_⟩
  refine ENNReal.div_le_of_le_mul ?_
  calc momentSum N γ V ≤ ∑ _j ∈ Finset.range N, C * potentialNorm γ V :=
        Finset.sum_le_sum fun j _ => hCf V hV.1 hV.2.1 (j + 1) (by omega)
    _ = N * C * potentialNorm γ V := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- `L_N < ∞` for all `N` and `γ > 0`. -/
theorem L_ne_top {γ : ℝ} (hγ : 0 < γ) (N : ℕ) : L N γ ≠ ⊤ := by
  obtain ⟨C, hC, hCf⟩ := exists_L_le hγ
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hC) (hCf N)

end LTFixedRank
