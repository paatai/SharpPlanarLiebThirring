import LTFixedRank.Analysis.GagliardoNirenberg
import LTFixedRank.Analysis.RankOne
import LTFixedRank.Basic.Price

/-!
# Lower bounds for `L₁` from a single test function

For a test function `f ≠ 0` put `N = ∫|f|^{2Q}`, `D = ∫|∇f|²`, `M = ∫f²` and
`V = β |f|^{2(Q-1)}` with `β = (D + M)/N`. Then `q_V(f) = D - βN = -M`, so `k₁² ≥ 1`, while
`∫V^p = β^p N`. Hence `L₁ ≥ N^{p-1}/(D+M)^p`, i.e.
`(∫|f|^{2Q})^{1/Q} ≤ L₁^{1/p} (‖∇f‖² + ‖f‖²)` — the sharp Gagliardo–Nirenberg inequality at
momentum one in the direction needed for `(scalar)`.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-! ### Scaling of the quadratic form -/

lemma fderiv_const_smul_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) (c : ℝ) (x : Plane) :
    fderiv ℝ (c • f) x = c • fderiv ℝ f x :=
  fderiv_const_smul ((hf.1.differentiable (by simp)).differentiableAt) c

lemma energy_smul_of_mem {V f : Plane → ℝ} (hf : f ∈ testFunctions) (c : ℝ) :
    energy V (c • f) = c ^ 2 * energy V f := by
  have h1 : ∫ x, ‖fderiv ℝ (c • f) x‖ ^ 2 = c ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    simp_rw [fderiv_const_smul_of_mem hf c, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul]
  have h2 : ∫ x, V x * (c • f) x ^ 2 = c ^ 2 * ∫ x, V x * f x ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext x
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  unfold energy; rw [h1, h2]; ring

lemma massSq_smul_left (f : Plane → ℝ) (c : ℝ) : massSq (c • f) = c ^ 2 * massSq f := by
  unfold massSq
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [integral_const_mul]

/-- `k₁² ≥ -q_V(f)/‖f‖²` for every nonzero test function `f`. -/
theorem ofReal_le_kSq_one {V f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) :
    ENNReal.ofReal (-(energy V f / massSq f)) ≤ kSq V 1 := by
  have hspan : Submodule.span ℝ {f} ≤ testFunctions := by
    rw [Submodule.span_le]; simpa using hf
  refine le_iSup₂_of_le (Submodule.span ℝ {f}) hspan (le_iSup_of_le (finrank_span_singleton h0) ?_)
  refine le_iInf₂ fun g hg => le_iInf fun hg0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
  have hc : c ≠ 0 := by rintro rfl; simp at hg0
  rw [energy_smul_of_mem hf, massSq_smul_left]
  have : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [mul_div_mul_left _ _ this]

/-! ### The test potential -/

variable {γ : ℝ}

lemma abs_rpow_mul_sq {t a : ℝ} (ha : 0 < a) :
    |t| ^ (2 * (a - 1)) * t ^ 2 = |t| ^ (2 * a) := by
  rw [← sq_abs t, ← rpow_two |t|, ← rpow_add' (abs_nonneg t) (by linarith)]
  ring_nf

lemma integrable_abs_rpow {f : Plane → ℝ} (hf : f ∈ testFunctions) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => |f x| ^ s) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (hf.1.continuous.abs).rpow_const fun _ => Or.inr hs.le
  · exact hf.2.comp_left (g := fun t : ℝ => |t| ^ s) (by simp [zero_rpow hs.ne'])

lemma integral_abs_rpow_pos {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) {s : ℝ}
    (hs : 0 < s) : 0 < ∫ x, |f x| ^ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  refine ((hf.1.continuous.abs).rpow_const fun _ => Or.inr hs.le).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := x) (hf.2.comp_left (g := fun t : ℝ => |t| ^ s) (by simp [zero_rpow hs.ne'])) (fun _ => by positivity) ?_
  exact (rpow_pos_of_pos (abs_pos.2 hx) s).ne'

/-- **GN quotient bound at momentum one.** For a nonzero test function `f`,
`L₁ ≥ N^{p-1} / (D + M)^p` with `N = ∫|f|^{2Q}`, `D = ‖∇f‖²`, `M = ‖f‖²`. -/
theorem L_one_ge_quotient (hγ : 0 < γ) {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) :
    ENNReal.ofReal ((∫ x, |f x| ^ (2 * Exps.Q γ)) ^ (Exps.p γ - 1) /
      (gradSq f + massSq f) ^ Exps.p γ) ≤ L 1 γ := by
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  set N := ∫ x, |f x| ^ (2 * Q)
  have hN : 0 < N := integral_abs_rpow_pos hf h0 (by linarith)
  have hM : 0 < massSq f := massSq_pos_of_mem hf h0
  have hD := gradSq_nonneg f
  set β := (gradSq f + massSq f) / N
  have hβ : 0 < β := by positivity
  set V : Plane → ℝ := fun x => β * |f x| ^ (2 * (Q - 1))
  have hVcont : Continuous V :=
    continuous_const.mul ((hf.1.continuous.abs).rpow_const fun _ => Or.inr (by linarith))
  have hVsupp : HasCompactSupport V :=
    hf.2.comp_left (g := fun t : ℝ => β * |t| ^ (2 * (Q - 1)))
      (by simp [zero_rpow (show 2 * (Q - 1) ≠ 0 by linarith)])
  have hV0 : ∀ x, 0 ≤ V x := fun x => by positivity
  -- `q_V(f) = -M`
  have hVf : ∫ x, V x * f x ^ 2 = β * N := by
    rw [← integral_const_mul]; congr 1; ext x
    simp only [V]; rw [mul_assoc, abs_rpow_mul_sq (by linarith : 0 < Q)]
  have henergy : energy V f = -massSq f := by
    unfold energy
    rw [hVf]
    change gradSq f - β * N = _
    simp only [β]; field_simp; ring
  have hk : 1 ≤ kSq V 1 := by
    have := ofReal_le_kSq_one (V := V) hf h0
    rwa [henergy, neg_div, neg_neg, div_self hM.ne', ENNReal.ofReal_one] at this
  -- `∫V^p = β^p N`
  have hVp : ∀ x, V x ^ (1 + γ) = β ^ p * |f x| ^ (2 * Q) := by
    intro x
    simp only [V]
    rw [mul_rpow hβ.le (by positivity), ← rpow_mul (abs_nonneg _)]
    congr 2
    have := Exps.Q_sub_one hγ
    have hg := Exps.gamma_mul_Q hγ
    simp only [Exps.p] at hg ⊢
    rw [this]; field_simp
    exact hg.symm
  have hint : Integrable (fun x => |f x| ^ (2 * Q)) := integrable_abs_rpow hf (by linarith)
  have hpot : potentialNorm γ V = ENNReal.ofReal (β ^ p * N) := by
    unfold potentialNorm
    simp_rw [hVp]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun x => by positivity)]
  -- admissibility
  have hadm : Admissible γ V := by
    refine ⟨hVcont.measurable, hV0, hVcont.memLp_of_hasCompactSupport hVsupp, ?_⟩
    intro hae
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
    have hpos : 0 < V x := mul_pos hβ (rpow_pos_of_pos (abs_pos.2 hx) _)
    have hopen : IsOpen {y | 0 < V y} := isOpen_lt continuous_const hVcont
    have hmeas : 0 < volume {y | 0 < V y} := hopen.measure_pos volume ⟨x, hpos⟩
    have : volume {y | 0 < V y} = 0 := by
      have h0' : volume {y | ¬ (V y = (0 : Plane → ℝ) y)} = 0 := ae_iff.1 hae
      exact measure_mono_null (fun y (hy : 0 < V y) => (show ¬ (V y = 0) from hy.ne')) h0'
    exact hmeas.ne' this
  -- conclude
  have hL : momentSum 1 γ V / potentialNorm γ V ≤ L 1 γ := le_iSup₂_of_le V hadm le_rfl
  refine le_trans ?_ hL
  have hm : 1 ≤ momentSum 1 γ V := by
    simp only [momentSum, Finset.sum_range_one, zero_add]
    exact ENNReal.one_le_rpow hk hγ
  calc ENNReal.ofReal (N ^ (p - 1) / (gradSq f + massSq f) ^ p)
      = 1 / potentialNorm γ V := by
        rw [hpot, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        simp only [β]
        rw [div_rpow (by positivity) hN.le, rpow_sub_one hN.ne']
        field_simp
    _ ≤ momentSum 1 γ V / potentialNorm γ V := by gcongr

/-- **`(scalar)` at momentum one**:
`(∫|f|^{2Q})^{1/Q} ≤ L₁^{1/p} (‖∇f‖² + ‖f‖²)` for every test function `f`. -/
theorem scalar_gn_one (hγ : 0 < γ) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (∫ x, |f x| ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤
      L1 γ ^ (1 / Exps.p γ) * (gradSq f + massSq f) := by
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  by_cases h0 : f = 0
  · subst h0
    simp [zero_rpow (show 2 * Q ≠ 0 by linarith)]
    rw [zero_rpow (by positivity)]
    exact mul_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)
      (add_nonneg (gradSq_nonneg _) (massSq_nonneg _))
  set N := ∫ x, |f x| ^ (2 * Q)
  have hN : 0 < N := integral_abs_rpow_pos hf h0 (by linarith)
  have hM : 0 < massSq f := massSq_pos_of_mem hf h0
  have hE : 0 < gradSq f + massSq f := by linarith [gradSq_nonneg f]
  have h := L_one_ge_quotient hγ hf h0
  have hLt := L_one_ne_top hγ
  have hreal : N ^ (p - 1) / (gradSq f + massSq f) ^ p ≤ L1 γ := by
    rw [L1, ← ENNReal.ofReal_le_iff_le_toReal hLt]; exact h
  -- take `1/p`-th powers: `N^{(p-1)/p} / (D+M) ≤ L₁^{1/p}`, and `(p-1)/p = 1/Q`
  have hexp : (p - 1) * (1 / p) = 1 / Q := by
    have := Exps.Q_sub_one hγ
    simp only [p, Q, Exps.p, Exps.Q] at *
    field_simp; ring
  have h2 := rpow_le_rpow (by positivity) hreal (show 0 ≤ 1 / p by positivity)
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul hN.le, ← rpow_mul hE.le, hexp,
    mul_one_div_cancel (by linarith : p ≠ 0), rpow_one, div_le_iff₀ hE] at h2
  exact h2

/-! ### Dilation to momentum `u` -/

lemma mem_testFunctions_comp_smul {f : Plane → ℝ} (hf : f ∈ testFunctions) {c : ℝ} (hc : c ≠ 0) :
    (fun x => f (c • x)) ∈ testFunctions :=
  ⟨hf.1.comp (contDiff_const_smul c), hf.2.comp_smul hc⟩

lemma integral_comp_smul_plane (h : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, h (c • x) = (c ^ 2)⁻¹ * ∫ x, h x := by
  rw [Measure.integral_comp_smul, finrank_plane, smul_eq_mul, abs_of_pos (by positivity)]

lemma gradSq_comp_smul (f : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    gradSq (fun x => f (c • x)) = gradSq f := by
  unfold gradSq
  simp_rw [fderiv_comp_smul (f := f) c, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_comp_smul_plane (fun y => ‖fderiv ℝ f y‖ ^ 2) hc]
  field_simp

lemma massSq_comp_smul (f : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    massSq (fun x => f (c • x)) = (c ^ 2)⁻¹ * massSq f := by
  unfold massSq; exact integral_comp_smul_plane (fun y => f y ^ 2) hc

/-- **`(scalar)`, dual form, at momentum `u`**:
`(∫|f|^{2Q})^{1/Q} ≤ (L₁/u^r)^{1/p} (‖∇f‖² + u² ‖f‖²)`. -/
theorem scalar_gn_proof (hγ : 0 < γ) {u : ℝ} (hu : 0 < u) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (∫ x, |f x| ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤
      (L1 γ / u ^ Exps.r γ) ^ (1 / Exps.p γ) * (gradSq f + u ^ 2 * massSq f) := by
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  set g : Plane → ℝ := fun x => f (u⁻¹ • x)
  have hg := scalar_gn_one hγ (mem_testFunctions_comp_smul hf (inv_ne_zero hu.ne'))
  have hN : ∫ x, |g x| ^ (2 * Q) = u ^ 2 * ∫ x, |f x| ^ (2 * Q) := by
    rw [integral_comp_smul_plane (fun y => |f y| ^ (2 * Q)) (inv_pos.2 hu), inv_pow, inv_inv]
  rw [hN, gradSq_comp_smul f (inv_pos.2 hu), massSq_comp_smul f (inv_pos.2 hu), inv_pow,
    inv_inv, mul_rpow (by positivity) (integral_nonneg fun _ => by positivity)] at hg
  have hL : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hur : (u ^ Exps.r γ) ^ (1 / p) = (u ^ 2) ^ (1 / Q) := by
    rw [← rpow_natCast, ← rpow_mul hu.le, ← rpow_mul hu.le]
    congr 1
    simp only [Exps.r, p, Q, Exps.p, Exps.Q]; push_cast; field_simp
  have hu2 : 0 < (u ^ 2) ^ (1 / Q) := by positivity
  rw [div_rpow hL (by positivity), hur, div_mul_eq_mul_div, le_div_iff₀ hu2]
  linarith [hg]

end LTFixedRank
