import LTFixedRank.Shallow.Blocks.Resolvent.InteriorCore
import LTFixedRank.Shallow.Blocks.Resolvent.DirichletGap
import LTFixedRank.Shallow.Blocks.Resolvent.Cutoffs
import LTFixedRank.Shallow.Blocks.Resolvent.Shell

/-!
# The resolvent on one component disc (deterministic form)

`disc_bound`: for a background `V` dominating a component potential `W_c` whose deep states and
neutral bound give the Dirichlet gap on `B(X, 4A)`, with `V ≤ W_c + δ` on `B(X, 4A)`, `V` form-small
near the shell, `Y` off the disc and the kernel of `V` dominated by `2 G_u` across the shell:
`∫_{B̄(X,A)} |u R_u^V(√Y ψ)|² ≤ (u C (A √M + 8 √C₀ A (1 + log₊(1/(4uA))) √(∫Y)) ‖ψ‖)²`.
-/

open MeasureTheory Metric Real
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace DiscBound

open CutoffH1 Interior

variable {V W : Plane → ℝ}

/-- `∫ V f² ≤ ∫ W f² + δ ‖f‖²` on `H¹₀(B(x₀, R))` when `V ≤ W + δ` a.e. on the disc. -/
theorem formV_le_add (hV : FormBounded V) (hW : FormBounded W) {x₀ : Plane} {R δ : ℝ}
    (h : ∀ᵐ x ∂volume, x ∈ ball x₀ R → V x ≤ W x + δ) {f : H1}
    (hf : f ∈ H10 x₀ R) : formV V f f ≤ formV W f f + δ * ‖toL2 f‖ ^ 2 := by
  rw [formV_apply hV, formV_apply hW, Interior.norm_sq_eq_integral_L2, ← integral_const_mul,
    ← integral_add (hW.1 f f) ((Interior.integrable_sq_L2 _).const_mul _)]
  refine integral_mono_ae (hV.1 f f) ((hW.1 f f).add ((Interior.integrable_sq_L2 _).const_mul _)) ?_
  filter_upwards [h, DirichletSolve.ae_eq_zero_of_mem_H10 hf] with x h1 h2
  by_cases hx : x ∈ ball x₀ R
  · have := h1 hx
    have hsq : 0 ≤ toL2 f x * toL2 f x := mul_self_nonneg _
    nlinarith
  · simp [h2 hx]

theorem lintegral_sq_eq (h : L2) : ∫⁻ x, ‖(h : Plane → ℝ) x‖ₑ ^ 2 = ENNReal.ofReal (‖h‖ ^ 2) := by
  rw [Interior.norm_sq_eq_integral_L2, ofReal_integral_eq_lintegral_ofReal
    (Interior.integrable_sq_L2 h) (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem lintegral_sqrt_mul_le {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYint : Integrable Y) {ψ : Plane → ℝ} (hψm : AEMeasurable ψ volume) (hψ : MemLp ψ 2) :
    ∫⁻ x, ‖Real.sqrt (Y x) * ψ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (∫ x, Y x) * Real.sqrt (∫ x, ψ x ^ 2)) := by
  have h := lintegral_mul_le_two (μ := volume) (hYm.sqrt.eNorm.aemeasurable) hψm.eNorm
  have e1 : ∫⁻ x, ‖Real.sqrt (Y x)‖ₑ ^ 2 = ENNReal.ofReal (∫ x, Y x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hYint (Filter.Eventually.of_forall hY0)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (hY0 x)]
  have hψ2 : Integrable fun x => ψ x ^ 2 := (memLp_two_iff_integrable_sq hψm.aestronglyMeasurable).1 hψ
  have e2 : ∫⁻ x, ‖ψ x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ψ x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hψ2 (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ∫⁻ x, ‖Real.sqrt (Y x) * ψ x‖ₑ = ∫⁻ x, ‖Real.sqrt (Y x)‖ₑ * ‖ψ x‖ₑ := by
        simp_rw [eNorm_mul]
    _ ≤ _ := h
    _ = _ := by
        rw [e1, e2, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hY0) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hY0) _), ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]

theorem scalar_deep {u s A : ℝ} (hu : 0 ≤ u) (hA : 0 < A) (hsA : 16 ≤ s ^ 2 * A ^ 2) (huA : u * A ≤ 1 / 4) :
    u ^ 2 - s ^ 2 / 8 ≤ -(1 / 512 / A ^ 2) := by
  have hA2 : 0 < A ^ 2 := by positivity
  have huA0 : 0 ≤ u * A := mul_nonneg hu hA.le
  have hu2 : u ^ 2 * A ^ 2 ≤ 1 / 16 := by nlinarith
  have : (u ^ 2 - s ^ 2 / 8) * A ^ 2 ≤ -(1 / 512) := by nlinarith
  rw [div_div, neg_div' , le_div_iff₀ (by positivity : (0:ℝ) < 512 * A ^ 2)]
  nlinarith

theorem scalar_gap {δ A : ℝ} (hA : 0 < A) (hδA : δ * A ^ 2 ≤ 1 / 1024) :
    1 / 512 / A ^ 2 + δ ≤ 1 / (16 * (4 * A) ^ 2) := by
  have hA2 : 0 < A ^ 2 := by positivity
  have e1 : 1 / 512 / A ^ 2 = (1 / 512) / A ^ 2 := rfl
  have e2 : 1 / (16 * (4 * A) ^ 2) = (1 / 256) / A ^ 2 := by field_simp; ring
  have hδ : δ ≤ (1 / 1024) / A ^ 2 := by rw [le_div_iff₀ hA2]; linarith
  rw [e2]
  calc 1 / 512 / A ^ 2 + δ ≤ 1 / 512 / A ^ 2 + 1 / 1024 / A ^ 2 := by linarith
    _ ≤ 1 / 256 / A ^ 2 := by rw [← add_div]; gcongr; norm_num

set_option maxHeartbeats 800000 in
/-- The shell bound for the resolvent field: on a set `S` inside the annulus
`A ≤ |x - X| ≤ 3A`, where the kernel of `V` is dominated by `2 G_u`. -/
theorem shell_F_bound {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hV : BSData γ V)
    (hV1 : Integrable V) (hY : BSData γ Y) (hYint : Integrable Y) {u : ℝ} (hu : 0 < u)
    (hgap : NoEigenAt V u) {X : Plane} {A : ℝ} (hA : 0 < A) {S : Set Plane}
    (hS : ∀ x ∈ S, A ≤ ‖x - X‖ ∧ ‖x - X‖ ≤ 3 * A)
    (hdom : ∀ᵐ p ∂(volume.prod volume), A < ‖p.1 - X‖ → ‖p.1 - X‖ < 4 * A → Y p.2 ≠ 0 →
      |resolventKernel V u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hshell : ∀ R : ℝ, 0 < R → ∀ (c : Plane) (φ : Plane → ℝ≥0∞),
      Measurable φ → ∀ (Γ : Plane → Plane → ℝ) (F : Plane → ℝ),
      (∀ᵐ x ∂volume, x ∈ ball c R → ‖F x‖ₑ ≤ ∫⁻ y, ‖Γ x y‖ₑ * φ y) →
      (∀ᵐ p ∂(volume.prod volume), p.1 ∈ ball c R → φ p.2 ≠ 0 →
        |Γ p.1 p.2| ≤ freeKernel u (p.1 - p.2)) →
      ∫⁻ x in ball c R, ‖F x‖ₑ ^ 2 ≤
        ENNReal.ofReal (C₀ * (R * (1 + max 0 (log (1 / (u * R))))) ^ 2) * (∫⁻ y, φ y) ^ 2)
    (ψ : L2) (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) {w : H1}
    (hw : toL2 w = resolvent V u (hψ.toLp _)) :
    ∫⁻ x, S.indicator (fun x => ‖toL2 w x‖ₑ ^ 2) x ≤
      ENNReal.ofReal ((2 * Real.sqrt C₀ * (4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))) *
        Real.sqrt (∫ x, Y x) * ‖ψ‖) ^ 2) := by
  obtain ⟨hΓ, hR⟩ := kernelOp_resolventKernel hγ hV.2.2 hV1 hV.1 hV.2.1 hu hgap
  set Γ := resolventKernel V u
  set g : L2 := hψ.toLp _
  have hFk : (toL2 w : Plane → ℝ) =ᵐ[volume] kernelApply volume Γ g := by
    rw [hw, ← hR]; exact kernelOp_ae_eq hΓ g
  have hψm := Lp.aestronglyMeasurable ψ
  set ψ' := hψm.mk
  have hψ'm : Measurable ψ' := hψm.stronglyMeasurable_mk.measurable
  have hψψ' : (ψ : Plane → ℝ) =ᵐ[volume] ψ' := hψm.ae_eq_mk
  have hg : (g : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (Y y) * ψ' y := by
    filter_upwards [MemLp.coeFn_toLp hψ, hψψ'] with y h1 h2; rw [h1, h2]
  set φ : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal 2 * ‖Real.sqrt (Y y) * ψ' y‖ₑ
  have hφm : Measurable φ := measurable_const.mul (hY.1.sqrt.mul hψ'm).eNorm
  set S' : Set Plane := {x | A < ‖x - X‖ ∧ ‖x - X‖ < 4 * A}
  classical
  set Γ' : Plane → Plane → ℝ := fun x y => if x ∈ S' then Γ x y / 2 else 0
  set F' : Plane → ℝ := S'.indicator (toL2 w)
  have h1 : ∀ᵐ x ∂volume, x ∈ ball X (4 * A) → ‖F' x‖ₑ ≤ ∫⁻ y, ‖Γ' x y‖ₑ * φ y := by
    filter_upwards [hFk] with x hx _
    by_cases hxS : x ∈ S'
    · simp only [F', Set.indicator_of_mem hxS, Γ', hxS, ↓reduceIte]
      rw [hx, kernelApply]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      refine lintegral_congr_ae ?_
      filter_upwards [hg] with y hy
      rw [hy, eNorm_mul, Real.eNorm_eq_ofReal_abs (Γ x y / 2), abs_div, abs_two,
        Real.eNorm_eq_ofReal_abs (Γ x y)]
      simp only [φ]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ two_ne_zero]
    · simp [F', Set.indicator_of_notMem hxS]
  have h2 : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ ball X (4 * A) → φ p.2 ≠ 0 →
      |Γ' p.1 p.2| ≤ freeKernel u (p.1 - p.2) := by
    filter_upwards [hdom] with p hp _ hφ
    by_cases hS' : p.1 ∈ S'
    · simp only [Γ', hS', ↓reduceIte]
      have hY0 : Y p.2 ≠ 0 := fun h0 => hφ (by simp [φ, h0])
      have := hp hS'.1 hS'.2 hY0
      rw [abs_div, abs_two, div_le_iff₀ two_pos]; linarith
    · simp only [Γ', hS', ↓reduceIte, abs_zero]; exact freeKernel_nonneg _ _
  have hsh := hshell (4 * A) (by positivity) X φ hφm Γ' F' h1 h2
  -- compare the shell integral with the integral over the ball
  have hnull : volume (Metric.sphere X A) = 0 := Measure.addHaar_sphere volume X A
  have hle : ∫⁻ x, S.indicator (fun x => ‖toL2 w x‖ₑ ^ 2) x ≤ ∫⁻ x in ball X (4 * A), ‖F' x‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono_ae ?_
    have hsph : ∀ᵐ x ∂volume, x ∉ Metric.sphere X A := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hsph] with x hx
    by_cases hxS : x ∈ S
    · obtain ⟨hl, hr⟩ := hS x hxS
      have hne : ‖x - X‖ ≠ A := fun h => hx (by rw [mem_sphere, dist_eq_norm]; exact h)
      have hl' : A < ‖x - X‖ := lt_of_le_of_ne hl (Ne.symm hne)
      have hS'x : x ∈ S' := ⟨hl', by linarith⟩
      have hB : x ∈ ball X (4 * A) := by rw [mem_ball, dist_eq_norm]; linarith
      rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hB]
      simp [F', Set.indicator_of_mem hS'x]
    · rw [Set.indicator_of_notMem hxS]; exact zero_le
  -- the mass of the source
  have hφint : ∫⁻ y, φ y ≤ ENNReal.ofReal (2 * (Real.sqrt (∫ x, Y x) * ‖ψ‖)) := by
    have hm' : Measurable fun y => ‖Real.sqrt (Y y) * ψ' y‖ₑ := (hY.1.sqrt.mul hψ'm).eNorm
    rw [show (∫⁻ y, φ y) = ENNReal.ofReal 2 * ∫⁻ y, ‖Real.sqrt (Y y) * ψ' y‖ₑ from
      lintegral_const_mul _ hm']
    have hψ'2 : MemLp ψ' 2 := (Lp.memLp ψ).ae_eq hψψ'
    have hnorm : Real.sqrt (∫ x, ψ' x ^ 2) = ‖ψ‖ := by
      rw [← Real.sqrt_sq (norm_nonneg ψ), Interior.norm_sq_eq_integral_L2]
      congr 1
      exact integral_congr_ae (by filter_upwards [hψψ'] with x hx; rw [hx])
    have := lintegral_sqrt_mul_le hY.1 hY.2.1 hYint hψ'm.aemeasurable hψ'2
    rw [hnorm] at this
    calc ENNReal.ofReal 2 * ∫⁻ y, ‖Real.sqrt (Y y) * ψ' y‖ₑ
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (∫ x, Y x) * ‖ψ‖) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]
  refine hle.trans (hsh.trans ?_)
  set L := 4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))
  have hL : 0 ≤ L := by positivity
  calc ENNReal.ofReal (C₀ * L ^ 2) * (∫⁻ y, φ y) ^ 2
      ≤ ENNReal.ofReal (C₀ * L ^ 2) * ENNReal.ofReal (2 * (Real.sqrt (∫ x, Y x) * ‖ψ‖)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [mul_pow, Real.sq_sqrt hC₀.le]
        ring

set_option maxHeartbeats 1600000 in
/-- **The resolvent on one disc.** -/
theorem disc_bound {γ : ℝ} (hγ : 0 < γ) {Y Wc : Plane → ℝ} (hV : BSData γ V)
    (hV1 : Integrable V) (hY : BSData γ Y) (hYint : Integrable Y) (hWc : BSData γ Wc) {u : ℝ} (hu : 0 < u)
    (hgap : NoEigenAt V u) {X : Plane} {A s δ M K : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {h0 : ℕ}
    (hdeepC : ∃ N : Submodule ℝ H1, N ≤ H10 X (4 * A) ∧ Module.finrank ℝ N = h0 ∧
      ∀ f ∈ N, ‖grad f‖ ^ 2 - formV Wc f f ≤ -(s ^ 2 / 8) * ‖toL2 f‖ ^ 2)
    (hsA : 16 ≤ s ^ 2 * A ^ 2) (huA : u * A ≤ 1 / 4)
    (hgapC : ∀ F : Submodule ℝ H1, F ≤ H10 X (4 * A) → Module.finrank ℝ F = h0 + 1 →
      ∃ f ∈ F, f ≠ 0 ∧ 1 / (16 * (4 * A) ^ 2) * ‖toL2 f‖ ^ 2 ≤ ‖grad f‖ ^ 2 - formV Wc f f)
    (hWcV : ∀ x, Wc x ≤ V x) (hδA : δ * A ^ 2 ≤ 1 / 1024)
    (hloc : ∀ᵐ x ∂volume, x ∈ ball X (4 * A) → V x ≤ Wc x + δ)
    (hVsh : ∀ g : H1, (∀ᵐ x ∂volume, (x ∈ ball X (A / 2) ∨ x ∉ ball X (4 * A)) → toL2 g x = 0) →
      formV V g g ≤ 3 / 8 * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2))
    (hYM : ∀ g : H1, formV Y g g ≤ M * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / A ^ 2))
    (hYdisc : ∀ x, Y x ≠ 0 → A < ‖x - X‖)
    (hdom : ∀ᵐ p ∂(volume.prod volume), A < ‖p.1 - X‖ → ‖p.1 - X‖ < 4 * A → Y p.2 ≠ 0 →
      |resolventKernel V u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2))
    (hcut : ∃ χ η : Plane → ℝ, χ ∈ testFunctions ∧ η ∈ testFunctions ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ closedBall X A, χ x = 1) ∧ tsupport χ ⊆ ball X (3 * A) ∧
      (∀ x, ‖gradient χ x‖ ≤ K / A) ∧ (∀ x, |Δ χ x| ≤ K / A ^ 2) ∧ Continuous (Δ χ) ∧
      (∀ x, (gradient χ x ≠ 0 ∨ Δ χ x ≠ 0) → A ≤ ‖x - X‖ ∧ ‖x - X‖ ≤ 3 * A) ∧
      (∀ x, A ≤ ‖x - X‖ → ‖x - X‖ ≤ 3 * A → η x = 1 ∧ gradient η x = 0) ∧
      (∀ x ∈ ball X (A / 2), η x = 0) ∧ tsupport η ⊆ ball X (4 * A) ∧
      (∀ x, ‖gradient η x‖ ≤ K / A))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hshell : ∀ R : ℝ, 0 < R → ∀ (c : Plane) (φ : Plane → ℝ≥0∞),
      Measurable φ → ∀ (Γ : Plane → Plane → ℝ) (F : Plane → ℝ),
      (∀ᵐ x ∂volume, x ∈ ball c R → ‖F x‖ₑ ≤ ∫⁻ y, ‖Γ x y‖ₑ * φ y) →
      (∀ᵐ p ∂(volume.prod volume), p.1 ∈ ball c R → φ p.2 ≠ 0 →
        |Γ p.1 p.2| ≤ freeKernel u (p.1 - p.2)) →
      ∫⁻ x in ball c R, ‖F x‖ₑ ^ 2 ≤
        ENNReal.ofReal (C₀ * (R * (1 + max 0 (log (1 / (u * R))))) ^ 2) * (∫⁻ y, φ y) ^ 2)
    (ψ : L2) (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) :
    ∫⁻ x in closedBall X A, ‖u * (resolvent V u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((u * interiorConst (1 / 512) K * (A * Real.sqrt M +
        2 * Real.sqrt C₀ * (4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))) *
          Real.sqrt (∫ x, Y x)) * ‖ψ‖) ^ 2) := by
  obtain ⟨χ, η, hχ, hη, hχ01, hη01, hχ1, hχsupp3, hχg, hχl, hΔc, hχsh, hηsh, hη0, hηsupp,
    hηg⟩ := hcut
  have hA2 : 0 < A ^ 2 := by positivity
  have hVok : SqrtMulOK V := hV.sqrtMulOK hγ
  have hWcok : SqrtMulOK Wc := hWc.sqrtMulOK hγ
  have hχsupp : tsupport χ ⊆ ball X (4 * A) := hχsupp3.trans (ball_subset_ball (by linarith))
  -- the deep subspace and the gap for `-Δ - V + u²` on the Dirichlet disc
  have hdeep : ∃ N : Submodule ℝ H1, N ≤ H10 X (4 * A) ∧ Module.finrank ℝ N = h0 ∧
      ∀ f ∈ N, innerU u f f - formV V f f ≤ -(1 / 512 / A ^ 2) * ‖toL2 f‖ ^ 2 := by
    obtain ⟨N, hN, hNd, hNf⟩ := hdeepC
    refine ⟨N, hN, hNd, fun f hf => ?_⟩
    have h1 := hNf f hf
    have h2 := formV_self_mono hVok hWcok hWcV f
    rw [innerU_self]
    have h3 := scalar_deep hu.le hA hsA huA
    nlinarith [sq_nonneg ‖toL2 f‖]
  have hgapD : ∀ F : Submodule ℝ H1, F ≤ H10 X (4 * A) → Module.finrank ℝ F = h0 + 1 →
      ∃ f ∈ F, f ≠ 0 ∧ 1 / 512 / A ^ 2 * ‖toL2 f‖ ^ 2 ≤ innerU u f f - formV V f f := by
    intro F hF hdim
    obtain ⟨f, hfF, hf0, hf⟩ := hgapC F hF hdim
    refine ⟨f, hfF, hf0, ?_⟩
    have h2 := formV_le_add hVok.2.2 hWcok.2.2 hloc (hF hfF)
    rw [innerU_self]
    have h3 := scalar_gap hA hδA
    nlinarith [sq_nonneg ‖toL2 f‖, sq_nonneg u]
  -- form bounds near the shell
  have hWη : ∀ f : H1, formV V (mulH1 hη f) (mulH1 hη f) ≤
      3 / 8 * (‖grad (mulH1 hη f)‖ ^ 2 + ‖toL2 (mulH1 hη f)‖ ^ 2 / A ^ 2) := fun f => by
    refine hVsh _ ?_
    filter_upwards [toL2_mulH1 hη f] with x hx hxs
    rw [hx]
    rcases hxs with hx1 | hx1
    · rw [hη0 x hx1, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx1 (hηsupp h)), zero_mul]
  have hYη : ∀ x, Y x ≠ 0 → χ x ≠ 0 → η x = 1 := fun x hYx hχx => by
    have h1 := hYdisc x hYx
    have h2 : x ∈ ball X (3 * A) := hχsupp3 (subset_tsupport _ hχx)
    rw [mem_ball, dist_eq_norm] at h2
    exact (hηsh x h1.le h2.le).1
  -- the full-plane weak solution
  obtain ⟨w, hw1, hw2⟩ := resolvent_spec hγ hV.2.2 hV.1 hV.2.1 hu hgap (hψ.toLp _)
  set B := 2 * Real.sqrt C₀ * (4 * A * (1 + max 0 (log (1 / (u * (4 * A)))))) *
    Real.sqrt (∫ x, Y x) * ‖ψ‖
  have hB : 0 ≤ B := by positivity
  have hFsh := shell_F_bound hγ hV hV1 hY hYint hu hgap hA (S := {x | gradient χ x ≠ 0 ∨ Δ χ x ≠ 0})
    (fun x hx => hχsh x hx) hdom hC₀ hshell ψ hψ hw1
  have hcore := Interior.interior_core hγ hV hY hA (by norm_num : (0 : ℝ) < 1 / 512) hK hM
    hdeep hgapD hχ hη hχ01 hη01 hχsupp hηsupp hχg hχl hΔc hηg
    (fun x hx => hηsh x (hχsh x hx).1 (hχsh x hx).2) hYη hWη (fun f => hYM _) ψ hψ hw2 hB hFsh
  -- the disc integral is controlled by `‖χ F‖`
  have hχw := toL2_mulH1 hχ w
  set c := interiorConst (1 / 512) K * (A * Real.sqrt M * ‖ψ‖ + B)
  have hc : 0 ≤ ‖toL2 (mulH1 hχ w)‖ := norm_nonneg _
  calc ∫⁻ x in closedBall X A, ‖u * (resolvent V u (hψ.toLp _) : Plane → ℝ) x‖ₑ ^ 2
      ≤ ∫⁻ x, ‖u * (toL2 (mulH1 hχ w) : Plane → ℝ) x‖ₑ ^ 2 := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono_ae ?_
        filter_upwards [hχw] with x hx
        by_cases hxB : x ∈ closedBall X A
        · rw [Set.indicator_of_mem hxB, hx, hχ1 x hxB, one_mul, ← hw1]
        · rw [Set.indicator_of_notMem hxB]; exact zero_le
    _ = ENNReal.ofReal ((u * ‖toL2 (mulH1 hχ w)‖) ^ 2) := by
        have e := lintegral_sq_eq (u • toL2 (mulH1 hχ w))
        rw [norm_smul, Real.norm_of_nonneg hu.le] at e
        rw [← e]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul u (toL2 (mulH1 hχ w))] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
        calc u * ‖toL2 (mulH1 hχ w)‖ ≤ u * c := mul_le_mul_of_nonneg_left hcore hu.le
          _ = _ := by simp only [c, B]; ring

end DiscBound

end LTFixedRank
