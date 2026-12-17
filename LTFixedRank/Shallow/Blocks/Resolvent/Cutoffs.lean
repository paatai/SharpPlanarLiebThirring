import LTFixedRank.Analysis.H1
import LTFixedRank.Analysis.Cutoff

/-!
# The two cutoffs of the interior estimate (interface)

For a disc `B(X, A)`: `χ = 1` on `B̄(X, A)`, supported in `B(X, 3A)`, with `|∇χ| ≤ K/A`,
`|Δχ| ≤ K/A²` and derivatives vanishing off the shell `A ≤ |x - X| ≤ 3A`; `η = 1` with `∇η = 0`
on that shell, `η = 0` on `B(X, A/2)`, supported in `B(X, 4A)`, `|∇η| ≤ K/A`. The constant `K`
does not depend on `X` and `A` (dilation and translation of fixed profiles).
-/

open MeasureTheory Metric Filter Topology
open scoped Laplacian

noncomputable section

namespace LTFixedRank

namespace Cutoffs

theorem norm_gradient_eq (f : Plane → ℝ) (x : Plane) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

theorem gradient_eq_zero_of_eventuallyEq {f : Plane → ℝ} {x : Plane} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : gradient f x = 0 := by
  rw [h.gradient_eq]; exact gradient_fun_const x c

theorem laplacian_eq_zero_of_eventuallyEq {f : Plane → ℝ} {x : Plane} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : Δ f x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
  simp

theorem norm_smul_sub {A : ℝ} (hA : 0 < A) (x X : Plane) : ‖A⁻¹ • (x - X)‖ = ‖x - X‖ / A := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA.le), inv_mul_eq_div]

theorem bump_one {r : ℝ} (b : ContDiffBump (0 : Plane)) (hb : b.rIn = r) {y : Plane}
    (hy : ‖y‖ ≤ r) : b y = 1 :=
  b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hb]; exact hy)

theorem bump_zero {R : ℝ} (b : ContDiffBump (0 : Plane)) (hb : b.rOut = R) {y : Plane}
    (hy : R ≤ ‖y‖) : b y = 0 :=
  b.zero_of_le_dist (by rw [dist_zero_right, hb]; exact hy)

theorem exists_cutoffs : ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Plane) (A : ℝ), 0 < A →
    ∃ χ η : Plane → ℝ, χ ∈ testFunctions ∧ η ∈ testFunctions ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ closedBall X A, χ x = 1) ∧ tsupport χ ⊆ ball X (3 * A) ∧
      (∀ x, ‖gradient χ x‖ ≤ K / A) ∧ (∀ x, |Δ χ x| ≤ K / A ^ 2) ∧ Continuous (Δ χ) ∧
      (∀ x, (gradient χ x ≠ 0 ∨ Δ χ x ≠ 0) → A ≤ ‖x - X‖ ∧ ‖x - X‖ ≤ 3 * A) ∧
      (∀ x, A ≤ ‖x - X‖ → ‖x - X‖ ≤ 3 * A → η x = 1 ∧ gradient η x = 0) ∧
      (∀ x ∈ ball X (A / 2), η x = 0) ∧ tsupport η ⊆ ball X (4 * A) ∧
      (∀ x, ‖gradient η x‖ ≤ K / A) := by
  let b₁ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, by norm_num⟩
  let c₁ : ContDiffBump (0 : Plane) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let c₂ : ContDiffBump (0 : Plane) := ⟨7 / 2, 19 / 5, by norm_num, by norm_num⟩
  set β : Plane → ℝ := fun y => b₁ y
  set θ : Plane → ℝ := fun y => c₂ y - c₁ y
  have hβmem : β ∈ testFunctions := ⟨b₁.contDiff, b₁.hasCompactSupport⟩
  have hθmem : θ ∈ testFunctions :=
    testFunctions.sub_mem ⟨c₂.contDiff, c₂.hasCompactSupport⟩ ⟨c₁.contDiff, c₁.hasCompactSupport⟩
  obtain ⟨K₁, hK₁, hgβ, hlβ⟩ := exists_bound_cutoff hβmem
  obtain ⟨K₂, hK₂, hgθ, -⟩ := exists_bound_cutoff hθmem
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, fun X A hA => ?_⟩
  set χ := rescaleFn β X A
  set η := rescaleFn θ X A
  have hχmem : χ ∈ testFunctions := rescale_mem hβmem X hA
  have hηmem : η ∈ testFunctions := rescale_mem hθmem X hA
  have hχ : ∀ y, χ y = b₁ (A⁻¹ • (y - X)) := fun y => rfl
  have hη : ∀ y, η y = c₂ (A⁻¹ • (y - X)) - c₁ (A⁻¹ • (y - X)) := fun y => rfl
  have hn := norm_smul_sub hA
  -- values of the profiles in terms of `‖y - X‖`
  have hχ1 : ∀ y, ‖y - X‖ ≤ A → χ y = 1 := fun y hy => by
    rw [hχ]; refine bump_one b₁ (r := 1) rfl ?_
    rw [hn, div_le_one hA]; exact hy
  have hχ0 : ∀ y, 2 * A ≤ ‖y - X‖ → χ y = 0 := fun y hy => by
    rw [hχ]; refine bump_zero b₁ (R := 2) rfl ?_
    rw [hn, le_div_iff₀ hA]; linarith
  have hc₁0 : ∀ y, 3 * A / 4 ≤ ‖y - X‖ → c₁ (A⁻¹ • (y - X)) = 0 := fun y hy => by
    refine bump_zero c₁ (R := 3 / 4) rfl ?_
    rw [hn, le_div_iff₀ hA]; linarith
  have hc₁1 : ∀ y, ‖y - X‖ ≤ A / 2 → c₁ (A⁻¹ • (y - X)) = 1 := fun y hy => by
    refine bump_one c₁ (r := 1 / 2) rfl ?_
    rw [hn, div_le_iff₀ hA]; linarith
  have hc₂1 : ∀ y, ‖y - X‖ ≤ 7 * A / 2 → c₂ (A⁻¹ • (y - X)) = 1 := fun y hy => by
    refine bump_one c₂ (r := 7 / 2) rfl ?_
    rw [hn, div_le_iff₀ hA]; linarith
  have hc₂0 : ∀ y, 19 * A / 5 ≤ ‖y - X‖ → c₂ (A⁻¹ • (y - X)) = 0 := fun y hy => by
    refine bump_zero c₂ (R := 19 / 5) rfl ?_
    rw [hn, le_div_iff₀ hA]; linarith
  have hsuppχ : tsupport χ ⊆ closedBall X (2 * A) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra h; push Not at h
    exact hy (hχ0 y h.le)
  have hsuppη : tsupport η ⊆ closedBall X (19 * A / 5) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra h; push Not at h
    apply hy
    rw [hη, hc₂0 y h.le, hc₁0 y (by linarith)]; ring
  have hηshell : ∀ y, 3 * A / 4 < ‖y - X‖ → ‖y - X‖ < 7 * A / 2 → η =ᶠ[𝓝 y] fun _ => 1 := by
    intro y h1 h2
    have hopen : IsOpen {z : Plane | 3 * A / 4 < ‖z - X‖ ∧ ‖z - X‖ < 7 * A / 2} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with z hz
    rw [hη, hc₂1 z hz.2.le, hc₁0 z hz.1.le]; ring
  have hgrad : ∀ (θ' : Plane → ℝ) (hθ' : θ' ∈ testFunctions) (K' : ℝ),
      (∀ y, ‖fderiv ℝ θ' y‖ ≤ K') → ∀ y, ‖gradient (rescaleFn θ' X A) y‖ ≤ K' / A := by
    intro θ' hθ' K' hK' y
    rw [norm_gradient_eq, norm_fderiv_rescale (hθ'.1.differentiable (by simp)) X hA,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hK' _) hA.le
  refine ⟨χ, η, hχmem, hηmem, fun y => ⟨b₁.nonneg, b₁.le_one⟩, fun y => ?_, fun y hy => ?_,
    hsuppχ.trans (closedBall_subset_ball (by linarith)), fun y => ?_, fun y => ?_, ?_,
    fun y hy => ?_, fun y h1 h2 => ?_, fun y hy => ?_,
    hsuppη.trans (closedBall_subset_ball (by linarith)), fun y => ?_⟩
  · -- `0 ≤ η ≤ 1`
    rw [hη]
    by_cases hy : ‖y - X‖ < 3 * A / 4
    · rw [hc₂1 y (by linarith)]
      exact ⟨by linarith [c₁.le_one (x := A⁻¹ • (y - X))], by linarith [c₁.nonneg (x := A⁻¹ • (y - X))]⟩
    · push Not at hy
      rw [hc₁0 y hy, sub_zero]
      exact ⟨c₂.nonneg, c₂.le_one⟩
  · exact hχ1 y (by rwa [mem_closedBall, dist_eq_norm] at hy)
  · exact (hgrad β hβmem K₁ hgβ y).trans (div_le_div_of_nonneg_right (le_max_left _ _) hA.le)
  · rw [laplacian_rescale (hβmem.1.of_le (by simp)) X A y, abs_mul, abs_of_nonneg (by positivity),
      inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hlβ _).trans (le_max_left _ _)) (by positivity)
  · exact continuous_laplacian (hχmem.1.of_le (by simp))
  · by_contra hcon
    rw [not_and_or] at hcon
    push Not at hcon
    rcases hcon with hlt | hgt
    · have hev : χ =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball X A by
          rw [mem_ball, dist_eq_norm]; exact hlt)] with z hz
        rw [mem_ball, dist_eq_norm] at hz
        exact hχ1 z hz.le
      rcases hy with h | h
      · exact h (gradient_eq_zero_of_eventuallyEq hev)
      · exact h (laplacian_eq_zero_of_eventuallyEq hev)
    · have hnot : y ∉ tsupport χ := fun hm => by
        have := hsuppχ hm
        rw [mem_closedBall, dist_eq_norm] at this; linarith
      have hev : χ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rcases hy with h | h
      · exact h (gradient_eq_zero_of_eventuallyEq hev)
      · exact h (laplacian_eq_zero_of_eventuallyEq hev)
  · have hev := hηshell y (by linarith) (by linarith)
    exact ⟨hev.eq_of_nhds, gradient_eq_zero_of_eventuallyEq hev⟩
  · rw [mem_ball, dist_eq_norm] at hy
    rw [hη, hc₂1 y (by linarith), hc₁1 y hy.le]; ring
  · exact (hgrad θ hθmem K₂ hgθ y).trans (div_le_div_of_nonneg_right (le_max_right _ _) hA.le)

end Cutoffs

end LTFixedRank
