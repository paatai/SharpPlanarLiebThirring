import LTFixedRank.Screen.Component
import LTFixedRank.Screen.Joining.RowPath
import LTFixedRank.Screen.Joining.Scattering
import LTFixedRank.Screen.Joining.DiskAvg
import LTFixedRank.Screen.Joining.DiscKernel
import LTFixedRank.Screen.Joining.Rep1Seq

/-!
# Joining the components: the expansion `(rep1)` (interface)

Paper, Section 3.2. Physical coordinates with the testing momentum dilated to one. Component `i`
is a potential `W_i` supported in the disc `B(x_i, A_i)`, with depth `τ_i`; it satisfies the
single-component point-source formula and the scattering formula of Section 3.1 (translated to
its centre). Write `b_i(x) = K(|x - x_i|)`, `B_i = K(A_i)`, `K_{ij} = K(|x_i - x_j|)`. Under the
margins `(margins)`
`τ_i - B_i ≥ δ τ_i`, `B_i - max_{j ≠ i} K_{ij} ≥ δ τ_i`, `min_i τ_i → ∞`,
the kernel `Γ` of `W = Σ W_i` satisfies on the exterior `Ω` of the discs `(rep1)`:
`2πΓ = Φ - b(x)ᵀ H⁻¹ b(y) + o(Σ)`, with `Φ(x,y) = K(|x-y|)`, `H = diag τ + K` and
`Σ(x,y) = Σ_i b_i(x) b_i(y)/τ_i` (milestone P09). The definitions `ScreenOut` and `poleSum` of
the exterior bounds `(screenout)` live here; the theorem `screenout` is in `Screen/ScreenOut.lean`
(it also needs the repulsive comparison of `Screen/Repulsive.lean`).

Proved finite-dimensional and scalar parts (sorry-free):
* `Joining/Matrix.lean`: eigenvalues of `Z^{-1/2} H Z^{-1/2}` in `[δ/2, #discs]` and the weighted
  inverse bound `|(H⁻¹ e)_i| ≤ C s β_i/τ_i` under the margins (`MarginHyp`);
* `Joining/RowPath.lean`: `(rowpath)` in both forms from `(3g)`, and `b_j ≤ C K_ij` near centre `i`;
* `Joining/DiskAvg.lean`: `(diskavg)` (`diskavg`, closed-disc form `diskavg_closedBall`), the
  own-disc average `K(A) ± C` (`disc_own_avg`) and the other-disc average `(1 ± θ) K_ij`
  (`disc_other_avg`);
* `Joining/Scattering.lean`: the scattering system bootstrap (`ScatterHyp`), the centre amplitudes,
  `(rep1)` from an outgoing representation, and `screenout_of_rep1`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

/-- The pole sum `Σ(x,y) = Σ_i K(u|x - x_i|) K(u|y - x_i|) / τ_i`. -/
def poleSum {m : ℕ} (u : ℝ) (x₀ : Fin m → Plane) (τ : Fin m → ℝ) (x y : Plane) : ℝ :=
  ∑ i, besselK0 (u * ‖x - x₀ i‖) * besselK0 (u * ‖y - x₀ i‖) / τ i

/-- The exterior kernel bounds `(screenout)` for the kernel `Γ` on `Ω × Ω` (a.e.). -/
def ScreenOut (Γ : Plane → Plane → ℝ) (u : ℝ) (Ω : Set Plane) {m : ℕ} (x₀ : Fin m → Plane)
    (τ : Fin m → ℝ) (c C : ℝ) : Prop :=
  ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
    c * besselK0 (u * ‖p.1 - p.2‖) ≤ 2 * Real.pi * Γ p.1 p.2 ∧
    2 * Real.pi * Γ p.1 p.2 ≤ besselK0 (u * ‖p.1 - p.2‖) ∧
    c * poleSum u x₀ τ p.1 p.2 ≤ besselK0 (u * ‖p.1 - p.2‖) - 2 * Real.pi * Γ p.1 p.2 ∧
    besselK0 (u * ‖p.1 - p.2‖) - 2 * Real.pi * Γ p.1 p.2 ≤ C * poleSum u x₀ τ p.1 p.2

/-- The interaction matrix `K_ij = K(|x_i - x_j|)` off the diagonal, `K_ii = 0`. -/
def interMat {m : ℕ} (x₀ : Fin m → Plane) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖

/-- The matrix term `b(x)ᵀ H⁻¹ b(y)` of `(rep1)`, `H = diag τ + K`, `b_j(x) = K(|x - x_j|)`. -/
def rep1Term {m : ℕ} (x₀ : Fin m → Plane) (τ : Fin m → ℝ) (x y : Plane) : ℝ :=
  ∑ j, besselK0 ‖x - x₀ j‖ *
    Matrix.mulVec (marginH τ (interMat x₀))⁻¹ (fun l => besselK0 ‖y - x₀ l‖) j

/-- **`(rep1)`**: `2πΓ = Φ - b(x)ᵀH⁻¹b(y) + o(Σ)` on the exterior of the discs (milestone P09). -/
theorem rep1 (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) {m : ℕ} (W : ℕ → Fin m → Plane → ℝ)
    (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (hW : ∀ n i, Admissible (γ n) (W n i))
    (hsupp : ∀ n i x, W n i x ≠ 0 → ‖x - x₀ n i‖ ≤ A n i)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (hbdd : ∀ n i, ∃ M, ∀ x, W n i x ≤ M)
    (hgap : ∀ n, NoEigenAt (∑ i, W n i) 1) (hgapi : ∀ n i, NoEigenAt (W n i) 1)
    (hpoint : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      A n i ≤ ‖p.1 - x₀ n i‖ → A n i ≤ ‖p.2 - x₀ n i‖ →
      |2 * Real.pi * resolventKernel (W n i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i| ≤
        ε * besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i)
    (Cs : ℝ) (hscatter : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ R : ℝ, 16 * A n i ≤ R → R ≤ 1 →
      ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → R ≤ ‖z - x₀ n i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ n i‖ < R → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A n i ≤ ‖x - x₀ n i‖ →
        |scattered (W n i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ n i‖ * (∫ z, freeKernel 1 (x₀ n i - z) * f z) / τ n i| ≤
          (ε + Cs * Real.sqrt (τ n i) * A n i / R) * besselK0 ‖x - x₀ n i‖ * M / τ n i)
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin₀ : ∀ n i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ n i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ n i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      p.1 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ → p.2 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ →
      |2 * Real.pi * resolventKernel (∑ i, W n i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          rep1Term (x₀ n) (τ n) p.1 p.2| ≤ ε * poleSum 1 (x₀ n) (τ n) p.1 p.2 := by
  intro ε' hε'
  set C₁ := nearC
  set C₂ := rowC m
  set C₃ := invC m δ
  set κ := C₃ * C₂ + 1
  have hC₁ : 0 ≤ C₁ := nearC_nonneg
  have hC₂ : 0 ≤ C₂ := rowC_nonneg m
  have hC₃ : 0 ≤ C₃ := by
    simp only [C₃, invC, marginConst]
    exact mul_nonneg (chConst_nonneg _ (by linarith) _)
      (Finset.sum_nonneg fun k _ => pow_nonneg (by linarith [rowC_nonneg m]) _)
  have hκ : 1 ≤ κ := by simp only [κ]; nlinarith
  set Λ₁ := 2 * (C₁ * C₂ * (C₃ + κ))
  have hΛ₁ : 0 ≤ Λ₁ := by positivity
  set ε := min 1 (ε' / (2 * κ))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  set η := min (ε' / (2 * κ * (Λ₁ + 1))) (1 / (2 * (C₁ * C₂ * κ + 1)))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hq : C₁ * C₂ * (C₃ * C₂ + 1) * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (C₁ * C₂ * κ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ C₁ * C₂ * κ * η := by positivity
    nlinarith
  set ε₀ : ℝ := δ / (2 * (m + 1))
  set σ := min (1 / 256) (min (ε₀ / (10 * (otherConst + 1))) (η / (8 * (|Cs| + 1))))
  have hoc := otherConst_nonneg
  have hσ0 : 0 < σ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ 1 / 256 := min_le_left _ _
  have hσ2 : σ * (10 * (otherConst + 1)) ≤ ε₀ := by
    have h := (min_le_right (1 / 256) (min (ε₀ / (10 * (otherConst + 1)))
      (η / (8 * (|Cs| + 1))))).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; exact h
  have hσ3 : 8 * (|Cs| + 1) * σ ≤ η := by
    have h := (min_le_right (1 / 256) (min (ε₀ / (10 * (otherConst + 1)))
      (η / (8 * (|Cs| + 1))))).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hpt := eventually_all.2 fun i => hpoint i ε hε0
  have hsc := eventually_all.2 fun i => hscatter i (η / 2) (by positivity)
  have hdep := eventually_depth hτ hδ (L := max (Real.log 2) (ownConst / ε₀)) hσ0
  filter_upwards [hpt, hsc, hdep] with n hn1 hn2 hn3
  have H : WellHyp (γ n) (W n) (x₀ n) (A n) :=
    ⟨hγ n, hW n, hsupp n, hA n, hbdd n, hgap n, hgapi n⟩
  have hdist : ∀ i j, i ≠ j → 0 < ‖x₀ n i - x₀ n j‖ := by
    intro i j hij
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := Set.disjoint_left.1 (hdisj n hij) (mem_closedBall_self (hA n i).le)
    exact this (by rw [h]; exact mem_closedBall_self (hA n j).le)
  have hcore := rep1_of_small H hdist hδ (hmargin₀ n) (hmargin₁ n) (hmargin₂ n) hε0.le hη0.le hq
    hσ0 hσ1 hσ2 hσ3 hn3 hn1 hn2
  have hc : κ * (ε + η * scatterConst C₁ C₂ C₃ ε) ≤ ε' := by
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ ε' / (2 * κ) := min_le_right _ _
    have hη1 : η ≤ ε' / (2 * κ * (Λ₁ + 1)) := min_le_left _ _
    have hS : scatterConst C₁ C₂ C₃ ε ≤ Λ₁ := by
      simp only [scatterConst, Λ₁, κ]
      have : C₃ + (C₃ * C₂ + 1) * ε ≤ C₃ + (C₃ * C₂ + 1) := by nlinarith
      have h0 : 0 ≤ C₁ * C₂ := by positivity
      nlinarith
    have hS0 : 0 ≤ scatterConst C₁ C₂ C₃ ε := by simp only [scatterConst]; positivity
    rw [le_div_iff₀ (by positivity)] at hε2 hη1
    have : η * scatterConst C₁ C₂ C₃ ε ≤ η * Λ₁ := mul_le_mul_of_nonneg_left hS hη0.le
    have : η * Λ₁ ≤ η * (Λ₁ + 1) := by nlinarith
    nlinarith
  filter_upwards [hcore] with p hp h1 h2
  have := hp h1 h2
  have e2 : poleSum 1 (x₀ n) (τ n) p.1 p.2 =
      ∑ j, besselK0 ‖p.1 - x₀ n j‖ * besselK0 ‖p.2 - x₀ n j‖ / τ n j := by
    simp only [poleSum, one_mul]
  have hsumnn : 0 ≤ ∑ j, besselK0 ‖p.1 - x₀ n j‖ * besselK0 ‖p.2 - x₀ n j‖ / τ n j :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _))
      (by linarith [(hn3 j).1])
  rw [e2]
  exact this.trans (mul_le_mul_of_nonneg_right hc hsumnn)

end LTFixedRank
