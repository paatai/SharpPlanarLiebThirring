import LTFixedRank.Screen.ScreenOut
import LTFixedRank.Spectral.Resolvent.AEInvariance

/-!
# `screenout` with eventual hypotheses (interface)

Used by `screen_of_stage_seq` (`Cut/NextExterior/ScreenStage.lean`). Same conclusion as
`screenout` (`Screen/ScreenOut.lean`), but the hypotheses that `screenout` asks for at every index
(disjoint discs, the two spectral gaps, the margins) are only assumed eventually along `𝔘`, and
the wells are only essentially bounded.

Route.
* Copy trick: take `E ∈ 𝔘` on which the eventual hypotheses hold, `n₀ ∈ E`, and
  `σ n = if n ∈ E then n else n₀`. All data composed with `σ` satisfy the `∀ n` hypotheses, the
  eventual ones (`hpoint`, `hscatter`) and the limit `hτ` are unchanged since `σ n = n` on `E`, and
  the conclusion for the data along `σ` is the conclusion for the original data on `E`.
* Essential boundedness: replace `W n i` by `min (W n i) M` (with the essential bound `M`), equal
  a.e.; it is admissible with the same support. `resolventKernel` (`resolventKernel_congr_ae`),
  `NoEigenAt` (`noEigenAt_congr_ae`) and `scattered` (an integral against `W n i`) are unchanged.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace ScreenStage

theorem screenout_ev (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) {m : ℕ} (W : ℕ → Fin m → Plane → ℝ)
    (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (hW : ∀ n i, Admissible (γ n) (W n i))
    (hsupp : ∀ n i x, W n i x ≠ 0 → ‖x - x₀ n i‖ ≤ A n i)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ᶠ n in (𝔘 : Filter ℕ), Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (hbdd : ∀ n i, ∃ M, ∀ᵐ x ∂(volume : Measure Plane), W n i x ≤ M)
    (hgap : ∀ᶠ n in (𝔘 : Filter ℕ), NoEigenAt (∑ i, W n i) 1)
    (hgapi : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, NoEigenAt (W n i) 1)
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
    (hmargin₀ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i j, i ≠ j →
      δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ScreenOut (resolventKernel (∑ i, W n i) 1) 1 (⋃ i, closedBall (x₀ n i) (A n i))ᶜ
        (x₀ n) (τ n) c C := by
  classical
  -- the good set and a base index
  set E : Set ℕ := {n | (Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j))) ∧ NoEigenAt (∑ i, W n i) 1 ∧ (∀ i, NoEigenAt (W n i) 1) ∧
      (∀ i, δ * τ n i ≤ besselK0 (A n i)) ∧ (∀ i, δ * τ n i ≤ τ n i - besselK0 (A n i)) ∧
      (∀ i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)} with hE_def
  have hE : ∀ᶠ n in (𝔘 : Filter ℕ), n ∈ E := by
    filter_upwards [hdisj, hgap, hgapi, hmargin₀, hmargin₁, hmargin₂] with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨n₀, hn₀⟩ := hE.exists
  set σ : ℕ → ℕ := fun n => if n ∈ E then n else n₀ with hσ_def
  have hσE : ∀ n, σ n ∈ E := fun n => by
    simp only [hσ_def]; split_ifs with h; exacts [h, hn₀]
  have hσeq : ∀ n ∈ E, σ n = n := fun n hn => by simp [hσ_def, hn]
  -- truncation by the essential bounds
  choose Mb hMb using hbdd
  set W' : ℕ → Fin m → Plane → ℝ := fun n i x => min (W n i x) (max (Mb n i) 0) with hW'_def
  have hW'ae : ∀ n i, W' n i =ᵐ[volume] W n i := fun n i => by
    filter_upwards [hMb n i] with x hx
    simp only [hW'_def]
    exact min_eq_left (hx.trans (le_max_left _ _))
  have hW'sum : ∀ n, (∑ i, W' n i) =ᵐ[volume] ∑ i, W n i := by
    intro n
    have : ∀ᵐ x ∂(volume : Measure Plane), ∀ i, W' n i x = W n i x :=
      ae_all_iff.2 fun i => hW'ae n i
    filter_upwards [this] with x hx
    simp only [Finset.sum_apply, hx]
  have hW'adm : ∀ n i, Admissible (γ n) (W' n i) := by
    intro n i
    obtain ⟨hm, h0, hp, hne⟩ := hW n i
    refine ⟨hm.min measurable_const, fun x => le_min (h0 x) (le_max_right _ _), ?_, ?_⟩
    · refine hp.mono (hm.min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simp only [hW'_def, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (h0 x) (le_max_right _ _)), abs_of_nonneg (h0 x)]
      exact min_le_left _ _
    · intro h; exact hne ((hW'ae n i).symm.trans h)
  have hscat_eq : ∀ n i (h : Plane → ℝ) (x : Plane),
      scattered (W' n i) 1 h x = scattered (W n i) 1 h x := by
    intro n i h x
    unfold scattered
    rw [resolventKernel_congr_ae (hW'ae n i)]
    refine integral_congr_ae ?_
    filter_upwards [hW'ae n i] with z hz
    rw [hz]
  -- `screenout` for the copied, truncated data
  obtain ⟨c, C, hc, hev⟩ := screenout (fun n => γ (σ n)) (fun n => hγ _)
    (fun n => W' (σ n)) (fun n => x₀ (σ n)) (fun n => A (σ n)) (fun n => τ (σ n))
    (fun n i => hW'adm _ i)
    (fun n i x hx => hsupp _ i x fun h => hx (by
      simp only [hW'_def, h]; exact min_eq_left (le_max_right _ _)))
    (fun n i => hA _ i) (fun n => (hσE n).1)
    (fun n i => ⟨max (Mb (σ n) i) 0, fun x => min_le_right _ _⟩)
    (fun n => (noEigenAt_congr_ae (hW'sum _) 1).2 (hσE n).2.1)
    (fun n i => (noEigenAt_congr_ae (hW'ae _ i) 1).2 ((hσE n).2.2.1 i))
    (fun i ε hε => by
      filter_upwards [hE, hpoint i ε hε] with n hnE hn
      simp only [hσeq n hnE]
      rw [resolventKernel_congr_ae (hW'ae n i)]
      exact hn)
    Cs
    (fun i ε hε => by
      filter_upwards [hE, hscatter i ε hε] with n hnE hn
      simp only [hσeq n hnE, hscat_eq]
      exact hn)
    δ hδ (fun n i => (hσE n).2.2.2.1 i) (fun n i => (hσE n).2.2.2.2.1 i)
    (fun n i j hij => (hσE n).2.2.2.2.2 i j hij)
    (fun i => (hτ i).congr' (hE.mono fun n hn => by simp only [hσeq n hn]))
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hev, hE] with n hn hnE
  simp only [hσeq n hnE] at hn
  rw [← resolventKernel_congr_ae (hW'sum n)]
  exact hn

end ScreenStage

end LTFixedRank
