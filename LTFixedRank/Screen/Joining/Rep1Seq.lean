import LTFixedRank.Screen.Joining.Rep1Core
import LTFixedRank.Screen.Joining.Margins
import LTFixedRank.Screen.Joining.Averaged

/-!
# `(rep1)` along the sequence

The radii `r_i = min(1, min_{j ≠ i} |x_i - x_j| / 4)` of the balls carrying the incident fields,
and the proof of `(rep1)` from the fixed-configuration core `rep1_core`: the margins make the
radii small against the separations and the depths (`le_four_exp_of_le_besselK0`,
`le_mul_exp_of_le_sub`), which gives the disc geometry, the margin hypothesis for the averaged
matrix (`marginHyp_avgMat`) and the incident-field error `η` at radius `r_i`.
-/

open MeasureTheory Set Filter Real Metric Matrix
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

variable {m : ℕ}

/-- `r_i = min(1, min_{j ≠ i} |x_i - x_j| / 4)` (`1` for a single disc). -/
def discRadius (x₀ : Fin m → Plane) (i : Fin m) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    min 1 ((Finset.univ.erase i).inf' h (fun j => ‖x₀ i - x₀ j‖) / 4)
  else 1

lemma discRadius_le_one (x₀ : Fin m → Plane) (i : Fin m) : discRadius x₀ i ≤ 1 := by
  unfold discRadius; split_ifs; exacts [min_le_left _ _, le_rfl]

lemma four_discRadius_le (x₀ : Fin m → Plane) {i j : Fin m} (hij : i ≠ j) :
    4 * discRadius x₀ i ≤ ‖x₀ i - x₀ j‖ := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  unfold discRadius
  rw [dif_pos ⟨j, hj⟩]
  have := Finset.inf'_le (fun j => ‖x₀ i - x₀ j‖) hj
  have := min_le_right 1 ((Finset.univ.erase i).inf' ⟨j, hj⟩ (fun j => ‖x₀ i - x₀ j‖) / 4)
  linarith

lemma le_discRadius (x₀ : Fin m → Plane) (i : Fin m) {t : ℝ} (ht1 : t ≤ 1)
    (ht : ∀ j, j ≠ i → 4 * t ≤ ‖x₀ i - x₀ j‖) : t ≤ discRadius x₀ i := by
  unfold discRadius
  split_ifs with h
  · refine le_min ht1 ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    rw [mul_comm]
    exact Finset.le_inf' h _ fun j hj => ht j (Finset.ne_of_mem_erase hj)
  · exact ht1

lemma ownConst_nonneg : 0 ≤ ownConst := disc_own_avg.choose_spec.1
lemma otherConst_nonneg : 0 ≤ otherConst := disc_other_avg.choose_spec.1

/-- **`(rep1)` at one configuration from smallness of the margins.** -/
theorem rep1_of_small {γ : ℝ} {W : Fin m → Plane → ℝ} {x₀ : Fin m → Plane} {A τ : Fin m → ℝ}
    (H : WellHyp γ W x₀ A) (hdist : ∀ i j, i ≠ j → 0 < ‖x₀ i - x₀ j‖) {δ : ℝ} (hδ : 0 < δ)
    (hm₀ : ∀ i, δ * τ i ≤ besselK0 (A i))
    (hm₁ : ∀ i, δ * τ i ≤ τ i - besselK0 (A i))
    (hm₂ : ∀ i j, i ≠ j → δ * τ i ≤ besselK0 (A i) - besselK0 ‖x₀ i - x₀ j‖)
    {ε η Cs σ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hq : nearC * rowC m * (invC m δ * rowC m + 1) * η ≤ 1 / 2)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 256)
    (hσ2 : σ * (10 * (otherConst + 1)) ≤ δ / (2 * (m + 1)))
    (hσ3 : 8 * (|Cs| + 1) * σ ≤ η)
    (hτ : ∀ i, 1 ≤ τ i ∧ max (Real.log 2) (ownConst / (δ / (2 * (m + 1)))) ≤ δ * τ i ∧
      τ i * exp (-(δ * τ i)) ≤ σ ∧ exp (-(δ * τ i)) ≤ σ)
    (hpoint : ∀ i, ∀ᵐ p ∂(volume.prod volume), A i ≤ ‖p.1 - x₀ i‖ → A i ≤ ‖p.2 - x₀ i‖ →
      |2 * Real.pi * resolventKernel (W i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          besselK0 ‖p.1 - x₀ i‖ * besselK0 ‖p.2 - x₀ i‖ / τ i| ≤
        ε * besselK0 ‖p.1 - x₀ i‖ * besselK0 ‖p.2 - x₀ i‖ / τ i)
    (hscatter : ∀ i, ∀ R : ℝ, 16 * A i ≤ R → R ≤ 1 →
      ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → R ≤ ‖z - x₀ i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ i‖ < R → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A i ≤ ‖x - x₀ i‖ →
        |scattered (W i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ i‖ * (∫ z, freeKernel 1 (x₀ i - z) * f z) / τ i| ≤
          (η / 2 + Cs * Real.sqrt (τ i) * A i / R) * besselK0 ‖x - x₀ i‖ * M / τ i) :
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      p.2 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      |2 * π * resolventKernel (∑ i, W i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          ∑ j, besselK0 ‖p.1 - x₀ j‖ *
            ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖p.2 - x₀ l‖) j| ≤
        (invC m δ * rowC m + 1) * (ε + η * scatterConst nearC (rowC m) (invC m δ) ε) *
          ∑ j, besselK0 ‖p.1 - x₀ j‖ * besselK0 ‖p.2 - x₀ j‖ / τ j := by
  set ε₀ : ℝ := δ / (2 * (m + 1)) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  set r : Fin m → ℝ := fun i => discRadius x₀ i
  have hA := H.A_pos
  -- radii against depths and separations
  have hAexp : ∀ i, A i ≤ 4 * exp (-(δ * τ i)) := fun i =>
    le_four_exp_of_le_besselK0 (hA i) ((le_max_left _ _).trans (hτ i).2.1) (hm₀ i)
  have hdpos := hdist
  have hAd : ∀ i j, i ≠ j → A i ≤ ‖x₀ i - x₀ j‖ * exp (-(δ * τ i)) := fun i j hij =>
    le_mul_exp_of_le_sub (hA i) (hdpos i j hij) (by nlinarith [(hτ i).1]) (hm₂ i j hij)
  have hAdσ : ∀ i j, i ≠ j → A i ≤ σ * ‖x₀ i - x₀ j‖ := fun i j hij => by
    have := hAd i j hij
    have := (hτ i).2.2.2
    nlinarith [norm_nonneg (x₀ i - x₀ j)]
  have hAσ : ∀ i, A i ≤ 4 * σ := fun i => (hAexp i).trans (by linarith [(hτ i).2.2.2])
  -- the geometry
  have hr_ge : ∀ i, A i * exp (δ * τ i) / 4 ≤ r i := by
    intro i
    refine le_discRadius x₀ i ?_ fun j hji => ?_
    · have := hAexp i
      rw [div_le_one (by norm_num), ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
      linarith
    · have := hAd i j hji.symm
      rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← le_div_iff₀ (exp_pos _),
        div_eq_mul_inv, ← Real.exp_neg]
      exact this
  have hr16 : ∀ i, 16 * A i ≤ r i := by
    intro i
    refine le_discRadius x₀ i ?_ fun j hji => ?_
    · linarith [hAσ i]
    · have := hAdσ i j hji.symm; nlinarith [norm_nonneg (x₀ i - x₀ j)]
  have G : DiscGeom x₀ A r :=
    { A_pos := hA
      r0 := hr16
      r1 := fun i => discRadius_le_one x₀ i
      rsep := fun i j hij => four_discRadius_le x₀ hij
      Dsep := fun i j hij => by
        have h1 := four_discRadius_le x₀ hij
        have h2 := hAdσ j i (Ne.symm hij)
        rw [norm_sub_rev] at h2
        nlinarith [norm_nonneg (x₀ i - x₀ j)] }
  -- the margin hypothesis for the averaged matrix
  have hM : MarginHyp τ (fun i => besselK0 (A i)) (kMat x₀) (avgMat x₀ A) δ ε₀ := by
    have := marginHyp_avgMat x₀ A τ (δ := δ) (ε := ε₀) hA
      (fun i => by linarith [hAσ i])
      (fun i => lt_of_lt_of_le one_pos (hτ i).1) hm₁ hm₂ hδ hε₀pos.le
      (by
        rw [hε₀, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith)
      (fun i => by
        have h1 := (le_max_right _ _).trans (hτ i).2.1
        rw [div_le_iff₀ hε₀pos] at h1
        nlinarith [hm₀ i])
      (fun i j hij => by
        have h1 := hAdσ i j hij
        have h2 := hAdσ j i (Ne.symm hij)
        rw [norm_sub_rev] at h2
        have hd := hdpos i j hij
        refine ⟨by nlinarith, by linarith [hAσ i, hAσ j], ?_⟩
        have hq1 : (A i + A j) / ‖x₀ i - x₀ j‖ ≤ 2 * σ := by
          rw [div_le_iff₀ hd]; linarith
        have hq2 : A i + A j ≤ 8 * σ := by linarith [hAσ i, hAσ j]
        have := otherConst_nonneg
        calc otherConst * ((A i + A j) + (A i + A j) / ‖x₀ i - x₀ j‖)
            ≤ otherConst * (8 * σ + 2 * σ) := by gcongr
          _ ≤ σ * (10 * (otherConst + 1)) := by nlinarith
          _ ≤ ε₀ := hσ2)
    exact this
  -- the incident-field formula at radius `r_i` with error `η`
  have hscat : ∀ i, ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → r i ≤ ‖z - x₀ i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ i‖ < r i → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A i ≤ ‖x - x₀ i‖ →
        |scattered (W i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ i‖ * (∫ z, freeKernel 1 (x₀ i - z) * f z) / τ i| ≤
          η * besselK0 ‖x - x₀ i‖ * M / τ i := by
    intro i f hf hfc hfs M hM'
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' (x₀ i) (by simp [G.r_pos i]))
    filter_upwards [hscatter i (r i) (hr16 i) (G.r1 i) f hf hfc hfs M hM'] with x hx hxA
    refine (hx hxA).trans ?_
    have hτ0 : 0 < τ i := lt_of_lt_of_le one_pos (hτ i).1
    have hb := besselK0_nonneg ‖x - x₀ i‖
    have herr : η / 2 + Cs * Real.sqrt (τ i) * A i / r i ≤ η := by
      have hr := G.r_pos i
      have h1 : Cs * Real.sqrt (τ i) * A i / r i ≤ |Cs| * Real.sqrt (τ i) * (A i / r i) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.sqrt_nonneg _)) (div_nonneg (hA i).le hr.le)
      have h2 : A i / r i ≤ 4 * exp (-(δ * τ i)) := by
        rw [div_le_iff₀ hr]
        have := hr_ge i
        have he := exp_pos (δ * τ i)
        have : A i = A i * exp (δ * τ i) / 4 * (4 * exp (-(δ * τ i))) := by
          rw [show A i * exp (δ * τ i) / 4 * (4 * exp (-(δ * τ i))) =
            A i * (exp (δ * τ i) * exp (-(δ * τ i))) by ring, ← exp_add, add_neg_cancel,
            exp_zero, mul_one]
        rw [this]; nlinarith [exp_pos (-(δ * τ i))]
      have h3 : Real.sqrt (τ i) ≤ τ i := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith [(hτ i).1]
      have h4 : |Cs| * Real.sqrt (τ i) * (A i / r i) ≤ 4 * |Cs| * σ := by
        have := (hτ i).2.2.1
        calc |Cs| * Real.sqrt (τ i) * (A i / r i)
            ≤ |Cs| * τ i * (4 * exp (-(δ * τ i))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h2
                (div_nonneg (hA i).le (G.r_pos i).le)
                (mul_nonneg (abs_nonneg _) (by linarith [(hτ i).1]))
          _ = 4 * |Cs| * (τ i * exp (-(δ * τ i))) := by ring
          _ ≤ 4 * |Cs| * σ := by gcongr
      nlinarith [abs_nonneg Cs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right herr hb) hM0) hτ0.le
  exact rep1_core H G hM (fun i => (hτ i).1) hε hη hq hpoint hscat

end LTFixedRank
