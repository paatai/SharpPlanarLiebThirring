import LTFixedRank.Screen.Repulsive.Matrix
import LTFixedRank.Screen.Joining.Rep1Seq
import LTFixedRank.Screen.Joining.Averaged

/-!
# The comparison kernel has the expansion `(rep1)`

Paper, Section 3.2, last paragraph: for the repulsive potential with weights
`λ_i = (τ_i - B_i)⁻¹`, `Φ₊ = 2π Γ_1^{-U₊}` satisfies `Φ₊ = Φ - b(x)ᵀ H⁻¹ b(y) + o(Σ)` on the
exterior, along the sequence. This is `repulsive_matrix` with the disc averages of
`Screen/Joining/DiskAvg.lean`, the averaged matrix of `Screen/Joining/Averaged.lean`, the row
bound `rowpath_sum_ite_le`, and the margins made small along `𝔘` as in `rep1_of_small`.
-/

open MeasureTheory Set Filter Real Metric Matrix
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

/-- `matrixErr` is at most `s` times an explicit constant for `ε = η = s ≤ 1`. -/
lemma matrixErr_le {m : ℕ} {δ C₂ s : ℝ} (hδ : 0 < δ) (hC₂ : 0 ≤ C₂) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) :
    matrixErr m δ C₂ s s ≤
      s * (2 / δ + marginConst m δ C₂ * (1 + 2 / δ * (2 + C₂))) := by
  have hmc : 0 ≤ marginConst m δ C₂ := by
    unfold marginConst
    exact mul_nonneg (chConst_nonneg _ (by linarith) _)
      (Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) _)
  unfold matrixErr
  have h1 : s * (1 + s) / δ ≤ s * 2 / δ := by gcongr; linarith
  have h2 : (1 + s) / δ * (s * (1 + C₂) + s) ≤ 2 / δ * (s * (2 + C₂)) := by
    have : (1 + s) / δ ≤ 2 / δ := by gcongr; linarith
    have e : s * (1 + C₂) + s = s * (2 + C₂) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : marginConst m δ C₂ * (s + (1 + s) / δ * (s * (1 + C₂) + s)) ≤
      marginConst m δ C₂ * (s + 2 / δ * (s * (2 + C₂))) := by gcongr
  calc s * (1 + s) / δ + marginConst m δ C₂ * (s + (1 + s) / δ * (s * (1 + C₂) + s))
      ≤ s * 2 / δ + marginConst m δ C₂ * (s + 2 / δ * (s * (2 + C₂))) := add_le_add h1 h3
    _ = _ := by ring

theorem repulsive_rep1_seq {m : ℕ} (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin₀ : ∀ n i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ n i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ n i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop) :
    ∀ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      p.1 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ → p.2 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ →
      |2 * Real.pi * resolventKernel
          (-discPotential (x₀ n) (A n) fun i => (τ n i - besselK0 (A n i))⁻¹) 1 p.1 p.2 -
        besselK0 ‖p.1 - p.2‖ + rep1Term (x₀ n) (τ n) p.1 p.2| ≤
      θ * poleSum 1 (x₀ n) (τ n) p.1 p.2 := by
  intro θ hθ
  set C₂ : ℝ := 6 * C3g * m
  have hC₂ : 0 ≤ C₂ := by have := C3g_pos; positivity
  set Kc := 2 / δ + marginConst m δ C₂ * (1 + 2 / δ * (2 + C₂))
  have hmc : 0 ≤ marginConst m δ C₂ := by
    unfold marginConst
    exact mul_nonneg (chConst_nonneg _ (by linarith) _)
      (Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) _)
  have hKc : 0 ≤ Kc := by positivity
  set s := min 1 (θ / (Kc + 1))
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have herr : matrixErr m δ C₂ s s ≤ θ := by
    refine (matrixErr_le hδ hC₂ hs0.le hs1).trans ?_
    have h := min_le_right 1 (θ / (Kc + 1))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨a, ha, hdiskA⟩ := diskavg_closedBall s hs0
  set ε₀ : ℝ := δ / (2 * (m + 1))
  have hε₀ : 0 < ε₀ := by positivity
  have hoc := otherConst_nonneg
  have hown0 := ownConst_nonneg
  set σ := min (1 / 256) (min (a / 8) (min (ε₀ / (10 * (otherConst + 1)))
    (s / (10 * (otherConst + 1)))))
  have hσ0 : 0 < σ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hσ1 : σ ≤ 1 / 256 := min_le_left _ _
  have hσa : σ ≤ a / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hσε₀ : σ * (10 * (otherConst + 1)) ≤ ε₀ := by
    have h := (min_le_right (1 / 256) (min (a / 8) (min (ε₀ / (10 * (otherConst + 1)))
      (s / (10 * (otherConst + 1)))))).trans ((min_le_right (a / 8) _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h; exact h
  have hσs : σ * (10 * (otherConst + 1)) ≤ s := by
    have h := (min_le_right (1 / 256) (min (a / 8) (min (ε₀ / (10 * (otherConst + 1)))
      (s / (10 * (otherConst + 1)))))).trans ((min_le_right (a / 8) _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; exact h
  have hdep := eventually_depth hτ hδ
    (L := max (Real.log 2) (max (ownConst / ε₀) (δ * ownConst / s))) hσ0
  filter_upwards [hdep] with n hn
  -- the geometry at `n`
  have hτ1 : ∀ i, 1 ≤ τ n i := fun i => (hn i).1
  have hτ0 : ∀ i, 0 < τ n i := fun i => lt_of_lt_of_le one_pos (hτ1 i)
  have hdist : ∀ i j, i ≠ j → 0 < ‖x₀ n i - x₀ n j‖ := by
    intro i j hij
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := Set.disjoint_left.1 (hdisj n hij) (mem_closedBall_self (hA n i).le)
    exact this (by rw [h]; exact mem_closedBall_self (hA n j).le)
  have hAexp : ∀ i, A n i ≤ 4 * exp (-(δ * τ n i)) := fun i =>
    le_four_exp_of_le_besselK0 (hA n i) ((le_max_left _ _).trans (hn i).2.1) (hmargin₀ n i)
  have hAσ : ∀ i, A n i ≤ 4 * σ := fun i => (hAexp i).trans (by linarith [(hn i).2.2.2])
  have hAdσ : ∀ i j, i ≠ j → A n i ≤ σ * ‖x₀ n i - x₀ n j‖ := fun i j hij => by
    have h1 := le_mul_exp_of_le_sub (hA n i) (hdist i j hij) (by nlinarith [hτ1 i])
      (hmargin₂ n i j hij)
    have := (hn i).2.2.2
    nlinarith [norm_nonneg (x₀ n i - x₀ n j)]
  have hA2 : ∀ i, A n i ≤ 1 / 2 := fun i => by linarith [hAσ i]
  have hpair : ∀ i j, i ≠ j → 2 * (A n i + A n j) ≤ ‖x₀ n i - x₀ n j‖ ∧ A n i + A n j ≤ 1 ∧
      otherConst * ((A n i + A n j) + (A n i + A n j) / ‖x₀ n i - x₀ n j‖) ≤
        σ * (10 * (otherConst + 1)) := by
    intro i j hij
    have h1 := hAdσ i j hij
    have h2 := hAdσ j i (Ne.symm hij)
    rw [norm_sub_rev] at h2
    have hd := hdist i j hij
    refine ⟨by nlinarith, by linarith [hAσ i, hAσ j], ?_⟩
    have hq1 : (A n i + A n j) / ‖x₀ n i - x₀ n j‖ ≤ 2 * σ := by
      rw [div_le_iff₀ hd]; linarith
    have hq2 : A n i + A n j ≤ 8 * σ := by linarith [hAσ i, hAσ j]
    calc otherConst * ((A n i + A n j) + (A n i + A n j) / ‖x₀ n i - x₀ n j‖)
        ≤ otherConst * (8 * σ + 2 * σ) := by gcongr
      _ ≤ σ * (10 * (otherConst + 1)) := by nlinarith
  -- the inputs of `repulsive_matrix`
  have hM := marginHyp_avgMat (x₀ n) (A n) (τ n) (δ := δ) (ε := ε₀) (hA n) hA2 hτ0
    (hmargin₁ n) (hmargin₂ n) hδ hε₀.le
    (by
      simp only [ε₀]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith)
    (fun i => by
      have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hn i).2.1)
      rw [div_le_iff₀ hε₀] at h1
      nlinarith [hmargin₀ n i])
    (fun i j hij => by
      obtain ⟨h1, h2, h3⟩ := hpair i j hij
      exact ⟨h1, h2, h3.trans hσε₀⟩)
  have hrow : ∀ y ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ, ∀ i,
      ∑ j, (if i = j then 0 else besselK0 ‖x₀ n i - x₀ n j‖) * besselK0 ‖y - x₀ n j‖ / τ n j ≤
        C₂ * besselK0 ‖y - x₀ n i‖ := by
    intro y hy i
    have hy' := mem_exterior_iff.1 hy
    have := rowpath_sum_ite_le (hA n)
      (fun i j hij => (hAdσ j i (Ne.symm hij)).trans (by
        rw [norm_sub_rev]; nlinarith [norm_nonneg (x₀ n i - x₀ n j), hσ1, hσ0]))
      hτ1 (fun j => hM.B_le j) (fun j => (hy' j).le) i
    simpa [C₂, Fintype.card_fin] using this
  have hη : ∀ i, ownConst / τ n i ≤ s := by
    intro i
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans (hn i).2.1)
    rw [div_le_iff₀ hs0] at h1
    rw [div_le_iff₀ (hτ0 i)]
    have : δ * ownConst ≤ δ * (s * τ n i) := by linarith
    exact le_of_mul_le_mul_left this hδ
  have hdisk : ∀ i, ∀ y ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ,
      ∫⁻ z in closedBall (x₀ n i) (A n i),
          ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 ‖y - x₀ n i‖) ^ 2) ≤
        ENNReal.ofReal ((s * besselK0 ‖y - x₀ n i‖) ^ 2) *
          volume (closedBall (x₀ n i) (A n i)) := fun i y hy =>
    hdiskA (A n i) (hA n i) (by linarith [hAσ i]) (x₀ n i) y (mem_exterior_iff.1 hy i).le
  have hown : ∀ i, ∀ w ∈ closedBall (x₀ n i) (A n i),
      ENNReal.ofReal (besselK0 (A n i) - ownConst) * volume (closedBall (x₀ n i) (A n i)) ≤
          ∫⁻ z in closedBall (x₀ n i) (A n i), ENNReal.ofReal (besselK0 ‖z - w‖) ∧
        ∫⁻ z in closedBall (x₀ n i) (A n i), ENNReal.ofReal (besselK0 ‖z - w‖) ≤
          ENNReal.ofReal (besselK0 (A n i) + ownConst) * volume (closedBall (x₀ n i) (A n i)) :=
    fun i w hw => disc_own_avg.choose_spec.2 (A n i) (hA n i) (hA2 i) (x₀ n i) w hw
  have hother : ∀ i j, i ≠ j → ∀ w ∈ closedBall (x₀ n i) (A n i),
      ENNReal.ofReal ((1 - s) * besselK0 ‖x₀ n j - x₀ n i‖) *
          volume (closedBall (x₀ n j) (A n j)) ≤
          ∫⁻ z in closedBall (x₀ n j) (A n j), ENNReal.ofReal (besselK0 ‖z - w‖) ∧
        ∫⁻ z in closedBall (x₀ n j) (A n j), ENNReal.ofReal (besselK0 ‖z - w‖) ≤
          ENNReal.ofReal ((1 + s) * besselK0 ‖x₀ n j - x₀ n i‖) *
            volume (closedBall (x₀ n j) (A n j)) := by
    intro i j hij w hw
    obtain ⟨h1, h2, h3⟩ := hpair i j hij
    have hθij : otherConst * ((A n i + A n j) + (A n i + A n j) / ‖x₀ n i - x₀ n j‖) ≤ s :=
      h3.trans hσs
    obtain ⟨hlo, hhi⟩ := disc_other_avg.choose_spec.2 (A n i) (A n j) (x₀ n i) (x₀ n j) w
      (hA n i) (hA n j) h1 h2 hw
    have hK := besselK0_nonneg ‖x₀ n i - x₀ n j‖
    rw [norm_sub_rev (x₀ n j) (x₀ n i)]
    refine ⟨le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hlo,
      le_trans hhi (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
    · have hθ' : disc_other_avg.choose * ((A n i + A n j) + (A n i + A n j) /
          ‖x₀ n i - x₀ n j‖) ≤ s := hθij
      exact mul_le_mul_of_nonneg_right (by linarith) hK
    · have hθ' : disc_other_avg.choose * ((A n i + A n j) + (A n i + A n j) /
          ‖x₀ n i - x₀ n j‖) ≤ s := hθij
      exact mul_le_mul_of_nonneg_right (by linarith) hK
  have hmat := repulsive_matrix (x₀ n) (A n) (τ n) (hA n) hM hC₂ hrow hs0.le hown0 hη hdisk hown
    hother
  filter_upwards [hmat] with p hp h1 h2
  have hpole : 0 ≤ poleSum 1 (x₀ n) (τ n) p.1 p.2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _))
      (hτ0 j).le
  exact (hp h1 h2).trans (mul_le_mul_of_nonneg_right herr hpole)

end LTFixedRank
