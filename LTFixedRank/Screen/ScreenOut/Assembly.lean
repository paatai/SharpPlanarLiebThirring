import LTFixedRank.Screen.Joining
import LTFixedRank.Screen.Joining.Averaged
import LTFixedRank.Screen.Repulsive.Matrix
import LTFixedRank.Screen.ScreenOut.RepulsiveRep1

/-!
# `(screenout)` from `(rep1)` and the repulsive comparison (interface)

Paper, Section 3.2, last two paragraphs. For a sequence of disc configurations obeying the
margins `(margins)` (with `B_i ≥ δ τ_i`, the paper's empty maximum) and `τ_i → ∞`, any kernel `Γ`
with the expansion `(rep1)` `2πΓ = Φ - b(x)ᵀH⁻¹b(y) + o(Σ)` on the exterior satisfies
`(screenout)`.

Route: put `λ_i = (τ_i - B_i)⁻¹` and `Φ₊ = 2π Γ_1^{-U₊}` with `U₊ = discPotential x₀ A λ`.
* `repulsive_comparison` with `h3G` from `disc_kernel_three_g` and `lintegral_discPotential`:
  `e^{-C₀} Φ ≤ Φ₊ ≤ Φ`, where `λ_i (K(A_i) + C) ≤ (1 + C)/δ` for `τ_i ≥ 1`.
* `repulsive_difference` with `hlow` from `disc_kernel_lower` and `hup` from `disc_kernel_upper`
  (and `diskavg_closedBall` at `ε = 1`): `Φ - Φ₊ ≍ Σ`, using `1/τ_i ≤ λ_i ≤ 1/(δ τ_i)`.
* `repulsive_matrix` with `marginHyp_avgMat`, `rowpath_sum_ite_le`, `diskavg_closedBall`,
  `disc_own_avg`, `disc_other_avg`: `Φ₊ = Φ - b(x)ᵀH⁻¹b(y) + O(matrixErr) Σ`.
* `poleSum_le_besselK0`: `Σ ≤ C Φ` off the diagonal (a null set).
* Combine pointwise with `screenout_of_rep1`.
The eventual conditions come from the margins: `B_i ≥ δ τ_i → ∞` forces `A_i → 0`
(`besselK0_le_log`), and `B_i - K_ij ≥ δ τ_i` gives `A_i ≤ |x_i - x_j| e^{-δ τ_i}`
(`abs_besselK0_sub_le`), so `(A_i + A_j)(1 + 1/|x_i - x_j|) → 0`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

/-- The depths of the repulsive potential, `λ_i = (τ_i - B_i)⁻¹`. -/
def repLam {m : ℕ} (A τ : Fin m → ℝ) (i : Fin m) : ℝ := (τ i - besselK0 (A i))⁻¹

theorem repLam_bounds {τ B δ : ℝ} (hδ : 0 < δ) (hτ : 1 ≤ τ) (hB : 0 ≤ B) (hm : δ * τ ≤ τ - B) :
    0 < (τ - B)⁻¹ ∧ 1 / τ ≤ (τ - B)⁻¹ ∧ (τ - B)⁻¹ ≤ 1 / (δ * τ) := by
  have hτ0 : 0 < τ := by linarith
  have h1 : 0 < δ * τ := by positivity
  have h2 : 0 < τ - B := h1.trans_le hm
  refine ⟨inv_pos.2 h2, ?_, ?_⟩
  · rw [one_div]; exact inv_anti₀ h2 (by linarith)
  · rw [one_div]; exact inv_anti₀ h1 hm

theorem repLam_mul_le {τ B δ : ℝ} (hδ : 0 < δ) (hτ : 1 ≤ τ) (hB : 0 ≤ B) (hm : δ * τ ≤ τ - B) :
    (τ - B)⁻¹ * (B + ellConst) ≤ (1 + ellConst) / δ := by
  obtain ⟨h0, -, h2⟩ := repLam_bounds hδ hτ hB hm
  have hτ0 : 0 < τ := by linarith
  have hBτ : B ≤ τ := by nlinarith
  have he := ellConst_nonneg
  calc (τ - B)⁻¹ * (B + ellConst) ≤ 1 / (δ * τ) * (τ + τ * ellConst) :=
        mul_le_mul h2 (by nlinarith) (by positivity) (by positivity)
    _ = (1 + ellConst) / δ := by field_simp

/-- **The three-G bound for the repulsive potential**:
`∫ K(x - z) U₊(z) K(z - y) dz ≤ 2π C₀ K(x - y)` with `C₀ = m · 2 C_{3G} (1 + ellConst)/δ`. -/
theorem three_g_discPotential {m : ℕ} (x₀ : Fin m → Plane) (A τ : Fin m → ℝ)
    (hA : ∀ i, 0 < A i) (hA2 : ∀ i, A i ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) (hτ : ∀ i, 1 ≤ τ i)
    (hm₁ : ∀ i, δ * τ i ≤ τ i - besselK0 (A i)) {x y : Plane} (hxy : x ≠ y) :
    ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * discPotential x₀ A (repLam A τ) z *
        besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * (m * (2 * C3g * (1 + ellConst) / δ)) * besselK0 ‖x - y‖) := by
  have hlam : ∀ i, 0 ≤ repLam A τ i := fun i =>
    (repLam_bounds hδ (hτ i) (besselK0_nonneg _) (hm₁ i)).1.le
  rw [lintegral_discPotential x₀ A (repLam A τ) hlam]
  have hK := besselK0_nonneg ‖x - y‖
  have hC := C3g_pos
  have he := ellConst_nonneg
  set c : ℝ := 2 * Real.pi * (2 * C3g * (1 + ellConst) / δ) * besselK0 ‖x - y‖ with hc
  have hterm : ∀ i, ENNReal.ofReal (2 * Real.pi * repLam A τ i *
      (volume (closedBall (x₀ i) (A i))).toReal⁻¹) * discInt x₀ A i x y ≤ ENNReal.ofReal c := by
    intro i
    set v := (volume (closedBall (x₀ i) (A i))).toReal
    have hvfin : volume (closedBall (x₀ i) (A i)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hv0 : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume _ (hA i)).ne' hvfin
    have hvol : volume (closedBall (x₀ i) (A i)) = ENNReal.ofReal v := (ENNReal.ofReal_toReal hvfin).symm
    have h3 := disc_kernel_three_g (hA i) (hA2 i) (x₀ i) hxy
    have hl := repLam_mul_le hδ (hτ i) (besselK0_nonneg (A i)) (hm₁ i)
    calc ENNReal.ofReal (2 * Real.pi * repLam A τ i * v⁻¹) * discInt x₀ A i x y
        ≤ ENNReal.ofReal (2 * Real.pi * repLam A τ i * v⁻¹) *
            (ENNReal.ofReal (2 * C3g * (besselK0 (A i) + ellConst) * besselK0 ‖x - y‖) *
              ENNReal.ofReal v) := by
          gcongr
          rw [← hvol]; exact h3
      _ = ENNReal.ofReal (2 * Real.pi * (repLam A τ i * (besselK0 (A i) + ellConst)) *
            (2 * C3g) * besselK0 ‖x - y‖) := by
          rw [← ENNReal.ofReal_mul (by have := besselK0_nonneg (A i); positivity),
            ← ENNReal.ofReal_mul (by have := hlam i; positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal c := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hc]
          have : 2 * Real.pi * (repLam A τ i * (besselK0 (A i) + ellConst)) * (2 * C3g) *
              besselK0 ‖x - y‖ ≤ 2 * Real.pi * ((1 + ellConst) / δ) * (2 * C3g) *
              besselK0 ‖x - y‖ := by gcongr; exact hl
          calc _ ≤ _ := this
            _ = _ := by ring
  calc ∑ i, ENNReal.ofReal (2 * Real.pi * repLam A τ i *
        (volume (closedBall (x₀ i) (A i))).toReal⁻¹) * discInt x₀ A i x y
      ≤ ∑ _i : Fin m, ENNReal.ofReal c := Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal (m * c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    _ = _ := by congr 1; rw [hc]; ring

theorem ae_ne_prod_plane : ∀ᵐ p ∂(volume.prod volume : Measure (Plane × Plane)), p.1 ≠ p.2 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hs : MeasurableSet {p : Plane × Plane | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.measure_prod_null hs]
  refine Filter.Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : Plane × Plane | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simp [this]

/-- `(screenout)` from `(rep1)` for `Γ` and for the repulsive comparison kernel. -/
theorem screenout_of_rep1_seq_of_plus {m : ℕ} (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (Γ : ℕ → Plane → Plane → ℝ)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin₀ : ∀ n i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ n i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ n i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop)
    (hrep1 : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      p.1 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ → p.2 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ →
      |2 * Real.pi * Γ n p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          rep1Term (x₀ n) (τ n) p.1 p.2| ≤ ε * poleSum 1 (x₀ n) (τ n) p.1 p.2)
    (hplus : ∀ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      p.1 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ → p.2 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ →
      |2 * Real.pi * resolventKernel
            (-discPotential (x₀ n) (A n) fun i => (τ n i - besselK0 (A n i))⁻¹) 1 p.1 p.2 -
          besselK0 ‖p.1 - p.2‖ + rep1Term (x₀ n) (τ n) p.1 p.2| ≤
        θ * poleSum 1 (x₀ n) (τ n) p.1 p.2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ScreenOut (Γ n) 1 (⋃ i, closedBall (x₀ n i) (A n i))ᶜ (x₀ n) (τ n) c C := by
  obtain ⟨a, ha, hdavg⟩ := diskavg_closedBall 1 one_pos
  set C0 : ℝ := m * (2 * C3g * (1 + ellConst) / δ) with hC0
  have hC0n : 0 ≤ C0 := by have := C3g_pos; have := ellConst_nonneg; positivity
  set c₁ : ℝ := addGeConst ^ 2 with hc₁
  have hc₁p : 0 < c₁ := by have := addGeConst_pos; positivity
  set c₀ : ℝ := Real.exp (-(2 * C0)) * c₁ with hc₀
  have hc₀p : 0 < c₀ := by positivity
  set Cr : ℝ := 6 * C3g * m with hCr
  have hCrn : 0 ≤ Cr := by have := C3g_pos; positivity
  set θ : ℝ := min (c₀ / 4) (Real.exp (-C0) / (4 * (Cr + 1))) with hθ
  have hθp : 0 < θ := lt_min (by positivity) (by positivity)
  have hθc : 4 * θ ≤ c₀ := by have := min_le_left (c₀ / 4) (Real.exp (-C0) / (4 * (Cr + 1))); linarith
  have hθr : 4 * θ * Cr ≤ Real.exp (-C0) := by
    have h1 := min_le_right (c₀ / 4) (Real.exp (-C0) / (4 * (Cr + 1)))
    have h2 : 4 * θ ≤ Real.exp (-C0) / (Cr + 1) := by
      rw [← hθ] at h1
      calc 4 * θ ≤ 4 * (Real.exp (-C0) / (4 * (Cr + 1))) := by linarith
        _ = Real.exp (-C0) / (Cr + 1) := by field_simp
    calc 4 * θ * Cr ≤ Real.exp (-C0) / (Cr + 1) * Cr := by gcongr
      _ ≤ Real.exp (-C0) / (Cr + 1) * (Cr + 1) := by gcongr; linarith
      _ = Real.exp (-C0) := by field_simp
  refine ⟨min (Real.exp (-C0) / 2) (c₀ / 2), 4 / δ + c₀, lt_min (by positivity) (by positivity), ?_⟩
  set σ : ℝ := min (1 / 16) (a / 8) with hσ
  have hσp : 0 < σ := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_depth hτ hδ (L := Real.log 2) hσp, hrep1 θ hθp, hplus θ hθp]
    with n hdep hF hP
  -- the geometry at `n`
  have hτ1 : ∀ i, 1 ≤ τ n i := fun i => (hdep i).1
  have hAs : ∀ i, A n i ≤ 4 * σ := fun i =>
    (le_four_exp_of_le_besselK0 (hA n i) (hdep i).2.1 (hmargin₀ n i)).trans
      (by linarith [(hdep i).2.2.2])
  have hA2 : ∀ i, A n i ≤ 1 / 2 := fun i => (hAs i).trans (by
    have := min_le_left (1 / 16 : ℝ) (a / 8); linarith)
  have hAa : ∀ i, A n i < a := fun i => (hAs i).trans_lt (by
    have := min_le_right (1 / 16 : ℝ) (a / 8); linarith)
  set Ω := (⋃ i, closedBall (x₀ n i) (A n i))ᶜ with hΩ
  have hout : ∀ x ∈ Ω, ∀ i, A n i < ‖x - x₀ n i‖ := fun x hx i => by
    by_contra h
    push Not at h
    exact hx (Set.mem_iUnion.2 ⟨i, by rw [mem_closedBall, dist_eq_norm]; exact h⟩)
  -- the comparison kernel
  have hlam : ∀ i, 0 ≤ repLam (A n) (τ n) i := fun i =>
    (repLam_bounds hδ (hτ1 i) (besselK0_nonneg _) (hmargin₁ n i)).1.le
  have h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ *
      discPotential (x₀ n) (A n) (repLam (A n) (τ n)) z * besselK0 ‖z - y‖) ≤
        ENNReal.ofReal (2 * Real.pi * C0 * besselK0 ‖x - y‖) := fun x y hxy =>
    three_g_discPotential (x₀ n) (A n) (τ n) (hA n) hA2 hδ hτ1 (hmargin₁ n) hxy
  have R1 := repulsive_comparison (x₀ n) (A n) (repLam (A n) (τ n)) (hA n) hlam C0 hC0n h3G
  have hlow : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ENNReal.ofReal (c₁ * besselK0 ‖x - x₀ n i‖ * besselK0 ‖y - x₀ n i‖) *
        volume (closedBall (x₀ n i) (A n i)) ≤ discInt (x₀ n) (A n) i x y := fun i x hx y hy =>
    disc_kernel_lower (hA n i) ((hA2 i).trans (by norm_num)) (hout x hx i) (hout y hy i)
  have hup : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, discInt (x₀ n) (A n) i x y ≤
      ENNReal.ofReal (4 * besselK0 ‖x - x₀ n i‖ * besselK0 ‖y - x₀ n i‖) *
        volume (closedBall (x₀ n i) (A n i)) := fun i x hx y hy =>
    disc_kernel_upper (besselK0_pos ((hA n i).trans (hout x hx i)))
      (besselK0_pos ((hA n i).trans (hout y hy i)))
      (hdavg (A n i) (hA n i) (hAa i) (x₀ n i) x (hout x hx i).le)
      (hdavg (A n i) (hA n i) (hAa i) (x₀ n i) y (hout y hy i).le)
  have R2 := repulsive_difference (x₀ n) (A n) (repLam (A n) (τ n)) (hA n) hlam C0 hC0n h3G Ω
    hc₁p.le (by norm_num : (0 : ℝ) ≤ 4) hlow hup
  -- combine
  unfold ScreenOut
  filter_upwards [R1, R2, hF, hP, ae_ne_prod_plane] with p hp1 hp2 hpF hpP hne hx hy
  obtain ⟨hl1, hl2⟩ := hp1
  obtain ⟨hd1, hd2⟩ := hp2 hx hy
  have hF' := hpF hx hy
  have hP' := hpP hx hy
  set S := poleSum 1 (x₀ n) (τ n) p.1 p.2 with hS
  have hSeq : S = ∑ i, besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i := by
    simp only [hS, poleSum, one_mul]
  have hKK : ∀ i, 0 ≤ besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ := fun i =>
    mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)
  have hS0 : 0 ≤ S := by
    rw [hSeq]; exact Finset.sum_nonneg fun i _ => div_nonneg (hKK i) (by linarith [hτ1 i])
  have hlamS : S ≤ ∑ i, repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ := by
    rw [hSeq]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (repLam_bounds hδ (hτ1 i) (besselK0_nonneg _) (hmargin₁ n i)).2.1
    rw [mul_assoc, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right this (hKK i)
  have hlamS' : ∑ i, repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ ≤
      1 / δ * S := by
    rw [hSeq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (repLam_bounds hδ (hτ1 i) (besselK0_nonneg _) (hmargin₁ n i)).2.2
    have hτ0 : 0 < τ n i := by linarith [hτ1 i]
    calc repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖
        ≤ 1 / (δ * τ n i) * (besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right this (hKK i)
      _ = 1 / δ * (besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i) := by
          field_simp
  have hr : S ≤ Cr * besselK0 ‖p.1 - p.2‖ := by
    rw [hSeq]
    have := poleSum_le_besselK0 (x₀ := x₀ n) (A := A n) (τ := τ n) (hA n) hτ1
      (fun j => by have := hmargin₁ n j; have := hδ.le; nlinarith [hτ1 j]) hne
      (fun j => (hout _ hx j).le) (fun j => (hout _ hy j).le)
    simpa [hCr, Fintype.card_fin] using this
  have key := screenout_of_rep1 (F := 2 * Real.pi * Γ n p.1 p.2) (Φ := besselK0 ‖p.1 - p.2‖)
    (Φp := 2 * Real.pi * resolventKernel (-discPotential (x₀ n) (A n) (repLam (A n) (τ n))) 1
      p.1 p.2) (S := S) (Q := rep1Term (x₀ n) (τ n) p.1 p.2) (θ := θ) (C := C0) (c₀ := c₀)
    (C₀ := 4 / δ) (Cr := Cr) (besselK0_nonneg _) hS0 hθp.le hF' hP' hl1
    (by
      calc c₀ * S ≤ c₀ * ∑ i, repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ *
            besselK0 ‖p.2 - x₀ n i‖ := by gcongr
        _ = Real.exp (-(2 * C0)) * c₁ * ∑ i, repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ *
            besselK0 ‖p.2 - x₀ n i‖ := rfl
        _ ≤ _ := hd1)
    (by
      calc _ ≤ 4 * ∑ i, repLam (A n) (τ n) i * besselK0 ‖p.1 - x₀ n i‖ *
            besselK0 ‖p.2 - x₀ n i‖ := hd2
        _ ≤ 4 * (1 / δ * S) := by gcongr
        _ = 4 / δ * S := by ring)
    hr hθc hθr
  obtain ⟨k1, k2, k3, k4⟩ := key
  simp only [one_mul]
  refine ⟨?_, k2, ?_, k4⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (besselK0_nonneg _)) k1
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS0) k3

theorem screenout_of_rep1_seq {m : ℕ} (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (Γ : ℕ → Plane → Plane → ℝ)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin₀ : ∀ n i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ n i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ n i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop)
    (hrep1 : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      p.1 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ → p.2 ∈ (⋃ i, closedBall (x₀ n i) (A n i))ᶜ →
      |2 * Real.pi * Γ n p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          rep1Term (x₀ n) (τ n) p.1 p.2| ≤ ε * poleSum 1 (x₀ n) (τ n) p.1 p.2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ScreenOut (Γ n) 1 (⋃ i, closedBall (x₀ n i) (A n i))ᶜ (x₀ n) (τ n) c C := by
  exact screenout_of_rep1_seq_of_plus x₀ A τ Γ hA hdisj δ hδ hmargin₀ hmargin₁ hmargin₂ hτ hrep1
    (repulsive_rep1_seq x₀ A τ hA hdisj δ hδ hmargin₀ hmargin₁ hmargin₂ hτ)

end LTFixedRank
