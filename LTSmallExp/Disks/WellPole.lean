import LTSmallExp.Disks.LocDefs
import LTSmallExp.Disks.Disk
import LTSmallExp.Disks.WellPoleSteps
import LTSmallExp.Variation.Chord

/-!
# A well of pole at least `c` (paper, lines 454–461)

Under the conclusions `LocalCores` of Lemma `loc` with tolerance `ν ≤ 1/8`, some core
`C_i = Z 1_{B(x_i,d)}`, `d = e^{-b/g}`, has `k₁(C_i) ≥ c = e^{-L}` for a constant `L`.

* Since `pole Z = 1`, `‖B_Z(1)‖ = 1`; and `‖B_R(1)‖ ≤ ‖B_R(e^{-30T})‖ ≤ 1 - √g`.
* By (disk), `∫_{B(y,1)} Z ≤ C g`, so the far part of the averaged kernel at a fixed radius
  `ρ ≤ min(c_sep/4, 1/4)` is `∫ G₁(y - z) (1 - w_ρ(y, z)) Z(z) dz ≤ C_E g < √g`. A disk `B(y, ρ)`
  meets at most one core disk, and `R ≤ e^{-2/g} < g` near the centers; hence
  (`exists_norm_core_ge`) some core has `‖B_{C_i}(1)‖ ≥ 1 - (C_E + 2) g > a = 1 - (C_E + 3) g`.
* The core has mass `M ≥ (1 - ν) 4πg` and neutral norm `≤ ν`. Lowering the momentum to `c` adds
  at least `κ = (2π)⁻¹ (L - 2d)` to the kernel on the core, and (`lt_pole_core`)
  `a + κ (a/2 - ν) M ≥ 1 - (C_E + 3) g + (2C_E + 13/2) (35/64) g ≥ 1` for `L = 2C_E + 7`,
  so `c < k₁(C_i)`.

Plan: `docs/blueprint/disks.md`, Section 4.7.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul freeKernel)

/-- `d = e^{-b/g} → 0` as `g → 0⁺`. -/
theorem tendsto_coreRad {b : ℝ} (hb : 0 < b) :
    Tendsto (fun g => coreRad b g) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ => -b / g) (𝓝[>] 0) atBot := by
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hb)
    refine this.congr fun g => ?_
    rw [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp h1

/-- `e^{-2/g} < g` for `g > 0`. -/
theorem exp_neg_two_div_lt {g : ℝ} (hg : 0 < g) : Real.exp (-2 / g) < g := by
  have h1 := Real.add_one_le_exp (2 / g)
  have h2 : Real.exp (-2 / g) = (Real.exp (2 / g))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [h2, inv_lt_comm₀ (Real.exp_pos _) hg]
  have h3 : g⁻¹ < 2 / g + 1 := by
    have := inv_pos.2 hg
    rw [div_eq_mul_inv]
    linarith
  linarith

/-- **A well of pole at least `c`** (paper, lines 454–461). -/
theorem exists_pole_ge : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ cmax ν₀ : ℝ, 0 < cmax ∧ 0 < ν₀ ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ ν : ℝ, ν ≤ ν₀ → ∀ (m : ℕ) (x : Fin m → Plane), LocalCores g ν b csep Z m x →
          ∃ i, cmax ≤ pole (core Z (x i) (coreRad b g)) := by
  intro b csep hb hcsep
  obtain ⟨Cd, cd, hCd, hcd, hdisk⟩ := disk
  obtain ⟨CA, hCA, hA⟩ := integral_freeKernel_one_sub_overlap_le
  set ρ : ℝ := min (csep / 4) (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hρc : ρ ≤ csep / 4 := min_le_left _ _
  have hlogρ : 0 ≤ Real.log (1 / ρ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  set CE : ℝ := CA * Cd * (1 + Real.log (1 / ρ)) with hCEdef
  have hCE : 0 < CE := by positivity
  set L : ℝ := 2 * CE + 7 with hLdef
  refine ⟨Real.exp (-L), 1 / 8, Real.exp_pos _, by norm_num, ?_⟩
  have ev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), coreRad b g ≤ ρ :=
    (tendsto_coreRad hb).eventually (eventually_le_nhds hρ)
  have ev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < min (1 / (8 * (CE + 3))) ((1 / CE) ^ 2) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min (by positivity) (by positivity)))
  filter_upwards [hdisk, ev1, ev2, self_mem_nhdsWithin] with g hdiskg hdg hg2 hg0
  intro n Cs lam ε Z hZ hε ν hν m x hx
  have hg : 0 < g := hg0
  have hg8 : (CE + 3) * g ≤ 1 / 8 := by
    have h1 := (lt_min_iff.1 hg2).1
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hgCE : CE * g < Real.sqrt g := by
    have hs : Real.sqrt g < 1 / CE := (Real.sqrt_lt' (by positivity)).2 (lt_min_iff.1 hg2).2
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
    calc CE * g = (CE * Real.sqrt g) * Real.sqrt g := by
          rw [mul_assoc CE, Real.mul_self_sqrt hg.le]
      _ < 1 * Real.sqrt g := by
          refine mul_lt_mul_of_pos_right ?_ hsg
          rwa [lt_div_iff₀ hCE, mul_comm] at hs
      _ = Real.sqrt g := one_mul _
  have hexp := exp_neg_two_div_lt hg
  set d := coreRad b g with hddef
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hZ1 : ‖bsMul Z 1‖ = 1 := norm_bsMul_one_of_pole hg hZ.admissible hZ.pole_eq
  obtain ⟨-, -, hmass1⟩ := hdiskg n Cs lam ε Z hZ hε
  have hE : ∀ y, ∫ z, freeKernel 1 (y - z) * (1 - overlap ρ y z) * Z z ≤ CE * g := by
    intro y
    calc ∫ z, freeKernel 1 (y - z) * (1 - overlap ρ y z) * Z z
        ≤ CA * (Cd * g) * (1 + Real.log (1 / ρ)) := hA hg hZp hρ (by linarith) hmass1 y
      _ = CE * g := by rw [hCEdef]; ring
  have hT : 0 < Scales.T g := Scales.T_pos hg
  have hsmall : ∀ i, ∀ᵐ z, dist z (x i) < 2 * ρ + d → diffuse Z x d z ≤ Real.exp (-2 / g) := by
    intro i
    filter_upwards [hx.diffuse_small i] with z hz hzi
    refine hz (lt_of_lt_of_le hzi ?_)
    have : 1 ≤ Real.exp (100 * Scales.T g) := Real.one_le_exp (by positivity)
    linarith
  have hdisj : ∀ i j, i ≠ j → 2 * d ≤ dist (x i) (x j) := fun i j hij =>
    le_trans (by linarith) (hx.sep i j hij)
  have hR : IsPot g (diffuse Z x d) := isPot_diffuse hZp hdisj
  have hdiff : ‖bsMul (diffuse Z x d) 1‖ ≤ 1 - Real.sqrt g := by
    refine (norm_bsMul_antitone hg hR (Real.exp_pos _) ?_).trans hx.diffuse_norm
    exact Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨i, hi⟩ := exists_norm_core_ge hg hZp hZ1.ge hρ (by linarith) hx.sep
    (Real.exp_pos _).le hsmall hdiff hE hgCE hg
  have hν0 : 0 ≤ ν := (neutralNorm_nonneg _ _).trans (hx.neutral i 1 one_pos)
  have hmassi : (1 - ν) * (4 * Real.pi * g) ≤ mass (core Z (x i) d) := by
    have := (abs_le.1 (hx.mass i)).1
    linarith
  have hlogc : Real.log (1 / Real.exp (-L)) = L := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  refine ⟨i, le_of_lt ?_⟩
  refine lt_pole_core hg hZp (x i) (a := 1 - (CE + 3) * g) (ν := ν) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by linarith)) ?_ ?_ (hx.neutral i 1 one_pos) (by linarith)
    (by linarith) ?_
  · rw [hlogc]
    linarith
  · calc ‖bsMul (core Z (x i) d) 1‖ ≤ ‖bsMul Z 1‖ :=
          norm_bsMul_mono hg (isPot_core hZp _ _) hZp (core_le hZp.nonneg _ _) one_pos
      _ = 1 := hZ1
  · rw [hlogc]
    have hP : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have hA0 : 5 / 16 ≤ (1 - (CE + 3) * g) / 2 - ν := by linarith
    have hM0 : 7 / 8 * (4 * Real.pi * g) ≤ mass (core Z (x i) d) := by
      have h4 : 0 ≤ 4 * Real.pi * g := by positivity
      calc 7 / 8 * (4 * Real.pi * g) ≤ (1 - ν) * (4 * Real.pi * g) :=
            mul_le_mul_of_nonneg_right (by linarith) h4
        _ ≤ _ := hmassi
    have hLd : 2 * CE + 13 / 2 ≤ L - 2 * d := by linarith
    have h1 : (2 * Real.pi)⁻¹ * (2 * CE + 13 / 2) ≤ (2 * Real.pi)⁻¹ * (L - 2 * d) :=
      mul_le_mul_of_nonneg_left hLd hP
    have h2 : (2 * Real.pi)⁻¹ * (2 * CE + 13 / 2) * (5 / 16) ≤
        (2 * Real.pi)⁻¹ * (L - 2 * d) * ((1 - (CE + 3) * g) / 2 - ν) :=
      mul_le_mul h1 hA0 (by norm_num) (mul_nonneg hP (by linarith))
    have h3 : (2 * Real.pi)⁻¹ * (2 * CE + 13 / 2) * (5 / 16) * (7 / 8 * (4 * Real.pi * g)) ≤
        (2 * Real.pi)⁻¹ * (L - 2 * d) * ((1 - (CE + 3) * g) / 2 - ν) *
          mass (core Z (x i) d) :=
      mul_le_mul h2 hM0 (by positivity) (mul_nonneg (mul_nonneg hP (by linarith)) (by linarith))
    have heq : (2 * Real.pi)⁻¹ * (2 * CE + 13 / 2) * (5 / 16) * (7 / 8 * (4 * Real.pi * g)) =
        (2 * CE + 13 / 2) * (35 / 64) * g := by
      field_simp
      ring
    linarith [mul_pos hCE hg]

end LTSmallExp.Disks
