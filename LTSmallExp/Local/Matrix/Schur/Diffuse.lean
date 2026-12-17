import LTSmallExp.Local.Matrix.Schur.DiffuseAux

/-!
# The Schur complement of the cores: the diffuse blocks at complex momentum (`local-matrix.md` §6)

At complex momentum `k = e^z`, on the rectangle `-27T < Re z < 1/2`, `|Im z| < c₀`, for the region
`Dᶜ` off the core disks (`D = coreRegion`):

* `diffuse_block_le`: `‖1_{Dᶜ} B_Z(e^z) 1_{Dᶜ}‖ ≤ 1 - √g`;
* `diffuse_coupling_le`: `‖1_{Dᶜ} B_Z(e^z) 1_D‖ ≤ e^{-c/g}`.

Proof (paper, lines 627–632). Take `c₀ = 1`, so `Re k = e^{Re z} cos(Im z) > e^{-27T}/2 ≥ e^{-30T}`.
`1_{Dᶜ} B_Z(k) 1_{Dᶜ}` is the Birman–Schwinger operator of the diffuse remainder `R = Z 1_{Dᶜ}`
(`Disks.diffuse`, the disks being disjoint). By domination (`norm_kernelOpC_le`,
`|K₀(kt)| ≤ K₀((Re k) t)`) its norm is at most `‖B_R(Re k)‖`, which decreases in the momentum, so
`LocalCores.diffuse_norm` applies. The coupling has kernel dominated by
`√R(x) G_κ(x - y) √(Z 1_D)(y)`, `κ = Re k`, and a Cauchy–Schwarz test bounds its norm by `√(AB)`
(`exists_norm_diffuseCoupling_le`). Here `A = sup_x ∫ e^{-κ|x-y|/2} (Z 1_D)(y) dy ≤ C e^{60T} g`
by smoothing over unit disks, which carry `Z`-mass `O(g)` (`Disks.disk`). Also
`B = sup_{y ∈ D} ∫ R(x) (e^{κ|x-y|/4} G_κ(x - y))² dx`. Within `e^{100T}` of a core
`R ≤ e^{-2/g}` (`LocalCores.diffuse_small`) and `‖e^{κ|·|/4} G_κ‖₂² ≤ C κ^{-2}`. Beyond it the
weight decays like `e^{-κ e^{100T}/2} ≤ e^{-2/g}`. So `AB ≤ C e^{120T} e^{-2/g} ≤ e^{-1/g}`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-- **The diffuse block**: `‖1_{Dᶜ} B_Z(e^z) 1_{Dᶜ}‖ ≤ 1 - √g`. -/
theorem diffuse_block_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c₀ : ℝ, 0 < ν₀ ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
          ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
              bsC Z (Complex.exp z) ∘L
              restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl‖ ≤
            1 - Real.sqrt g := by
  intro b csep hb hcsep
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    (Disks.tendsto_coreRad hb).eventually (eventually_le_nhds (half_pos hcsep))]
    with g ⟨hg, hg1⟩ hd
  intro n Cs lam ε Z m x hZ _ hx z hz _ hzi
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hT := Disks.T_ge_one hg hg1.le
  have hdisj : ∀ i j, i ≠ j → 2 * Disks.coreRad b g ≤ dist (x i) (x j) := fun i j hij => by
    linarith [hx.sep i j hij]
  have hR := Disks.isPot_diffuse hZp hdisj
  have hκ := exp_neg_div_two_lt_re_exp hz hzi
  have hk : 0 < (Complex.exp z).re := lt_trans (by positivity) hκ
  calc _ ≤ ‖bsMul (Disks.diffuse Z x (Disks.coreRad b g)) (Complex.exp z).re‖ :=
        norm_restrC_compl_bsC_restrC_compl_le hg hZp (measurableSet_coreRegion g b x) hR
          (fun p hp => diffuse_eq_of_notMem Z hp) hk
    _ ≤ ‖bsMul (Disks.diffuse Z x (Disks.coreRad b g)) (Real.exp (-30 * Scales.T g))‖ :=
        Disks.norm_bsMul_antitone hg hR (Real.exp_pos _) ((exp_neg_thirty_le hT).trans hκ.le)
    _ ≤ 1 - Real.sqrt g := hx.diffuse_norm

/-- **The core–diffuse coupling**: `‖1_{Dᶜ} B_Z(e^z) 1_D‖ ≤ e^{-c/g}`. -/
theorem diffuse_coupling_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c c₀ : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
          ‖restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl ∘L
              bsC Z (Complex.exp z) ∘L
              restrC (coreRegion g b x) (measurableSet_coreRegion g b x)‖ ≤
            Real.exp (-(c / g)) := by
  intro b csep hb hcsep
  obtain ⟨Cd, cd, hCd, -, hdisk⟩ := Disks.disk
  obtain ⟨C₁, C₂, hC₁, hC₂, hcoup⟩ := exists_norm_diffuseCoupling_le
  refine ⟨1, 1 / 2, 1, one_pos, one_half_pos, one_pos, fun _ _ _ => ?_⟩
  filter_upwards [hdisk, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    (Disks.tendsto_coreRad hb).eventually
      (eventually_le_nhds (show (0 : ℝ) < min (csep / 2) (1 / 2) by positivity)),
    Deletion.eventually_mul_exp_neg_T_le 8 1 (a := 73) (by norm_num) one_pos,
    Deletion.eventually_mul_exp_T_mul_exp_neg_le (C₁ * Cd * (C₂ + 4 * (C₁ * Cd))) 0 120
      (c := 1) one_pos one_pos]
    with g hdg ⟨hg, hg1⟩ hd h73 h120
  intro n Cs lam ε Z m x hZ hε hx z hz _ hzi
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hT := Disks.T_ge_one hg hg1.le
  have hdisj : ∀ i j, i ≠ j → 2 * Disks.coreRad b g ≤ dist (x i) (x j) := fun i j hij => by
    linarith [hx.sep i j hij, hd.trans (min_le_left _ _)]
  have hκ := exp_neg_div_two_lt_re_exp hz hzi
  have hκ0 : 0 < (Complex.exp z).re := lt_trans (by positivity) hκ
  have h8 : 8 / g ≤ Real.exp (73 * Scales.T g) := by
    rw [Real.rpow_neg_one] at h73
    have he : Real.exp (-(73 * Scales.T g)) * Real.exp (73 * Scales.T g) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 8 / g = 8 * g⁻¹ * Real.exp (-(73 * Scales.T g)) * Real.exp (73 * Scales.T g) := by
          rw [mul_assoc (8 * g⁻¹), he]; ring
      _ ≤ 1 * Real.exp (73 * Scales.T g) := mul_le_mul_of_nonneg_right h73 (Real.exp_pos _).le
      _ = _ := one_mul _
  have hκL : 2 / g ≤ (Complex.exp z).re * (Real.exp (100 * Scales.T g) / 2) := by
    have he : Real.exp (-(27 * Scales.T g)) / 2 * (Real.exp (100 * Scales.T g) / 2) =
        Real.exp (73 * Scales.T g) / 4 := by
      rw [div_mul_div_comm, ← Real.exp_add]
      congr 1
      · congr 1; ring
      · norm_num
    calc 2 / g = 8 / g / 4 := by ring
      _ ≤ Real.exp (73 * Scales.T g) / 4 := by gcongr
      _ = Real.exp (-(27 * Scales.T g)) / 2 * (Real.exp (100 * Scales.T g) / 2) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ.le (by positivity)
  have hκL1 : 1 ≤ (Complex.exp z).re * (Real.exp (100 * Scales.T g) / 2) := by
    have : 1 ≤ 2 / g := by rw [le_div_iff₀ hg]; linarith
    linarith
  have hsmall : ∀ i, ∀ᵐ p, dist p (x i) < Real.exp (100 * Scales.T g) / 2 + Disks.coreRad b g →
      Disks.diffuse Z x (Disks.coreRad b g) p ≤ Real.exp (-2 / g) := fun i =>
    (hx.diffuse_small i).mono fun p hp hpL => hp (hpL.trans_le (by
      have h1 : 1 ≤ Real.exp (100 * Scales.T g) := Real.one_le_exp (by linarith)
      linarith [hd.trans (min_le_right _ _)]))
  refine (hcoup (k := Complex.exp z) hg hZp hdisj hκ0 (mul_nonneg hCd.le hg.le)
    (hdg n Cs lam ε Z hZ hε).2.2 (Real.exp_pos _).le hsmall hκL1).trans ?_
  refine sqrt_coupling_le hC₁ hC₂ hCd.le hg hg1.le hT ((exp_neg_thirty_le hT).trans hκ.le) hκL ?_
  simpa only [neg_zero, Real.rpow_zero, mul_one] using h120

end Schur

end LTSmallExp.Local
