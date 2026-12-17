import LTSmallExp.Comparison.Reduction.Profile

/-!
# The surplus identity for the wells (paper, line 1123)

For a configuration, `L₁ Σ_j ∫ Y_j (V^γ − Y_j^γ) ≤ S`. The decomposition
`V = Σ D_i + Σ Y_i + R` (`Config.decomp`, reordered) gives pointwise
`Σ_j Y_j (V^γ − Y_j^γ) ≤ V^p − Σ D_i^p − Σ Y_i^p − R^p` (`surplus_pointwise_inner`), and
integrating (`integral_le_surplus_of_le`) the right side becomes
`𝒫(V) − Σ 𝒫(D_i) − Σ 𝒫(Y_i) − 𝒫(R) = S`. This is the argument for the inner pieces `D_j` in
`inner_mass_explicit`, with the roles of the two families exchanged.
-/

open MeasureTheory Filter

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- `Y_j (V^γ − Y_j^γ)` is integrable: `0 ≤ Y_j ≤ V` with `V` bounded and compactly supported,
and `0 ≤ V^γ − Y_j^γ ≤ (sup V)^γ`. -/
theorem integrable_Y_mul_rpow_sub (hg : 0 < g) (hb : cfg.Basic g) (j : ι) :
    Integrable fun y => cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g) := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have hVi : Integrable cfg.V := memLp_one_iff_integrable.1
    (hb.V_compact.memLp_of_bound hb.V_meas.aestronglyMeasurable MV
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hb.V_nonneg y)]; exact hMV ⟨y, rfl⟩))
  have hYi : Integrable (cfg.Y g j) :=
    hVi.mono' (cfg.measurable_Y g hb j).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.Y_nonneg g hb.V_nonneg j y)]
      exact cfg.Y_le_V g hb.V_nonneg j y)
  refine hYi.mul_bdd (c := MV ^ g)
    ((hb.V_meas.pow_const g).sub ((cfg.measurable_Y g hb j).pow_const g)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hY0 := cfg.Y_nonneg g hb.V_nonneg j y
  have h1 : cfg.Y g j y ^ g ≤ cfg.V y ^ g :=
    Real.rpow_le_rpow hY0 (cfg.Y_le_V g hb.V_nonneg j y) hg.le
  have h2 : cfg.V y ^ g ≤ MV ^ g := Real.rpow_le_rpow (hb.V_nonneg y) (hMV ⟨y, rfl⟩) hg.le
  have h3 : 0 ≤ cfg.Y g j y ^ g := Real.rpow_nonneg hY0 _
  rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- **The surplus identity for the wells** (line 1123): `L₁ Σ_j ∫ Y_j (V^γ − Y_j^γ) ≤ S`. -/
theorem sum_integral_well_le_surplus (hg : 0 < g) (hb : cfg.Basic g) :
    L1 g * ∑ j, ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g) ≤ cfg.surplus g := by
  have hdec : ∀ y, cfg.V y = ∑ i, cfg.D g i y + ∑ i, cfg.Y g i y + cfg.R g y := fun y => by
    linarith [cfg.decomp g hb y]
  have h := integral_le_surplus_of_le hg (cfg.isPot_V g hb) (cfg.measurable_D g hb)
    (cfg.D_nonneg g) (cfg.measurable_Y g hb) (cfg.Y_nonneg g hb.V_nonneg)
    (cfg.measurable_R g hb) (cfg.R_nonneg g) hdec
    (f := fun y => ∑ j, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g))
    (fun y => Finset.sum_nonneg fun j _ => mul_nonneg (cfg.Y_nonneg g hb.V_nonneg j y)
      (sub_nonneg.2 (Real.rpow_le_rpow (cfg.Y_nonneg g hb.V_nonneg j y)
        (cfg.Y_le_V g hb.V_nonneg j y) hg.le)))
    (fun y => surplus_pointwise_inner hg (fun i => cfg.D_nonneg g i y)
      (fun i => cfg.Y_nonneg g hb.V_nonneg i y) (cfg.R_nonneg g y) (hdec y))
  rw [← integral_finsetSum Finset.univ fun j _ => cfg.integrable_Y_mul_rpow_sub hg hb j]
  refine h.trans_eq ?_
  simp only [Config.surplus, Config.Pin]
  ring

end Config

end LTSmallExp.Comparison
