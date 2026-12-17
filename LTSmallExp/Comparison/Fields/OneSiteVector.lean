import LTSmallExp.Comparison.Fields.OneSiteVectorXi

/-!
# One site: existence of site vectors (paper, (O2)–(O5), lines 1222–1237)

For a well satisfying the site hypotheses the site family satisfies the hypotheses of the
abstract family with `ε = m √Q`, `Q = 4 e^{−2β/g} + μ(σ)/m`, and `√Q ≤ 3 e^{−c₀/g}`,
`c₀ = min(β, 1/8)`. Hence `ε, δ = O(e^{−c₀/g})`, and the site coordinate `ξ = R ũ` has all the
properties of a site vector on the disk `|z − log p| < 1/8` with `c = c₀/2` once `g` is small.
The bound `C = 64(2M + 1)(1 + 16M)`, with the absolute row bound `M` of `exists_row_bound`, does
not depend on `β`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

section Fixed

variable {Y : Plane → ℝ} [IsProbabilityMeasure (siteMeasure Y)] {M ε : ℝ}
  {ζ : Lp ℂ 2 (siteMeasure Y)}

/-- `Re ξ(log p) ≥ 0`. -/
lemma re_siteXi_pole_nonneg
    (hrow : ∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
      ∫⁻ x', ‖kap Y z y x'‖ₑ ^ 2 ∂(siteMeasure Y) ≤ ENNReal.ofReal (M ^ 2))
    (F : FamHyp (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (1 / 4)
      (mass Y / (2 * Real.pi)) ε M ζ)
    (hδ : FamHyp.Ks ε M / (mass Y / (2 * Real.pi)) ≤ 1 / 2) (hp : 0 < pole Y)
    (hm : 0 < mass Y) (hζ0 : ∀ᵐ x ∂siteMeasure Y, (ζ x).im = 0 ∧ 0 ≤ (ζ x).re) (y : Plane) :
    0 ≤ (siteXi Y ((Real.log (pole Y) : ℝ) : ℂ) y).re := by
  obtain ⟨hR0, hR1⟩ := siteR_pole hrow F hδ
  have hu : siteU Y ((Real.log (pole Y) : ℝ) : ℂ) = ζ := F.schurU_l
  have hs : siteS Y ((Real.log (pole Y) : ℝ) : ℂ) = 0 := F.schurS_l
  have hK : 0 ≤ (kerApplyC (siteMeasure Y) (kap Y ((Real.log (pole Y) : ℝ) : ℂ)) ζ y).re := by
    rw [kerApplyC]
    by_cases hi : Integrable (fun x => kap Y ((Real.log (pole Y) : ℝ) : ℂ) y x * ζ x)
      (siteMeasure Y)
    · have h := integral_re hi
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hζ0] with x hx
      show 0 ≤ (kap Y ((Real.log (pole Y) : ℝ) : ℂ) y x * ζ x).re
      rw [kap_log_pole hp, Complex.re_ofReal_mul]
      exact mul_nonneg (mul_nonneg hm.le (LTFixedRank.freeKernel_nonneg _ _)) hx.2
    · rw [integral_undef hi, Complex.zero_re]
  rw [siteXi, siteUt, hu, hs, sub_zero, Complex.mul_re, hR0, zero_mul, sub_zero]
  exact mul_nonneg hR1.le hK

/-- The site coordinate has the properties of a site vector on `|z − log p| < 1/8`. -/
theorem siteXi_spec
    (hrow : ∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
      ∫⁻ x', ‖kap Y z y x'‖ₑ ^ 2 ∂(siteMeasure Y) ≤ ENNReal.ofReal (M ^ 2))
    (F : FamHyp (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (1 / 4)
      (mass Y / (2 * Real.pi)) ε M ζ)
    (hδ : FamHyp.Ks ε M / (mass Y / (2 * Real.pi)) ≤ 1 / 2) (hYm : Measurable Y)
    (hd : ∀ y, 0 ≤ dens Y y) (hm : 0 < mass Y) (hp : 0 < pole Y)
    (hζ0 : ∀ᵐ x ∂siteMeasure Y, (ζ x).im = 0 ∧ 0 ≤ (ζ x).re) {η C : ℝ}
    (hC : 16 * (4 * (2 * M + 1) * (1 + 16 * M)) ≤ C)
    (hmean : 3 / 2 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) ≤ η)
    (hder : ((24 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) + 64 * ε) * (1 + 16 * M)) ^ 2
      ≤ η) :
    (∀ z, Measurable (siteXi Y z)) ∧
    (∀ y, DifferentiableOn ℂ (fun z => siteXi Y z y)
      (ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8))) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8), ∀ y, ‖siteXi Y z y‖ ≤ C) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8 / 2), ∀ y,
      ‖deriv (fun w => siteXi Y w y) z‖ ≤ C) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8), ∀ y,
      siteXi Y (conj z) y = conj (siteXi Y z y)) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8),
      siteForm Y (Complex.exp z) (siteXi Y z) (siteXi Y z) =
        ((Real.log (pole Y) : ℝ) : ℂ) - z) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8), ∀ h : Plane → ℂ,
      MemLp h 2 (siteMeasure Y) → IsNeutral Y h → siteForm Y (Complex.exp z) (siteXi Y z) h = 0) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8 / 2),
      ‖(∫ y, siteXi Y z y ∂siteMeasure Y) - 1‖ ≤ η) ∧
    (∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8 / 2),
      ∫ y, ‖deriv (fun w => siteXi Y w y) z‖ ^ 2 ∂siteMeasure Y ≤ η) ∧
    (∀ y, 0 ≤ (siteXi Y ((Real.log (pole Y) : ℝ) : ℂ) y).re) := by
  have h8 : ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8) ⊆
      ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4) := ball_subset_ball (by norm_num)
  have h16 : ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8 / 2) ⊆
      ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8) := ball_subset_ball (by norm_num)
  have hM := F.M_nonneg
  have hC0 : 4 * (2 * M + 1) * (1 + 16 * M) ≤ C := by
    have : 0 ≤ 4 * (2 * M + 1) * (1 + 16 * M) := by positivity
    linarith
  have hdiff : ∀ y, DifferentiableOn ℂ (fun w => siteXi Y w y)
      (ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8)) := fun y w hw =>
    (hasDerivAt_siteXi hrow F hδ hm (h8 hw) y).differentiableAt.differentiableWithinAt
  refine ⟨measurable_siteXi, hdiff,
    fun z hz y => (norm_siteXi_le hrow F hδ (h8 hz) y).trans hC0, fun z hz y => ?_,
    fun z hz y => siteXi_conj hrow F hδ (h8 hz) y,
    fun z hz => siteForm_siteXi_self hrow F hδ hYm hd hm (h8 hz),
    fun z hz h hh hn => siteForm_siteXi_neutral hrow F hYm hd hm (h8 hz) hh hn,
    fun z hz => ?_, fun z hz => (integral_deriv_siteXi_le hrow F hδ hm (h16 hz)).trans hder,
    re_siteXi_pole_nonneg hrow F hδ hp hm hζ0⟩
  · have h := norm_deriv_le_of_ball (by norm_num : (0 : ℝ) < 1 / 8) (hdiff y) hz 0
      (fun w hw => by rw [sub_zero]; exact norm_siteXi_le hrow F hδ (h8 hw) y)
    calc _ ≤ _ := h
      _ = 16 * (4 * (2 * M + 1) * (1 + 16 * M)) := by ring
      _ ≤ C := hC
  · rw [integral_siteXi hrow F (h8 (h16 hz))]
    exact (norm_siteR_sub_le F hδ (h8 (h16 hz))).trans hmean

end Fixed

lemma eventually_exp_neg_le {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c / g)) ≤ η := by
  filter_upwards [Ioc_mem_nhdsGT (mul_pos hc hη)] with g ⟨hg, hgη⟩
  have h := OneSiteBasic.exp_neg_inv_le (div_pos hg hc)
  rw [one_div_div] at h
  calc Real.exp (-(c / g)) ≤ g / c := h
    _ ≤ η := by rw [div_le_iff₀ hc, mul_comm]; exact hgη

lemma Ks_div_eq {m s M : ℝ} (hm : m ≠ 0) :
    FamHyp.Ks (m * s) M / (m / (2 * Real.pi)) =
      2 * Real.pi * s * ((1 + 16 * M) * (16 * M + 18)) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold FamHyp.Ks
  field_simp

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

/-- `m √Q ≤ e^{−c₀/g}` and `√Q ≤ 3 e^{−c₀/g}` for `c₀ ≤ min(β, 1/4)`. -/
lemma sqrt_Q_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) (hg1 : g ≤ 1 / 100)
    {c₀ : ℝ} (hc₀β : c₀ ≤ β) (hc₀ : c₀ ≤ 1 / 4) :
    mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) ≤
        Real.exp (-(c₀ / g)) ∧
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) ≤
        3 * Real.exp (-(c₀ / g)) := by
  have hm1 := OneSiteFields.mass_ge H hν hg
  have hm2 := mass_le H hν hg
  have hs := OneSiteGaps.mass_tail_le H
  have hm : 0 < mass (Cc + σ) := OneSiteFields.mass_pos H hν hg
  have hπ := Real.pi_pos
  have hE0 : 0 < Real.exp (-(c₀ / g)) := Real.exp_pos _
  have h1 : Real.exp (-β / g) ≤ Real.exp (-(c₀ / g)) := by
    rw [Real.exp_le_exp, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hc₀β hg.le)
  have h2 : Real.exp (-(1 / (2 * g))) ≤ Real.exp (-(c₀ / g)) ^ 2 := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    have hgi := inv_pos.2 hg
    have e1 : c₀ / g = c₀ * g⁻¹ := div_eq_mul_inv _ _
    have e2 : 1 / (2 * g) = 1 / 2 * g⁻¹ := by ring
    rw [e1, e2]
    nlinarith
  have h3 : Real.exp (-(1 / g)) ≤ 2 * g * Real.exp (-(1 / (2 * g))) := by
    have h := OneSiteBasic.exp_neg_inv_le (show 0 < 2 * g by positivity)
    have e : Real.exp (-(1 / g)) = Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / (2 * g))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have h4 : mass σ / mass (Cc + σ) ≤ Real.exp (-(c₀ / g)) ^ 2 := by
    rw [div_le_iff₀ hm]
    have hP : 0 ≤ Real.pi * g * Real.exp (-(c₀ / g)) ^ 2 := by positivity
    calc mass σ ≤ 2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10 := hs
      _ ≤ 2 * Real.pi * (2 * g * Real.exp (-(c₀ / g)) ^ 2) / 10 ^ 10 := by
          gcongr
          exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ Real.exp (-(c₀ / g)) ^ 2 * (2 * Real.pi * g) := by linarith
      _ ≤ Real.exp (-(c₀ / g)) ^ 2 * mass (Cc + σ) := by gcongr
  have hQ : 4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ) ≤
      (3 * Real.exp (-(c₀ / g))) ^ 2 := by
    have : Real.exp (-β / g) ^ 2 ≤ Real.exp (-(c₀ / g)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 2
    have : 0 ≤ Real.exp (-(c₀ / g)) ^ 2 := by positivity
    linarith
  have hsq : Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) ≤
      3 * Real.exp (-(c₀ / g)) :=
    calc _ ≤ Real.sqrt ((3 * Real.exp (-(c₀ / g))) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = 3 * Real.exp (-(c₀ / g)) := Real.sqrt_sq (by positivity)
  refine ⟨?_, hsq⟩
  have hπg : Real.pi * g ≤ 1 / 24 := by nlinarith [Real.pi_le_four]
  have h5 := mul_le_mul_of_nonneg_right hπg hE0.le
  calc mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))
      ≤ 8 * Real.pi * g * (3 * Real.exp (-(c₀ / g))) := by gcongr
    _ ≤ Real.exp (-(c₀ / g)) := by linarith

/-- (O2)–(O5) Site vectors on `|z − log p| < ρ`, written out field by field. The radius `ρ`
and the bound `C` do not depend on `β`. -/
theorem exists_siteVector_data_uniform : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    ∃ c ν₀ : ℝ, 0 < c ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
        ∃ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) ∧
          (∀ y, DifferentiableOn ℂ (fun z => ξ z y)
            (ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ)) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2), ∀ y,
            ‖deriv (fun w => ξ w y) z‖ ≤ C) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y,
            ξ (conj z) y = conj (ξ z y)) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ,
            siteForm (Cc + σ) (Complex.exp z) (ξ z) (ξ z) =
              ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) - z) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ h : Plane → ℂ,
            MemLp h 2 (siteMeasure (Cc + σ)) → IsNeutral (Cc + σ) h →
              siteForm (Cc + σ) (Complex.exp z) (ξ z) h = 0) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2),
            ‖(∫ y, ξ z y ∂siteMeasure (Cc + σ)) - 1‖ ≤ Real.exp (-(c / g))) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2),
            ∫ y, ‖deriv (fun w => ξ w y) z‖ ^ 2 ∂siteMeasure (Cc + σ) ≤ Real.exp (-(c / g))) ∧
          (∀ y, 0 ≤ (ξ ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y).re) := by
  obtain ⟨M, hM, hrowM⟩ := exists_row_bound
  refine ⟨1 / 8, 16 * (4 * (2 * M + 1) * (1 + 16 * M)), by norm_num, by positivity,
    fun β hβ => ?_⟩
  have hc₀ : 0 < min β (1 / 8) := lt_min hβ (by norm_num)
  have hc₀β : min β (1 / 8) ≤ β := min_le_left _ _
  have hc₀8 : min β (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have hK₁ : 0 < 6 * Real.pi * ((1 + 16 * M) * (16 * M + 18)) := by positivity
  have hK₂ : 0 < (24 * (6 * Real.pi * ((1 + 16 * M) * (16 * M + 18))) + 64) * (1 + 16 * M) := by
    positivity
  refine ⟨min β (1 / 8) / 2, 1 / 8, by positivity, by norm_num, fun ν hν hν8 => ?_⟩
  have hη : 0 < min (1 / 4) (min (1 / (2 * (6 * Real.pi * ((1 + 16 * M) * (16 * M + 18)))))
      (1 / ((24 * (6 * Real.pi * ((1 + 16 * M) * (16 * M + 18))) + 64) * (1 + 16 * M)) ^ 2)) := by
    positivity
  filter_upwards [hrowM β hβ ν hν (by linarith),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_exp_neg_le hη (half_pos hc₀)] with g hrow hg' hE t x Cc σ H
  obtain ⟨hg, hg1⟩ := hg'
  have hν2 : ν ≤ 1 / 2 := by linarith
  have hd := OneSiteFields.dens_nonneg H hν2 hg
  have hm := OneSiteFields.mass_pos H hν2 hg
  have hYi : Integrable (Cc + σ) :=
    (OneSiteBasic.integrable_core H hν2 hg).add (OneSiteGaps.integrable_tail H)
  have := isProbabilityMeasure_siteMeasure hd hm hYi
  have hadm := OneSiteGaps.admissible_well H hν2 hg
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hrow' := hrow t x Cc σ H
  obtain ⟨ζ, hζ, hζ1, hζ0⟩ :=
    exists_perron hg hadm hYi hm hp (isHS_kap hrow' (mem_ball_self (by norm_num)))
  set K₁ := 6 * Real.pi * ((1 + 16 * M) * (16 * M + 18)) with hK₁def
  set K₂ := (24 * K₁ + 64) * (1 + 16 * M) with hK₂def
  set E₂ := Real.exp (-(min β (1 / 8) / 2 / g)) with hE₂def
  have hE₂0 : 0 < E₂ := Real.exp_pos _
  have hEE : Real.exp (-(min β (1 / 8) / g)) = E₂ ^ 2 := by
    rw [hE₂def, sq, ← Real.exp_add]; congr 1; ring
  have hE₂1 : E₂ ≤ 1 / 4 := hE.trans (min_le_left _ _)
  have hE₂K₁ : E₂ ≤ 1 / (2 * K₁) := hE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE₂K₂ : E₂ ≤ 1 / K₂ ^ 2 := hE.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hE₂K₁
  rw [le_div_iff₀ (by positivity)] at hE₂K₂
  have hE₂le : E₂ ≤ 1 := by linarith
  have hEsq : E₂ ^ 2 ≤ E₂ := pow_le_of_le_one hE₂0.le hE₂le two_ne_zero
  have hEcube : E₂ ^ 3 ≤ E₂ := pow_le_of_le_one hE₂0.le hE₂le (by norm_num)
  obtain ⟨hε, hsq⟩ := sqrt_Q_le H hν2 hg hg1 hc₀β (by linarith : min β (1 / 8) ≤ 1 / 4)
  rw [hEE] at hε hsq
  have hsmall : mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) *
      (1 / 4) ≤ 1 / 16 := by linarith
  have F : FamHyp (oneLp (siteMeasure (Cc + σ))) (siteT (Cc + σ)) (Real.log (pole (Cc + σ)))
      (1 / 4) (mass (Cc + σ) / (2 * Real.pi))
      (mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M ζ :=
    famHyp_site hrow' H hg hg1 hν8 hM.le hζ hζ1 hsmall
  have hP : 0 ≤ (1 + 16 * M) * (16 * M + 18) := by positivity
  have hδ0 : FamHyp.Ks (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
        (mass (Cc + σ) / (2 * Real.pi)) ≤ K₁ * E₂ ^ 2 := by
    rw [Ks_div_eq hm.ne', hK₁def]
    have hπ := Real.pi_pos
    calc 2 * Real.pi * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) *
          ((1 + 16 * M) * (16 * M + 18))
        ≤ 2 * Real.pi * (3 * E₂ ^ 2) * ((1 + 16 * M) * (16 * M + 18)) := by gcongr
      _ = 6 * Real.pi * ((1 + 16 * M) * (16 * M + 18)) * E₂ ^ 2 := by ring
  have hK₁E : K₁ * E₂ ^ 2 ≤ K₁ * E₂ := mul_le_mul_of_nonneg_left hEsq hK₁.le
  have hδ : FamHyp.Ks (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
        (mass (Cc + σ) / (2 * Real.pi)) ≤ 1 / 2 := by linarith
  have hmean : 3 / 2 * (FamHyp.Ks (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
        (mass (Cc + σ) / (2 * Real.pi))) ≤ E₂ := by
    have : K₁ * E₂ ^ 2 = (K₁ * E₂) * E₂ := by ring
    nlinarith
  have hδnn := Ks_div_nonneg F
  have hεnn := F.hε
  have hX : (24 * (FamHyp.Ks (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
        (mass (Cc + σ) / (2 * Real.pi))) + 64 * (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)))) * (1 + 16 * M) ≤
        K₂ * E₂ ^ 2 := by
    calc _ ≤ (24 * (K₁ * E₂ ^ 2) + 64 * E₂ ^ 2) * (1 + 16 * M) := by
          have : 0 ≤ 1 + 16 * M := by positivity
          gcongr
      _ = K₂ * E₂ ^ 2 := by rw [hK₂def]; ring
  have hder : ((24 * (FamHyp.Ks (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
        (mass (Cc + σ) / (2 * Real.pi))) + 64 * (mass (Cc + σ) *
      Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)))) * (1 + 16 * M)) ^ 2 ≤
        E₂ := by
    have hX0 : 0 ≤ (24 * (FamHyp.Ks (mass (Cc + σ) *
        Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M /
          (mass (Cc + σ) / (2 * Real.pi))) + 64 * (mass (Cc + σ) *
        Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)))) * (1 + 16 * M) := by
      have : 0 ≤ 1 + 16 * M := by positivity
      positivity
    calc _ ≤ (K₂ * E₂ ^ 2) ^ 2 := pow_le_pow_left₀ hX0 hX 2
      _ = (E₂ * K₂ ^ 2) * E₂ ^ 3 := by ring
      _ ≤ 1 * E₂ ^ 3 := by gcongr
      _ ≤ E₂ := by linarith
  exact ⟨siteXi (Cc + σ), siteXi_spec hrow' F hδ hadm.1 hd hm hp hζ0 le_rfl hmean hder⟩

/-- (O2)–(O5) Site vectors on `|z − log p| < ρ`, written out field by field. -/
theorem exists_siteVector_data : ∃ ρ : ℝ, 0 < ρ ∧ ∀ β : ℝ, 0 < β → ∃ c C ν₀ : ℝ, 0 < c ∧
    0 < C ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
        ∃ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) ∧
          (∀ y, DifferentiableOn ℂ (fun z => ξ z y)
            (ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ)) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2), ∀ y,
            ‖deriv (fun w => ξ w y) z‖ ≤ C) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y,
            ξ (conj z) y = conj (ξ z y)) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ,
            siteForm (Cc + σ) (Complex.exp z) (ξ z) (ξ z) =
              ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) - z) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ h : Plane → ℂ,
            MemLp h 2 (siteMeasure (Cc + σ)) → IsNeutral (Cc + σ) h →
              siteForm (Cc + σ) (Complex.exp z) (ξ z) h = 0) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2),
            ‖(∫ y, ξ z y ∂siteMeasure (Cc + σ)) - 1‖ ≤ Real.exp (-(c / g))) ∧
          (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2),
            ∫ y, ‖deriv (fun w => ξ w y) z‖ ^ 2 ∂siteMeasure (Cc + σ) ≤ Real.exp (-(c / g))) ∧
          (∀ y, 0 ≤ (ξ ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) y).re) := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_siteVector_data_uniform
  refine ⟨ρ, hρ, fun β hβ => ?_⟩
  obtain ⟨c, ν₀, hc, hν₀, h⟩ := h β hβ
  exact ⟨c, C, ν₀, hc, hC, hν₀, h⟩

end LTSmallExp.Comparison.OneSiteVector
