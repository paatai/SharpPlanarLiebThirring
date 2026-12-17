import LTSmallExp.Comparison.Reduction.OffsumActive
import LTSmallExp.Comparison.Reduction.BandDataSites
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Cubes.GradBridge

/-!
# Band-unit field bounds of the active sites

(paper, lines 1241–1247.) For an active site `i` of a band and `z` in the band rectangle, the
active field `u_i(z) = G(e^{2z}) f_i(z)` and its gradient are, almost everywhere, the field
`u = potC(e^z)(ξ̂(z) μ̂_i)` of the band-unit site vector and its pointwise gradient; `u` is
Lipschitz since the band-unit density is bounded. In band units, with the band-unit centre
`x̂_i = κ x_i`:

* (F1) `|u|, |∇u| ≤ C L(Re(e^z)|y − x̂_i|)` at distance at least `5` from `x̂_i`;
* (F2) `∫_Q (|u|^{2+g} + |∇u|^{2+g}) ≤ (C g^{−C} L(Re(e^z) dist(x̂_i, Q)))^{2+g}` on unit squares;
* `|u| ≤ C g^{−C}` everywhere: `|G_k(ξμ)| ≤ C_ξ ∫ G_{Re k}(· − y) μ(y) dy` and the row bound;
* (F3) the band-unit pole field `û_i^*(y) = u_i^*(y/κ)` has the pole field bounds with pole
  `pole(Ŷ_i)` and centre `x̂_i`.

`BandSites.SiteFieldBounds` collects these for one site, with the facts on the band-unit density
they need; `Config.bandSites_siteFieldBounds` and `CompactConfig.bandSites_siteFieldBounds`
provide them for the active sites of every band, for small `g`, uniformly over configurations.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale freeKernel)

/-! ### Fields and pole fields under a change of units -/

namespace SiteVector

variable {s g ρ c C : ℝ} {Y Yt : Plane → ℝ}

theorem field_move (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (sv : SiteVector g Yt ρ c C) (z : ℂ) (y : Plane) :
    (sv.move hs x₀ hY hp).field z y = sv.field (z - (Real.log s : ℂ)) (s • (y - x₀)) := by
  simp only [field]
  rw [SiteMove.exp_eq_mul_exp_sub_log hs z]
  exact SiteMove.potC_units hs x₀ _ (sv.src (z - (Real.log s : ℂ))) _
    (move_src hs x₀ hY hp sv z) y

theorem poleField_move (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (sv : SiteVector g Yt ρ c C) (y : Plane) :
    (sv.move hs x₀ hY hp).poleField y = sv.poleField (s • (y - x₀)) := by
  simp only [poleField]
  rw [field_move]
  subst hY
  rw [SiteMove.log_pole_rescale hs x₀ hp, Complex.ofReal_sub]

theorem poleField_ofEq (sv : SiteVector g Y ρ c C) {Y' : Plane → ℝ} (h : Y = Y') :
    (sv.ofEq h).poleField = sv.poleField := by
  subst h
  rfl

theorem measurable_src (sv : SiteVector g Y ρ c C) (hm : Measurable (dens Y)) (z : ℂ) :
    Measurable (sv.src z) :=
  (sv.measurable z).mul (Complex.measurable_ofReal.comp hm)

theorem norm_src_le (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ)
    (hd0 : ∀ y, 0 ≤ dens Y y) {b : ℝ} (hb : ∀ y, dens Y y ≤ b) (y : Plane) :
    ‖sv.src z y‖ ≤ C * b := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (sv.bound z hz y)
  rw [src, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 y)]
  exact mul_le_mul (sv.bound z hz y) (hb y) (hd0 y) hC

theorem norm_src_le_mul (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ)
    (hd0 : ∀ y, 0 ≤ dens Y y) (y : Plane) : ‖sv.src z y‖ ≤ C * dens Y y := by
  rw [src, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 y)]
  exact mul_le_mul_of_nonneg_right (sv.bound z hz y) (hd0 y)

/-- The field of a site vector with a bounded density is Lipschitz. -/
theorem lipschitz_field (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ)
    (hk : 0 < (Complex.exp z).re) (hm : Measurable (dens Y)) (hd0 : ∀ y, 0 ≤ dens Y y)
    {b : ℝ} (hb : ∀ y, dens Y y ≤ b) : ∃ K : ℝ≥0, LipschitzWith K (sv.field z) :=
  ⟨_, Cubes.lipschitzWith_potC hk (sv.measurable_src hm z) (B := (C * b).toNNReal)
    fun y => (sv.norm_src_le hz hd0 hb y).trans (Real.le_coe_toNNReal _)⟩

end SiteVector

/-! ### The bound `|u| ≤ C g^{−1}` -/

namespace BqFields

theorem freeKernel_antitone {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (w : Plane) :
    freeKernel k' w ≤ freeKernel k w := by
  unfold freeKernel
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    exact mul_le_mul_of_nonneg_left (LTFixedRank.besselK0_antitoneOn
      (Set.mem_Ioi.2 (mul_pos hk hw')) (Set.mem_Ioi.2 (mul_pos (hk.trans_le hkk) hw'))
      (mul_le_mul_of_nonneg_right hkk hw'.le)) (by positivity)

/-- **The field of a site vector is bounded by `C' g^{−1}`** in units with `|log t| ≤ 1`:
`|G_k(ξμ)(y)| ≤ C ∫ G_{1/9}(y − y') μ(y') dy'` (`Re k ≥ 1/9`) and the row bound
`lintegral_freeKernel_le` with the bound (B1) of the density in `L^{1+g}`. -/
theorem norm_field_le : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ sv : SiteVector g (Cc + σ) ρ c C, ∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ y : Plane,
        ‖sv.field z y‖ ≤ C' * g⁻¹ := by
  intro ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨CB, hCB, hB1⟩ := eLpNorm_dens_le
  obtain ⟨K, hK, hrow⟩ := lintegral_freeKernel_le
  refine ⟨C * (2 * CB * K + 6), by positivity, fun ν hν hν2 => ?_⟩
  filter_upwards [hB1 β hβ ν hν hν2, Ioc_mem_nhdsGT zero_lt_one] with g hB1g ⟨hg0, hg1⟩
  intro t x Cc σ H hlogt sv z hz y
  have ht := H.t_pos
  have hp : 0 < pole (Cc + σ) := OneSiteGaps.pole_pos H hν2 hg0
  have hz2 : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 2) :=
    ball_subset_ball (by linarith) hz
  have hzρ : z ∈ siteDisk (Cc + σ) ρ := ball_subset_ball (by linarith) hz
  obtain ⟨ha9, -⟩ := OneSiteFields.momentum_bounds H hp hlogt hz2
  have hl := abs_le.1 hlogt
  have hte : Real.exp (-1) ≤ t := by
    rw [← Real.exp_log ht]
    exact Real.exp_le_exp.2 hl.1
  have hk9 : (1 / 9 : ℝ) ≤ t := by
    have : (1 / 9 : ℝ) ≤ Real.exp (-1) := by
      have h := Real.add_one_le_exp (-1)
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (-1)]
    linarith
  have hm : 0 < mass (Cc + σ) := OneSiteGaps.mass_well_pos H hν2 hg0
  have hYm : Measurable (Cc + σ) := Measurable.add H.core_meas H.tail_meas
  have hμm : Measurable (dens (Cc + σ)) := hYm.div_const _
  have hμ0 : ∀ y, 0 ≤ dens (Cc + σ) y := fun y =>
    div_nonneg (add_nonneg (H.core_nonneg y) (H.tail_nonneg y)) hm.le
  have hYi : Integrable (Cc + σ) :=
    (OneSiteBasic.integrable_core H hν2 hg0).add (OneSiteGaps.integrable_tail H)
  have hμi : Integrable (dens (Cc + σ)) := hYi.div_const _
  have hμ1 : ∫⁻ y, ENNReal.ofReal (dens (Cc + σ) y) ≤ 1 := by
    have e : ∫ y, dens (Cc + σ) y = 1 := by
      simp only [dens]
      rw [integral_div]
      exact div_self hm.ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hμi (Eventually.of_forall hμ0), e,
      ENNReal.ofReal_one]
  have hμp : eLpNorm (rescale t x (dens (Cc + σ))) (ENNReal.ofReal (1 + g)) volume ≤
      ENNReal.ofReal CB := by
    have e : dens (rescale t x (Cc + σ)) = rescale t x (dens (Cc + σ)) := by
      funext y
      simp only [dens, LTFixedRank.rescale, mass_rescale ht, mul_div_assoc]
    have h := (hB1g t x Cc σ H).1
    rw [e] at h
    exact h
  have hrow' := hrow g hg0 (1 / 9) t CB (by norm_num) hk9 hCB.le x (dens (Cc + σ)) hμm hμ0 hμ1
    hμp y
  set N := (2 * Real.pi)⁻¹ * (CB * (K * LTFixedRank.Exps.Q g) + Real.log (t / (1 / 9)) + 2)
    with hN
  have hlog : Real.log (t / (1 / 9)) ≤ 4 := by
    have h1 : t / (1 / 9) = 9 * t := by ring
    rw [h1, Real.log_mul (by norm_num) ht.ne']
    have h2 : Real.log 9 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp 3
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [pow_le_pow_left₀ (by norm_num) h4 3]
    linarith [hl.2]
  have hlog0 : 0 ≤ Real.log (t / (1 / 9)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hQ : LTFixedRank.Exps.Q g ≤ 2 * g⁻¹ := by
    simp only [LTFixedRank.Exps.Q]
    rw [div_eq_mul_inv]
    have : 0 < g⁻¹ := inv_pos.2 hg0
    nlinarith
  have hN0 : 0 ≤ N := by
    have h2 := mul_pos hCB (mul_pos hK (LTFixedRank.Exps.Q_pos hg0))
    exact mul_nonneg (by positivity) (by linarith)
  have hNle : N ≤ (2 * CB * K + 6) * g⁻¹ := by
    have hpi : (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [Real.pi_gt_three]
    have hg1' : 1 ≤ g⁻¹ := one_le_inv₀ hg0 |>.2 hg1
    have hinner : CB * (K * LTFixedRank.Exps.Q g) + Real.log (t / (1 / 9)) + 2 ≤
        (2 * CB * K + 6) * g⁻¹ := by
      have h1 : CB * (K * LTFixedRank.Exps.Q g) ≤ CB * (K * (2 * g⁻¹)) := by gcongr
      nlinarith
    have hin0 : 0 ≤ CB * (K * LTFixedRank.Exps.Q g) + Real.log (t / (1 / 9)) + 2 := by
      have h2 := mul_pos hCB (mul_pos hK (LTFixedRank.Exps.Q_pos hg0))
      linarith
    calc N ≤ 1 * (CB * (K * LTFixedRank.Exps.Q g) + Real.log (t / (1 / 9)) + 2) := by
          rw [hN]
          exact mul_le_mul_of_nonneg_right hpi hin0
      _ ≤ _ := by rw [one_mul]; exact hinner
  have hpt : ∀ x', ENNReal.ofReal ‖greenC (Complex.exp z) (y - x') * sv.src z x'‖ ≤
      ENNReal.ofReal C * ENNReal.ofReal (freeKernel (1 / 9) (y - x') * dens (Cc + σ) x') := by
    intro x'
    rw [← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul]
    have h1 : ‖greenC (Complex.exp z) (y - x')‖ ≤ freeKernel (1 / 9) (y - x') :=
      (FreeResPot.norm_greenC_le _ _).trans (freeKernel_antitone (by norm_num) ha9 _)
    have h2 := sv.norm_src_le_mul hzρ hμ0 x'
    calc ‖greenC (Complex.exp z) (y - x')‖ * ‖sv.src z x'‖
        ≤ freeKernel (1 / 9) (y - x') * (C * dens (Cc + σ) x') :=
          mul_le_mul h1 h2 (norm_nonneg _) (freeKernel_nonneg' _ _)
      _ = C * (freeKernel (1 / 9) (y - x') * dens (Cc + σ) x') := by ring
  have hlin : ∫⁻ x', ENNReal.ofReal ‖greenC (Complex.exp z) (y - x') * sv.src z x'‖ ≤
      ENNReal.ofReal (C * N) := by
    calc ∫⁻ x', ENNReal.ofReal ‖greenC (Complex.exp z) (y - x') * sv.src z x'‖
        ≤ ∫⁻ x', ENNReal.ofReal C *
            ENNReal.ofReal (freeKernel (1 / 9) (y - x') * dens (Cc + σ) x') :=
          lintegral_mono hpt
      _ = ENNReal.ofReal C *
            ∫⁻ x', ENNReal.ofReal (freeKernel (1 / 9) (y - x') * dens (Cc + σ) x') :=
          lintegral_const_mul _ ((measurable_freeKernel_sub_left _ y).mul hμm).ennreal_ofReal
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal N := by gcongr
      _ = ENNReal.ofReal (C * N) := (ENNReal.ofReal_mul hC.le).symm
  calc ‖sv.field z y‖ = ‖∫ x', greenC (Complex.exp z) (y - x') * sv.src z x'‖ := rfl
    _ ≤ (∫⁻ x', ENNReal.ofReal ‖greenC (Complex.exp z) (y - x') * sv.src z x'‖).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (C * N)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = C * N := ENNReal.toReal_ofReal (mul_nonneg hC.le hN0)
    _ ≤ C * ((2 * CB * K + 6) * g⁻¹) := mul_le_mul_of_nonneg_left hNle hC.le
    _ = C * (2 * CB * K + 6) * g⁻¹ := by ring

end BqFields

theorem PoleFieldBounds.mono {c₁ C₁ c₁' C₁' R₀ a : ℝ} {x : Plane} {u : Plane → ℝ}
    (h : PoleFieldBounds c₁ C₁ R₀ a x u) (hc : c₁' ≤ c₁) (hC : C₁ ≤ C₁') :
    PoleFieldBounds c₁' C₁' R₀ a x u :=
  ⟨h.aestronglyMeasurable, h.bdd,
    fun y => (mul_le_mul_of_nonneg_right hc (OneSiteKernel.Lfun_nonneg _)).trans (h.ge y),
    fun y hy => (h.le_far y hy).trans
      (mul_le_mul_of_nonneg_right hC (OneSiteKernel.Lfun_nonneg _))⟩

/-! ### The one-site bounds at a fixed coupling -/

/-- The one-site field bounds at the coupling `g` with constant `C`, for wells with the site
hypotheses in units with `|log t| ≤ 1` and `z` in the half disk: (F1) at distance `≥ 5`, (F2) on
unit squares, `|u| ≤ C g^{−C}`, and (F3) for the pole field. -/
def OneSiteFieldBounds (g ν β ρ c Cξ C : ℝ) : Prop :=
  ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
    ∀ sv : SiteVector g (Cc + σ) ρ c Cξ,
      (∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ y, 5 ≤ dist y x →
        ‖sv.field z y‖ ≤ C * Lfun ((Complex.exp z).re * dist y x) ∧
        ‖fderiv ℝ (sv.field z) y‖ ≤ C * Lfun ((Complex.exp z).re * dist y x)) ∧
      (∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ n : Fin 2 → ℤ,
        ∫ y in unitSquare n, (‖sv.field z y‖ ^ (2 + g) + ‖fderiv ℝ (sv.field z) y‖ ^ (2 + g)) ≤
          (C * g ^ (-C) * Lfun ((Complex.exp z).re * infDist x (unitSquare n))) ^ (2 + g)) ∧
      (∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ y, ‖sv.field z y‖ ≤ C * g ^ (-C)) ∧
      PoleFieldBounds C⁻¹ C 20 (pole (Cc + σ)) x sv.poleField

/-- The one-site field bounds hold for small `g`, with one constant `C ≥ 1`. -/
theorem eventually_oneSiteFieldBounds : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c Cξ : ℝ, 0 < β → 0 < c →
    0 < Cξ → ∃ C : ℝ, 1 ≤ C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      OneSiteFieldBounds g ν β ρ c Cξ C := by
  intro ρ hρ hρ1 β c Cξ hβ hc hCξ
  obtain ⟨C1, hC1, h1⟩ := field_le_far ρ hρ hρ1 β c Cξ hβ hc hCξ
  obtain ⟨C2, hC2, h2⟩ := field_sobolev_le ρ hρ hρ1 β c Cξ hβ hc hCξ
  obtain ⟨C3, hC3, h3⟩ := BqFields.norm_field_le ρ hρ hρ1 β c Cξ hβ hc hCξ
  obtain ⟨c₁, C₁, hc₁, hC₁, h4⟩ := SiteVector.poleField_bounds ρ hρ hρ1 β c Cξ hβ hc hCξ
  set C := max (max 1 (max C1 C2)) (max C3 (max C₁ c₁⁻¹)) with hCdef
  have hC1' : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCa : C1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCb : C2 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCc : C3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCd : C₁ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCe : c₁⁻¹ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC1', fun ν hν hν2 => ?_⟩
  filter_upwards [h1 ν hν hν2, h2 ν hν hν2, h3 ν hν hν2, h4 ν hν hν2,
    Ioc_mem_nhdsGT zero_lt_one] with g hg1 hg2 hg3 hg4 hg
  obtain ⟨hg0, hgl⟩ := hg
  have hpow : ∀ {a b : ℝ}, a ≤ b → g ^ (-a) ≤ g ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hg0 hgl (neg_le_neg hab)
  intro t x Cc σ H hlogt sv
  refine ⟨fun z hz y hy => ?_, fun z hz n => ?_, fun z hz y => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := hg1 t x Cc σ H hlogt sv z hz y hy
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hCa (OneSiteKernel.Lfun_nonneg _)),
      a2.trans (mul_le_mul_of_nonneg_right hCa (OneSiteKernel.Lfun_nonneg _))⟩
  · refine (hg2 t x Cc σ H hlogt sv z hz n).trans ?_
    have hL := OneSiteKernel.Lfun_nonneg ((Complex.exp z).re * infDist x (unitSquare n))
    have hgC2 : 0 ≤ g ^ (-C2) := Real.rpow_nonneg hg0.le _
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCb (hpow hCb) hgC2 (by linarith)) hL
  · refine (hg3 t x Cc σ H hlogt sv z hz y).trans ?_
    have e : g⁻¹ = g ^ (-(1 : ℝ)) := (Real.rpow_neg_one g).symm
    rw [e]
    exact mul_le_mul hCc (hpow hC1') (Real.rpow_nonneg hg0.le _) (by linarith)
  · refine (hg4 t x Cc σ H hlogt sv).mono ?_ hCd
    exact inv_le_of_inv_le₀ hc₁ hCe

theorem mem_siteDisk_of_mem_bandRect {W : Plane → ℝ} {d r : ℝ} (hW : |Real.log (pole W)| ≤ 2 * d)
    (hdr : 34 / 10 * d ≤ r) {z : ℂ} (hz : z ∈ bandRect d) : z ∈ siteDisk W r := by
  rw [siteDisk, mem_ball, dist_eq_norm]
  obtain ⟨hre, him⟩ := hz
  have hm := abs_le.1 hW
  have hre' := abs_lt.1 hre
  have h1 : |z.re - Real.log (pole W)| < 7 / 10 * d + 2 * d := abs_lt.2 ⟨by linarith, by linarith⟩
  calc ‖z - ((Real.log (pole W) : ℝ) : ℂ)‖
      ≤ |(z - ((Real.log (pole W) : ℝ) : ℂ)).re| + |(z - ((Real.log (pole W) : ℝ) : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - Real.log (pole W)| + |z.im| := by simp
    _ < r := by linarith

/-! ### Band-unit fields of a site -/

namespace BandSites

variable {ι : Type*} (S : BandSites ι) {κc : BandConsts}

theorem physVec_poleField (h : S.VecHyp κc) (i : ι) (y : Plane) :
    (S.physVec h i).poleField y = S.poleField κc i y := by
  refine (SiteVector.poleField_move (h.t_pos i) (S.x i) (nativeWell_eq _ _ _ _) (h.pole_ne i)
    (h.vecs i).some y).trans ?_
  simp only [BandSites.poleField, sitePoleField, nativePoleField, dite_eq_left (h.vecs i)]

/-- **The band-unit pole field** is the physical pole field in band units:
`û_i^*(y) = u_i^*(y/κ)`. -/
theorem bandVec_poleField (h : S.VecHyp κc) (i : ι) (y : Plane) :
    (S.bandVec h i).poleField y = S.poleField κc i (S.κ⁻¹ • y) := by
  refine (SiteVector.poleField_move _ _ _ _ (S.physVec h i) y).trans ?_
  rw [sub_zero, physVec_poleField]

/-- **Band-unit field bounds of a site** with constant `C ≥ 1`: the facts on the band-unit
density used for the fields, and (F1), (F2), `|u| ≤ C g^{−C}` and (F3) for the band-unit site
vector on the half disk of the site, which contains the band rectangle. -/
structure SiteFieldBounds (κc : BandConsts) (h : S.VecHyp κc) (i : ι) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  rho_pos : 0 < κc.ρ
  rho_le : κc.ρ ≤ 1
  disk : bandRect (Scales.d₀' S.g) ⊆ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)
  dens_meas : Measurable (dens (S.bs (S.Y i)))
  dens_nonneg : ∀ y, 0 ≤ dens (S.bs (S.Y i)) y
  dens_memLp : MemLp (dens (S.bs (S.Y i))) 2
  dens_bdd : ∃ b, ∀ y, dens (S.bs (S.Y i)) y ≤ b
  far : ∀ z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2), ∀ y, 5 ≤ dist y (S.xb i) →
    ‖(S.bandVec h i).field z y‖ ≤ C * Lfun ((Complex.exp z).re * dist y (S.xb i)) ∧
    ‖fderiv ℝ ((S.bandVec h i).field z) y‖ ≤ C * Lfun ((Complex.exp z).re * dist y (S.xb i))
  sobolev : ∀ z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2), ∀ n : Fin 2 → ℤ,
    ∫ y in unitSquare n, (‖(S.bandVec h i).field z y‖ ^ (2 + S.g) +
        ‖fderiv ℝ ((S.bandVec h i).field z) y‖ ^ (2 + S.g)) ≤
      (C * S.g ^ (-C) * Lfun ((Complex.exp z).re * infDist (S.xb i) (unitSquare n))) ^
        (2 + S.g)
  sup : ∀ z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2), ∀ y,
    ‖(S.bandVec h i).field z y‖ ≤ C * S.g ^ (-C)
  pole : PoleFieldBounds C⁻¹ C 20 (pole (S.bs (S.Y i))) (S.xb i) (S.bandVec h i).poleField

/-- The band-unit field bounds of a site from the one-site bounds at the coupling of the band. -/
theorem siteFieldBounds_of {ν β C : ℝ} (hOS : OneSiteFieldBounds S.g ν β κc.ρ κc.cξ κc.Cξ C)
    (hC : 1 ≤ C) (hρ : 0 < κc.ρ) (hρ1 : κc.ρ ≤ 1) (h : S.VecHyp κc) (i : ι)
    (hH : SiteHyp S.g ν β (S.t i / S.κ) (S.κ • S.x i) (rescale S.κ 0 (S.C i))
      (rescale S.κ 0 (S.σ i)))
    (hlogt : |Real.log (S.t i / S.κ)| ≤ 1)
    (hdisk : bandRect (Scales.d₀' S.g) ⊆ siteDisk (S.bs (S.Y i)) (κc.ρ / 2))
    (hd2 : MemLp (dens (S.bs (S.Y i))) 2) (hdb : ∃ b, ∀ y, dens (S.bs (S.Y i)) y ≤ b)
    (hν2 : ν ≤ 1 / 2) (hg : 0 < S.g) :
    S.SiteFieldBounds κc h i C := by
  have hY := S.bs_Y_eq i
  obtain ⟨hfar, hsob, hsup, hpole⟩ := hOS _ _ _ _ hH hlogt ((S.bandVec h i).ofEq hY)
  simp only [SiteVector.field_ofEq, SiteVector.poleField_ofEq] at hfar hsob hsup hpole
  rw [← hY] at hfar hsob hsup hpole
  have hm : Measurable (S.bs (S.Y i)) := by
    rw [hY]
    exact hH.core_meas.add hH.tail_meas
  have hd0 : ∀ y, 0 ≤ dens (S.bs (S.Y i)) y := by
    rw [hY]
    exact OneSiteFields.dens_nonneg hH hν2 hg
  exact ⟨hC, hρ, hρ1, hdisk, hm.div_const _, hd0, hd2, hdb, hfar, hsob, hsup, hpole⟩

namespace SiteFieldBounds

variable {S} {h : S.VecHyp κc} {i : ι} {C : ℝ}

theorem mem_siteDisk (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ :=
  ball_subset_ball (half_le_self hB.rho_pos.le) hz

theorem abs_im_lt (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) : |z.im| < 1 / 2 := by
  rw [siteDisk, mem_ball, dist_eq_norm] at hz
  have := Complex.abs_im_le_norm (z - ((Real.log (LTSmallExp.pole (S.bs (S.Y i))) : ℝ) : ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  linarith [hB.rho_le]

theorem re_exp_pos (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) : 0 < (Complex.exp z).re := by
  have him := abs_lt.1 (hB.abs_im_lt hz)
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    linarith [Real.pi_gt_three]

theorem abs_im_lt_pi_div_four (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) : |z.im| < Real.pi / 4 := by
  linarith [hB.abs_im_lt hz, Real.pi_gt_three]

theorem memLp_field (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) : MemLp ((S.bandVec h i).field z) 2 :=
  FreeResPot.memLp_potC
    (FreeResPot.re_pos_of_mem_sector (abs_im_exp_lt_re (hB.abs_im_lt_pi_div_four hz)))
    ((S.bandVec h i).memLp_src (hB.mem_siteDisk hz) hB.dens_memLp)

/-- The active field is, almost everywhere, the field of the band-unit site vector. -/
theorem actField_ae_eq (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) :
    (S.actField κc i z : Plane → ℂ) =ᵐ[volume] (S.bandVec h i).field z := by
  rw [S.actField_eq h (hB.mem_siteDisk hz) (hB.abs_im_lt_pi_div_four hz) hB.dens_memLp]
  exact coeFn_toL2CFun (hB.memLp_field hz)

/-- The gradient columns are, almost everywhere, the pointwise gradient of the field of the
band-unit site vector. -/
theorem gradCol_ae_eq (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) (m : Fin 2) :
    (S.gradCol κc m i z : Plane → ℂ) =ᵐ[volume]
      fun y => fderiv ℝ ((S.bandVec h i).field z) y (EuclideanSpace.single m 1) := by
  obtain ⟨b, hb⟩ := hB.dens_bdd
  have hsrc := (S.bandVec h i).memLp_src (hB.mem_siteDisk hz) hB.dens_memLp
  rw [gradCol, S.actSrc_eq h, toL2CFun_eq hsrc]
  exact Cubes.freeGradC_exp_ae_eq_fderiv (by linarith [abs_nonneg z.im, hB.abs_im_lt hz])
    ((S.bandVec h i).measurable_src hB.dens_meas z) (B := (κc.Cξ * b).toNNReal)
    (fun y => ((S.bandVec h i).norm_src_le (hB.mem_siteDisk hz) hB.dens_nonneg hb y).trans
      (Real.le_coe_toNNReal _)) hsrc m

theorem norm_actField_le (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) :
    ∀ᵐ y ∂volume, ‖(S.actField κc i z : Plane → ℂ) y‖ ≤ C * S.g ^ (-C) :=
  (hB.actField_ae_eq hz).mono fun y hy => by rw [hy]; exact hB.sup z hz y

/-- (F3) for the band-unit pole field `û_i^*(y) = u_i^*(y/κ)`. -/
theorem poleFieldBounds (hB : S.SiteFieldBounds κc h i C) :
    PoleFieldBounds C⁻¹ C 20 (LTSmallExp.pole (S.bs (S.Y i))) (S.xb i)
      fun y => S.poleField κc i (S.κ⁻¹ • y) := by
  have e : (fun y => S.poleField κc i (S.κ⁻¹ • y)) = (S.bandVec h i).poleField :=
    funext fun y => (S.bandVec_poleField h i y).symm
  rw [e]
  exact hB.pole

/-- The lower bound of the band-unit pole field. -/
theorem poleField_ge (hB : S.SiteFieldBounds κc h i C) (y : Plane) :
    C⁻¹ * Lfun (LTSmallExp.pole (S.bs (S.Y i)) * dist y (S.xb i)) ≤
      S.poleField κc i (S.κ⁻¹ • y) :=
  hB.poleFieldBounds.ge y

/-- The field of the band-unit site vector is Lipschitz. -/
theorem lipschitz (hB : S.SiteFieldBounds κc h i C) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) :
    ∃ K : ℝ≥0, LipschitzWith K ((S.bandVec h i).field z) := by
  obtain ⟨b, hb⟩ := hB.dens_bdd
  exact (S.bandVec h i).lipschitz_field (hB.mem_siteDisk hz) (hB.re_exp_pos hz) hB.dens_meas
    hB.dens_nonneg hb

end SiteFieldBounds

/-- The band rectangle lies in the half disk of an active site once `d ≤ ρ/7`. -/
theorem bandRect_subset_siteDisk (h : S.VecHyp κc) {i : ι} (hpl : S.pl i = pole (S.Y i))
    (hact : |Real.log (S.pl i / S.κ)| ≤ 2 * Scales.d₀' S.g) (hρ : 0 < κc.ρ)
    (hd : Scales.d₀' S.g ≤ κc.ρ / 7) :
    bandRect (Scales.d₀' S.g) ⊆ siteDisk (S.bs (S.Y i)) (κc.ρ / 2) := by
  intro z hz
  refine mem_siteDisk_of_mem_bandRect ?_ (by linarith) hz
  rw [S.pole_bs h.κ_pos, inv_mul_eq_div, ← hpl]
  exact hact

/-- A bound for the band-unit density of a site with a bounded well. -/
theorem exists_dens_le (i : ι) {ν β t' : ℝ} {x' : Plane}
    (hH : SiteHyp S.g ν β t' x' (rescale S.κ 0 (S.C i)) (rescale S.κ 0 (S.σ i)))
    (hν2 : ν ≤ 1 / 2) (hg : 0 < S.g) {M : ℝ} (hM : ∀ y, S.Y i y ≤ M) :
    ∃ b, ∀ y, dens (S.bs (S.Y i)) y ≤ b := by
  have hmass := OneSiteFields.mass_pos hH hν2 hg
  refine ⟨(S.κ⁻¹) ^ 2 * M / mass (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i)), fun y => ?_⟩
  rw [S.bs_Y_eq i]
  refine div_le_div_of_nonneg_right ?_ hmass.le
  rw [← OneSiteBasic.rescale_add]
  simp only [LTFixedRank.rescale]
  exact mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)

end BandSites

/-! ### The active sites of all bands -/

/-- **Band-unit field bounds of the active sites of a configuration**, for small `g`, uniformly
over configurations, bands and active sites. -/
theorem Config.bandSites_siteFieldBounds : ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι]
      (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ → ∀ (n : ℤ)
      (h : (cfg.bandSites g c₀ CZ β n).VecHyp κc) (i : ι),
      i ∈ (cfg.bandSites g c₀ CZ β n).active →
        (cfg.bandSites g c₀ CZ β n).SiteFieldBounds κc h i C := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC1, hOS⟩ := eventually_oneSiteFieldBounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  refine ⟨C, hC1, fun ν c₀ CZ hν hν2 => ?_⟩
  filter_upwards [hOS ν hν hν2, Config.eventually_activeSite c β ν c₀ hc hν2 one_pos,
    BandSiteFacts.eventually_d₀'_le (show 0 < κc.ρ / 7 by positivity), self_mem_nhdsWithin]
    with g hOSg hact hd (hg : 0 < g) ι _ cfg hb hh n h i hi
  have hact' := cfg.bandSites_active n hi
  obtain ⟨hH, hlogt, -, hd2⟩ := hact ι cfg hb hh (bandMom g n) h.κ_pos i hact'
  obtain ⟨M, hM⟩ := hb.V_bdd
  refine (cfg.bandSites g c₀ CZ β n).siteFieldBounds_of hOSg hC1 hρ hρ1 h i hH hlogt
    ((cfg.bandSites g c₀ CZ β n).bandRect_subset_siteDisk h rfl hact' hρ hd) hd2
    ((cfg.bandSites g c₀ CZ β n).exists_dens_le i hH hν2 hg
      fun y => (cfg.Y_le_V g hb.V_nonneg i y).trans (hM (mem_range_self _))) hν2 hg

/-- **Band-unit field bounds of the active sites of a compact configuration**, for small `g`,
uniformly over compact configurations, bands and active sites. -/
theorem CompactConfig.bandSites_siteFieldBounds : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι]
      (cc : CompactConfig ι), cc.Hyp g β ν → ∀ (n : ℤ) (h : (cc.bandSites g n).VecHyp κc)
      (i : ι), i ∈ (cc.bandSites g n).active →
        (cc.bandSites g n).SiteFieldBounds κc h i C := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC1, hOS⟩ := eventually_oneSiteFieldBounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  refine ⟨C, hC1, fun ν hν hν2 => ?_⟩
  filter_upwards [hOS ν hν hν2,
    BandSiteFacts.eventually_d₀'_le (show 0 < min (κc.ρ / 7) (1 / 2) by positivity),
    self_mem_nhdsWithin] with g hOSg hd (hg : 0 < g) ι _ cc hh n h i hi
  have hd1 := min_le_left (κc.ρ / 7) (1 / 2)
  have hd2 := min_le_right (κc.ρ / 7) (1 / 2)
  have hact := cc.bandSites_active n hi
  have hH := (cc.siteHyp hh i).rescale_origin h.κ_pos
  have hC0 : ∀ j y, 0 ≤ cc.C j y := fun j y => (cc.siteHyp hh j).core_nonneg y
  obtain ⟨M, hM⟩ := hh.V_bdd
  have hYM : ∀ y, (cc.bandSites g n).Y i y ≤ M := fun y => by
    rw [cc.bandSites_Y]
    exact (Finset.single_le_sum (fun j _ => hC0 j y) (Finset.mem_univ i)).trans
      (hM (mem_range_self y))
  have hlogt : |Real.log (cc.t i / (cc.bandSites g n).κ)| ≤ 1 :=
    hact.trans (show 2 * Scales.d₀' g ≤ 1 by linarith)
  refine (cc.bandSites g n).siteFieldBounds_of hOSg hC1 hρ hρ1 h i hH hlogt
    ((cc.bandSites g n).bandRect_subset_siteDisk h (cc.bandSites_pl n i) hact hρ
      (hd.trans hd1))
    (cc.memLp_dens_bs hh (cc.memLp_C_of_bddAbove hg hν2 hh hh.V_bdd) n i)
    ((cc.bandSites g n).exists_dens_le i hH hν2 hg hYM) hν2 hg

end LTSmallExp.Comparison
