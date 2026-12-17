import LTSmallExp.Comparison.Reduction.BandGaps.GapHyp
import LTSmallExp.Comparison.Reduction.BandGaps.SiteBound
import LTSmallExp.Comparison.Reduction.BandGaps.Offsite

/-!
# The gaps of the band form: the geometric facts of a band

`GapHyp` at a real point `x` follows from facts about the band alone (paper, lines 1433–1449 and
1491–1500), collected in `GapGeom S κc ν β x εD ηR`:

* the site vectors (`VecHyp`), the site hypotheses `BandWell` of the active and slow sites, and
  the poles of the active sites;
* the marks: `|log(p_i/κ)| ≤ 2d` for active and `log(p_j/κ) ≤ −2d` for slow sites, with
  `|x| ≤ 11d/20`;
* the measurability and bounds of `q`, `θ`, `Z_κ`, the residual, `D_m` and the cores and tails;
* the cores of the active and slow sites `K/4`-separated with mass at most one, their tails
  summing to at most `4e^{−1/g}`, and `∫D_m w² ≤ ε_D ‖w‖²_{H¹}` with `ε_D ≤ 1/8`;
* the residual estimate (res) with constant `ηR`.

`gapHyp_of_geom`: for small `g` these give `GapHyp` with the gaps `min c₁ 1` (`band_neutral_gap`,
`k ≥ e^{−1}p_i/κ`), `c₂ d g` (`band_slow_gap`, `x − log(p_j/κ) ≥ d`) and `1/2` (`mid_le`), and
the off-site constant `C₀(e^{−K/32} + 2e^{−1/(2g)} + √ε_D)` of `offsite_le` (with `site_le_two` on
the active and the slow gap on the slow sites).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2)

open Classical in
/-- The geometric facts of a band at the real point `x`, with the constant `εD` of the form bound
of `D_m` and the constant `ηR` of (res). -/
structure GapGeom {ι : Type*} [Fintype ι] (S : BandSites ι) (κc : BandConsts)
    (ν β x εD ηR : ℝ) : Prop where
  vec : S.VecHyp κc
  disj : Disjoint S.active S.slow
  wellA : ∀ i ∈ S.active, BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i)
  wellS : ∀ j ∈ S.slow, BandWell S.g ν β (S.t j) S.κ (S.x j) (S.C j) (S.σ j)
  pl_eq : ∀ i ∈ S.active, S.pl i = pole (S.C i + S.σ i)
  /-- The marks of the active sites. -/
  markA : ∀ i ∈ S.active, |Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 2 * Scales.d₀' S.g
  /-- The marks of the slow sites. -/
  markS : ∀ j ∈ S.slow, Real.log (pole (S.C j + S.σ j) / S.κ) ≤ -(2 * Scales.d₀' S.g)
  x_mem : x ∈ Set.Icc (-(11 / 20 * Scales.d₀' S.g)) (11 / 20 * Scales.d₀' S.g)
  q_meas : Measurable S.qb
  q_nonneg : ∀ y, 0 ≤ S.qb y
  q_bdd : ∃ B, ∀ y, S.qb y ≤ B
  θ_meas : Measurable S.ext.θ
  θ_nonneg : ∀ y, 0 ≤ S.ext.θ y
  θ_bdd : ∃ B, ∀ y, S.ext.θ y ≤ B
  Z_meas : Measurable S.ext.Z
  Z_nonneg : ∀ y, 0 ≤ S.ext.Z y
  Z_bdd : ∃ B, ∀ y, S.ext.Z y ≤ B
  R_eq : S.ext.R = S.resPiece
  R_meas : Measurable S.resPiece
  R_nonneg : ∀ y, 0 ≤ S.resPiece y
  R_bdd : ∃ B, ∀ y, S.resPiece y ≤ B
  M_meas : Measurable S.midPiece
  M_nonneg : ∀ y, 0 ≤ S.midPiece y
  M_bdd : ∃ B, ∀ y, S.midPiece y ≤ B
  innerW_nonneg : ∀ i ∈ S.active, 0 ≤ S.innerW i
  /-- `α² = 1 + τ/10`, or there is no residual. -/
  α_sq : S.ext.α ^ 2 = 1 + Scales.τ S.g / 10 ∨ S.resPiece = 0
  C_meas : ∀ a, Measurable (S.bs (S.C a))
  C_nonneg : ∀ a y, 0 ≤ S.bs (S.C a) y
  C_bdd : ∀ a, ∃ B, ∀ y, S.bs (S.C a) y ≤ B
  C_int : ∀ a, Integrable (S.bs (S.C a))
  σ_meas : ∀ a, Measurable (S.bs (S.σ a))
  σ_nonneg : ∀ a y, 0 ≤ S.bs (S.σ a) y
  σ_bdd : ∀ a, ∃ B, ∀ y, S.bs (S.σ a) y ≤ B
  /-- The cores of the active and slow sites are `K/4`-separated. -/
  core_sep : ∀ a ∈ S.active ∪ S.slow, ∀ b ∈ S.active ∪ S.slow, a ≠ b → ∀ y y' : Plane,
    S.bs (S.C a) y ≠ 0 → S.bs (S.C b) y' ≠ 0 → Scales.K S.g / 4 ≤ dist y y'
  core_mass : ∀ a ∈ S.active ∪ S.slow, ∫ y, S.bs (S.C a) y ≤ 1
  tail_sum : ∀ y, ∑ a ∈ S.active ∪ S.slow, S.bs (S.σ a) y ≤ 4 * Real.exp (-(1 / S.g))
  εD_nonneg : 0 ≤ εD
  εD_le : εD ≤ 1 / 8
  /-- The form bound of `D_m`. -/
  form_mid : ∀ w : H1, ∫ y, S.midPiece y * toL2 w y ^ 2 ≤ εD * ‖w‖ ^ 2
  /-- The residual estimate (res) for `u = G_k √R f_R`. -/
  res : ∀ fR : L2,
    (∑ j ∈ S.slow, ∫ y, (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2
        ∂siteMeasure (S.bs (S.Y j))) +
      (∑ j ∈ S.active, ∫ y, ((resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y -
          ∫ y', (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y'
            ∂siteMeasure (S.bs (S.Y j))) ^ 2 ∂siteMeasure (S.bs (S.Y j))) +
      ∫ y, S.midPiece y * (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2 ≤
    ηR * ((∫ y, S.ext.θ y * (fR : Plane → ℝ) y ^ 2) +
      (∫ y, S.ext.Z y * (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2) +
      Scales.τ S.g * ⟪mulSqrt S.resPiece fR, resolventL x (mulSqrt S.resPiece fR)⟫_ℝ)

namespace GapGeomAux

theorem eventually_d₀'_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (30 / 1000 : ℝ) ≠ 0)] using this.tendsto
  exact h.eventually (ge_mem_nhds hε)

theorem eventually_exp_neg_J_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(a * Scales.J g)) ≤ ε := by
  filter_upwards [Scales.tendsto_J.eventually_ge_atTop (Real.log ε⁻¹ / a)] with g hg
  have h1 : Real.log ε⁻¹ ≤ a * Scales.J g := (div_le_iff₀' ha).1 hg
  calc Real.exp (-(a * Scales.J g)) ≤ Real.exp (-Real.log ε⁻¹) :=
        Real.exp_le_exp.2 (by linarith)
    _ = ε := by rw [Real.exp_neg, Real.exp_log (inv_pos.2 hε), inv_inv]

theorem exp_neg_div_le {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Real.exp (-(c / u)) ≤ u / c := by
  have h := Real.add_one_le_exp (c / u)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hu hc), inv_div]
  linarith

theorem sqrt_exp_neg (u : ℝ) : Real.sqrt (Real.exp (-u)) = Real.exp (-(u / 2)) := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
  congr 1
  ring

theorem sqrt_four_exp {g : ℝ} (hg : 0 < g) :
    Real.sqrt (4 * Real.exp (-(1 / g))) = 2 * Real.exp (-(1 / (2 * g))) := by
  rw [Real.sqrt_mul (by norm_num), sqrt_exp_neg,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  congr 2
  field_simp

end GapGeomAux

open GapGeomAux

open Classical in
/-- **The geometric facts of a band give `GapHyp`** for small `g` (lines 1433–1449): the gaps
`min c₁ 1` of the active neutral inputs, `c₂ d g` of the slow inputs and `1/2` of the `D_m` input,
and the off-site constant `C₀(e^{−K/32} + 2e^{−1/(2g)} + √ε_D)`. -/
theorem gapHyp_of_geom : ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (S : BandSites ι) (x εD ηR : ℝ), S.g = g →
        GapGeom S κc ν β x εD ηR →
        GapHyp S κc ν β x (min c₁ 1) (c₂ * Scales.d₀' g * g) (1 / 2)
          (C₀ * (Real.exp (-(Scales.K g / 32)) + 2 * Real.exp (-(1 / (2 * g))) + Real.sqrt εD))
          ηR := by
  obtain ⟨c₁, hc₁, hneu⟩ := band_neutral_gap
  obtain ⟨c₂, hc₂, hslow⟩ := band_slow_gap
  obtain ⟨C₀, hC₀, hoff⟩ := Offsite.offsite_le
  refine ⟨c₁, c₂, C₀, hc₁, hc₂, hC₀, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hneuβ⟩ := hneu β hβ
  obtain ⟨ν₂, hν₂, hslowβ⟩ := hslow β hβ
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, fun ν hν hνle κc hρ hcξ => ?_⟩
  filter_upwards [hneuβ ν hν (hνle.trans (min_le_left _ _)),
    hslowβ ν hν (hνle.trans (min_le_right _ _)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 100) (min (κc.cξ / 2) c₂⁻¹) by positivity),
    eventually_d₀'_le (show (0 : ℝ) < min (1 / 100) (κc.ρ / 6) by positivity),
    Scales.tendsto_K.eventually_ge_atTop 4] with g hN hS hg hd hK
  intro ι _ S x εD ηR hSg G
  subst hSg
  have hgpos : 0 < S.g := hg.1
  have hg100 : S.g ≤ 1 / 100 := hg.2.le.trans (min_le_left _ _)
  have hgcξ : S.g ≤ κc.cξ / 2 := hg.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgc₂ : S.g ≤ c₂⁻¹ := hg.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd100 : Scales.d₀' S.g ≤ 1 / 100 := hd.trans (min_le_left _ _)
  have hdρ : Scales.d₀' S.g ≤ κc.ρ / 6 := hd.trans (min_le_right _ _)
  have hd0 : 0 < Scales.d₀' S.g := Real.rpow_pos_of_pos hgpos _
  have hx := G.x_mem
  have hxabs : |x| ≤ 11 / 20 * Scales.d₀' S.g := abs_le.2 ⟨hx.1, hx.2⟩
  -- the active sites are within `51d/20` of `x`
  have hnear : ∀ i ∈ S.active,
      |x - Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 51 / 20 * Scales.d₀' S.g := fun i hi => by
    have := G.markA i hi
    calc |x - Real.log (pole (S.C i + S.σ i) / S.κ)|
        ≤ |x| + |Real.log (pole (S.C i + S.σ i) / S.κ)| := abs_sub _ _
      _ ≤ 51 / 20 * Scales.d₀' S.g := by linarith
  have hnearρ : ∀ i ∈ S.active, |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ / 2 :=
    fun i hi => by have := hnear i hi; linarith
  have hnear1 : ∀ i ∈ S.active, |x - Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 1 :=
    fun i hi => by have := hnear i hi; linarith
  -- `1/2 ≤ e^x ≤ 2`
  have hlog2 : 11 / 20 * Scales.d₀' S.g ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hk1 : 1 / 2 ≤ Real.exp x := by
    have h : Real.exp (-Real.log 2) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith [hx.1])
    rwa [Real.exp_neg, Real.exp_log two_pos, ← one_div] at h
  have hk2 : Real.exp x ≤ 2 := by
    have h : Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith [hx.2])
    rwa [Real.exp_log two_pos] at h
  -- the means of the band coordinate
  have hxi : ∀ i ∈ S.active, 1 / 2 ≤ S.xiMean κc x i := fun i hi => by
    have h1 := abs_xiMean_sub_le S G.vec (G.wellA i hi) (hnearρ i hi)
    have h2 : Real.exp (-(κc.cξ / S.g)) ≤ 1 / 2 :=
      (exp_neg_div_le hgpos hcξ).trans (by rw [div_le_iff₀ hcξ]; linarith)
    linarith [(abs_le.1 h1).1]
  -- the gap of the active neutral inputs
  have hgapA : ∀ i ∈ S.active, ∀ e : L2, ⟪e, S.wellDir i⟫_ℝ = 0 →
      ⟪mulSqrt (S.bs (S.Y i)) e, resolventL x (mulSqrt (S.bs (S.Y i)) e)⟫_ℝ ≤
        (1 - min c₁ 1) * ‖e‖ ^ 2 := by
    intro i hi e he
    have W := G.wellA i hi
    have hk : Real.exp (-1) * (S.κ⁻¹ * pole (S.C i + S.σ i)) ≤ Real.exp x := by
      have hm : S.κ⁻¹ * pole (S.C i + S.σ i) =
          Real.exp (Real.log (pole (S.C i + S.σ i) / S.κ)) := by
        rw [Real.exp_log (div_pos W.pole_pos W.hκ), div_eq_inv_mul]
      rw [hm, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hnear1 i hi)).1])
    have h := hN (S.t i) S.κ (S.x i) (S.C i) (S.σ i) W (Real.exp x) hk e he
    change ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale S.κ (S.C i + S.σ i) y)) e,
      LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt (Config.bandScale S.κ (S.C i + S.σ i) y)) e)⟫_ℝ ≤ _
    linarith
  -- the gap of the slow inputs: `x − log(p_j/κ) ≥ d`
  have hgapS : ∀ j ∈ S.slow, ∀ e : L2,
      ⟪mulSqrt (S.bs (S.Y j)) e, resolventL x (mulSqrt (S.bs (S.Y j)) e)⟫_ℝ ≤
        (1 - c₂ * Scales.d₀' S.g * S.g) * ‖e‖ ^ 2 := by
    intro j hj e
    have W := G.wellS j hj
    have hp := W.pole_pos
    have hsd : Scales.d₀' S.g ≤ x - Real.log (pole (S.C j + S.σ j) / S.κ) := by
      have := G.markS j hj; linarith [hx.1]
    have hks : S.κ⁻¹ * pole (S.C j + S.σ j) *
        Real.exp (x - Real.log (pole (S.C j + S.σ j) / S.κ)) = Real.exp x := by
      have := hp.ne'
      have := W.hκ.ne'
      rw [Real.exp_sub, Real.exp_log (div_pos hp W.hκ)]
      field_simp
    have h := hS (S.t j) S.κ (S.x j) (S.C j) (S.σ j) W _ (hd0.le.trans hsd) e
    rw [hks] at h
    have hmin : c₂ * Scales.d₀' S.g * S.g ≤
        min (c₂ * min (x - Real.log (pole (S.C j + S.σ j) / S.κ)) 1 * S.g) 1 := by
      refine le_min ?_ ?_
      · have h1 : Scales.d₀' S.g ≤ min (x - Real.log (pole (S.C j + S.σ j) / S.κ)) 1 :=
          le_min hsd (by linarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc₂.le) hgpos.le
      · calc c₂ * Scales.d₀' S.g * S.g ≤ c₂ * 1 * c₂⁻¹ := by
              gcongr
              linarith
          _ = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖e‖)
    change ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale S.κ (S.C j + S.σ j) y)) e,
      LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt (Config.bandScale S.κ (S.C j + S.σ j) y)) e)⟫_ℝ ≤ _
    linarith
  -- every active or slow site is bounded by two
  have hsite : ∀ a ∈ S.active ∪ S.slow, ∀ h : L2,
      ⟪mulSqrt (S.bs (S.Y a)) h, resolventL x (mulSqrt (S.bs (S.Y a)) h)⟫_ℝ ≤ 2 * ‖h‖ ^ 2 := by
    intro a ha h
    rcases Finset.mem_union.1 ha with ha | ha
    · refine site_le_two S G.vec (G.wellA a ha) ((hnearρ a ha).trans (half_lt_self hρ))
        (hnear1 a ha) (hxi a ha) hg100 (fun e he => (hgapA a ha e he).trans ?_) h
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [le_min hc₁.le zero_le_one])
    · refine (hgapS a ha h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have : 0 ≤ c₂ * Scales.d₀' S.g * S.g := by positivity
      linarith
  have hY : ∀ a y, S.bs (S.C a) y + S.bs (S.σ a) y = S.bs (S.Y a) y := fun a y => by
    simp only [BandSites.bs, BandSites.Y, Config.bandScale, Pi.add_apply, mul_add]
  have hsite' : ∀ a ∈ S.active ∪ S.slow, ∀ h : L2,
      ⟪bddMulL2 (fun y => Real.sqrt (S.bs (S.C a) y + S.bs (S.σ a) y)) h,
        LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt (S.bs (S.C a) y + S.bs (S.σ a) y)) h)⟫_ℝ ≤
        2 * ‖h‖ ^ 2 := by
    intro a ha h
    simp only [hY]
    exact hsite a ha h
  have hσ1 : 4 * Real.exp (-(1 / S.g)) ≤ 1 := by
    have := exp_neg_div_le hgpos one_pos
    rw [div_one] at this
    linarith
  exact
    { vec := G.vec
      disj := G.disj
      wellA := G.wellA
      wellS := G.wellS
      pl_eq := G.pl_eq
      near := fun i hi => (hnearρ i hi).trans (half_lt_self hρ)
      xiMean_pos := fun i hi => by linarith [hxi i hi]
      q_meas := G.q_meas
      q_nonneg := G.q_nonneg
      q_bdd := G.q_bdd
      θ_meas := G.θ_meas
      θ_nonneg := G.θ_nonneg
      θ_bdd := G.θ_bdd
      Z_meas := G.Z_meas
      Z_nonneg := G.Z_nonneg
      Z_bdd := G.Z_bdd
      R_eq := G.R_eq
      R_meas := G.R_meas
      R_nonneg := G.R_nonneg
      R_bdd := G.R_bdd
      M_meas := G.M_meas
      M_nonneg := G.M_nonneg
      M_bdd := G.M_bdd
      innerW_nonneg := G.innerW_nonneg
      α_sq := G.α_sq
      gapA := hgapA
      gapS := hgapS
      gapM := fun e => by
        have h := Offsite.mid_le hk1 G.εD_nonneg G.M_meas G.M_nonneg G.M_bdd G.form_mid e
        have h2 : 4 * εD * ‖e‖ ^ 2 ≤ (1 - 1 / 2) * ‖e‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [G.εD_le]) (sq_nonneg _)
        exact h.trans h2
      offsite := fun fa fM => by
        have h := hoff (S.active ∪ S.slow) (fun a => S.bs (S.C a)) (fun a => S.bs (S.σ a))
          S.midPiece (Real.exp x) (Scales.K S.g / 4) 1 (4 * Real.exp (-(1 / S.g))) εD hk1 hk2
          (by linarith) zero_le_one le_rfl (by positivity) hσ1 G.εD_nonneg
          (by linarith [G.εD_le]) G.C_meas G.C_nonneg G.C_bdd G.C_int G.σ_meas G.σ_nonneg
          G.σ_bdd G.M_meas G.M_nonneg G.M_bdd G.core_sep G.core_mass G.tail_sum hsite'
          G.form_mid fa fM
        simp only [hY] at h
        rw [one_mul, show Scales.K S.g / 4 / 8 = Scales.K S.g / 32 by ring,
          sqrt_four_exp hgpos] at h
        exact h
      res := G.res }

end LTSmallExp.Comparison.BandGaps
