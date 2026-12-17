import LTSmallExp.Comparison.Reduction.InnerCoupling.Rows
import LTSmallExp.Comparison.Reduction.InnerCoupling.Fields

/-!
# The (inner) coupling (paper, lines 1453–1460)

For `U = Σ_i c_i u_i(x)` at real `x`, `∫ D_m U² ≤ A (1 + C_ξ)² Σ_i I_i c_i²` with an absolute
constant `A` (`realform_inner_proof`). In band units, at a point `y` of `{D_m ≠ 0}`:

* every active center is at native distance `≥ e^{-2β/g}/t_i` from `y`, by (ii)
  (`dist_ge_of_inner`): otherwise `g^{-5} t_i < t_j ≤ e p_j ≤ 100 e K κ ≤ 100 e³ K t_i`;
* `|Re u_i(x)(y)| ≤ C_ξ R_i(y)` with the rows `R_i(y) = ∫ G_k(y − w) dμ̂_i(w)`, `k = e^x`
  (`actField_ae_le`), and `R_i(y)² e^{s/4} ≤ 1800² w_i(y/κ)`, `s = |y − κx_i|`, where `w_i` is
  the weight of `I_i` (`wt`; `site_rows`, `sq_mul_exp_le_weight`);
* Cauchy–Schwarz with the weights `e^{−s/4}` and the packing of the active centers give
  `U(y)² ≤ packE C_ξ² Σ_i c_i² 1800² w_i(y/κ)` (`sq_sum_le_of_rows`).

Integrating, `∫ D_m w_i(·/κ) = I_i` by the change of variables `y = κz`
(`integral_midPiece_mul`).

The rows need the core to be small outside the radius `e^{-3β/g}` in native units. This is the
outer price bound of (i), with `δ = e^{−c₀K} ≤ c_L g⁹` (`outer_eLpNorm_le`), which needs
`c₀ > 0`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (freeKernel rescale L1 L2)
open LTFixedRank.Exps (p r)

namespace InnerCoupling

/-! ### Elementary bounds -/

theorem exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.add_one_le_exp (-x)
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.exp (-x) by linarith)
    (Real.exp_pos x).le]

theorem eventually_d₀'_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (30 / 1000) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h.eventually (ge_mem_nhds hε)

/-- `100 e³ K g⁵ ≤ 1` for `g ≤ 1/100`. -/
theorem K_mul_pow_le {g : ℝ} (hg : 0 < g) (hg100 : g ≤ 1 / 100) :
    100 * Real.exp 3 * Scales.K g * g ^ 5 ≤ 1 := by
  have hg1 : g ≤ 1 := by linarith
  have hK : Scales.K g ≤ g⁻¹ := by
    unfold Scales.K
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have he3 : Real.exp 3 ≤ 21 := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 3 ≤ 2.72 ^ 3 := by gcongr; linarith
      _ ≤ 21 := by norm_num
  have hK5 : Scales.K g * g ^ 5 ≤ g ^ 4 := by
    calc Scales.K g * g ^ 5 ≤ g⁻¹ * g ^ 5 := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = g ^ 4 := by
          rw [show g ^ 5 = g * g ^ 4 by ring, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
  have hg4 : g ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
  calc 100 * Real.exp 3 * Scales.K g * g ^ 5 = 100 * Real.exp 3 * (Scales.K g * g ^ 5) := by
        ring
    _ ≤ 100 * 21 * (1 / 100) ^ 4 :=
        mul_le_mul (by linarith) (hK5.trans hg4) (mul_pos (Scales.K_pos hg) (by positivity)).le
          (by norm_num)
    _ ≤ 1 := by norm_num

/-- **The weight of a row**: `F² e^{s/4} ≤ 1800² (log²(1/g) e^{−as/4} + (1 + β/g)² ι)` from the
row bounds of `site_rows` at band distance `s`, for `a ∈ [e^{-1}, e]`, `k ≥ 9/10`, and `ι = 1`
when `as ≤ g^{10}`. -/
theorem sq_mul_exp_le_weight {g β F D a k ι₀ : ℝ} (hg : 0 < g) (hge : g ≤ Real.exp (-1))
    (hβ : 0 ≤ β) (hF : 0 ≤ F) (hD : 0 ≤ D) (ha1 : Real.exp (-1) ≤ a) (ha2 : a ≤ Real.exp 1)
    (hk : 9 / 10 ≤ k) (hι0 : 0 ≤ ι₀) (hι : a * D ≤ g ^ 10 → ι₀ = 1)
    (h1 : F ≤ 2 * (1 + β / g)) (h2 : g ^ 11 ≤ D → F ≤ 3 * Real.log (1 / g))
    (h3 : 2 ≤ D → F ≤ 1800 * Real.exp (-(k * D))) :
    F ^ 2 * Real.exp (D / 4) ≤
      1800 ^ 2 * (Real.log (1 / g) ^ 2 * Real.exp (-(a * D / 4)) + (1 + β / g) ^ 2 * ι₀) := by
  have he1 : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha1
  have hg1 : g ≤ 1 := hge.trans (Real.exp_le_one_iff.2 (by norm_num))
  have heg : Real.exp 1 * g ≤ 1 := by
    calc Real.exp 1 * g ≤ Real.exp 1 * Real.exp (-1) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hL1 : 1 ≤ Real.log (1 / g) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hg]; linarith
  set L := Real.log (1 / g) with hL
  have hbg : 0 ≤ β / g := by positivity
  have hE0 : 0 < Real.exp (-(a * D / 4)) := Real.exp_pos _
  have hLE : 0 ≤ L ^ 2 * Real.exp (-(a * D / 4)) := by positivity
  have hrest : 0 ≤ (1 + β / g) ^ 2 * ι₀ := mul_nonneg (sq_nonneg _) hι0
  rcases le_or_gt (a * D) (g ^ 10) with hc | hc
  · -- the central disc
    rw [hι hc]
    have hg10 : g ^ 10 ≤ g := by
      calc g ^ 10 ≤ g ^ 1 := pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
        _ = g := pow_one g
    have hD1 : D ≤ 1 := by
      have h' : a * D ≤ Real.exp (-1) * 1 := by rw [mul_one]; linarith
      by_contra h
      push Not at h
      have : Real.exp (-1) * 1 < a * D := mul_lt_mul' ha1 h zero_le_one hapos
      linarith
    have hexp : Real.exp (D / 4) ≤ 2 := exp_le_two (by linarith)
    have hF2 : F ^ 2 ≤ (2 * (1 + β / g)) ^ 2 := pow_le_pow_left₀ hF h1 2
    calc F ^ 2 * Real.exp (D / 4) ≤ (2 * (1 + β / g)) ^ 2 * 2 :=
          mul_le_mul hF2 hexp (Real.exp_pos _).le (by positivity)
      _ = 8 * (1 + β / g) ^ 2 := by ring
      _ ≤ 1800 ^ 2 * (L ^ 2 * Real.exp (-(a * D / 4)) + (1 + β / g) ^ 2 * 1) := by
          nlinarith [sq_nonneg (1 + β / g)]
  rcases lt_or_ge D 2 with hD2 | hD2
  · -- intermediate distances
    have hD11 : g ^ 11 ≤ D := by
      have h1' : Real.exp 1 * g ^ 11 ≤ g ^ 10 := by
        calc Real.exp 1 * g ^ 11 = (Real.exp 1 * g) * g ^ 10 := by ring
          _ ≤ 1 * g ^ 10 := by gcongr
          _ = g ^ 10 := one_mul _
      have h2' : a * D ≤ Real.exp 1 * D := mul_le_mul_of_nonneg_right ha2 hD
      nlinarith [Real.exp_pos 1]
    have hF3 := h2 hD11
    have hexp : Real.exp (D / 4) ≤ 2 := exp_le_two (by linarith)
    have hw : 1 / 8 ≤ Real.exp (-(a * D / 4)) := by
      have hb : -2 ≤ -(a * D / 4) := by
        nlinarith [mul_le_mul ha2 hD2.le hD (Real.exp_pos 1).le]
      have h8 : 1 / 8 ≤ Real.exp (-2) := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (Real.exp_pos _) ?_
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact h8.trans (Real.exp_le_exp.2 hb)
    have hF3' : F ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hF hF3 2
    calc F ^ 2 * Real.exp (D / 4) ≤ (3 * L) ^ 2 * 2 :=
          mul_le_mul hF3' hexp (Real.exp_pos _).le (by positivity)
      _ = 144 * (L ^ 2 * (1 / 8)) := by ring
      _ ≤ 1800 ^ 2 * (L ^ 2 * Real.exp (-(a * D / 4))) := by
          have : L ^ 2 * (1 / 8) ≤ L ^ 2 * Real.exp (-(a * D / 4)) :=
            mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrest) (by norm_num)
  · -- far
    have hF3 := h3 hD2
    have hF3' : F ^ 2 ≤ (1800 * Real.exp (-(k * D))) ^ 2 := pow_le_pow_left₀ hF hF3 2
    calc F ^ 2 * Real.exp (D / 4) ≤ (1800 * Real.exp (-(k * D))) ^ 2 * Real.exp (D / 4) :=
          mul_le_mul_of_nonneg_right hF3' (Real.exp_pos _).le
      _ = 1800 ^ 2 * Real.exp (-(2 * k - 1 / 4) * D) := by
          rw [mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ 1800 ^ 2 * Real.exp (-(a * D / 4)) := by
          gcongr
          nlinarith [mul_nonneg (show 0 ≤ 2 * k - 1 / 4 - a / 4 by linarith) hD]
      _ ≤ 1800 ^ 2 * (L ^ 2 * Real.exp (-(a * D / 4))) := by
          gcongr
          exact le_mul_of_one_le_left hE0.le (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrest) (by norm_num)

/-- **Cauchy–Schwarz with the weights `e^{−D_i/4}`**: if `|u_i| ≤ C F_i`,
`Σ e^{−D_i/4} ≤ P` and `F_i² e^{D_i/4} ≤ w_i`, then `(Σ c_i u_i)² ≤ P C² Σ c_i² w_i`. -/
theorem sq_sum_le_of_rows {ι : Type*} (A : Finset ι) (cc u F D w : ι → ℝ) {C P : ℝ}
    (hu : ∀ i ∈ A, |u i| ≤ C * F i) (hpack : ∑ i ∈ A, Real.exp (-(D i / 4)) ≤ P)
    (hw : ∀ i ∈ A, F i ^ 2 * Real.exp (D i / 4) ≤ w i) :
    (∑ i ∈ A, cc i * u i) ^ 2 ≤ P * C ^ 2 * ∑ i ∈ A, cc i ^ 2 * w i := by
  have h1 : |∑ i ∈ A, cc i * u i| ≤
      ∑ i ∈ A, Real.exp (-(D i / 8)) * (|cc i| * C * F i * Real.exp (D i / 8)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have e : Real.exp (-(D i / 8)) * Real.exp (D i / 8) = 1 := by rw [← Real.exp_add]; simp
    calc |cc i * u i| = |cc i| * |u i| := abs_mul _ _
      _ ≤ |cc i| * (C * F i) := mul_le_mul_of_nonneg_left (hu i hi) (abs_nonneg _)
      _ = |cc i| * C * F i * (Real.exp (-(D i / 8)) * Real.exp (D i / 8)) := by rw [e]; ring
      _ = _ := by ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.exp (-(D i / 8)))
    (fun i => |cc i| * C * F i * Real.exp (D i / 8))
  have h3 : ∀ i, Real.exp (-(D i / 8)) ^ 2 = Real.exp (-(D i / 4)) := fun i => by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h4 : ∀ i ∈ A, (|cc i| * C * F i * Real.exp (D i / 8)) ^ 2 ≤ C ^ 2 * (cc i ^ 2 * w i) := by
    intro i hi
    have e : Real.exp (D i / 8) ^ 2 = Real.exp (D i / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (|cc i| * C * F i * Real.exp (D i / 8)) ^ 2 =
        C ^ 2 * (cc i ^ 2 * (F i ^ 2 * Real.exp (D i / 8) ^ 2)) := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      _ = C ^ 2 * (cc i ^ 2 * (F i ^ 2 * Real.exp (D i / 4))) := by rw [e]
      _ ≤ C ^ 2 * (cc i ^ 2 * w i) := by gcongr; exact hw i hi
  have hS0 : 0 ≤ ∑ i ∈ A, (|cc i| * C * F i * Real.exp (D i / 8)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hP0 : 0 ≤ P := le_trans (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le) hpack
  calc (∑ i ∈ A, cc i * u i) ^ 2 = |∑ i ∈ A, cc i * u i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ A, Real.exp (-(D i / 8)) * (|cc i| * C * F i * Real.exp (D i / 8))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∑ i ∈ A, Real.exp (-(D i / 8)) ^ 2) *
          ∑ i ∈ A, (|cc i| * C * F i * Real.exp (D i / 8)) ^ 2 := h2
    _ ≤ P * ∑ i ∈ A, C ^ 2 * (cc i ^ 2 * w i) := by
        simp only [h3]
        exact mul_le_mul hpack (Finset.sum_le_sum h4) hS0 hP0
    _ = P * C ^ 2 * ∑ i ∈ A, cc i ^ 2 * w i := by rw [← Finset.mul_sum]; ring

theorem dist_smul_eq {κ : ℝ} (hκ : 0 < κ) (y z : Plane) :
    dist y (κ • z) = κ * dist (κ⁻¹ • y) z := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : y - κ • z = κ • (κ⁻¹ • y - z) := by rw [smul_sub, smul_inv_smul₀ hκ.ne']
  rw [e, norm_smul, Real.norm_of_nonneg hκ.le]

/-- The core is small outside the radius `e^{-3β/g}` in native units: by the outer price
bound of (i), `‖·‖_p ≤ √(δ g/c_L) ≤ g⁵` when `δ ≤ c_L g⁹`. -/
theorem outer_eLpNorm_le {cL : ℝ} (hcL : 0 < cL) (hL : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → cL / γ ≤ L1 γ)
    {g ν β t c₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) (hδ : Scales.δ c₀ g ≤ cL * g ^ 9)
    (hprice : priceOn g C {y | Real.exp (-(3 * β) / g) / t < dist y x} ≤
      Scales.δ c₀ g * t ^ r g) :
    eLpNorm (rescale t x ({y | Real.exp (-(3 * β) / g) / t < dist y x}.indicator C))
      (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal (g ^ 5) := by
  have ht := H.t_pos
  have hEm : MeasurableSet {y | Real.exp (-(3 * β) / g) / t < dist y x} :=
    measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hind0 : ∀ y, 0 ≤ {y | Real.exp (-(3 * β) / g) / t < dist y x}.indicator C y :=
    fun y => Set.indicator_nonneg (fun v _ => H.core_nonneg v) y
  have hN0 : ∀ w, 0 ≤ rescale t x ({y | Real.exp (-(3 * β) / g) / t < dist y x}.indicator C) w :=
    fun w => mul_nonneg (by positivity) (hind0 _)
  have hNp : MemLp (rescale t x ({y | Real.exp (-(3 * β) / g) / t < dist y x}.indicator C))
      (ENNReal.ofReal (p g)) := by
    rw [rescale_indicator_far ht]
    have hm : MeasurableSet {w : Plane | Real.exp (-(3 * β) / g) < ‖w‖} :=
      measurableSet_lt measurable_const (continuous_norm (E := Plane)).measurable
    exact H.template.admissible.2.2.1.indicator hm.nullMeasurableSet
  have hpr : price g (rescale t x ({y | Real.exp (-(3 * β) / g) / t < dist y x}.indicator C)) ≤
      Scales.δ c₀ g := by
    rw [price_rescale ht x hind0, ← priceOn_eq_price_indicator hg hEm]
    calc t ^ (-r g) * priceOn g C {y | Real.exp (-(3 * β) / g) / t < dist y x}
        ≤ t ^ (-r g) * (Scales.δ c₀ g * t ^ r g) :=
          mul_le_mul_of_nonneg_left hprice (by positivity)
      _ = Scales.δ c₀ g := by
          rw [Real.rpow_neg ht.le, inv_mul_eq_div, mul_div_assoc,
            div_self (Real.rpow_pos_of_pos ht _).ne', mul_one]
  have hδ0 : 0 ≤ Scales.δ c₀ g := (Real.exp_pos _).le
  have hX : Scales.δ c₀ g * g / cL ≤ g ^ 10 := by
    rw [div_le_iff₀ hcL]
    calc Scales.δ c₀ g * g ≤ cL * g ^ 9 * g := mul_le_mul_of_nonneg_right hδ hg.le
      _ = g ^ 10 * cL := by ring
  have hg10 : g ^ 10 ≤ 1 := pow_le_one₀ hg.le hg1
  refine (eLpNorm_le_sqrt_of_price hcL hL hg hg1 (hX.trans hg10) hδ0 hN0 hNp hpr).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (Scales.δ c₀ g * g / cL) ≤ Real.sqrt (g ^ 10) := Real.sqrt_le_sqrt hX
    _ = g ^ 5 := by rw [show g ^ 10 = (g ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-! ### The band of a configuration -/

section Band

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem bs_Y_eq (c₀ CZ β : ℝ) (n : ℤ) (i : ι) :
    (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i) =
      rescale (bandMom g n) 0 (cfg.C g i) + rescale (bandMom g n) 0 (cfg.tail g i) := by
  funext y
  simp only [BandSites.bs, BandSites.Y, Config.bandScale, Config.bandSites, LTFixedRank.rescale,
    Pi.add_apply, zero_add, inv_pow]
  ring

theorem midPiece_eq (c₀ CZ β : ℝ) (n : ℤ) (y : Plane) :
    (cfg.bandSites g c₀ CZ β n).midPiece y =
      (bandMom g n ^ 2)⁻¹ * cfg.innerMid g n ((bandMom g n)⁻¹ • y) := by
  simp only [BandSites.midPiece, BandSites.bs, Config.bandScale, Config.innerMid]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold BandSites.veryFast
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  exact Iff.rfl

theorem innerMid_nonneg (n : ℤ) (z : Plane) : 0 ≤ cfg.innerMid g n z := by
  unfold Config.innerMid
  exact Finset.sum_nonneg fun j _ => cfg.D_nonneg g j z

theorem midPiece_nonneg (c₀ CZ β : ℝ) (n : ℤ) (y : Plane) :
    0 ≤ (cfg.bandSites g c₀ CZ β n).midPiece y := by
  rw [midPiece_eq]
  exact mul_nonneg (by positivity) (innerMid_nonneg cfg n _)

/-- The change of variables `y = κz`: `∫ D_m f(·/κ) = ∫ D_m^{phys} f`. -/
theorem integral_midPiece_mul (c₀ CZ β : ℝ) (n : ℤ) (f : Plane → ℝ) :
    ∫ y, (cfg.bandSites g c₀ CZ β n).midPiece y * f ((bandMom g n)⁻¹ • y) =
      ∫ z, cfg.innerMid g n z * f z := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  simp only [midPiece_eq, mul_assoc, integral_const_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun z => cfg.innerMid g n z * f z) hκ.le
  rw [h, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

theorem integrable_midPiece_mul (hb : cfg.Basic g) (c₀ CZ β : ℝ) (n : ℤ) {f : Plane → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    Integrable fun y => (cfg.bandSites g c₀ CZ β n).midPiece y * f ((bandMom g n)⁻¹ • y) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hI : Integrable (cfg.innerMid g n) := by
    unfold Config.innerMid
    exact integrable_finsetSum _ fun j _ => cfg.integrable_D_of_basic hb j
  have h2 : Integrable fun z => cfg.innerMid g n z * f z :=
    hI.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hM z)
  have h3 := (h2.comp_smul (inv_ne_zero hκ.ne')).const_mul ((bandMom g n ^ 2)⁻¹)
  refine h3.congr (Eventually.of_forall fun y => ?_)
  simp only [midPiece_eq]
  ring

theorem exists_D_ne_zero_of_midPiece {c₀ CZ β : ℝ} {n : ℤ} {y : Plane}
    (hy : (cfg.bandSites g c₀ CZ β n).midPiece y ≠ 0) :
    ∃ j, cfg.pl g j / bandMom g n ≤ 100 * Scales.K g ∧ cfg.D g j ((bandMom g n)⁻¹ • y) ≠ 0 := by
  rw [midPiece_eq] at hy
  obtain ⟨j, hj, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hy)
  exact ⟨j, (Finset.mem_filter.1 hj).2, hD⟩

/-- **Separation from the inner pieces**: at a point of an inner piece `D_j` with
`p_j ≤ 100Kκ`, every site active in the band `κ` is at native distance `≥ e^{-2β/g}/t_i`, by
(ii): otherwise `g^{-5} t_i < t_j ≤ e p_j ≤ 100 e K κ ≤ 100 e^{2+2d} K t_i`. -/
theorem dist_ge_of_inner {c β ν c₀ : ℝ} (hg : 0 < g) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (hd : Scales.d₀' g ≤ 1 / 2)
    (hgK : 100 * Real.exp 3 * Scales.K g * g ^ 5 ≤ 1) {κ : ℝ} (hκ : 0 < κ) {i j : ι}
    (hi : cfg.IsActive g κ i) (hj : cfg.pl g j / κ ≤ 100 * Scales.K g) {z : Plane}
    (hz : cfg.D g j z ≠ 0) :
    Real.exp (-(2 * β) / g) / cfg.t i ≤ dist z (cfg.x i) := by
  by_contra hcon
  push Not at hcon
  have h1 := h.inner_center i j z hcon hz
  have hpi := cfg.pl_pos hg hb h i
  have hpj := cfg.pl_pos hg hb h j
  have hti := hb.t_pos i
  have hK := Scales.K_pos hg
  have htj : cfg.t j ≤ Real.exp 1 * cfg.pl g j := cfg.t_le_pl hg hc hb h hpj
  have hpjκ : cfg.pl g j ≤ 100 * Scales.K g * κ := by rwa [div_le_iff₀ hκ] at hj
  have hκi : κ ≤ Real.exp (2 * Scales.d₀' g) * cfg.pl g i := cfg.le_of_active hκ hpi hi
  have hpit : cfg.pl g i ≤ Real.exp 1 * cfg.t i := cfg.pl_le_t hg hc hb h i
  have he2d : Real.exp (2 * Scales.d₀' g) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have hchain : cfg.t j ≤ 100 * Real.exp 3 * Scales.K g * cfg.t i := by
    have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have he := Real.exp_pos 1
    calc cfg.t j ≤ Real.exp 1 * cfg.pl g j := htj
      _ ≤ Real.exp 1 * (100 * Scales.K g * κ) := by gcongr
      _ ≤ Real.exp 1 * (100 * Scales.K g * (Real.exp 1 * cfg.pl g i)) := by
          gcongr
          exact hκi.trans (mul_le_mul_of_nonneg_right he2d hpi.le)
      _ ≤ Real.exp 1 * (100 * Scales.K g * (Real.exp 1 * (Real.exp 1 * cfg.t i))) := by
          gcongr
      _ = 100 * Real.exp 3 * Scales.K g * cfg.t i := by rw [e3]; ring
  have hg5 : g ^ (-5 : ℝ) = (g ^ 5)⁻¹ := by
    rw [Real.rpow_neg hg.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hg5] at h1
  have h3 : (g ^ 5)⁻¹ < 100 * Real.exp 3 * Scales.K g :=
    lt_of_mul_lt_mul_right (h1.trans_le hchain) hti.le
  have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hg 5)
  rw [inv_mul_cancel₀ (pow_pos hg 5).ne'] at h4
  linarith

/-- The parameter `x + log(κ/t_i)` of the site vector of an active site lies in its disc. -/
theorem mem_siteDisk_of_active {c β ν c₀ : ℝ} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {κ ρ x : ℝ} (hκ : 0 < κ) {i : ι} (hi : cfg.IsActive g κ i)
    (hx : |x| ≤ 11 / 20 * Scales.d₀' g) (hρ : 3 * Scales.d₀' g < ρ) :
    (x : ℂ) + (Real.log (κ / cfg.t i) : ℂ) ∈
      siteDisk (nativeWell (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) ρ := by
  have hti := hb.t_pos i
  have hpi := cfg.pl_pos hg hb hh i
  have hpole : pole (nativeWell (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) =
      (cfg.t i)⁻¹ * cfg.pl g i := by
    rw [nativeWell, ← OneSiteBasic.rescale_add, pole_rescale hti]; rfl
  have er : x + Real.log (κ / cfg.t i) - Real.log ((cfg.t i)⁻¹ * cfg.pl g i) =
      x - Real.log (cfg.pl g i / κ) := by
    rw [Real.log_div hκ.ne' hti.ne', Real.log_mul (inv_ne_zero hti.ne') hpi.ne', Real.log_inv,
      Real.log_div hpi.ne' hκ.ne']
    ring
  have e : (x : ℂ) + (Real.log (κ / cfg.t i) : ℂ) -
      ((Real.log ((cfg.t i)⁻¹ * cfg.pl g i) : ℝ) : ℂ) =
        ((x - Real.log (cfg.pl g i / κ) : ℝ) : ℂ) := by
    rw [← er]; push_cast; ring
  rw [siteDisk, Metric.mem_ball, hpole, Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs]
  have hm : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g := hi
  have hd := Scales.d₀'_pos hg
  calc |x - Real.log (cfg.pl g i / κ)| ≤ |x| + |Real.log (cfg.pl g i / κ)| := abs_sub _ _
    _ ≤ 11 / 20 * Scales.d₀' g + 2 * Scales.d₀' g := add_le_add hx hm
    _ < ρ := by linarith

/-- An active site has `|log(t_i/κ)| ≤ 2d + 1/10 ≤ 1`. -/
theorem log_t_div_le {c β ν c₀ : ℝ} (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    {κ : ℝ} (hκ : 0 < κ) {i : ι} (hi : cfg.IsActive g κ i)
    (hpn : |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10) (hd : Scales.d₀' g ≤ 1 / 10) :
    |Real.log (cfg.t i / κ)| ≤ 1 := by
  have hpi := cfg.pl_pos hg hb hh i
  have hti := hb.t_pos i
  have h1 : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g := hi
  have e : Real.log (cfg.t i / κ) =
      Real.log (cfg.pl g i / κ) - Real.log (cfg.pl g i / cfg.t i) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [e]
  calc |Real.log (cfg.pl g i / κ) - Real.log (cfg.pl g i / cfg.t i)|
      ≤ |Real.log (cfg.pl g i / κ)| + |Real.log (cfg.pl g i / cfg.t i)| := abs_sub _ _
    _ ≤ 2 * Scales.d₀' g + 1 / 10 := add_le_add h1 hpn
    _ ≤ 1 := by linarith

end Band

/-- The weight `log²(1/g) e^{−p_i|z − x_i|/4} + (1 + β/g)² 1_{p_i|z − x_i| ≤ g^{10}}` of `I_i`
(line 1458). -/
def wt {ι : Type*} (cfg : Config ι) (g β : ℝ) (i : ι) (z : Plane) : ℝ :=
  Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist z (cfg.x i) / 4)) +
    (1 + β / g) ^ 2 *
      Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) z

section Weight

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

theorem measurable_wt (β : ℝ) (i : ι) : Measurable (wt cfg g β i) := by
  have h1 : Measurable fun z : Plane => Real.exp (-(cfg.pl g i * dist z (cfg.x i) / 4)) :=
    (by fun_prop : Continuous fun z : Plane =>
      Real.exp (-(cfg.pl g i * dist z (cfg.x i) / 4))).measurable
  have h2 : MeasurableSet {y : Plane | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} :=
    measurableSet_le (by fun_prop : Continuous fun y : Plane =>
      cfg.pl g i * dist y (cfg.x i)).measurable measurable_const
  exact (measurable_const.mul h1).add (measurable_const.mul (measurable_const.indicator h2))

theorem wt_nonneg (β : ℝ) (i : ι) (z : Plane) : 0 ≤ wt cfg g β i z := by
  unfold wt
  have : 0 ≤ Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
      (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  positivity

theorem abs_wt_le (β : ℝ) (i : ι) (z : Plane) :
    |wt cfg g β i z| ≤ Real.log (1 / g) ^ 2 + (1 + β / g) ^ 2 := by
  rw [abs_of_nonneg (wt_nonneg cfg β i z)]
  unfold wt
  have he : Real.exp (-(cfg.pl g i * dist z (cfg.x i) / 4)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (cfg.pl_nonneg g i) (dist_nonneg (x := z) (y := cfg.x i))
    linarith
  have hind : Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
      (fun _ => (1 : ℝ)) z ≤ 1 := by
    unfold Set.indicator; split_ifs <;> norm_num
  exact add_le_add (mul_le_of_le_one_right (sq_nonneg _) he)
    (mul_le_of_le_one_right (sq_nonneg _) hind)

end Weight

/-! ### The rows of the active sites of a band -/

/-- **Rows of the active sites**: at a point `y` of `{D_m ≠ 0}` (band units) the row
`R_i(y) = ∫ G_k(y − w) dμ̂_i(w)` of an active site is finite and
`R_i(y)² e^{|y − κx_i|/4} ≤ 1800² w_i(y/κ)`. -/
theorem eventually_row_weight_le {c β ν c₀ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν)
    (hν2 : ν ≤ 1 / 2) (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (CZ : ℝ) (n : ℤ) (k : ℝ), 9 / 10 ≤ k → k ≤ 2 →
      ∀ i ∈ cfg.active g (bandMom g n), ∀ y : Plane,
        (cfg.bandSites g c₀ CZ β n).midPiece y ≠ 0 →
        ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) *
            dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) w) ≠ ⊤ ∧
          (∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) *
              dens ((cfg.bandSites g c₀ CZ β n).bs
                ((cfg.bandSites g c₀ CZ β n).Y i)) w)).toReal ^ 2 *
              Real.exp (dist y (bandMom g n • cfg.x i) / 4) ≤
            1800 ^ 2 * wt cfg g β i ((bandMom g n)⁻¹ • y) := by
  obtain ⟨cL, hcL, hL⟩ := LTFixedRank.L1_lower
  have hδ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.δ c₀ g ≤ cL * g ^ 9 := by
    filter_upwards [Selection.eventually_exp_neg_le (a := 39 / 1000) (c := c₀) (C := cL)
      (N := 9) (by norm_num) hc₀ hcL] with g hg
    have e2 : g ^ (9 : ℝ) = g ^ 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e2] at hg; exact hg
  filter_upwards [site_rows β hβ ν hν hν2, Config.siteHyp c β ν c₀ hc, hδ,
    eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)]
    with g hrows hsite hδg hd ⟨hg, hg100⟩
  intro ι _ cfg hb hh CZ n k hk1 hk2 i hi y hy
  have hg1 : g ≤ 1 := by linarith
  have hge : g ≤ Real.exp (-1) := by
    have : (1 : ℝ) / 100 ≤ Real.exp (-1) := by
      have := Real.exp_neg_one_gt_d9; norm_num at this ⊢; linarith
    linarith
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hiA : cfg.IsActive g (bandMom g n) i := (cfg.mem_active).1 hi
  have hsH := hsite ι cfg hb hh i
  have hH' := hsH.rescale_origin hκ
  have hti := hb.t_pos i
  have hpi := cfg.pl_pos hg hb hh i
  have hlog' : |Real.log (cfg.t i / bandMom g n)| ≤ 1 :=
    log_t_div_le cfg hg hb hh hκ hiA hsH.pole_near hd
  have hout' : eLpNorm ({w | Real.exp (-(3 * β) / g) < ‖w‖}.indicator
      (rescale (cfg.t i / bandMom g n) (bandMom g n • cfg.x i)
        (rescale (bandMom g n) 0 (cfg.C g i)))) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal (g ^ 5) := by
    have e1 : rescale (cfg.t i / bandMom g n) (bandMom g n • cfg.x i)
        (rescale (bandMom g n) 0 (cfg.C g i)) = rescale (cfg.t i) (cfg.x i) (cfg.C g i) := by
      rw [rescale_comp_rescale, zero_add, inv_smul_smul₀ hκ.ne', div_mul_cancel₀ _ hκ.ne']
    rw [e1, ← rescale_indicator_far hti]
    exact outer_eLpNorm_le hcL hL hg hg1 hsH hδg (hh.outer_price i)
  obtain ⟨r1, r2, r3⟩ := hrows (cfg.t i / bandMom g n) (bandMom g n • cfg.x i) _ _ hH' hlog'
    hout' k hk1 hk2 y
  rw [bs_Y_eq]
  have hdist := dist_smul_eq hκ y (cfg.x i)
  have hsep : Real.exp (-(2 * β) / g) / (cfg.t i / bandMom g n) ≤
      dist y (bandMom g n • cfg.x i) := by
    obtain ⟨j, hj, hDj⟩ := exists_D_ne_zero_of_midPiece cfg hy
    have h := dist_ge_of_inner cfg hg hc hb hh (by linarith) (K_mul_pow_le hg hg100) hκ hiA hj
      hDj
    rw [hdist]
    calc Real.exp (-(2 * β) / g) / (cfg.t i / bandMom g n) =
        bandMom g n * (Real.exp (-(2 * β) / g) / cfg.t i) := by field_simp
      _ ≤ bandMom g n * dist ((bandMom g n)⁻¹ • y) (cfg.x i) :=
          mul_le_mul_of_nonneg_left h hκ.le
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (r1 hsep), ?_⟩
  set a := cfg.pl g i / bandMom g n with ha_def
  have ha0 : 0 < a := div_pos hpi hκ
  have hla : |Real.log a| ≤ 2 * Scales.d₀' g := hiA
  have ha1 : Real.exp (-1) ≤ a := by
    rw [← Real.exp_log ha0]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log a)])
  have ha2 : a ≤ Real.exp 1 := by
    rw [← Real.exp_log ha0]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self (Real.log a)])
  have hprod : cfg.pl g i * dist ((bandMom g n)⁻¹ • y) (cfg.x i) =
      a * dist y (bandMom g n • cfg.x i) := by
    rw [hdist, ha_def]; field_simp
  have hL0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)
  unfold wt
  rw [hprod]
  refine sq_mul_exp_le_weight hg hge hβ.le ENNReal.toReal_nonneg dist_nonneg ha1 ha2 hk1
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (fun hc' => ?_)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (r1 hsep))
    (fun h => ENNReal.toReal_le_of_le_ofReal (by positivity) (r2 h))
    (fun h => ENNReal.toReal_le_of_le_ofReal (by positivity) (r3 h))
  exact Set.indicator_of_mem (show cfg.pl g i * dist ((bandMom g n)⁻¹ • y) (cfg.x i) ≤ g ^ 10
    by rw [hprod]; exact hc') _

/-! ### The (inner) coupling -/

/-- **The (inner) coupling** (lines 1453–1460) for `c₀ > 0`, with `A = 1800² packE`. -/
theorem realform_inner_of_pos (c : ℝ) (hc : 0 < c) (β ν c₀ CZ : ℝ) (hβ : 0 < β) (hν : 0 < ν)
    (hν2 : ν ≤ 1 / 2) (hc₀ : 0 < c₀) (κc : BandConsts) (hρ : 0 < κc.ρ) (hCξ : 0 < κc.Cξ) :
    ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
          x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) → ∀ cc : ι → ℝ,
            ∫ y, (cfg.bandSites g c₀ CZ β n).midPiece y *
                ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                  cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) :
                    Plane → ℝ) y ^ 2 ≤
              packE * 1800 ^ 2 * (1 + κc.Cξ) ^ 2 * ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                (cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2 := by
  filter_upwards [eventually_row_weight_le hc hβ hν hν2 hc₀, Config.siteHyp c β ν c₀ hc,
    eventually_d₀'_le (show 0 < min (1 / 10) (κc.ρ / 4) by positivity),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with g hrw hsite hdg ⟨hg, hg100⟩
  intro ι _ cfg hb hh hsv n x hx cc
  have hg1 : g < 1 := by linarith
  have hd10 : Scales.d₀' g ≤ 1 / 10 := hdg.trans (min_le_left _ _)
  have hdρ : Scales.d₀' g ≤ κc.ρ / 4 := hdg.trans (min_le_right _ _)
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hxd : |x| ≤ 11 / 20 * Scales.d₀' g := abs_le.2 ⟨hx.1, hx.2⟩
  have hk1 : 9 / 10 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    have := hx.1
    linarith
  have hk2 : Real.exp x ≤ 2 := exp_le_two (by linarith [hx.2])
  have hrw' := hrw ι cfg hb hh CZ n (Real.exp x) hk1 hk2
  -- the active fields
  have hfield : ∀ i ∈ (cfg.bandSites g c₀ CZ β n).active, ∀ᵐ y,
      ‖(reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : Plane → ℝ) y‖ₑ ≤
        ENNReal.ofReal κc.Cξ * ∫⁻ w, ENNReal.ofReal (freeKernel (Real.exp x) (y - w) *
          dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) w) := by
    intro i hi
    refine actField_ae_le _ κc i x hCξ.le
      (fun w => norm_xi_le _ κc i x (hsv i) ?_ w) (fun w => ?_)
    · have hρ3 : 3 * Scales.d₀' g < κc.ρ := by linarith
      exact mem_siteDisk_of_active cfg hg hb hh hκ ((cfg.mem_active).1 hi) hxd hρ3
    · rw [bs_Y_eq]
      exact OneSiteFields.dens_nonneg ((hsite ι cfg hb hh i).rescale_origin hκ) hν2 hg w
  -- the sum of the fields
  have hsum : ∀ᵐ y, ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
      cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) : Plane → ℝ) y =
      ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
        cc i * (reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : Plane → ℝ) y := by
    have h2 : ∀ i ∈ (cfg.bandSites g c₀ CZ β n).active, ∀ᵐ y,
        ((cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) : Plane → ℝ) y =
          cc i * (reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : Plane → ℝ) y :=
      fun i _ => by
        filter_upwards [Lp.coeFn_smul (cc i) (reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x))]
          with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum (cfg.bandSites g c₀ CZ β n).active
      (fun i => cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x)),
      (Filter.eventually_all_finset _).2 h2] with y hy1 hy2
    rw [hy1]
    exact Finset.sum_congr rfl hy2
  -- the pointwise bound
  have hpt : ∀ᵐ y, (cfg.bandSites g c₀ CZ β n).midPiece y *
      ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
        cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) : Plane → ℝ) y ^ 2 ≤
      ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active, packE * 1800 ^ 2 * κc.Cξ ^ 2 * cc i ^ 2 *
        ((cfg.bandSites g c₀ CZ β n).midPiece y * wt cfg g β i ((bandMom g n)⁻¹ • y)) := by
    filter_upwards [(Filter.eventually_all_finset _).2 hfield, hsum] with y hy1 hy2
    by_cases h0 : (cfg.bandSites g c₀ CZ β n).midPiece y = 0
    · simp [h0]
    have hm0 : 0 ≤ (cfg.bandSites g c₀ CZ β n).midPiece y := midPiece_nonneg cfg c₀ CZ β n y
    have hcs := sq_sum_le_of_rows (cfg.bandSites g c₀ CZ β n).active cc
      (fun i => (reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : Plane → ℝ) y)
      (fun i => (∫⁻ w, ENNReal.ofReal (freeKernel (Real.exp x) (y - w) *
          dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) w)).toReal)
      (fun i => dist y (bandMom g n • cfg.x i))
      (fun i => 1800 ^ 2 * wt cfg g β i ((bandMom g n)⁻¹ • y)) (C := κc.Cξ) (P := packE)
      (fun i hi => ?_) ?_ (fun i hi => (hrw' i hi y h0).2)
    · rw [hy2]
      calc (cfg.bandSites g c₀ CZ β n).midPiece y * (∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
            cc i * (reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : Plane → ℝ) y) ^ 2
          ≤ (cfg.bandSites g c₀ CZ β n).midPiece y * (packE * κc.Cξ ^ 2 *
              ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
                cc i ^ 2 * (1800 ^ 2 * wt cfg g β i ((bandMom g n)⁻¹ • y))) :=
            mul_le_mul_of_nonneg_left hcs hm0
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    · have h1 := hy1 i hi
      rw [← ENNReal.ofReal_toReal (hrw' i hi y h0).1, ← ENNReal.ofReal_mul hCξ.le,
        Real.eNorm_eq_ofReal_abs] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    · have h := cfg.sum_active_exp_le hg hg1 hc hb hh hκ ((bandMom g n)⁻¹ • y)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
      rw [dist_smul_eq hκ]
  have hint : ∀ i, Integrable fun y => (cfg.bandSites g c₀ CZ β n).midPiece y *
      wt cfg g β i ((bandMom g n)⁻¹ • y) :=
    fun i => integrable_midPiece_mul cfg hb c₀ CZ β n (measurable_wt cfg β i) (abs_wt_le cfg β i)
  calc ∫ y, (cfg.bandSites g c₀ CZ β n).midPiece y *
        ((∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
          cc i • reL2 ((cfg.bandSites g c₀ CZ β n).actField κc i x) : L2) : Plane → ℝ) y ^ 2
      ≤ ∫ y, ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active, packE * 1800 ^ 2 * κc.Cξ ^ 2 * cc i ^ 2 *
          ((cfg.bandSites g c₀ CZ β n).midPiece y * wt cfg g β i ((bandMom g n)⁻¹ • y)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (midPiece_nonneg cfg c₀ CZ β n y) (sq_nonneg _))
          (integrable_finsetSum _ fun i _ => (hint i).const_mul _) hpt
    _ = ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active, packE * 1800 ^ 2 * κc.Cξ ^ 2 * cc i ^ 2 *
          (cfg.bandSites g c₀ CZ β n).innerW i := by
        rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_midPiece_mul]
        rfl
    _ ≤ packE * 1800 ^ 2 * (1 + κc.Cξ) ^ 2 * ∑ i ∈ (cfg.bandSites g c₀ CZ β n).active,
          (cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hI : 0 ≤ (cfg.bandSites g c₀ CZ β n).innerW i :=
          integral_nonneg fun z => mul_nonneg (innerMid_nonneg cfg n z) (wt_nonneg cfg β i z)
        have hP : packE * 1800 ^ 2 * κc.Cξ ^ 2 ≤ packE * 1800 ^ 2 * (1 + κc.Cξ) ^ 2 := by
          have := packE_pos
          gcongr
          linarith
        calc packE * 1800 ^ 2 * κc.Cξ ^ 2 * cc i ^ 2 * (cfg.bandSites g c₀ CZ β n).innerW i =
            (packE * 1800 ^ 2 * κc.Cξ ^ 2) * ((cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2) := by
              ring
          _ ≤ (packE * 1800 ^ 2 * (1 + κc.Cξ) ^ 2) *
                ((cfg.bandSites g c₀ CZ β n).innerW i * cc i ^ 2) :=
              mul_le_mul_of_nonneg_right hP (mul_nonneg hI (sq_nonneg _))

/-- **The (inner) coupling** (lines 1453–1460), with `A = 1800² packE`. The hypothesis
`c₀ > 0` is needed by the outer price bound of (i) (`outer_eLpNorm_le`). -/
theorem realform_inner_proof : RealformInnerStatement :=
  fun c hc => ⟨packE * 1800 ^ 2, by have := packE_pos; positivity,
    fun β ν c₀ CZ hβ hν hν2 hc₀ κc hρ _ hCξ =>
      realform_inner_of_pos c hc β ν c₀ CZ hβ hν hν2 hc₀ κc hρ hCξ⟩

end InnerCoupling

end LTSmallExp.Comparison
