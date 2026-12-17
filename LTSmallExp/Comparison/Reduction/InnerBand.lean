import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.TraceExp.EmbeddingPack

/-!
# The band sum of the inner weights: auxiliary bounds (paper, Section 9, lines 1466–1469)

* **Five bands.** A site is active in the band `κ_n = e^{dn}` only if
  `n ∈ [log p_i/d - 2, log p_i/d + 2]` (`mem_Icc_of_active`), which contains at most five
  integers (`card_Icc_le_five`), and there `κ_n^r ≤ e^{2rd} p_i^r`. Hence
  `Σ_n κ_n^r Σ_{i active} f_i ≤ 5 e^{2rd} Σ_i p_i^r f_i` for `f ≥ 0`
  (`Config.sum_bands_active_le`).
* **Inner masses.** `Σ_j ∫D_j V^γ ≤ (γ/c_L)(P_in + S)` by the surplus identity
  (`Config.sum_integral_D_mul_rpow_le`).
* **The central site.** At a point with `W > 0` and `p_i|y - x_i| ≤ γ^{10}` the profile of `i`
  gives `p_i^r ≤ e⁴ V^γ` (`Config.pl_rpow_le_of_central`). At a point of `{D_{j₀} ≠ 0}` two
  sites with `p|y - x| ≤ γ^{10}` and `p_{j₀} ≤ 100K e^{2d} p` coincide (`Config.central_unique`):
  the faster one has `y` in its inner ball, so by (ii) its scale is at most `t_{j₀} ≤ e p_{j₀}`,
  and the separation (i) in its units contradicts `|x_i - x_{i'}| ≤ 200K e^{2d} γ^{10}/p_{j₀}` once
  `200 e³ γ^{10} < 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-! ### Five bands -/

/-- The bands in which a pole `P` is active: `|log(P/e^{dn})| ≤ 2d` forces
`n ∈ [log P/d - 2, log P/d + 2]`. -/
theorem mem_Icc_of_active {d P : ℝ} (hd : 0 < d) (hP : 0 < P) {n : ℤ}
    (h : |Real.log (P / Real.exp (d * n))| ≤ 2 * d) :
    n ∈ Finset.Icc ⌈Real.log P / d - 2⌉ ⌊Real.log P / d + 2⌋ := by
  rw [Real.log_div hP.ne' (Real.exp_pos _).ne', Real.log_exp, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hd]; linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hd]; linarith

theorem card_Icc_le_five (x : ℝ) : (Finset.Icc ⌈x - 2⌉ ⌊x + 2⌋).card ≤ 5 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (x + 2)
  have h2 := Int.le_ceil (x - 2)
  have h3 : ((⌊x + 2⌋ - ⌈x - 2⌉ : ℤ) : ℝ) < 5 := by push_cast; linarith
  have h4 : ⌊x + 2⌋ - ⌈x - 2⌉ < 5 := by exact_mod_cast h3
  omega

/-- A pole is active in at most five bands, and there `κ_n^ρ ≤ e^{2ρd} P^ρ`. -/
theorem sum_band_active_le {d P ρ : ℝ} (hd : 0 < d) (hP : 0 < P) (hρ : 0 ≤ ρ) (N : Finset ℤ)
    (Q : ℤ → Prop) [DecidablePred Q]
    (hQ : ∀ n, Q n → |Real.log (P / Real.exp (d * n))| ≤ 2 * d) :
    ∑ n ∈ N, (if Q n then Real.exp (ρ * (d * n)) else 0) ≤ 5 * Real.exp (2 * ρ * d) * P ^ ρ := by
  rw [← Finset.sum_filter]
  have hsub : N.filter Q ⊆ Finset.Icc ⌈Real.log P / d - 2⌉ ⌊Real.log P / d + 2⌋ :=
    fun n hn => mem_Icc_of_active hd hP (hQ n (Finset.mem_filter.1 hn).2)
  have hcard : ((N.filter Q).card : ℝ) ≤ 5 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_Icc_le_five _)
  have hval : ∀ n ∈ N.filter Q, Real.exp (ρ * (d * n)) ≤ Real.exp (2 * ρ * d) * P ^ ρ := by
    intro n hn
    have h := hQ n (Finset.mem_filter.1 hn).2
    rw [Real.log_div hP.ne' (Real.exp_pos _).ne', Real.log_exp, abs_le] at h
    rw [Real.rpow_def_of_pos hP, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hρ (show 0 ≤ Real.log P - d * n + 2 * d by linarith [h.1])]
  calc ∑ n ∈ N.filter Q, Real.exp (ρ * (d * n))
      ≤ ∑ n ∈ N.filter Q, Real.exp (2 * ρ * d) * P ^ ρ := Finset.sum_le_sum hval
    _ = (N.filter Q).card * (Real.exp (2 * ρ * d) * P ^ ρ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * (Real.exp (2 * ρ * d) * P ^ ρ) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 5 * Real.exp (2 * ρ * d) * P ^ ρ := by ring

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

omit [Fintype ι] in
/-- An active band satisfies `κ ≤ e^{2d} p_i`. -/
theorem le_of_active {κ : ℝ} (hκ : 0 < κ) {i : ι} (hpos : 0 < cfg.pl g i)
    (hi : cfg.IsActive g κ i) : κ ≤ Real.exp (2 * Scales.d₀' g) * cfg.pl g i := by
  have hi' : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g := hi
  have h1 : -(2 * Scales.d₀' g) ≤ Real.log (cfg.pl g i / κ) := by
    linarith [neg_abs_le (Real.log (cfg.pl g i / κ))]
  have h2 := (Real.le_log_iff_exp_le (div_pos hpos hκ)).1 h1
  rw [le_div_iff₀ hκ] at h2
  have e : Real.exp (2 * Scales.d₀' g) * Real.exp (-(2 * Scales.d₀' g)) = 1 := by
    rw [← Real.exp_add]; simp
  calc κ = Real.exp (2 * Scales.d₀' g) * (Real.exp (-(2 * Scales.d₀' g)) * κ) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (2 * Scales.d₀' g) * cfg.pl g i :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- **Five bands**: `Σ_n κ_n^r Σ_{i active} f_i ≤ 5 e^{2rd} Σ_i p_i^r f_i` for `f ≥ 0`. -/
theorem sum_bands_active_le {c β ν c₀ : ℝ} (hg : 0 < g) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (N : Finset ℤ) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ n ∈ N, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ cfg.active g (bandMom g n), f i ≤
      5 * Real.exp (2 * r g * Scales.d₀' g) * ∑ i, cfg.pl g i ^ r g * f i := by
  classical
  have hd := Scales.d₀'_pos hg
  have e : ∑ n ∈ N, Real.exp (r g * (Scales.d₀' g * n)) *
      ∑ i ∈ cfg.active g (bandMom g n), f i =
      ∑ i, f i * ∑ n ∈ N, (if cfg.IsActive g (bandMom g n) i then
        Real.exp (r g * (Scales.d₀' g * n)) else 0) := by
    simp only [Config.active, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc f i * ∑ n ∈ N, (if cfg.IsActive g (bandMom g n) i then
        Real.exp (r g * (Scales.d₀' g * n)) else 0)
      ≤ f i * (5 * Real.exp (2 * r g * Scales.d₀' g) * cfg.pl g i ^ r g) :=
        mul_le_mul_of_nonneg_left (sum_band_active_le hd (cfg.pl_pos hg hb h i)
          (LTFixedRank.Exps.r_pos hg).le N _ fun n hn => hn) (hf i)
    _ = 5 * Real.exp (2 * r g * Scales.d₀' g) * (cfg.pl g i ^ r g * f i) := by ring

/-! ### Inner masses -/

omit [Fintype ι] in
theorem integrable_V_of_basic (hb : cfg.Basic g) : Integrable cfg.V := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  exact memLp_one_iff_integrable.1
    (hb.V_compact.memLp_of_bound hb.V_meas.aestronglyMeasurable MV
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hb.V_nonneg y)]; exact hMV ⟨y, rfl⟩))

theorem integrable_D_of_basic (hb : cfg.Basic g) (j : ι) : Integrable (cfg.D g j) :=
  (cfg.integrable_V_of_basic hb).mono' (cfg.measurable_D g hb j).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.D_nonneg g j y)]; exact cfg.D_le_V g hb.V_nonneg j y)

theorem integrable_D_mul_rpow (hg : 0 < g) (hb : cfg.Basic g) (j : ι) :
    Integrable fun y => cfg.D g j y * cfg.V y ^ g := by
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  exact (cfg.integrable_D_of_basic hb j).mul_bdd (hb.V_meas.pow_const g).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb.V_nonneg y) _)]
      exact Real.rpow_le_rpow (hb.V_nonneg y) (hMV ⟨y, rfl⟩) hg.le)

/-- **Inner masses** (line 1427): `Σ_j ∫D_j V^γ ≤ (γ/c_L)(P_in + S)`, since
`D_j V^γ = D_j^p + D_j(V^γ - D_j^γ)` and the second terms are controlled by the surplus. -/
theorem sum_integral_D_mul_rpow_le {cL : ℝ} (hcL : 0 < cL)
    (hL1 : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → cL / γ ≤ L1 γ) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hb : cfg.Basic g) :
    ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ g / cL * (cfg.Pin g + cfg.surplus g) := by
  have iDV := cfg.integrable_D_mul_rpow hg0 hb
  have iDp : ∀ j, Integrable fun y => cfg.D g j y ^ p g := fun j =>
    integrable_rpow_p hg0 (cfg.D_nonneg g j) (cfg.isPot_D g hb j).memLp
  have hsplitpt : ∀ j y, cfg.D g j y * cfg.V y ^ g =
      cfg.D g j y ^ p g + cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j y => by
    rw [show p g = 1 + g from rfl, Real.rpow_one_add' (cfg.D_nonneg g j y) (by linarith)]
    ring
  have iH : ∀ j, Integrable fun y => cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j =>
    ((iDV j).sub (iDp j)).congr (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]
      rw [hsplitpt j y]
      ring)
  have hsurp : L1 g * ∫ y, ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) ≤
      cfg.surplus g := by
    have := integral_le_surplus_of_le hg0 (cfg.isPot_V g hb) (cfg.measurable_Y g hb)
      (cfg.Y_nonneg g hb.V_nonneg) (cfg.measurable_D g hb) (cfg.D_nonneg g)
      (cfg.measurable_R g hb) (cfg.R_nonneg g) (cfg.decomp g hb)
      (f := fun y => ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g))
      (fun y => Finset.sum_nonneg fun j _ => mul_nonneg (cfg.D_nonneg g j y)
        (sub_nonneg.2 (Real.rpow_le_rpow (cfg.D_nonneg g j y) (cfg.D_le_V g hb.V_nonneg j y)
          hg0.le)))
      (fun y => surplus_pointwise_inner hg0 (fun i => cfg.Y_nonneg g hb.V_nonneg i y)
        (fun i => cfg.D_nonneg g i y) (cfg.R_nonneg g y) (cfg.decomp g hb y))
    simpa [Config.surplus, Config.Pin] using this
  have hPin : L1 g * ∑ j, ∫ y, cfg.D g j y ^ p g = cfg.Pin g := by
    rw [Config.Pin, Finset.mul_sum]
    simp only [price_eq]
  have hsplit : ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g = (∑ j, ∫ y, cfg.D g j y ^ p g) +
      ∫ y, ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := by
    have hj : ∀ j, ∫ y, cfg.D g j y * cfg.V y ^ g = (∫ y, cfg.D g j y ^ p g) +
        ∫ y, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j => by
      rw [← integral_add (iDp j) (iH j)]
      exact integral_congr_ae (Eventually.of_forall fun y => hsplitpt j y)
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib,
      integral_finsetSum _ fun j _ => iH j]
  have hfin : L1 g * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ cfg.Pin g + cfg.surplus g := by
    rw [hsplit, mul_add, hPin]
    linarith [hsurp]
  have hS0 : 0 ≤ ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g := Finset.sum_nonneg fun j _ =>
    integral_nonneg fun y => mul_nonneg (cfg.D_nonneg g j y) (Real.rpow_nonneg (hb.V_nonneg y) _)
  have h1 : cL / g * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ cfg.Pin g + cfg.surplus g :=
    (mul_le_mul_of_nonneg_right (hL1 g hg0 hg1) hS0).trans hfin
  rw [div_mul_eq_mul_div, div_le_iff₀ hg0] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hcL]
  linarith

/-! ### The central site -/

/-- **The central site**: if `W(y) > 0` and `p_i|y - x_i| ≤ γ^{10}`, the profile of `i` gives
`p_i^r ≤ e⁴ V(y)^γ` once `10⁵ e γ^{10} ≤ 1`. -/
theorem pl_rpow_le_of_central {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hgs : 10 ^ 5 * Real.exp 1 * g ^ 10 ≤ 1) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) {y : Plane} (hW : 0 < cfg.W g y) {i : ι}
    (hi : cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10) :
    cfg.pl g i ^ r g ≤ Real.exp 4 * cfg.V y ^ g := by
  have ht := hb.t_pos i
  have hpos := cfg.pl_pos hg hb h i
  have hprof := cfg.profile_lt_V hW i
  have htd : 10 ^ 5 * cfg.t i * dist y (cfg.x i) ≤ 1 := by
    have h1 : cfg.t i * dist y (cfg.x i) ≤ Real.exp 1 * g ^ 10 :=
      calc cfg.t i * dist y (cfg.x i) ≤ Real.exp 1 * cfg.pl g i * dist y (cfg.x i) :=
            mul_le_mul_of_nonneg_right (cfg.t_le_pl hg hc hb h hpos) dist_nonneg
        _ = Real.exp 1 * (cfg.pl g i * dist y (cfg.x i)) := by ring
        _ ≤ Real.exp 1 * g ^ 10 := mul_le_mul_of_nonneg_left hi (Real.exp_pos 1).le
    nlinarith
  have hlow : Real.exp (-(1 / g)) * cfg.t i ^ 2 * Real.exp (-1) ≤ cfg.V y := by
    refine le_trans ?_ hprof.le
    unfold profile
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hpow := Real.rpow_le_rpow (by positivity) hlow hg.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.exp_mul, ← Real.exp_mul] at hpow
  have ht2 : (cfg.t i ^ 2) ^ g = cfg.t i ^ r g := by
    rw [show r g = 2 * g from rfl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have e1 : -(1 / g) * g = -1 := by field_simp
  rw [ht2, e1] at hpow
  have e2 : Real.exp (-1) ≤ Real.exp (-1 * g) := Real.exp_le_exp.2 (by nlinarith)
  have e3 : Real.exp 2 * Real.exp (-1) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have htr : cfg.t i ^ r g ≤ Real.exp 2 * cfg.V y ^ g :=
    calc cfg.t i ^ r g = Real.exp 2 * (Real.exp (-1) * cfg.t i ^ r g * Real.exp (-1)) := by
          linear_combination (-(cfg.t i ^ r g)) * e3
      _ ≤ Real.exp 2 * cfg.V y ^ g :=
          mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left e2
            (by positivity)) hpow) (Real.exp_pos _).le
  have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  calc cfg.pl g i ^ r g ≤ Real.exp 2 * cfg.t i ^ r g := cfg.pl_rpow_le hg hg1 hc hb h i
    _ ≤ Real.exp 2 * (Real.exp 2 * cfg.V y ^ g) :=
        mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le
    _ = Real.exp 4 * cfg.V y ^ g := by rw [e4]; ring

/-- **Uniqueness of the central site**: at a point of `{D_{j₀} ≠ 0}`, two sites with
`p|y - x| ≤ γ^{10}` and `p_{j₀} ≤ 100K e^{2d} p` coincide, once `200 e³ γ^{10} < 1`. -/
theorem central_unique {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hgs : 200 * Real.exp 3 * g ^ 10 < 1) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) {y : Plane} {j₀ : ι} (hD : cfg.D g j₀ y ≠ 0) {i i' : ι}
    (hi : cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10)
    (hi' : cfg.pl g i' * dist y (cfg.x i') ≤ g ^ 10)
    (hwi : cfg.pl g j₀ ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) * cfg.pl g i)
    (hwi' : cfg.pl g j₀ ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) * cfg.pl g i') :
    i = i' := by
  have hK := Scales.K_pos hg
  have hK1 := Scales.one_lt_K hg hg1
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1.le (by norm_num)
  have hp0 := cfg.pl_pos hg hb h j₀
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hΛ : Real.exp (2 * Scales.d₀' g) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
  have heg : Real.exp 1 * g ^ 10 < 1 := by
    have h2 : Real.exp 1 ≤ 200 * Real.exp 3 := by
      rw [he3]; nlinarith [Real.add_one_le_exp 2, Real.exp_pos 1]
    nlinarith [pow_pos hg 10]
  have key : ∀ a b : ι, a ≠ b → cfg.t a ≤ cfg.t b →
      cfg.pl g a * dist y (cfg.x a) ≤ g ^ 10 → cfg.pl g b * dist y (cfg.x b) ≤ g ^ 10 →
      cfg.pl g j₀ ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) * cfg.pl g a →
      cfg.pl g j₀ ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) * cfg.pl g b → False := by
    intro a b hab hle ha hb' hwa hwb
    have hpa := cfg.pl_pos hg hb h a
    have hpb := cfg.pl_pos hg hb h b
    have htb := hb.t_pos b
    have hda : dist y (cfg.x a) ≤ g ^ 10 / cfg.pl g a := by
      rw [le_div_iff₀ hpa, mul_comm]; exact ha
    have hdb : dist y (cfg.x b) ≤ g ^ 10 / cfg.pl g b := by
      rw [le_div_iff₀ hpb, mul_comm]; exact hb'
    -- the faster site `b` has `y` in its inner ball
    have htdb : cfg.t b * dist y (cfg.x b) ≤ Real.exp 1 * g ^ 10 :=
      calc cfg.t b * dist y (cfg.x b) ≤ Real.exp 1 * cfg.pl g b * dist y (cfg.x b) :=
            mul_le_mul_of_nonneg_right (cfg.t_le_pl hg hc hb h hpb) dist_nonneg
        _ = Real.exp 1 * (cfg.pl g b * dist y (cfg.x b)) := by ring
        _ ≤ Real.exp 1 * g ^ 10 := mul_le_mul_of_nonneg_left hb' (Real.exp_pos 1).le
    have hU : y ∈ cfg.U g b := by
      rw [Config.U, Metric.mem_ball, lt_div_iff₀ htb]
      linarith
    have h3 : cfg.t b ≤ Real.exp 1 * cfg.pl g j₀ :=
      (h.inner_owner b y hU j₀ hD).trans (cfg.t_le_pl hg hc hb h hp0)
    have h1 : Scales.K g ≤ cfg.t b * dist (cfg.x a) (cfg.x b) := by
      have := h.sep_center a b hab hle
      rwa [div_le_iff₀ htb, mul_comm] at this
    have h2 : dist (cfg.x a) (cfg.x b) ≤ g ^ 10 / cfg.pl g a + g ^ 10 / cfg.pl g b :=
      (dist_triangle_left _ _ y).trans (add_le_add hda hdb)
    have h4 : cfg.t b * dist (cfg.x a) (cfg.x b) ≤
        Real.exp 1 * cfg.pl g j₀ * (g ^ 10 / cfg.pl g a + g ^ 10 / cfg.pl g b) :=
      mul_le_mul h3 h2 dist_nonneg (by positivity)
    have hra : cfg.pl g j₀ / cfg.pl g a ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) := by
      rw [div_le_iff₀ hpa]; exact hwa
    have hrb : cfg.pl g j₀ / cfg.pl g b ≤ 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) := by
      rw [div_le_iff₀ hpb]; exact hwb
    have h5 : Real.exp 1 * cfg.pl g j₀ * (g ^ 10 / cfg.pl g a + g ^ 10 / cfg.pl g b) =
        Real.exp 1 * g ^ 10 * (cfg.pl g j₀ / cfg.pl g a + cfg.pl g j₀ / cfg.pl g b) := by ring
    have h6 : Real.exp 1 * g ^ 10 * (cfg.pl g j₀ / cfg.pl g a + cfg.pl g j₀ / cfg.pl g b) ≤
        Real.exp 1 * g ^ 10 * (2 * (100 * Scales.K g * Real.exp 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) ≤ 100 * Scales.K g * Real.exp 2 :=
        mul_le_mul_of_nonneg_left hΛ (by positivity)
      linarith
    have h7 : Real.exp 1 * g ^ 10 * (2 * (100 * Scales.K g * Real.exp 2)) =
        Scales.K g * (200 * Real.exp 3 * g ^ 10) := by rw [he3]; ring
    have h8 : Scales.K g * (200 * Real.exp 3 * g ^ 10) < Scales.K g * 1 :=
      mul_lt_mul_of_pos_left hgs hK
    linarith [h1, h4, h5, h6, h7, h8]
  by_contra hne
  rcases le_total (cfg.t i) (cfg.t i') with hle | hle
  · exact key i i' hne hle hi hi' hwi hwi'
  · exact key i' i (Ne.symm hne) hle hi' hi hwi' hwi

end Config

end LTSmallExp.Comparison
