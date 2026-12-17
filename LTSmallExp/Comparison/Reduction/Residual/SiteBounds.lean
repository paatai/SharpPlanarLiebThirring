import LTSmallExp.Comparison.Reduction.Residual.Sites
import LTSmallExp.Comparison.Reduction.Residual.Field
import LTSmallExp.Comparison.Reduction.Residual.Holder

/-!
# The field of the residual: bounds per site (paper, lines 1491–1506)

Notation of `Residual/Defs.lean`: `u = G_k s_R`, `u_j = G_k(1_{V_j} s_R)`, `F_j`, and
`[v]_j² = ⨍_{V_j} v²` with `|V_j| = π(L_j/t_j)²`.

* `phi_le_two_mul_exp`, `one_add_mul_exp_le`: the factor `L(1 + qL)e^{-2q(L-b-1)}` of (hom) is
  `≤ 2L e^{-qL/2}` when `2(b + 1) ≤ L`, and for `b = 1` and `q ≥ q₀ ≥ 0`,
  `(1 + qL)e^{-2q(L-2)} ≤ (2 + q₀L)e^{-2q₀(L-2)}`;
* `apMeanSq_eq`, `integral_Zj_mul_sq`: `[v]_j² = |V_j|⁻¹ ∫_{V_j} v²` and
  `∫Z_j v² = (C_Z(K/L_j)² m'_j + 1_{L_j<T} πL_j² e^{-2(1+d/4)L_j}) [v]_j²`;
* `sq_le_of_osc_hom`: if `u_j² ≤ a` on `V_j` and `(u - u_j)(y)² ≤ Φ[u - u_j]_j²`, then
  `u(y)² ≤ 2a(1 + 2Φ) + 4Φ[u]_j²`;
* `integral_mul_le_of_support`: `∫X h ≤ M ∫X` if `h ≤ M` on the support of `X ≥ 0`;
* `sum_resWeight_le`: `Σ_j F_j = ∫W_R f_R² ≤ δ^{-1/8} ∫θ f_R²`;
* `mp_le`, `mp_le_one`: `m'_j ≤ (e^{-cJ}/L₁)^{1/p} (4πK²)^{γ/p}` (Hölder on `2U_j`, (ii));
* `t_le_exp_mul_pl`: `t_j ≤ e^{e^{-cJ}} p_j` (i);
* `sum_apMeanSq_le`: dyadic packing, `Σ_{j∈S} [v]_j² ≤ (4/3)(1 + 4T/K)² λ₀² ∫v²/(π(cJ)²)` for
  `t_j ≤ λ₀` on `S`.
-/

open MeasureTheory Metric

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p)

/-! ### The factor of (hom) -/

/-- `L(1 + qL)e^{-2q(L-b-1)} ≤ 2L e^{-qL/2}` for `q, L ≥ 0` and `2(b + 1) ≤ L`. -/
theorem phi_le_two_mul_exp {q b L : ℝ} (hq : 0 ≤ q) (hbL : 2 * (b + 1) ≤ L) (hL : 0 ≤ L) :
    L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1))) ≤ 2 * L * Real.exp (-(q * L / 2)) := by
  have hqL : 0 ≤ q * L := mul_nonneg hq hL
  have h1 : Real.exp (-(2 * q * (L - b - 1))) ≤ Real.exp (-(q * L)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : 1 + q * L ≤ 2 * Real.exp (q * L / 2) := by
    have := Real.add_one_le_exp (q * L / 2); linarith
  calc L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1)))
      ≤ L * (2 * Real.exp (q * L / 2)) * Real.exp (-(q * L)) := by gcongr
    _ = 2 * L * (Real.exp (q * L / 2) * Real.exp (-(q * L))) := by ring
    _ = 2 * L * Real.exp (-(q * L / 2)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- For `0 ≤ q₀ ≤ q` and `L ≥ 4`: `(1 + qL)e^{-2q(L-2)} ≤ (2 + q₀L)e^{-2q₀(L-2)}`. -/
theorem one_add_mul_exp_le {q₀ q L : ℝ} (hq₀ : 0 ≤ q₀) (hq : q₀ ≤ q) (hL : 4 ≤ L) :
    (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1))) ≤
      (2 + q₀ * L) * Real.exp (-(2 * q₀ * (L - 2))) := by
  set s := q - q₀ with hs_def
  have hs : 0 ≤ s := sub_nonneg.2 hq
  have hqs : q = q₀ + s := by rw [hs_def]; ring
  set E₀ := Real.exp (-(2 * q₀ * (L - 2))) with hE₀
  set Es := Real.exp (-(2 * s * (L - 2))) with hEs_def
  have e : Real.exp (-(2 * q * (L - 1 - 1))) = E₀ * Es := by
    rw [hE₀, hEs_def, ← Real.exp_add, hqs]; congr 1; ring
  have hE0 : 0 ≤ E₀ := (Real.exp_pos _).le
  have hEs0 : 0 ≤ Es := (Real.exp_pos _).le
  have h1 : Es ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : s * L * Es ≤ 1 := by
    have h3 := Real.add_one_le_exp (2 * s * (L - 2))
    have h4 : Real.exp (2 * s * (L - 2)) * Es = 1 := by
      rw [hEs_def, ← Real.exp_add]; simp
    have h6 : s * L ≤ Real.exp (2 * s * (L - 2)) := by nlinarith
    calc s * L * Es ≤ Real.exp (2 * s * (L - 2)) * Es := mul_le_mul_of_nonneg_right h6 hEs0
      _ = 1 := h4
  have hqL : 0 ≤ 1 + q₀ * L := by nlinarith
  rw [e, hqs]
  calc (1 + (q₀ + s) * L) * (E₀ * Es) = E₀ * ((1 + q₀ * L) * Es + s * L * Es) := by ring
    _ ≤ E₀ * ((1 + q₀ * L) * 1 + 1) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ h2) hE0
        exact mul_le_mul_of_nonneg_left h1 hqL
    _ = (2 + q₀ * L) * E₀ := by ring

/-- `L e^{-qL/2} ≤ L₂ e^{-q₁L₁/2}` for `0 ≤ q₁ ≤ q` and `0 ≤ L₁ ≤ L ≤ L₂`. -/
theorem mul_exp_neg_le {q q₁ L L₁ L₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q) (hL₁ : 0 ≤ L₁)
    (hL₁L : L₁ ≤ L) (hLL₂ : L ≤ L₂) :
    L * Real.exp (-(q * L / 2)) ≤ L₂ * Real.exp (-(q₁ * L₁ / 2)) := by
  have h : q₁ * L₁ ≤ q * L := mul_le_mul hq hL₁L hL₁ (hq₁.trans hq)
  have hL : 0 ≤ L := hL₁.trans hL₁L
  have hL₂ : 0 ≤ L₂ := hL.trans hLL₂
  gcongr

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-! ### Means over the aperture disks and the exterior densities -/

omit [Fintype ι] in
theorem measurableSet_Vd' (j : ι) : MeasurableSet (cfg.Vd j) := measurableSet_ball

omit [Fintype ι] in
/-- `[v]_j² = |V_j|⁻¹ ∫_{V_j} v²` with `|V_j| = π(L_j/t_j)²`. -/
theorem apMeanSq_eq {j : ι} (ht : 0 < cfg.t j) (hL : 0 < cfg.aper j) (v : Plane → ℝ) :
    cfg.apMeanSq j v = (∫ y in cfg.Vd j, v y ^ 2) / (Real.pi * (cfg.aper j / cfg.t j) ^ 2) := by
  rw [apMeanSq, setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact LTFixedRank.volume_real_ball_plane' _ (div_pos hL ht)

omit [Fintype ι] in
theorem apMeanSq_nonneg (j : ι) (v : Plane → ℝ) : 0 ≤ cfg.apMeanSq j v := by
  rw [apMeanSq, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun z => sq_nonneg _)

omit [Fintype ι] in
/-- `∫Z_j v² = (C_Z(K/L_j)² m'_j + 1_{L_j<T} πL_j² e^{-2(1+d/4)L_j}) [v]_j²`. -/
theorem integral_Zj_mul_sq (CZ : ℝ) {j : ι} (ht : 0 < cfg.t j) (hL : 0 < cfg.aper j)
    (v : Plane → ℝ) :
    ∫ y, cfg.Zj g CZ j y * v y ^ 2 =
      (CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j +
        if cfg.aper j < Scales.T₀ g then
          Real.pi * cfg.aper j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))
        else 0) * cfg.apMeanSq j v := by
  set Z₀ := CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j /
      (Real.pi * (cfg.aper j / cfg.t j) ^ 2) +
    (if cfg.aper j < Scales.T₀ g then
      cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) else 0) with hZ₀
  have e1 : (fun y => cfg.Zj g CZ j y * v y ^ 2) =
      (cfg.Vd j).indicator (fun y => Z₀ * v y ^ 2) := by
    funext y
    by_cases hy : y ∈ cfg.Vd j
    · rw [Set.indicator_of_mem hy]; simp only [Zj, Set.indicator_of_mem hy, hZ₀]
    · rw [Set.indicator_of_notMem hy]; simp only [Zj, Set.indicator_of_notMem hy, zero_mul]
  rw [e1, integral_indicator (cfg.measurableSet_Vd' j), integral_const_mul,
    cfg.apMeanSq_eq ht hL, hZ₀]
  have hπ : 0 < Real.pi := Real.pi_pos
  have ht' := ht.ne'
  have hL' := hL.ne'
  split_ifs
  · field_simp
  · simp only [add_zero]; ring

omit [Fintype ι] in
/-- `∫Z_j v² ≥ C_Z(K/L_j)² m'_j [v]_j²`. -/
theorem le_integral_Zj_mul_sq (CZ : ℝ) {j : ι} (ht : 0 < cfg.t j)
    (hL : 0 < cfg.aper j) (v : Plane → ℝ) :
    CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j v ≤
      ∫ y, cfg.Zj g CZ j y * v y ^ 2 := by
  rw [cfg.integral_Zj_mul_sq CZ ht hL]
  have h0 : (0 : ℝ) ≤ if cfg.aper j < Scales.T₀ g then
      Real.pi * cfg.aper j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))
      else 0 := by
    split_ifs <;> positivity
  have := cfg.apMeanSq_nonneg j v
  nlinarith

omit [Fintype ι] in
/-- `∫Z_j v² ≥ πL_j² e^{-2(1+d/4)L_j} [v]_j²` if `L_j < T`. -/
theorem le_integral_Zj_mul_sq' {CZ : ℝ} (hCZ : 0 ≤ CZ) {j : ι} (ht : 0 < cfg.t j)
    (hL : 0 < cfg.aper j) (hLT : cfg.aper j < Scales.T₀ g) (v : Plane → ℝ) :
    Real.pi * cfg.aper j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) *
        cfg.apMeanSq j v ≤ ∫ y, cfg.Zj g CZ j y * v y ^ 2 := by
  rw [cfg.integral_Zj_mul_sq CZ ht hL, ite_eq_left hLT]
  have h0 : 0 ≤ CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j :=
    mul_nonneg (by positivity) (cfg.mp_nonneg j)
  have := cfg.apMeanSq_nonneg j v
  nlinarith

/-! ### (osc) and (hom) at a point -/

omit [Fintype ι] in
/-- **Per-site bound.** If `w² ≤ a` on `V_j` and `(u - w)(y)² ≤ Φ[u - w]_j²` at `y ∈ V_j`, then
`u(y)² ≤ 2a(1 + 2Φ) + 4Φ[u]_j²` (with `w = u_j`: (osc) and (hom)). -/
theorem sq_le_of_osc_hom {j : ι} (ht : 0 < cfg.t j) (hL : 0 < cfg.aper j) {u w : Plane → ℝ}
    (hu : Continuous u) (hw : Continuous w) {a Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hw2 : ∀ y ∈ cfg.Vd j, w y ^ 2 ≤ a) {y : Plane} (hy : y ∈ cfg.Vd j)
    (hhom : (u y - w y) ^ 2 ≤ Φ * cfg.apMeanSq j (fun z => u z - w z)) :
    u y ^ 2 ≤ 2 * a * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u := by
  have hint : ∀ v : Plane → ℝ, Continuous v → IntegrableOn (fun z => v z ^ 2) (cfg.Vd j) :=
    fun v hv => ((hv.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hvol : 0 < Real.pi * (cfg.aper j / cfg.t j) ^ 2 := by positivity
  have hvolr : volume.real (cfg.Vd j) = Real.pi * (cfg.aper j / cfg.t j) ^ 2 :=
    LTFixedRank.volume_real_ball_plane' _ (div_pos hL ht)
  have hmean : cfg.apMeanSq j (fun z => u z - w z) ≤ 2 * cfg.apMeanSq j u + 2 * a := by
    rw [cfg.apMeanSq_eq ht hL, cfg.apMeanSq_eq ht hL]
    set V := Real.pi * (cfg.aper j / cfg.t j) ^ 2 with hV
    set I := ∫ z in cfg.Vd j, u z ^ 2 with hI
    have hfin : volume (cfg.Vd j) ≠ ⊤ := by rw [Vd]; exact measure_ball_lt_top.ne
    have h1 : ∫ z in cfg.Vd j, (u z - w z) ^ 2 ≤ 2 * I + V * (2 * a) := by
      calc ∫ z in cfg.Vd j, (u z - w z) ^ 2 ≤ ∫ z in cfg.Vd j, (2 * u z ^ 2 + 2 * a) := by
            refine setIntegral_mono_on (hint _ (hu.sub hw))
              (((hint u hu).const_mul 2).add (integrableOn_const hfin))
              (cfg.measurableSet_Vd' j) fun z hz => ?_
            have := hw2 z hz
            nlinarith [sq_nonneg (u z + w z)]
        _ = 2 * I + V * (2 * a) := by
            rw [integral_add ((hint u hu).const_mul 2) (integrableOn_const hfin),
              integral_const_mul, setIntegral_const, hvolr, smul_eq_mul]
    rw [div_le_iff₀ hvol]
    calc ∫ z in cfg.Vd j, (u z - w z) ^ 2 ≤ 2 * I + V * (2 * a) := h1
      _ = (2 * (I / V) + 2 * a) * V := by field_simp
  have hwy := hw2 y hy
  have hsq : u y ^ 2 ≤ 2 * w y ^ 2 + 2 * (u y - w y) ^ 2 := by
    nlinarith [sq_nonneg (u y - 2 * w y)]
  have h3 : Φ * cfg.apMeanSq j (fun z => u z - w z) ≤ Φ * (2 * cfg.apMeanSq j u + 2 * a) :=
    mul_le_mul_of_nonneg_left hmean hΦ
  nlinarith

/-- `∫X h ≤ M ∫X` if `X ≥ 0` is integrable, `h` is measurable and bounded, and `h ≤ M` on the
support of `X`. -/
theorem integral_mul_le_of_support {X h : Plane → ℝ} (hX : Integrable X) (hX0 : ∀ y, 0 ≤ X y)
    (hh : Measurable h) {B : ℝ} (hB : ∀ y, |h y| ≤ B) {M : ℝ}
    (hM : ∀ y, X y ≠ 0 → h y ≤ M) : ∫ y, X y * h y ≤ M * ∫ y, X y := by
  rw [← integral_const_mul]
  refine integral_mono (hX.mul_bdd hh.aestronglyMeasurable (c := B)
    (Filter.Eventually.of_forall fun y => ?_)) (hX.const_mul M) fun y => ?_
  · simpa [Real.norm_eq_abs] using hB y
  · by_cases hy : X y = 0
    · simp [hy]
    · have := hM y hy
      have := hX0 y
      simp only
      nlinarith

/-! ### The weights `F_j` -/

/-- `Σ_j F_j = ∫ W_R f_R² ≤ δ^{-1/8} ∫θ f_R²`, since `θ ≥ δ^{1/8} W_R`. -/
theorem sum_resWeight_le (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) {f : Plane → ℝ} (hf : MemLp f 2) :
    ∑ j, cfg.resWeight g f j ≤ Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) * ∫ y, cfg.θ g c₀ y * f y ^ 2 := by
  have hf2 : Integrable fun y => f y ^ 2 := hf.integrable_sq
  have hRm := cfg.measurable_R g hb
  have hwm : ∀ j, Measurable fun y => wgt g (cfg.t j) (cfg.R g y) := fun j => by
    unfold wgt
    refine Measurable.ite (measurableSet_lt measurable_const hRm) ?_ measurable_const
    exact Real.measurable_exp.comp (measurable_const.mul
      ((hRm.div_const _).log.abs))
  have hint : ∀ j, Integrable fun y =>
      (cfg.Vd j).indicator (fun y => wgt g (cfg.t j) (cfg.R g y)) y * f y ^ 2 := fun j => by
    refine hf2.bdd_mul ((hwm j).indicator (cfg.measurableSet_Vd' j)).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact (neg_nonpos.2 zero_le_one).trans (Set.indicator_nonneg
        (fun y _ => wgt_nonneg g _ _) y)
    · by_cases hy : y ∈ cfg.Vd j
      · rw [Set.indicator_of_mem hy]; exact wgt_le_one hg.le _ _
      · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  have e1 : ∑ j, cfg.resWeight g f j = ∫ y, cfg.WR g y * f y ^ 2 := by
    have : ∀ j, cfg.resWeight g f j = ∫ y,
        (cfg.Vd j).indicator (fun y => wgt g (cfg.t j) (cfg.R g y)) y * f y ^ 2 := fun j => by
      rw [resWeight, ← integral_indicator (cfg.measurableSet_Vd' j)]
      congr 1
      funext y
      by_cases hy : y ∈ cfg.Vd j
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [this]
    rw [← integral_finsetSum _ fun j _ => hint j]
    congr 1
    funext y
    rw [WR, Finset.sum_mul]
  rw [e1]
  have hδ := Scales.δ_pos c₀ g
  have hθ : ∀ y, cfg.WR g y ≤ Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) * cfg.θ g c₀ y := fun y => by
    have h1 : Scales.δ c₀ g ^ (1 / 8 : ℝ) * cfg.WR g y ≤ cfg.θ g c₀ y := by
      unfold θ
      have h2 : (0 : ℝ) ≤ if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0 := by
        split_ifs <;> norm_num
      have h3 := (Real.rpow_pos_of_pos hδ (1 / 8 : ℝ)).le
      have h4 : 0 ≤ Scales.τ g := (Real.exp_pos _).le
      nlinarith
    have e : Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) * Scales.δ c₀ g ^ (1 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hδ]; simp
    calc cfg.WR g y = Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) *
          (Scales.δ c₀ g ^ (1 / 8 : ℝ) * cfg.WR g y) := by rw [← mul_assoc, e, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ.le _)
  have hθint : Integrable fun y => cfg.θ g c₀ y * f y ^ 2 :=
    hf2.bdd_mul (cfg.measurable_θ hb c₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cfg.θ_nonneg c₀ y)]
        exact cfg.θ_le hg hg1 hb hh y)
  rw [← integral_const_mul]
  have hWint : Integrable fun y => cfg.WR g y * f y ^ 2 := by
    refine (integrable_finsetSum Finset.univ fun j _ => hint j).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [WR, Finset.sum_mul]
  refine integral_mono hWint (hθint.const_mul _) fun y => ?_
  have := hθ y
  have := sq_nonneg (f y)
  simp only
  nlinarith

/-! ### Inner masses -/

/-- `m'_j ≤ (e^{-cJ}/L₁)^{1/p} (4πK²)^{γ/p}`: Hölder on `2U_j ⊇ supp D_j` with
`𝒫(D_j) ≤ e^{-cJ} t_j^r` (ii). -/
theorem mp_le (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) (j : ι) :
    cfg.mp g j ≤ (Real.exp (-(c * Scales.J g)) / L1 g) ^ (1 / p g) *
      (4 * Real.pi * Scales.K g ^ 2) ^ (g / p g) := by
  have ht := hb.t_pos j
  have hp1 : 1 < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hp0 : 0 < p g := by linarith
  have hK := Scales.K_pos hg
  have hrad : 0 < 2 * Scales.K g / cfg.t j := by positivity
  set E := ball (cfg.x j) (2 * Scales.K g / cfg.t j) with hE
  have hDm := cfg.measurable_D g hb j
  have hD0 := cfg.D_nonneg g j
  have hDint := cfg.integrable_D_of_basic hb j
  have hDp : Integrable fun y => cfg.D g j y ^ p g :=
    integrable_rpow_p hg hD0 (cfg.isPot_D g hb j).memLp
  have hE0 := Real.exp_pos (-(c * Scales.J g))
  have hL1 := L1_pos hg hg1
  have hpr : ∫ y, cfg.D g j y ^ p g ≤
      Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g := by
    have h := hh.inner_price j
    rw [price_eq] at h
    rw [le_div_iff₀ hL1, mul_comm]
    exact h
  have hθ0 : 0 < 1 / p g := by positivity
  have hθ1 : 1 / p g < 1 := by rw [div_lt_one hp0]; exact hp1
  have hH := lintegral_rpow_le_mul (μ := volume.restrict E)
    (F := fun y => ENNReal.ofReal (cfg.D g j y ^ p g))
    (ENNReal.measurable_ofReal.comp (hDm.pow_const _)).aemeasurable hθ0 hθ1
  have hLHS : ∫⁻ y in E, ENNReal.ofReal (cfg.D g j y ^ p g) ^ (1 / p g) =
      ENNReal.ofReal (cfg.mp g j) := by
    have e1 : ∀ y, ENNReal.ofReal (cfg.D g j y ^ p g) ^ (1 / p g) =
        ENNReal.ofReal (cfg.D g j y) := fun y => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hD0 y) _) hθ0.le,
        ← Real.rpow_mul (hD0 y), mul_one_div_cancel hp0.ne', Real.rpow_one]
    simp_rw [e1]
    rw [mp, mass, ofReal_integral_eq_lintegral_ofReal hDint (Filter.Eventually.of_forall hD0),
      ← lintegral_indicator measurableSet_ball]
    congr 1
    funext y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have : cfg.D g j y = 0 := by
        by_contra hne
        exact hy (hh.inner_support j y hne)
      simp [this]
  have hR1 : ∫⁻ y in E, ENNReal.ofReal (cfg.D g j y ^ p g) ≤
      ENNReal.ofReal (Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hDp
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (hD0 y) _)]
    exact ENNReal.ofReal_le_ofReal hpr
  have hR2 : (volume.restrict E) Set.univ =
      ENNReal.ofReal (Real.pi * (2 * Scales.K g / cfg.t j) ^ 2) := by
    rw [Measure.restrict_apply_univ, ← LTFixedRank.volume_real_ball_plane' _ hrad,
      ofReal_measureReal measure_ball_lt_top.ne]
  have key : (Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g) ^ (1 / p g) *
      (Real.pi * (2 * Scales.K g / cfg.t j) ^ 2) ^ (1 - 1 / p g) =
      (Real.exp (-(c * Scales.J g)) / L1 g) ^ (1 / p g) *
        (4 * Real.pi * Scales.K g ^ 2) ^ (g / p g) := by
    have e1 : 1 - 1 / p g = g / p g := by
      simp only [LTFixedRank.Exps.p]; field_simp; ring
    have e2 : Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g =
        Real.exp (-(c * Scales.J g)) / L1 g * cfg.t j ^ (2 * g) := by ring
    have e3 : Real.pi * (2 * Scales.K g / cfg.t j) ^ 2 =
        4 * Real.pi * Scales.K g ^ 2 / cfg.t j ^ (2 : ℝ) := by
      rw [Real.rpow_two]; field_simp; ring
    rw [e1, e2, e3, Real.mul_rpow (div_nonneg hE0.le hL1.le) (Real.rpow_nonneg ht.le _),
      Real.div_rpow (by positivity) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le]
    have e4 : 2 * g * (1 / p g) = 2 * (g / p g) := by ring
    rw [e4]
    have h5 : 0 < cfg.t j ^ (2 * (g / p g)) := Real.rpow_pos_of_pos ht _
    field_simp
  rw [hLHS, hR2] at hH
  have hX0 : 0 ≤ Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g :=
    div_nonneg (mul_nonneg hE0.le (Real.rpow_nonneg ht.le _)) hL1.le
  have hH2 := hH.trans (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hR1 hθ0.le) bot_le)
  rw [ENNReal.ofReal_rpow_of_nonneg hX0 hθ0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : (0 : ℝ) ≤ 1 - 1 / p g),
    ← ENNReal.ofReal_mul (by positivity)] at hH2
  rw [← key]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hH2

/-- `m'_j ≤ 1` if `L₁ ≥ 1` and `(4πK²)^γ e^{-cJ} ≤ 1`. -/
theorem mp_le_one (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) (hL1 : 1 ≤ L1 g)
    (hKJ : (4 * Real.pi * Scales.K g ^ 2) ^ g * Real.exp (-(c * Scales.J g)) ≤ 1) (j : ι) :
    cfg.mp g j ≤ 1 := by
  refine (cfg.mp_le hg hg1 hb hh j).trans ?_
  have hp : 0 < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hA : 0 ≤ 4 * Real.pi * Scales.K g ^ 2 := by positivity
  have hE := Real.exp_pos (-(c * Scales.J g))
  have h1 : (Real.exp (-(c * Scales.J g)) / L1 g) ^ (1 / p g) ≤
      Real.exp (-(c * Scales.J g)) ^ (1 / p g) :=
    Real.rpow_le_rpow (div_nonneg hE.le (zero_le_one.trans hL1)) (div_le_self hE.le hL1)
      (by positivity)
  have h2 : (4 * Real.pi * Scales.K g ^ 2) ^ (g / p g) =
      ((4 * Real.pi * Scales.K g ^ 2) ^ g) ^ (1 / p g) := by
    rw [← Real.rpow_mul hA]; ring_nf
  calc (Real.exp (-(c * Scales.J g)) / L1 g) ^ (1 / p g) *
        (4 * Real.pi * Scales.K g ^ 2) ^ (g / p g)
      ≤ Real.exp (-(c * Scales.J g)) ^ (1 / p g) *
          ((4 * Real.pi * Scales.K g ^ 2) ^ g) ^ (1 / p g) := by
        rw [h2]; gcongr
    _ = ((4 * Real.pi * Scales.K g ^ 2) ^ g * Real.exp (-(c * Scales.J g))) ^ (1 / p g) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hA _) hE.le, mul_comm]
    _ ≤ 1 := Real.rpow_le_one (by positivity) hKJ (by positivity)

/-! ### Poles and nominal momenta -/

/-- `t_j ≤ e^{e^{-cJ}} p_j`, from `|log(p_j/t_j)| ≤ e^{-cJ}` (i). -/
theorem t_le_exp_mul_pl (hg : 0 < g) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) (j : ι) :
    cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g))) * cfg.pl g j := by
  have ht := hb.t_pos j
  have hp := cfg.pl_pos hg hb hh j
  have h1 := (abs_le.1 (hh.pole_close j)).1
  have h2 : Real.exp (-Real.exp (-(c * Scales.J g))) ≤ cfg.pl g j / cfg.t j := by
    rw [← Real.exp_log (div_pos hp ht)]
    exact Real.exp_le_exp.2 h1
  rw [le_div_iff₀ ht] at h2
  have h3 : Real.exp (Real.exp (-(c * Scales.J g))) *
      Real.exp (-Real.exp (-(c * Scales.J g))) = 1 := by
    rw [← Real.exp_add]; simp
  calc cfg.t j = Real.exp (Real.exp (-(c * Scales.J g))) *
        (Real.exp (-Real.exp (-(c * Scales.J g))) * cfg.t j) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ Real.exp (Real.exp (-(c * Scales.J g))) * cfg.pl g j :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-! ### Dyadic packing of the means -/

omit [Fintype ι] in
/-- **Dyadic packing of `[v]_j²`**: for `t_j ≤ λ₀` on `S`,
`Σ_{j∈S} [v]_j² ≤ (4/3)(1 + 4T/K)² (π(cJ)²)⁻¹ λ₀² ∫v²`, since `V_j ⊆ B(x_j, T/t_j)` and
`|V_j|⁻¹ = t_j²/(πL_j²) ≤ t_j²/(π(cJ)²)` (iii). -/
theorem sum_apMeanSq_le (hg : 0 < g) (hb : cfg.Basic g) {c β ν c₀ : ℝ} (hc : 0 < c)
    (hh : cfg.Hyp g c β ν c₀) (S : Finset ι) {lam₀ : ℝ} (htl : ∀ j ∈ S, cfg.t j ≤ lam₀)
    {v : Plane → ℝ} (hv : Integrable fun y => v y ^ 2) :
    ∑ j ∈ S, cfg.apMeanSq j v ≤
      4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
        (1 / (Real.pi * (c * Scales.J g) ^ 2)) * lam₀ ^ 2 * ∫ y, v y ^ 2 := by
  have hJ : 0 < c * Scales.J g := mul_pos hc (by unfold Scales.J; positivity)
  have hL : ∀ j, 0 < cfg.aper j := fun j => hJ.trans_le (hh.aper_ge j)
  have hT0 : 0 < Scales.T₀ g := by unfold Scales.T₀; positivity
  have hK : 0 < Scales.K g := Scales.K_pos hg
  have hε : 0 ≤ 1 / (Real.pi * (c * Scales.J g) ^ 2) := by positivity
  have hstep : ∀ j ∈ S, cfg.apMeanSq j v ≤
      1 / (Real.pi * (c * Scales.J g) ^ 2) * cfg.t j ^ 2 *
        ∫ y in ball (cfg.x j) (Scales.T₀ g / cfg.t j), v y ^ 2 := by
    intro j _
    have ht := hb.t_pos j
    rw [cfg.apMeanSq_eq ht (hL j)]
    have h1 : ∫ y in cfg.Vd j, v y ^ 2 ≤
        ∫ y in ball (cfg.x j) (Scales.T₀ g / cfg.t j), v y ^ 2 :=
      setIntegral_mono_set hv.integrableOn (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (Filter.Eventually.of_forall
          (ball_subset_ball (div_le_div_of_nonneg_right (hh.aper_le j) ht.le)))
    have h2 : 0 ≤ ∫ y in cfg.Vd j, v y ^ 2 :=
      setIntegral_nonneg (cfg.measurableSet_Vd' j) fun y _ => sq_nonneg _
    have hLj := hL j
    have e : (∫ y in cfg.Vd j, v y ^ 2) / (Real.pi * (cfg.aper j / cfg.t j) ^ 2) =
        cfg.t j ^ 2 / (Real.pi * cfg.aper j ^ 2) * ∫ y in cfg.Vd j, v y ^ 2 := by
      field_simp
    rw [e]
    have h3 : cfg.t j ^ 2 / (Real.pi * cfg.aper j ^ 2) ≤
        1 / (Real.pi * (c * Scales.J g) ^ 2) * cfg.t j ^ 2 := by
      rw [div_eq_mul_inv, one_div, mul_comm]
      gcongr
      exact hh.aper_ge j
    calc cfg.t j ^ 2 / (Real.pi * cfg.aper j ^ 2) * ∫ y in cfg.Vd j, v y ^ 2
        ≤ 1 / (Real.pi * (c * Scales.J g) ^ 2) * cfg.t j ^ 2 * ∫ y in cfg.Vd j, v y ^ 2 :=
          mul_le_mul_of_nonneg_right h3 h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∑ j ∈ S, cfg.apMeanSq j v
      ≤ ∑ j ∈ S, 1 / (Real.pi * (c * Scales.J g) ^ 2) * cfg.t j ^ 2 *
          ∫ y in ball (cfg.x j) (Scales.T₀ g / cfg.t j), v y ^ 2 := Finset.sum_le_sum hstep
    _ ≤ _ := sum_mul_setIntegral_ball_le S cfg.x cfg.t
          (fun j => 1 / (Real.pi * (c * Scales.J g) ^ 2) * cfg.t j ^ 2) hT0.le hK hε
          (fun j _ => hb.t_pos j) htl (fun j _ => by positivity) (fun j _ => le_rfl)
          (fun i _ j _ hij hle => hh.sep_center i j hij hle) (fun y => sq_nonneg _) hv

end Config

end LTSmallExp.Comparison
