import LTSmallExp.Comparison.TraceExp.ElimOnesideNear

/-!
# Section 10, (oneside): band multiplicity and the bad squares

* `card_bands_le`: a site is active in at most five bands (`|log p_i - d n| ≤ 2d`).
* `tsum_active_le`: hence `Σ_n Σ_{i active in n} f_{n,i} ≤ 5 Σ_i F_i` when `f_{n,i} ≤ F_i`.
* `band_rpow_le`: `κ^r ≤ 2 t_i^r` for an active site.
* `sum_active_sq_le`: packing over the active centers of a band: for a square `Q`,
  `Σ_i 1_{D_{iQ} ≥ D₀} L(ρ_i D_{iQ})² ≤ e^{1/2} packE e^{-3D₀/4}` with `ρ_i ≥ λ a_i ≥ 1/2`.
* `far_total_le`: the bad squares of a family `φ_n ≤ κ_n^{-2} Y(·/κ_n)` at distance `≥ D₀`,
  summed over the bands with weight `κ^r` (paper, lines 1688–1693).
* `near_total_le`: the near bad squares of the residual, summed over the bands
  (paper, lines 1694–1700): `≤ 10 Csib e^{(1-λ)T} (T/J²) e^{20} 𝔅`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

namespace Oneside

theorem unitSquare_nonempty (Q : Fin 2 → ℤ) : (unitSquare Q).Nonempty :=
  nonempty_of_measure_ne_zero (μ := volume) (by rw [volume_unitSquare]; exact one_ne_zero)

theorem exp_r_eq (g : ℝ) (n : ℤ) :
    Real.exp (r g * (Scales.d₀' g * n)) = bandMom g n ^ r g := by
  show Real.exp (r g * (Scales.d₀' g * n)) = Real.exp (Scales.d₀' g * n) ^ r g
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

open Classical in
/-- A site is active in at most five bands. -/
theorem card_bands_le {ι : Type*} (cfg : Config ι) {g : ℝ} (hd : 0 < Scales.d₀' g) {i : ι}
    (hp : 0 < cfg.pl g i) :
    ∑' n : ℤ, (if cfg.IsActive g (bandMom g n) i then (1 : ℝ≥0∞) else 0) ≤ 5 := by
  classical
  set x := Real.log (cfg.pl g i) / Scales.d₀' g with hx
  set S : Finset ℤ := Finset.Icc (⌈x⌉ - 2) (⌈x⌉ + 2) with hS
  have hsupp : ∀ n ∉ S, (if cfg.IsActive g (bandMom g n) i then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    by_contra hne
    have hact : cfg.IsActive g (bandMom g n) i := by
      by_contra h'
      simp only [h', ite_false, not_true_eq_false] at hne
    apply hn
    have h1 : |Real.log (cfg.pl g i / Real.exp (Scales.d₀' g * n))| ≤ 2 * Scales.d₀' g := hact
    rw [Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp, abs_le] at h1
    have h2 : x ≤ n + 2 := by
      rw [hx, div_le_iff₀ hd]
      linear_combination h1.2
    have h3 : (n : ℝ) - 2 ≤ x := by
      rw [hx, le_div_iff₀ hd]
      linear_combination h1.1
    rw [hS, Finset.mem_Icc]
    constructor
    · have : ⌈x⌉ ≤ n + 2 := Int.ceil_le.2 (by push_cast; linarith)
      omega
    · have h4 : ((n - 2 : ℤ) : ℝ) ≤ ⌈x⌉ := by push_cast; linarith [Int.le_ceil x]
      have : n - 2 ≤ ⌈x⌉ := by exact_mod_cast h4
      omega
  rw [tsum_eq_sum hsupp]
  calc ∑ n ∈ S, (if cfg.IsActive g (bandMom g n) i then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _n ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => by split_ifs <;> simp
    _ = S.card := by simp
    _ = 5 := by
        rw [hS, Int.card_Icc]
        have : ⌈x⌉ + 2 + 1 - (⌈x⌉ - 2) = 5 := by ring
        rw [this]
        rfl

/-- **Band multiplicity.** If `f_{n,i} ≤ F_i` whenever `i` is active in the band `n`, then
`Σ_n Σ_{i active in n} f_{n,i} ≤ 5 Σ_i F_i`. -/
theorem tsum_active_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}
    (hd : 0 < Scales.d₀' g) (hp : ∀ i, 0 < cfg.pl g i) (f : ℤ → ι → ℝ≥0∞) (F : ι → ℝ≥0∞)
    (hf : ∀ n i, cfg.IsActive g (bandMom g n) i → f n i ≤ F i) :
    ∑' n : ℤ, ∑ i : ↥(cfg.active g (bandMom g n)), f n i.1 ≤ 5 * ∑ i, F i := by
  classical
  have e : ∀ n : ℤ, ∑ i : ↥(cfg.active g (bandMom g n)), f n i.1 =
      ∑ i, (if cfg.IsActive g (bandMom g n) i then f n i else 0) := fun n => by
    rw [Finset.sum_coe_sort (cfg.active g (bandMom g n)) (f n), Config.active,
      Finset.sum_filter]
  simp_rw [e]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑' n : ℤ, (if cfg.IsActive g (bandMom g n) i then f n i else 0)
      ≤ ∑' n : ℤ, (if cfg.IsActive g (bandMom g n) i then (1 : ℝ≥0∞) else 0) * F i :=
        tsum_le_tsum fun n => by
          split_ifs with h
          · rw [one_mul]; exact hf n i h
          · exact zero_le
    _ = (∑' n : ℤ, (if cfg.IsActive g (bandMom g n) i then (1 : ℝ≥0∞) else 0)) * F i :=
        ENNReal.tsum_mul_right
    _ ≤ 5 * F i := mul_le_mul_left (card_bands_le cfg hd (hp i)) _

/-- `κ^r ≤ 2 t_i^r` for a site active in the band `κ`. -/
theorem band_rpow_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hs : Small c β c₀ cL g) {n : ℤ} {i : ι}
    (hi : cfg.IsActive g (bandMom g n) i) : bandMom g n ^ r g ≤ 2 * cfg.t i ^ r g := by
  obtain ⟨hpk, hkp, hpt, htp, htp'⟩ :=
    site_bounds cfg hb h hs (show 0 < bandMom g n from Real.exp_pos _) hi
  have ht := hb.t_pos i
  have hκ : bandMom g n ≤ 2 * cfg.t i := by linarith
  have hr : r g ≤ 1 := by show 2 * g ≤ 1; linarith [hs.g_le]
  have hr0 : 0 ≤ r g := by show 0 ≤ 2 * g; linarith [hs.g_pos]
  calc bandMom g n ^ r g ≤ (2 * cfg.t i) ^ r g := Real.rpow_le_rpow (Real.exp_pos _).le hκ hr0
    _ = 2 ^ r g * cfg.t i ^ r g := Real.mul_rpow (by norm_num) ht.le
    _ ≤ 2 * cfg.t i ^ r g := by
        gcongr
        calc (2 : ℝ) ^ r g ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
          _ = 2 := Real.rpow_one 2

/-- **Packing over the active centers of a band** (in band units): for a square `Q` and `D₀ ≥ 0`,
`Σ_i 1_{D_{iQ} ≥ D₀} L(λ a_i D_{iQ})² ≤ e^{1/2} packE e^{-3D₀/4}`. -/
theorem sum_active_sq_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hs : Small c β c₀ cL g) (n : ℤ)
    (Q : Fin 2 → ℤ) {lam D₀ : ℝ} (hl0 : 19 / 20 ≤ lam) :
    ∑ i : ↥(cfg.active g (bandMom g n)),
      (if D₀ ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
    ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) * packE) := by
  obtain ⟨q, hq⟩ := unitSquare_nonempty Q
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set κ := bandMom g n with hκdef
  have hterm : ∀ i : ↥(cfg.active g κ),
      (if D₀ ≤ infDist (κ • cfg.x i.1) (unitSquare Q) then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / κ) *
          infDist (κ • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) *
        Real.exp (-(κ * dist (κ⁻¹ • q) (cfg.x i.1) / 4))) := by
    intro i
    split_ifs with hD
    · refine ENNReal.ofReal_le_ofReal ?_
      have hi := (cfg.mem_active).1 i.2
      obtain ⟨-, hkp, -, -, -⟩ := site_bounds cfg hb h hs hκ hi
      have hp := cfg.pl_pos hs.g_pos hb h i.1
      have hD0 : 0 ≤ infDist (κ • cfg.x i.1) (unitSquare Q) := infDist_nonneg
      have ha : 10 / 11 ≤ cfg.pl g i.1 / κ := by rw [le_div_iff₀ hκ]; linarith
      have hla : 1 / 2 ≤ lam * (cfg.pl g i.1 / κ) := by nlinarith
      have hv : 0 ≤ lam * (cfg.pl g i.1 / κ) * infDist (κ • cfg.x i.1) (unitSquare Q) :=
        mul_nonneg (by linarith) hD0
      refine (Lfun_sq_le_exp hv).trans ?_
      have hdq : κ * dist (κ⁻¹ • q) (cfg.x i.1) = dist q (κ • cfg.x i.1) :=
        dist_inv_smul hκ q (cfg.x i.1)
      have hDq := infDist_unitSquare_ge hq (κ • cfg.x i.1)
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hdq, dist_comm]
      nlinarith [mul_nonneg (sub_nonneg.2 hla) hD0]
    · exact zero_le
  have hsum : ∑ i : ↥(cfg.active g κ), Real.exp (-(κ * dist (κ⁻¹ • q) (cfg.x i.1) / 4)) ≤
      packE := by
    rw [Finset.sum_coe_sort (cfg.active g κ)
      (fun i => Real.exp (-(κ * dist (κ⁻¹ • q) (cfg.x i) / 4)))]
    exact cfg.sum_active_exp_le hs.g_pos hs.g_lt_one hc hb h hκ _
  calc _ ≤ ∑ i : ↥(cfg.active g κ), ENNReal.ofReal (Real.exp (1 / 2) *
        Real.exp (-(3 / 4 * D₀)) * Real.exp (-(κ * dist (κ⁻¹ • q) (cfg.x i.1) / 4))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) *
        ∑ i : ↥(cfg.active g κ), Real.exp (-(κ * dist (κ⁻¹ • q) (cfg.x i.1) / 4))) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- The constant of the band count of bad squares, at the threshold `g^{20}`. -/
def Ccnt (g : ℝ) : ℝ :=
  2 ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ / (1 - Real.exp (-(g * Scales.d₀' g)))

/-- **The far bad squares**, summed over the bands (paper, lines 1688–1693): for `0 ≤ φ_n ≤`
`κ_n^{-2} Y(·/κ_n)`, the squares bad for `φ_n` at distance `≥ D₀` from the active centers cost
`e^{1/2} packE e^{-3D₀/4} Ccnt ∫ Y^p`. -/
theorem far_total_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hs : Small c β c₀ cL g)
    {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (φ : ℤ → Plane → ℝ)
    (hφ0 : ∀ n y, 0 ≤ φ n y) (hφY : ∀ n y, φ n y ≤ Config.bandScale (bandMom g n) Y y)
    {lam D₀ : ℝ} (hl0 : 19 / 20 ≤ lam) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) * ∑ i : ↥(cfg.active g (bandMom g n)),
      ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q ∧
          D₀ ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
    ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) * packE) *
      (ENNReal.ofReal (Ccnt g) * ∫⁻ y, ENNReal.ofReal (Y y ^ p g)) := by
  classical
  have hband : ∀ n : ℤ, ∑ i : ↥(cfg.active g (bandMom g n)),
      ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q ∧
          D₀ ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) * packE) *
        ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q then (1 : ℝ≥0∞) else 0) := by
    intro n
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun Q => ?_
    by_cases hQ : g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q
    · simp only [hQ, true_and, ite_true, mul_one]
      exact sum_active_sq_le cfg hb h hc hs n Q hl0
    · simp only [hQ, false_and, ite_false, Finset.sum_const_zero, mul_zero, le_refl]
  calc _ ≤ ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
        (ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) * packE) *
          ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q then (1 : ℝ≥0∞) else 0)) :=
        tsum_le_tsum fun n => mul_le_mul_right (hband n) _
    _ = ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * D₀)) * packE) *
        ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
          ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (φ n) Q then (1 : ℝ≥0∞) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext n; ring
    _ ≤ _ := mul_le_mul_right (tsum_band_bad_le_of_le hYm hY0 hs.g_pos (by
        have := hs.g_pos; positivity) φ hφ0 hφY) _

/-- **The near bad squares of the residual**, summed over the bands (paper, lines 1694–1700). -/
theorem near_total_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hs : Small c β c₀ cL g) {B : ℝ} (hB : cfg.BoundaryBound g B)
    {lam : ℝ} (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) * ∑ i : ↥(cfg.active g (bandMom g n)),
      ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2)
          (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q) < Scales.T₀ g / 3 then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
    ENNReal.ofReal (10 * Csib c * Real.exp ((1 - lam) * Scales.T₀ g) *
      (Scales.T₀ g / Scales.J g ^ 2) * (Real.exp 20 * B)) := by
  set E := Csib c * Real.exp ((1 - lam) * Scales.T₀ g) * (Scales.T₀ g / Scales.J g ^ 2) with hE
  have hE0 : 0 ≤ E := by
    have := Csib_pos hc
    have := Scales.J_pos hs.g_pos
    have := hs.T_ge
    rw [hE]; positivity
  set F : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (2 * cfg.t i ^ r g *
    (E * (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0))) with hF
  have h1 := tsum_active_le cfg (Scales.d₀'_pos hs.g_pos) (fun i => cfg.pl_pos hs.g_pos hb h i)
    (fun n i => ENNReal.ofReal (bandMom g n ^ r g) * ∑' Q : Fin 2 → ℤ, (if g ^ 20 <
      sqLpNorm (1 + g / 2) (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
      infDist (bandMom g n • cfg.x i) (unitSquare Q) < Scales.T₀ g / 3 then
      ENNReal.ofReal (Lfun (lam * (cfg.pl g i / bandMom g n) *
        infDist (bandMom g n • cfg.x i) (unitSquare Q)) ^ 2) else 0)) F (fun n i hi => by
      have ht := hb.t_pos i
      have hif : 0 ≤ (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0) := by
        split_ifs <;> positivity
      calc _ ≤ ENNReal.ofReal (2 * cfg.t i ^ r g) * ENNReal.ofReal (E *
            (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (band_rpow_le cfg hb h hs hi))
              (near_bad_le cfg hb h hc hcL hL1 hs n hi hl0 hl1)
        _ = F i := by rw [hF, ← ENNReal.ofReal_mul (by positivity)])
  have hsumF : 5 * ∑ i, F i = ENNReal.ofReal (10 * E * ∑ i,
      (if cfg.aper i < Scales.T₀ g then cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0)) := by
    rw [hF, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hb.t_pos i
      have : 0 ≤ (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0) := by
        split_ifs <;> positivity
      positivity), show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp,
      ← ENNReal.ofReal_mul (by norm_num), Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hBB : ∑ i, (if cfg.aper i < Scales.T₀ g then
      cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ Real.exp 20 * B := by
    have := hB
    unfold Config.BoundaryBound at this
    have h20 : Real.exp 20 * Real.exp (-20) = 1 := by rw [← Real.exp_add]; norm_num
    calc _ = Real.exp 20 * (Real.exp (-20) * ∑ i, (if cfg.aper i < Scales.T₀ g then
          cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0)) := by rw [← mul_assoc, h20, one_mul]
      _ ≤ Real.exp 20 * B := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  calc _ = ∑' n : ℤ, ∑ i : ↥(cfg.active g (bandMom g n)), ENNReal.ofReal (bandMom g n ^ r g) *
        ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2)
          (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q) < Scales.T₀ g / 3 then
        ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) := by
        congr 1; ext n; rw [Finset.mul_sum]
    _ ≤ 5 * ∑ i, F i := h1
    _ = _ := hsumF
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [show 10 * Csib c * Real.exp ((1 - lam) * Scales.T₀ g) *
          (Scales.T₀ g / Scales.J g ^ 2) * (Real.exp 20 * B) = 10 * E * (Real.exp 20 * B) by
          rw [hE]; ring]
        exact mul_le_mul_of_nonneg_left hBB (by positivity))

end Oneside

end LTSmallExp.Comparison
