import LTSmallExp.Comparison.Reduction.Inner
import LTSmallExp.Comparison.ExtPacking
import LTSmallExp.Comparison.Analytic.Sobolev

/-!
# The price of `D_m` on one unit square (paper, Section 9, lines 1441–1442)

The estimate behind `innerMid_price` (`Reduction/Nonfast.lean`), before the limit `γ → 0`.

* `Nonfast.sum_rpow_of_unique`: if at most one of the numbers `f_i` is nonzero, then
  `(Σ_i f_i)^q = Σ_i f_i^q`. This is how the disjoint supports of the `D_j` enter.
* `Nonfast.sum_rpow_le_of_sep`: if `0 < b_j ≤ B`, the points `z_j` lie within `ρ/b_j` of a fixed
  point, and `|z_i - z_j| ≥ K/b_j` whenever `b_i ≤ b_j`, then
  `Σ_j b_j^{2γ} ≤ 4 B^{2γ} (1 + 4ρ/K)² / γ`. The class `B 2^{-k-1} < b_j ≤ B 2^{-k}` has at most
  `(1 + 4ρ/K)²` members (`card_class_le`), and `Σ_k 2^{-γk} ≤ 4/γ`.
* `Config.integral_rescale_sum_D_rpow_le`: if every site of `F` has `t_j ≤ 300Kκ`, then on every
  lattice unit square `Q` the dilation `(Σ_{j∈F} D_j)_κ = κ^{-2} Σ_{j∈F} D_j(·/κ)` satisfies
  `∫_Q (Σ_{j∈F} D_j)_κ^p ≤ 4 · 2409² (300K)^r e^{-cJ} / (γ L₁)`. Only the sites whose support
  meets `Q` contribute. By (i.b) their centres `κ x_j` lie within `602K/(t_j/κ)` of a point of
  `Q`, by (i.a) they are separated, and by (ii.b) each has `∫ D_j^p ≤ e^{-cJ} t_j^r / L₁`.
* `Config.integral_innerMid_rpow_le`: the case `F = {j : p_j/κ_n ≤ 100K}`, `κ = κ_n` of `D_m`
  (line 1418), where `t_j ≤ e p_j ≤ 300Kκ_n`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale L1)
open LTFixedRank.Exps (p r)

namespace Nonfast

/-- Two points of a lattice unit square are at distance at most `2`. -/
theorem dist_le_two_of_mem_unitSquare {m : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare m)
    (hy' : y' ∈ unitSquare m) : dist y y' ≤ 2 := by
  have h : ∀ a, dist (y a) (y' a) ^ 2 ≤ 1 := fun a => by
    obtain ⟨h1, h2⟩ := hy a
    obtain ⟨h3, h4⟩ := hy' a
    rw [Real.dist_eq, sq_abs]
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  calc _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [h 0, h 1])
    _ = 2 := Real.sqrt_sq zero_le_two

/-- **Disjoint supports**: if at most one of the numbers `f_i`, `i ∈ s`, is nonzero, then
`(Σ_i f_i)^q = Σ_i f_i^q` for `q > 0`. -/
theorem sum_rpow_of_unique {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    have hz : ∀ j ∈ s, j ≠ i → f j = 0 := fun j hj hji => by
      by_contra hfj
      exact hji (huniq j hj i hi hfj hfi)
    rw [Finset.sum_eq_single_of_mem i hi hz, Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      rw [hz j hj hji, Real.zero_rpow hq.ne']]
  · have h0 : ∀ i ∈ s, f i = 0 := fun i hi => by
      by_contra hfi
      exact h ⟨i, hi, hfi⟩
    rw [Finset.sum_eq_zero h0, Real.zero_rpow hq.ne', Finset.sum_eq_zero fun i hi => by
      rw [h0 i hi, Real.zero_rpow hq.ne']]

/-- **Packing by dyadic classes**: if `0 < b_j ≤ B` for `j ∈ S`, the points `z_j` lie within
`ρ/b_j` of `y`, and `K/b_j ≤ |z_i - z_j|` whenever `i ≠ j` and `b_i ≤ b_j`, then
`Σ_{j∈S} b_j^{2γ} ≤ 4 B^{2γ} (1 + 4ρ/K)² / γ` for `0 < γ ≤ 1`. -/
theorem sum_rpow_le_of_sep {ι : Type*} (S : Finset ι) (z : ι → Plane) (b : ι → ℝ) (y : Plane)
    {ρ K B g : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hB : 0 < B) (hg : 0 < g) (hg1 : g ≤ 1)
    (hb : ∀ j ∈ S, 0 < b j) (hbB : ∀ j ∈ S, b j ≤ B) (hy : ∀ j ∈ S, dist y (z j) ≤ ρ / b j)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ b j → K / b j ≤ dist (z i) (z j)) :
    ∑ j ∈ S, b j ^ (2 * g) ≤ 4 * B ^ (2 * g) * (1 + 4 * ρ / K) ^ 2 / g := by
  classical
  set k : ι → ℕ := fun j => ⌊Real.logb 2 (B / b j)⌋₊ with hk_def
  have hk : ∀ j ∈ S, 2 ^ k j * b j ≤ B ∧ B < 2 ^ (k j + 1) * b j := fun j hj => by
    have h := level_spec one_lt_two ((one_le_div (hb j hj)).2 (hbB j hj))
    exact ⟨(le_div_iff₀ (hb j hj)).1 h.1, (div_lt_iff₀ (hb j hj)).1 h.2⟩
  set q := Real.exp (-(g * Real.log 2)) with hq_def
  have hq4 : g / 4 ≤ 1 - q := quarter_le_one_sub_exp hg hg1
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by linarith
  have hw : ∀ j ∈ S, (b j / B) ^ (2 * g) ≤ q ^ k j := fun j hj => by
    have h1 : b j / B ≤ (2 : ℝ)⁻¹ ^ k j := by
      rw [inv_pow, div_le_iff₀ hB, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact (hk j hj).1
    have h2 : 0 ≤ g * k j * Real.log 2 := by positivity
    calc (b j / B) ^ (2 * g) ≤ ((2 : ℝ)⁻¹ ^ k j) ^ (2 * g) :=
          Real.rpow_le_rpow (div_nonneg (hb j hj).le hB.le) h1 (by positivity)
      _ = Real.exp (-(2 * g * k j * Real.log 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.log_inv]
          congr 1
          ring
      _ ≤ Real.exp (-(g * k j * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
      _ = q ^ k j := by
          rw [hq_def, ← Real.exp_nat_mul]
          congr 1
          ring
  have hcount : ∀ n : ℕ, ((S.filter fun j => k j = n).card : ℝ) ≤ (1 + 4 * ρ / K) ^ 2 := by
    intro n
    have hlam : 0 < B / 2 ^ (n + 1) := by positivity
    have hsub : S.filter (fun j => k j = n) ⊆
        S.filter (fun j => B / 2 ^ (n + 1) ≤ b j ∧ b j ≤ 2 * (B / 2 ^ (n + 1))) := by
      intro j hj
      obtain ⟨hjS, hkj⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := hk j hjS
      rw [hkj] at h1 h2
      refine Finset.mem_filter.2 ⟨hjS, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity), mul_comm]
        exact h2.le
      · rw [show 2 * (B / 2 ^ (n + 1)) = B / 2 ^ n by ring, le_div_iff₀ (by positivity),
          mul_comm]
        exact h1
    calc ((S.filter fun j => k j = n).card : ℝ)
        ≤ ((S.filter fun j => B / 2 ^ (n + 1) ≤ b j ∧ b j ≤ 2 * (B / 2 ^ (n + 1))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (1 + 4 * ρ / K) ^ 2 := card_class_le S z b y hρ hK hlam hy hsep
  have hsum := sum_le_of_level_count S k (fun j => (b j / B) ^ (2 * g)) hq0 hq1 hw hcount
  have hBg : 0 < B ^ (2 * g) := Real.rpow_pos_of_pos hB _
  calc ∑ j ∈ S, b j ^ (2 * g) = B ^ (2 * g) * ∑ j ∈ S, (b j / B) ^ (2 * g) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Real.div_rpow (hb j hj).le hB.le, mul_comm (B ^ (2 * g)), div_mul_cancel₀ _ hBg.ne']
    _ ≤ B ^ (2 * g) * ((1 + 4 * ρ / K) ^ 2 / (1 - q)) := mul_le_mul_of_nonneg_left hsum hBg.le
    _ ≤ B ^ (2 * g) * ((1 + 4 * ρ / K) ^ 2 / (g / 4)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hq4)
          hBg.le
    _ = 4 * B ^ (2 * g) * (1 + 4 * ρ / K) ^ 2 / g := by
        rw [div_div_eq_mul_div]
        ring

end Nonfast

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- **One unit square** (paper, lines 1441–1442): if every site of `F` has `t_j ≤ 300Kκ`, then on
every lattice unit square `Q` the dilation `(Σ_{j∈F} D_j)_κ = κ^{-2} Σ_{j∈F} D_j(·/κ)` satisfies
`∫_Q (Σ_{j∈F} D_j)_κ^p ≤ 4 · 2409² (300K)^{2γ} e^{-cJ} / (γ L₁)`. -/
theorem integral_rescale_sum_D_rpow_le {c β ν c₀ κ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hκ : 0 < κ) (F : Finset ι)
    (hF : ∀ j ∈ F, cfg.t j ≤ 300 * Scales.K g * κ) (m : Fin 2 → ℤ) :
    IntegrableOn (fun y => rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g) (unitSquare m) ∧
      ∫ y in unitSquare m, rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g ≤
        4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * Real.exp (-(c * Scales.J g)) /
          (g * L1 g) := by
  classical
  have hK := Scales.K_pos hg
  have hL := L1_pos hg hg1
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hκi : κ⁻¹ ≠ 0 := inv_ne_zero hκ.ne'
  set T : ι → Plane → ℝ := fun j y => κ⁻¹ ^ 2 * cfg.D g j (κ⁻¹ • y) with hT
  have hT0 : ∀ j y, 0 ≤ T j y := fun j y => mul_nonneg (by positivity) (cfg.D_nonneg g j _)
  have hTD : ∀ j y, T j y ≠ 0 → cfg.D g j (κ⁻¹ • y) ≠ 0 := fun j y hne h0 =>
    hne (by simp only [hT, h0, mul_zero])
  have hDin : ∀ j y, T j y ≠ 0 → κ⁻¹ • y ∈ cfg.inner j := fun j y hne => by
    by_contra hy
    exact hTD j y hne (Set.indicator_of_notMem hy _)
  -- `D_m^p = Σ D_j^p` by disjointness of the supports
  have hpow : ∀ y, rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g =
      ∑ j ∈ F, T j y ^ p g := by
    intro y
    have hYT : rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y = ∑ j ∈ F, T j y := by
      simp only [rescale, zero_add, hT, Finset.mul_sum]
    rw [hYT]
    refine Nonfast.sum_rpow_of_unique F (fun j => T j y) hp0 fun i _ j _ hi hj => ?_
    by_contra hij
    exact Set.disjoint_left.1 (hb.inner_disj hij) (hDin i y hi) (hDin j y hj)
  have hTp : ∀ j, Integrable fun y => T j y ^ p g := by
    intro j
    have hD := integrable_rpow_p hg (cfg.D_nonneg g j) (cfg.isPot_D g hb j).memLp
    have e : (fun y => T j y ^ p g) =
        fun y => (κ⁻¹ ^ 2) ^ p g * cfg.D g j (κ⁻¹ • y) ^ p g := by
      funext y
      exact Real.mul_rpow (by positivity) (cfg.D_nonneg g j _)
    rw [e]
    exact (hD.comp_smul hκi).const_mul _
  have hTint : ∀ j, ∫ y, T j y ^ p g = κ ^ (-(2 * g)) * ∫ x, cfg.D g j x ^ p g := by
    intro j
    have := LTFixedRank.Cells.potInt_rescale (γ := g) hκ 0 (cfg.D_nonneg g j)
    simp only [LTFixedRank.potInt, setIntegral_univ, rescale, zero_add] at this
    exact this
  -- (ii.b) per site
  have hsite : ∀ j, ∫ x, cfg.D g j x ^ p g ≤
      Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g := by
    intro j
    have := h.inner_price j
    rw [price_eq] at this
    rw [le_div_iff₀ hL, mul_comm _ (L1 g)]
    exact this
  -- only the sites whose support meets `Q` contribute
  set S := F.filter (fun j => ∃ y ∈ unitSquare m, T j y ≠ 0) with hS
  have hpowQ : ∀ y ∈ unitSquare m,
      rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g = ∑ j ∈ S, T j y ^ p g := by
    intro y hy
    rw [hpow y, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · have h0 : T j y = 0 := by
        by_contra hne
        exact hj ⟨y, hy, hne⟩
      rw [h0, Real.zero_rpow hp0.ne']
  -- packing of the contributing centres `κ x_j` in band units
  have hpack : ∑ j ∈ S, (cfg.t j / κ) ^ (2 * g) ≤
      4 * (300 * Scales.K g) ^ (2 * g) * (1 + 4 * (602 * Scales.K g) / Scales.K g) ^ 2 / g := by
    rcases S.eq_empty_or_nonempty with hS0 | ⟨j₁, hj₁⟩
    · rw [hS0, Finset.sum_empty]
      positivity
    obtain ⟨y₁, hy₁, -⟩ := (Finset.mem_filter.1 hj₁).2
    have hbpos : ∀ j, 0 < cfg.t j / κ := fun j => div_pos (hb.t_pos j) hκ
    have hbB : ∀ j ∈ S, cfg.t j / κ ≤ 300 * Scales.K g := fun j hj =>
      (div_le_iff₀ hκ).2 (hF j (Finset.mem_filter.1 hj).1)
    refine Nonfast.sum_rpow_le_of_sep S (fun j => κ • cfg.x j) (fun j => cfg.t j / κ) y₁
      (by positivity) hK (by positivity) hg hg1 (fun j _ => hbpos j) hbB ?_ ?_
    · intro j hj
      show dist y₁ (κ • cfg.x j) ≤ 602 * Scales.K g / (cfg.t j / κ)
      obtain ⟨yj, hyj, hTj⟩ := (Finset.mem_filter.1 hj).2
      have hsupp := h.inner_support j (κ⁻¹ • yj) (hTD j yj hTj)
      have hd : dist yj (κ • cfg.x j) = κ * dist (κ⁻¹ • yj) (cfg.x j) := by
        calc dist yj (κ • cfg.x j) = dist (κ • κ⁻¹ • yj) (κ • cfg.x j) := by
              rw [smul_inv_smul₀ hκ.ne']
          _ = ‖κ‖ * dist (κ⁻¹ • yj) (cfg.x j) := dist_smul₀ _ _ _
          _ = κ * dist (κ⁻¹ • yj) (cfg.x j) := by rw [Real.norm_of_nonneg hκ.le]
      have h1 := Nonfast.dist_le_two_of_mem_unitSquare hy₁ hyj
      have h2 : dist yj (κ • cfg.x j) ≤ 2 * Scales.K g / (cfg.t j / κ) := by
        rw [hd, div_div_eq_mul_div, mul_comm (2 * Scales.K g) κ, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsupp.le hκ.le
      have h3 := hbB j hj
      have hbj := hbpos j
      calc dist y₁ (κ • cfg.x j) ≤ dist y₁ yj + dist yj (κ • cfg.x j) := dist_triangle _ _ _
        _ ≤ 2 + 2 * Scales.K g / (cfg.t j / κ) := add_le_add h1 h2
        _ ≤ 602 * Scales.K g / (cfg.t j / κ) := by
          rw [le_div_iff₀ hbj, add_mul, div_mul_cancel₀ _ hbj.ne']
          linarith
    · intro i _ j _ hij hle
      show Scales.K g / (cfg.t j / κ) ≤ dist (κ • cfg.x i) (κ • cfg.x j)
      have htle : cfg.t i ≤ cfg.t j := (div_le_div_iff_of_pos_right hκ).1 hle
      have hs := h.sep_center i j hij htle
      rw [dist_smul₀, Real.norm_of_nonneg hκ.le, div_div_eq_mul_div, mul_comm (Scales.K g) κ,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hs hκ.le
  have hint : Integrable fun y => rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g :=
    (integrable_finsetSum F fun j _ => hTp j).congr (Eventually.of_forall fun y => (hpow y).symm)
  refine ⟨hint.integrableOn, ?_⟩
  have hE : 0 ≤ Real.exp (-(c * Scales.J g)) / L1 g := by positivity
  have h2408 : 4 * (602 * Scales.K g) / Scales.K g = 2408 := by
    rw [mul_div_assoc, mul_div_assoc, div_self hK.ne']
    norm_num
  calc ∫ y in unitSquare m, rescale κ 0 (fun z => ∑ j ∈ F, cfg.D g j z) y ^ p g
      = ∫ y in unitSquare m, ∑ j ∈ S, T j y ^ p g :=
        setIntegral_congr_fun (measurableSet_unitSquare m) hpowQ
    _ ≤ ∫ y, ∑ j ∈ S, T j y ^ p g :=
        setIntegral_le_integral (integrable_finsetSum S fun j _ => hTp j)
          (Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hT0 j y) _)
    _ = ∑ j ∈ S, ∫ y, T j y ^ p g := integral_finsetSum S fun j _ => hTp j
    _ = ∑ j ∈ S, κ ^ (-(2 * g)) * ∫ x, cfg.D g j x ^ p g := Finset.sum_congr rfl fun j _ => hTint j
    _ ≤ ∑ j ∈ S, κ ^ (-(2 * g)) * (Real.exp (-(c * Scales.J g)) * cfg.t j ^ (2 * g) / L1 g) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsite j) (by positivity)
    _ = Real.exp (-(c * Scales.J g)) / L1 g * ∑ j ∈ S, (cfg.t j / κ) ^ (2 * g) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.div_rpow (hb.t_pos j).le hκ.le, Real.rpow_neg hκ.le]
        ring
    _ ≤ Real.exp (-(c * Scales.J g)) / L1 g *
          (4 * (300 * Scales.K g) ^ (2 * g) * (1 + 4 * (602 * Scales.K g) / Scales.K g) ^ 2 / g) :=
        mul_le_mul_of_nonneg_left hpack hE
    _ = 4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * Real.exp (-(c * Scales.J g)) /
          (g * L1 g) := by
        rw [h2408]
        ring

/-- **One unit square for `D_m`** (paper, lines 1418, 1441–1442): in the band `n`, on every lattice
unit square `Q` in band units, `∫_Q (D_m)_{κ_n}^p ≤ 4 · 2409² (300K)^{2γ} e^{-cJ} / (γ L₁)`, since
the sites of `D_m` have `t_j ≤ e p_j ≤ 300Kκ_n`. -/
theorem integral_innerMid_rpow_le {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (n : ℤ) (m : Fin 2 → ℤ) :
    IntegrableOn (fun y => rescale (bandMom g n) 0 (cfg.innerMid g n) y ^ p g) (unitSquare m) ∧
      ∫ y in unitSquare m, rescale (bandMom g n) 0 (cfg.innerMid g n) y ^ p g ≤
        4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * Real.exp (-(c * Scales.J g)) /
          (g * L1 g) := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  refine cfg.integral_rescale_sum_D_rpow_le hg hg1 hb h hκ
    (Finset.univ.filter fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g) (fun j hj => ?_) m
  have hpos := cfg.pl_pos hg hb h j
  have hpl : cfg.pl g j ≤ 100 * Scales.K g * bandMom g n :=
    (div_le_iff₀ hκ).1 (Finset.mem_filter.1 hj).2
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc cfg.t j ≤ Real.exp 1 * cfg.pl g j := cfg.t_le_pl hg hc hb h hpos
    _ ≤ 3 * (100 * Scales.K g * bandMom g n) := mul_le_mul he hpl hpos.le (by norm_num)
    _ = 300 * Scales.K g * bandMom g n := by ring

end Config

end LTSmallExp.Comparison
