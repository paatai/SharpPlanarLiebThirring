import LTSmallExp.Comparison.Reduction.NonfastPack
import LTSmallExp.Comparison.Analytic.Sobolev
import LTSmallExp.Selection.Asymp

/-!
# Nonfast terms: the price of `D_m` per unit square (paper, Section 9, lines 1441–1443)

(Blueprint: `docs/blueprint/comparison.md`, §5.2.) In the band `n` (momentum `κ = κ_n = e^{dn}`,
`bandMom`) let `D_m = Σ_{a_j ≤ 100K} D_j`, `a_j = p_j/κ` (line 1418). Paper, lines 1441–1443: the
price of `D_m` per unit square is at most `e^{-cJ}`, by packing the centers of each class
`a_j ∼ u ≤ 100K` that meet a unit square and summing `u^r`; hence `∫D_m|w|² ≤ e^{-cJ}‖w‖²_{H¹}`.
The second bound follows from the first by the form bound by unit squares, which uses (B3)
(lines 1209–1211); the same per-square bound gives `I_i ≤ e^{-cJ}` (line 1469).

## Statements
* `Config.innerMidBand`: `D_m` of the band `n` in band units.
* `InnerMidPriceStatement`, the price of `D_m` per unit square (lines 1441–1442):
  `‖D_m‖_{L^p(Q)} ≤ e^{-c'J}` with `p = 1 + γ` on every lattice unit square `Q` in band units,
  uniformly over the bands. A finite `L^p` bound on every unit square also gives the a.e. strong
  measurability of `D_m` (`aestronglyMeasurable_of_eLpNorm_unitSquare_le`).
* `InnerMidFormStatement`, the form bound for `D_m` (line 1443): `∫ D_m |w|² ≤ e^{-c''J}‖w‖²_{H¹}`
  for every `w ∈ H¹`, uniformly over the bands.

## Proof
* `innerMid_price`. On a unit square `Q` only the sites whose support meets `Q` contribute. In band
  units their centres are separated by (i.a), lie within `602K/a_j` of a point of `Q` by (i.b),
  and have `a_j = t_j/κ_n ≤ e · 100K`, so each dyadic class of `a_j` has boundedly many of them.
  The supports are disjoint, so `∫_Q D_m^p` is at most the sum of the per-site integrals, each at
  most `e^{-cJ} a_j^r / L₁` by (ii.b). Summing `a_j^r` over the classes costs `C K^r / γ`, and
  `L₁ ≥ c/γ`, so `∫_Q D_m^p ≤ C K² e^{-cJ} ≤ e^{-cJ/2}`; then `c' = c/4` works since `p ≤ 2`.
  The estimate on one square is in `Reduction/NonfastPack.lean`.
* `innerMid_form`. The form bound by unit squares (`form_bound`) with `q = p`, `ε = e^{-c'J}`
  gives `C (p/(p-1)) e^{-c'J} ≤ 2Cγ^{-1} e^{-c'J}`, and `J ≫ log(1/γ)` absorbs `2C/γ` into half
  of the rate: `c'' = c'/2`.

## Formal readings
* Units. `Config.innerMid` (`Reduction/Inner.lean`) is physical: it is the sum of the physical
  `D_j` over `p_j/κ_n ≤ 100K`, and the band enters only through this cut (in (inner) only `∫D_m`
  and `t = p_i|y - x_i|` occur, which are invariant under the band rescaling). The unit squares
  and `H¹` of Sections 8–10 are in band units and the `L^p` norm on a unit square is not
  invariant, so the bounds are stated for the band-unit potential
  `Config.innerMidBand = rescale κ_n 0 (innerMid)`, `y ↦ κ_n^{-2} D_m(y/κ_n)` (line 151 with
  `t = κ_n`, `x = 0`). In physical terms its `p`-th power on `unitSquare m` is
  `κ_n^{-r} ∫_{Q'} D_m^p` over the physical square `Q' = κ_n^{-1} unitSquare m` of side `1/κ_n`.
* Price and norm. The paper bounds the price `L₁ ∫_Q D_m^p` per unit square; here the bound is
  on `‖D_m‖_{L^p(Q)}`, `p = 1 + γ`, the form taken by the form bound by unit squares. The two
  readings agree up to the value of the rate, since `L₁ ≍ 1/γ`, `1 < p ≤ 2` and `J ≫ log(1/γ)`.
* The rates `c'` and `c''` depend only on `c` of (i)–(ii) and are uniform over the bands, the
  squares and `w`; the smallness of `γ` may depend on all parameters.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale H1 toL2 L1)
open LTFixedRank.Exps (p)

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι)

/-- `D_m = Σ_{a_j ≤ 100K} D_j` of the band `n` in band units (paper, line 1418): the dilation
`y ↦ κ_n^{-2} D_m(y/κ_n)` (`rescale κ_n 0`) of the physical `innerMid`, which carries the band
`κ_n` to the band `1`. -/
def innerMidBand (g : ℝ) (n : ℤ) : Plane → ℝ := rescale (bandMom g n) 0 (cfg.innerMid g n)

end Config

/-- **The price of `D_m` per unit square** (paper, lines 1441–1442): there is a rate `c' > 0`,
depending only on `c` of (i)–(ii), such that for small `γ`, in every band `n` and on every
lattice unit square `Q` in band units, the band-unit `D_m` (`Config.innerMidBand`) satisfies
`‖D_m‖_{L^p(Q)} ≤ e^{-c'J}`, `p = 1 + γ`. -/
def InnerMidPriceStatement : Prop := ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ β ν c₀ : ℝ,
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (m : Fin 2 → ℤ),
        eLpNorm (cfg.innerMidBand g n) (ENNReal.ofReal (p g)) (volume.restrict (unitSquare m)) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.J g)))

/-- **The price of `D_m` per unit square** (paper, lines 1441–1442). -/
theorem innerMid_price : InnerMidPriceStatement := by
  intro c hc
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  refine ⟨c / 4, by positivity, fun β ν c₀ => ?_⟩
  have hA : 0 < 4 * 2409 ^ 2 * 300 ^ 2 / cL := by positivity
  filter_upwards [Selection.eventually_exp_neg_le (a := 50 / 1000) (c := c / 2)
      (C := (4 * 2409 ^ 2 * 300 ^ 2 / cL)⁻¹) (N := 78 / 1000) (by norm_num) (by positivity)
      (inv_pos.2 hA), Ioo_mem_nhdsGT one_pos] with g hexp hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h n m
  obtain ⟨hint, hle⟩ := cfg.integral_innerMid_rpow_le hg0 hg1.le hc hb h n m
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hJ := Scales.J_pos hg0
  have hK1 : 1 ≤ Scales.K g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1.le (by norm_num)
  have hKsq : Scales.K g ^ 2 = g ^ (-(78 / 1000 : ℝ)) := by
    rw [Scales.K, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    norm_num
  have hgg : g ^ (-(78 / 1000 : ℝ)) * g ^ (78 / 1000 : ℝ) = 1 := by
    rw [← Real.rpow_add hg0]
    norm_num
  have hL : cL ≤ g * L1 g := by
    have := hL1 g hg0 hg1.le
    rwa [div_le_iff₀ hg0, mul_comm] at this
  have h300 : (300 * Scales.K g) ^ (2 * g) ≤ (300 * Scales.K g) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hexp' : Real.exp (-(c / 2 * Scales.J g)) ≤
      (4 * 2409 ^ 2 * 300 ^ 2 / cL)⁻¹ * g ^ (78 / 1000 : ℝ) := hexp
  have hE : Real.exp (-(c * Scales.J g)) =
      Real.exp (-(c / 2 * Scales.J g)) * Real.exp (-(c / 2 * Scales.J g)) := by
    rw [← Real.exp_add]
    ring_nf
  -- `∫_Q D_m^p ≤ e^{-cJ/2}`
  have hbound : ∫ y in unitSquare m, rescale (bandMom g n) 0 (cfg.innerMid g n) y ^ p g ≤
      Real.exp (-(c / 2 * Scales.J g)) := by
    calc _ ≤ 4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * Real.exp (-(c * Scales.J g)) /
          (g * L1 g) := hle
      _ ≤ 4 * 2409 ^ 2 * (300 * Scales.K g) ^ 2 * Real.exp (-(c * Scales.J g)) / cL := by
          gcongr
      _ = 4 * 2409 ^ 2 * 300 ^ 2 / cL * g ^ (-(78 / 1000 : ℝ)) *
            Real.exp (-(c / 2 * Scales.J g)) * Real.exp (-(c / 2 * Scales.J g)) := by
          rw [hE, ← hKsq]
          ring
      _ ≤ 4 * 2409 ^ 2 * 300 ^ 2 / cL * g ^ (-(78 / 1000 : ℝ)) *
            ((4 * 2409 ^ 2 * 300 ^ 2 / cL)⁻¹ * g ^ (78 / 1000 : ℝ)) *
              Real.exp (-(c / 2 * Scales.J g)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (by positivity))
            (Real.exp_pos _).le
      _ = (4 * 2409 ^ 2 * 300 ^ 2 / cL * (4 * 2409 ^ 2 * 300 ^ 2 / cL)⁻¹) *
            (g ^ (-(78 / 1000 : ℝ)) * g ^ (78 / 1000 : ℝ)) * Real.exp (-(c / 2 * Scales.J g)) := by
          ring
      _ = Real.exp (-(c / 2 * Scales.J g)) := by
          rw [mul_inv_cancel₀ hA.ne', hgg, one_mul, one_mul]
  -- `e^{-cJ/2} ≤ (e^{-c'J})^p` since `p ≤ 2`
  have hfin : Real.exp (-(c / 2 * Scales.J g)) ≤ Real.exp (-(c / 4 * Scales.J g)) ^ p g := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have hcJ : 0 ≤ c * Scales.J g := by positivity
    show -(c / 2 * Scales.J g) ≤ -(c / 4 * Scales.J g) * (1 + g)
    nlinarith [mul_le_mul_of_nonneg_left hg1.le hcJ]
  have hY0 : ∀ y, 0 ≤ cfg.innerMidBand g n y := fun y => by
    show 0 ≤ (bandMom g n)⁻¹ ^ 2 * cfg.innerMid g n (0 + (bandMom g n)⁻¹ • y)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j _)
  have hYm : Measurable (cfg.innerMidBand g n) := by
    have hX : Measurable (cfg.innerMid g n) :=
      Finset.measurable_sum _ fun j _ => cfg.measurable_D g hb j
    have hs : Measurable fun y : Plane => (0 : Plane) + (bandMom g n)⁻¹ • y := by fun_prop
    exact (hX.comp hs).const_mul _
  have hfun : (fun y => |cfg.innerMidBand g n y| ^ p g) =
      fun y => rescale (bandMom g n) 0 (cfg.innerMid g n) y ^ p g :=
    funext fun y => congrArg (· ^ p g) (abs_of_nonneg (hY0 y))
  refine eLpNorm_restrict_le_of_integral hp0 (Real.exp_pos _).le hYm.aestronglyMeasurable ?_ ?_
  · rw [hfun]
    exact hint
  · rw [hfun]
    exact hbound.trans hfin

/-- **The form bound for `D_m`** (paper, line 1443): there is a rate `c'' > 0`, depending only on
`c` of (i)–(ii), such that for small `γ`, in every band `n` and for every `w ∈ H¹` (band units),
the band-unit `D_m` (`Config.innerMidBand`) satisfies `∫ D_m |w|² ≤ e^{-c''J} ‖w‖²_{H¹}`. -/
def InnerMidFormStatement : Prop := ∀ c : ℝ, 0 < c → ∃ c'' : ℝ, 0 < c'' ∧ ∀ β ν c₀ : ℝ,
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (w : H1),
        Integrable (fun y => cfg.innerMidBand g n y * toL2 w y ^ 2) ∧
          ∫ y, cfg.innerMidBand g n y * toL2 w y ^ 2 ≤ Real.exp (-(c'' * Scales.J g)) * ‖w‖ ^ 2

/-- **The form bound for `D_m`** (paper, line 1443). -/
theorem innerMid_form : InnerMidFormStatement := by
  intro c hc
  obtain ⟨c', hc', hprice⟩ := innerMid_price c hc
  obtain ⟨C, hC, hform⟩ := form_bound
  refine ⟨c' / 2, by positivity, fun β ν c₀ => ?_⟩
  filter_upwards [hprice β ν c₀, Selection.eventually_exp_neg_le (a := 50 / 1000) (c := c' / 2)
      (C := (4 * C)⁻¹) (N := 1) (by norm_num) (by positivity) (by positivity),
      Ioo_mem_nhdsGT one_pos] with g hpr hexp hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h n w
  obtain ⟨hint, hle⟩ := hform (p g) (by show 1 < 1 + g; linarith) (Real.exp (-(c' * Scales.J g)))
    (Real.exp_pos _).le (cfg.innerMidBand g n) (hpr ι cfg hb h n) w
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  rw [Real.rpow_one] at hexp
  have hexp' : Real.exp (-(c' / 2 * Scales.J g)) ≤ (4 * C)⁻¹ * g := hexp
  have hp : p g / (p g - 1) = (1 + g) / g := by
    show (1 + g) / (1 + g - 1) = (1 + g) / g
    rw [add_sub_cancel_left]
  have hE : Real.exp (-(c' * Scales.J g)) =
      Real.exp (-(c' / 2 * Scales.J g)) * Real.exp (-(c' / 2 * Scales.J g)) := by
    rw [← Real.exp_add]
    ring_nf
  have he := Real.exp_pos (-(c' / 2 * Scales.J g))
  have hC0 := hC.ne'
  have hg0' := hg0.ne'
  calc C * (p g / (p g - 1)) * Real.exp (-(c' * Scales.J g))
      = C * ((1 + g) / g) * Real.exp (-(c' / 2 * Scales.J g)) *
          Real.exp (-(c' / 2 * Scales.J g)) := by
        rw [hp, hE]
        ring
    _ ≤ C * ((1 + g) / g) * ((4 * C)⁻¹ * g) * Real.exp (-(c' / 2 * Scales.J g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (by positivity)) he.le
    _ = (1 + g) / 4 * Real.exp (-(c' / 2 * Scales.J g)) := by
        field_simp
    _ ≤ Real.exp (-(c' / 2 * Scales.J g)) := by
        nlinarith

end LTSmallExp.Comparison
