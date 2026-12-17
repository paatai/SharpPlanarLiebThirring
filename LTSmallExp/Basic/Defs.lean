import LTSmallExp.Basic.Bridge
import LTFixedRank.Optimizer.Defs
import LTFixedRank.Selection.Cells.Rescale
import LTFixedRank.Scalar.RankOne

/-!
# Shared vocabulary of the paper

Definitions used throughout *The sharp planar Lieb–Thirring inequality at small exponents*, built
on those of `LTFixedRank` (`kSq`, `L1`, `price`, `momentum`, `bsMul`, `negCount`, `rescale`).
Throughout `g = γ > 0`, `p = 1 + g`, `r = 2g`, `Q = p / g` (`LTFixedRank.Exps.p/r/Q`), and
`L₁ = L1 γ = (L 1 γ).toReal` is the real value of the rank-one constant.

## Price, distance, mass (paper, line 150)
* `price γ X = 𝒫(X) = L₁ ∫ X^p` and `priceOn γ X E = 𝒫(X 1_E) = L₁ ∫_E X^p` (both are
  `LTFixedRank.price`, with `E = univ` for the first);
* `priceDist γ X Y = 𝒟(X, Y) = L₁ ∫ |X^p - Y^p|`;
* `mass X = ∫ X` and `massOn X E = ∫_E X`;
* `IsPot γ X`: `X` is a measurable nonnegative `L^p` function (admissible iff not a.e. zero).

## Momenta and moments (paper, lines 104–108)
* `momentum X j = k_j(X) = √(k_j²)` (`LTFixedRank.momentum`) and the pole `pole X = k₁(X)`;
* `moment n γ X = M_n(X)` for `n : ℕ∞`, the real value of the statement's `momentSum n γ X`
  (`momentSum_coe_ne_top`: finite for finite `n` and admissible `X`).

## Birman–Schwinger operator and counts (paper, lines 171–175)
* `bsMul X k = B_X(k) = √X G_k √X` on `L²(ℝ²)`, `G_k = (-Δ + k²)⁻¹`, is **indexed by the
  momentum `k`** (not by `k²`): its kernel is `√X(x) (2π)⁻¹ K₀(k|x - y|) √X(y)`. For admissible
  `X` it is compact and positive, `‖B_X(k)‖ = eig (B_X(k)) 1`, and `k ≤ k_j(X)` iff the `j`-th
  eigenvalue of `B_X(k)` is `≥ 1` (`le_momentum_iff`, `lt_momentum_iff`, `le_pole_iff`). The first
  half of `(BS)`, `‖B_X(k)‖ ≤ (𝒫(X)/k^r)^{1/p}`, is `norm_bsMul_le_price`, and
  `pole_rpow_le_price` is `k₁(X)^r ≤ 𝒫(X)`.
* `negCount X k = N_X(k) = #{j ≥ 1 : k_j(X) > k}` (strict count, in `ℕ∞`; `le_negCount_iff'`)
  and `capCount n X k = N_X^n(k) = min n N_X(k)`, with the layer cake formula
  `M_n = ∫_0^∞ N_X^n(k) d(k^r)` (`momentSum_eq_lintegral_capCount`).

## Dilations (paper, lines 151–152)
`rescale t x X = t⁻² X(x + t⁻¹ ·)` is `X` in units of momentum `t` about `x`: the momenta are
divided by `t` (`momentum_rescale`), the price is multiplied by `t^{-r}` (`price_rescale`), the
moments too (`momentSum_rescale`), the mass is unchanged (`mass_rescale`), and
`B_{rescale t x X}(k)` has the spectrum of `B_X(t k)` (`norm_bsMul_rescale`).

## Scales (paper, lines 154–162)
`Scales.K g = g^{-.039}`, `Scales.J g = g^{-.050}`, `Scales.A g = g^{-.051}`,
`Scales.F₀ g = g^{-.053}`, `Scales.H₀ g = g^{-.054}`, `Scales.T₀ g = g^{-.058}`,
`Scales.d₀' g = g^{.030}`, `Scales.δ c₀ g = e^{-c₀ K}`, `Scales.η c₀ g = δ^{1/20}`,
`Scales.τ g = e^{-H₀}` and the local scale `Scales.T g = g^{-.080}`. The small absolute constant
`c₀ > 0` of the paper is kept as a parameter.

## Charge, neutral norms, templates (paper, lines 220–221, 543–546, 1009–1012)
* `sqrtL2 X = √X` as an element of `L²` (for `X ∈ L¹`), `charge X = √X / ‖√X‖₂`;
* `neutral X`, the orthogonal complement of `√X` in `L²` (the neutral inputs);
* `neutralNorm X k = ‖P B_X(k) P‖`, `P` the orthogonal projection onto `neutral X`;
* `TemplateBounds γ ν b P₀ X`: admissible, price `≤ P₀`, mass `4πg(1 ± ν)`, support in
  `B(0, e^{-b/g})`, neutral norms `≤ ν` at every momentum; `IsTemplate γ ν b P₀ X` adds pole one.
  The paper's templates (line 1009) are `IsTemplate γ ν b 2`; Section 7, hypothesis (i), uses
  price bound `3`. A translated dilated template of pole `t` about `x` is a `Y` with
  `IsTemplate γ ν b 2 (rescale t x Y)` (`IsTemplateAt`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp

open LTFixedRank (L1 L2 bsMul negCount rescale momentum eig)

/-! ### Price, distance, mass -/

/-- The price `𝒫(X) = L₁ ∫ X^p` (paper, line 150), `L₁ = L1 γ = (L 1 γ).toReal`. -/
def price (γ : ℝ) (X : Plane → ℝ) : ℝ := LTFixedRank.price γ X Set.univ

/-- The local price `𝒫(X 1_E) = L₁ ∫_E X^p`. -/
def priceOn (γ : ℝ) (X : Plane → ℝ) (E : Set Plane) : ℝ := LTFixedRank.price γ X E

/-- The distance `𝒟(X, Y) = L₁ ∫ |X^p - Y^p|` (paper, line 150). -/
def priceDist (γ : ℝ) (X Y : Plane → ℝ) : ℝ :=
  L1 γ * ∫ x, |X x ^ LTFixedRank.Exps.p γ - Y x ^ LTFixedRank.Exps.p γ|

/-- The mass `∫ X`. -/
def mass (X : Plane → ℝ) : ℝ := ∫ x, X x

/-- The local mass `∫_E X`. -/
def massOn (X : Plane → ℝ) (E : Set Plane) : ℝ := ∫ x in E, X x

/-- A potential in the sense of the paper: a measurable `X ≥ 0` in `L^p`. It is admissible iff it
is not a.e. zero (`IsPot.admissible`). -/
structure IsPot (γ : ℝ) (X : Plane → ℝ) : Prop where
  measurable : Measurable X
  nonneg : ∀ x, 0 ≤ X x
  memLp : MemLp X (ENNReal.ofReal (1 + γ))

/-! ### Momenta and moments -/

/-- The pole `k₁(X)`: the first binding momentum (paper, line 166). -/
def pole (X : Plane → ℝ) : ℝ := momentum X 1

/-- The moment `M_n(X)` for `n : ℕ∞` as a real number: the real value of `momentSum n γ X`. It is
the honest `∑_{j ≤ n} k_j^r` whenever `momentSum n γ X < ∞`: always for finite `n` and admissible
`X` (`momentSum_coe_ne_top`), and for `n = ⊤` by `M_∞ ≤ C 𝒫` (paper, line 193). -/
def moment (n : ℕ∞) (γ : ℝ) (X : Plane → ℝ) : ℝ := (momentSum n γ X).toReal

/-! ### Counts -/

/-- The strict count capped at `n`: `N_X^n(k) = min n N_X(k)`, `N_X(k) = negCount X k`
(paper, line 174). -/
def capCount (n : ℕ∞) (X : Plane → ℝ) (k : ℝ) : ℕ∞ := min n (negCount X k)

/-! ### Scales -/

namespace Scales

/-- `K = g^{-.039}`. -/
def K (g : ℝ) : ℝ := g ^ (-(39 / 1000 : ℝ))

/-- `J = g^{-.050}`. -/
def J (g : ℝ) : ℝ := g ^ (-(50 / 1000 : ℝ))

/-- `A = g^{-.051}`. -/
def A (g : ℝ) : ℝ := g ^ (-(51 / 1000 : ℝ))

/-- `F₀ = g^{-.053}`. -/
def F₀ (g : ℝ) : ℝ := g ^ (-(53 / 1000 : ℝ))

/-- `H₀ = g^{-.054}`. -/
def H₀ (g : ℝ) : ℝ := g ^ (-(54 / 1000 : ℝ))

/-- `T₀ = g^{-.058}`. -/
def T₀ (g : ℝ) : ℝ := g ^ (-(58 / 1000 : ℝ))

/-- `d₀' = g^{.030}`. -/
def d₀' (g : ℝ) : ℝ := g ^ (30 / 1000 : ℝ)

/-- `δ = e^{-c₀ K}`, for the small absolute constant `c₀ > 0` of the paper. -/
def δ (c₀ g : ℝ) : ℝ := Real.exp (-(c₀ * K g))

/-- `η = δ^{1/20}`. -/
def η (c₀ g : ℝ) : ℝ := δ c₀ g ^ (1 / 20 : ℝ)

/-- `τ = e^{-H₀}`. -/
def τ (g : ℝ) : ℝ := Real.exp (-H₀ g)

/-- The local scale `T = g^{-.080}` (paper, line 163). -/
def T (g : ℝ) : ℝ := g ^ (-(80 / 1000 : ℝ))

end Scales

/-! ### Charge, neutral space, neutral norms -/

open Classical in
/-- `√X` as an element of `L²(ℝ²)`; the zero element if `√X ∉ L²` (`√X ∈ L²` iff `X ∈ L¹`). -/
def sqrtL2 (X : Plane → ℝ) : L2 :=
  if h : MemLp (fun x => Real.sqrt (X x)) 2 volume then h.toLp _ else 0

/-- The charge `√X / ‖√X‖₂` (paper, line 220). -/
def charge (X : Plane → ℝ) : L2 := ‖sqrtL2 X‖⁻¹ • sqrtL2 X

/-- The neutral space: the orthogonal complement of `√X` in `L²` (paper, line 221). -/
def neutral (X : Plane → ℝ) : Submodule ℝ L2 := (ℝ ∙ sqrtL2 X)ᗮ

instance (X : Plane → ℝ) : (neutral X).HasOrthogonalProjection := by
  unfold neutral; infer_instance

/-- The orthogonal projection of `L²` onto the neutral space. -/
def neutralProj (X : Plane → ℝ) : L2 →L[ℝ] L2 := (neutral X).starProjection

/-- The neutral norm at momentum `k`: the norm of `B_X(k)` compressed to the neutral space
(paper, lines 221, 319, 545). -/
def neutralNorm (X : Plane → ℝ) (k : ℝ) : ℝ :=
  ‖neutralProj X ∘L bsMul X k ∘L neutralProj X‖

/-! ### Templates -/

/-- The bounds of a template in native units, with tolerance `ν`, radius exponent `b` and price
bound `P₀` (paper, lines 1009–1012): admissible, price at most `P₀`, mass `4πg(1 ± ν)`, support
in `B(0, e^{-b/g})` and neutral norms at most `ν` at every momentum. -/
structure TemplateBounds (γ ν b P₀ : ℝ) (X : Plane → ℝ) : Prop where
  admissible : Admissible γ X
  price_le : price γ X ≤ P₀
  abs_mass_sub_le : |mass X - 4 * Real.pi * γ| ≤ ν * (4 * Real.pi * γ)
  support_subset : Function.support X ⊆ closedBall 0 (Real.exp (-b / γ))
  neutralNorm_le : ∀ k : ℝ, 0 < k → neutralNorm X k ≤ ν

/-- A template (paper, line 1009, with `P₀ = 2`): pole one and the template bounds. -/
structure IsTemplate (γ ν b P₀ : ℝ) (X : Plane → ℝ) : Prop extends TemplateBounds γ ν b P₀ X where
  pole_eq : pole X = 1

/-- `Y` is a template translated to `x` and dilated to pole `t`: in units of momentum `t` about `x`
it is a template (paper, line 1013). -/
def IsTemplateAt (γ ν b P₀ t : ℝ) (x : Plane) (Y : Plane → ℝ) : Prop :=
  IsTemplate γ ν b P₀ (rescale t x Y)

/-! ### Basic API: price, distance, mass -/

section PriceAPI

variable {γ : ℝ} {X Y : Plane → ℝ}

theorem price_def (γ : ℝ) (X : Plane → ℝ) : price γ X = LTFixedRank.price γ X Set.univ := rfl

theorem price_eq (γ : ℝ) (X : Plane → ℝ) : price γ X = L1 γ * ∫ x, X x ^ LTFixedRank.Exps.p γ := by
  simp [price, LTFixedRank.price, LTFixedRank.potInt]

theorem priceOn_eq (γ : ℝ) (X : Plane → ℝ) (E : Set Plane) :
    priceOn γ X E = L1 γ * ∫ x in E, X x ^ LTFixedRank.Exps.p γ := rfl

@[simp] theorem priceOn_univ (γ : ℝ) (X : Plane → ℝ) : priceOn γ X Set.univ = price γ X := rfl

theorem L1_nonneg (γ : ℝ) : 0 ≤ L1 γ := ENNReal.toReal_nonneg

/-- `L₁ > 0` for `0 < γ ≤ 1` (`c/γ ≤ L₁`). -/
theorem L1_pos {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 < L1 γ := by
  obtain ⟨c, hc, h⟩ := LTFixedRank.L1_lower
  exact (div_pos hc hγ).trans_le (h γ hγ hγ1)

theorem price_nonneg (hX : ∀ x, 0 ≤ X x) : 0 ≤ price γ X := by
  rw [price_eq]
  exact mul_nonneg (L1_nonneg γ) (integral_nonneg fun x => Real.rpow_nonneg (hX x) _)

theorem priceOn_nonneg (hX : ∀ x, 0 ≤ X x) (E : Set Plane) : 0 ≤ priceOn γ X E := by
  rw [priceOn_eq]
  exact mul_nonneg (L1_nonneg γ) (setIntegral_nonneg_of_ae (Eventually.of_forall
    fun x => Real.rpow_nonneg (hX x) _))

/-- The local price is the price of the restriction. -/
theorem priceOn_eq_price_indicator (hγ : 0 < γ) {E : Set Plane} (hE : MeasurableSet E) :
    priceOn γ X E = price γ (E.indicator X) := by
  rw [priceOn, price, LTFixedRank.price, LTFixedRank.price,
    LTFixedRank.Cells.potInt_indicator hγ hE]

theorem priceDist_comm (γ : ℝ) (X Y : Plane → ℝ) : priceDist γ X Y = priceDist γ Y X := by
  simp only [priceDist, abs_sub_comm]

@[simp] theorem priceDist_self (γ : ℝ) (X : Plane → ℝ) : priceDist γ X X = 0 := by
  simp [priceDist]

theorem priceDist_nonneg (γ : ℝ) (X Y : Plane → ℝ) : 0 ≤ priceDist γ X Y :=
  mul_nonneg (L1_nonneg γ) (integral_nonneg fun _ => abs_nonneg _)

/-- `x ↦ X(x)^p` is integrable for `X ≥ 0` in `Lᵖ`. -/
theorem integrable_rpow_p (hγ : 0 < γ) (hX0 : ∀ x, 0 ≤ X x)
    (hXp : MemLp X (ENNReal.ofReal (1 + γ))) : Integrable fun x => X x ^ LTFixedRank.Exps.p γ := by
  have := hXp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (hX0 x), LTFixedRank.Exps.p]

theorem priceDist_triangle (hγ : 0 < γ) {Z : Plane → ℝ} (hX0 : ∀ x, 0 ≤ X x)
    (hXp : MemLp X (ENNReal.ofReal (1 + γ))) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) :
    priceDist γ X Z ≤ priceDist γ X Y + priceDist γ Y Z := by
  have hX := integrable_rpow_p hγ hX0 hXp
  have hY := integrable_rpow_p hγ hY0 hYp
  have hZ := integrable_rpow_p hγ hZ0 hZp
  have h1 : Integrable fun x => |X x ^ LTFixedRank.Exps.p γ - Y x ^ LTFixedRank.Exps.p γ| :=
    (hX.sub hY).abs
  have h2 : Integrable fun x => |Y x ^ LTFixedRank.Exps.p γ - Z x ^ LTFixedRank.Exps.p γ| :=
    (hY.sub hZ).abs
  have h3 : Integrable fun x => |X x ^ LTFixedRank.Exps.p γ - Z x ^ LTFixedRank.Exps.p γ| :=
    (hX.sub hZ).abs
  rw [priceDist, priceDist, priceDist, ← mul_add, ← integral_add h1 h2]
  refine mul_le_mul_of_nonneg_left (integral_mono h3 (h1.add h2) fun x => ?_) (L1_nonneg γ)
  exact abs_sub_le _ _ _

/-- `|𝒫(X) - 𝒫(Y)| ≤ 𝒟(X, Y)`. -/
theorem abs_price_sub_le_priceDist (hγ : 0 < γ) (hX0 : ∀ x, 0 ≤ X x)
    (hXp : MemLp X (ENNReal.ofReal (1 + γ))) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) : |price γ X - price γ Y| ≤ priceDist γ X Y := by
  have hX := integrable_rpow_p hγ hX0 hXp
  have hY := integrable_rpow_p hγ hY0 hYp
  rw [price_eq, price_eq, priceDist, ← mul_sub, abs_mul, abs_of_nonneg (L1_nonneg γ),
    ← integral_sub hX hY]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (L1_nonneg γ)

/-- For `Y ≤ X`, `𝒟(X, Y) = 𝒫(X) - 𝒫(Y)`. -/
theorem priceDist_eq_sub_of_le (hγ : 0 < γ) (hX0 : ∀ x, 0 ≤ X x)
    (hXp : MemLp X (ENNReal.ofReal (1 + γ))) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hYX : ∀ x, Y x ≤ X x) :
    priceDist γ X Y = price γ X - price γ Y := by
  have hX := integrable_rpow_p hγ hX0 hXp
  have hY := integrable_rpow_p hγ hY0 hYp
  rw [price_eq, price_eq, priceDist, ← mul_sub, ← integral_sub hX hY]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine abs_of_nonneg (sub_nonneg.2 ?_)
  exact Real.rpow_le_rpow (hY0 x) (hYX x) (LTFixedRank.Exps.p_pos hγ).le

/-- The price is monotone. -/
theorem price_mono (hγ : 0 < γ) (hY0 : ∀ x, 0 ≤ Y x) (hXp : MemLp X (ENNReal.ofReal (1 + γ)))
    (hX0 : ∀ x, 0 ≤ X x) (hYX : ∀ x, Y x ≤ X x) (hYm : AEStronglyMeasurable Y volume) :
    price γ Y ≤ price γ X := by
  have hX := integrable_rpow_p hγ hX0 hXp
  have hYp : MemLp Y (ENNReal.ofReal (1 + γ)) := hXp.mono hYm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hY0 x), abs_of_nonneg (hX0 x)]
    exact hYX x)
  have hY := integrable_rpow_p hγ hY0 hYp
  rw [price_eq, price_eq]
  exact mul_le_mul_of_nonneg_left (integral_mono hY hX fun x =>
    Real.rpow_le_rpow (hY0 x) (hYX x) (LTFixedRank.Exps.p_pos hγ).le) (L1_nonneg γ)

theorem massOn_univ (X : Plane → ℝ) : massOn X Set.univ = mass X := by
  simp [massOn, mass]

theorem mass_nonneg (hX : ∀ x, 0 ≤ X x) : 0 ≤ mass X := integral_nonneg hX

theorem Admissible.isPot (hX : Admissible γ X) : IsPot γ X := ⟨hX.1, hX.2.1, hX.2.2.1⟩

theorem IsPot.admissible (hX : IsPot γ X) (h0 : ¬ X =ᵐ[volume] 0) : Admissible γ X :=
  ⟨hX.measurable, hX.nonneg, hX.memLp, h0⟩

theorem isPot_zero : IsPot γ (0 : Plane → ℝ) :=
  ⟨measurable_const, fun _ => le_rfl, MemLp.zero⟩

theorem IsPot.add (hX : IsPot γ X) (hY : IsPot γ Y) : IsPot γ (X + Y) :=
  ⟨hX.measurable.add hY.measurable, fun x => add_nonneg (hX.nonneg x) (hY.nonneg x),
    hX.memLp.add hY.memLp⟩

theorem IsPot.const_mul (hX : IsPot γ X) {c : ℝ} (hc : 0 ≤ c) : IsPot γ (fun x => c * X x) :=
  ⟨measurable_const.mul hX.measurable, fun x => mul_nonneg hc (hX.nonneg x),
    hX.memLp.const_mul c⟩

/-- A measurable potential below a potential is a potential. -/
theorem IsPot.of_le (hX : IsPot γ X) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYX : ∀ x, Y x ≤ X x) : IsPot γ Y :=
  ⟨hY, hY0, hX.memLp.mono hY.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hY0 x), Real.norm_of_nonneg (hX.nonneg x)]; exact hYX x)⟩

theorem IsPot.sub_of_le (hX : IsPot γ X) (hY : IsPot γ Y) (hYX : ∀ x, Y x ≤ X x) :
    IsPot γ (X - Y) :=
  ⟨hX.measurable.sub hY.measurable, fun x => sub_nonneg.2 (hYX x), hX.memLp.sub hY.memLp⟩

theorem IsPot.indicator (hX : IsPot γ X) {E : Set Plane} (hE : MeasurableSet E) :
    IsPot γ (E.indicator X) :=
  hX.of_le (hX.measurable.indicator hE) (fun x => Set.indicator_nonneg (fun y _ => hX.nonneg y) x)
    (fun x => Set.indicator_le_self' (fun y _ => hX.nonneg y) x)

end PriceAPI

/-! ### Basic API: momenta, poles, moments -/

section MomentAPI

variable {γ : ℝ} {X : Plane → ℝ}

theorem momentum_nonneg (X : Plane → ℝ) (j : ℕ) : 0 ≤ momentum X j := Real.sqrt_nonneg _

theorem pole_nonneg (X : Plane → ℝ) : 0 ≤ pole X := momentum_nonneg X 1

theorem momentum_sq (X : Plane → ℝ) (j : ℕ) : momentum X j ^ 2 = (kSq X j).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- `k_j² < ∞` for admissible `X` and `j ≥ 1`. -/
theorem kSq_ne_top' (hγ : 0 < γ) (hX : Admissible γ X) {j : ℕ} (hj : 1 ≤ j) : kSq X j ≠ ⊤ :=
  LTFixedRank.kSq_ne_top hγ hX hj

/-- The min–max values are nonincreasing in the index. -/
theorem kSq_antitone' (X : Plane → ℝ) : Antitone (kSq X) :=
  antitone_nat_of_succ_le (LTFixedRank.kSq_succ_le X)

/-- For admissible `X`, `k_j² = ofReal (k_j(X)²)`. -/
theorem kSq_eq_ofReal (hγ : 0 < γ) (hX : Admissible γ X) {j : ℕ} (hj : 1 ≤ j) :
    kSq X j = ENNReal.ofReal (momentum X j ^ 2) := by
  rw [momentum_sq, ENNReal.ofReal_toReal (kSq_ne_top' hγ hX hj)]

/-- `(k_j²)^γ = k_j^r` for admissible `X`. -/
theorem kSq_rpow_eq (hγ : 0 < γ) (hX : Admissible γ X) {j : ℕ} (hj : 1 ≤ j) :
    kSq X j ^ γ = ENNReal.ofReal (momentum X j ^ LTFixedRank.Exps.r γ) := by
  rw [kSq_eq_ofReal hγ hX hj, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hγ.le,
    ← Real.rpow_natCast, ← Real.rpow_mul (momentum_nonneg X j)]
  simp [LTFixedRank.Exps.r]

theorem momentum_antitone (X : Plane → ℝ) (h1 : kSq X 1 ≠ ⊤) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) : momentum X j ≤ momentum X i := by
  have hi' : kSq X i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone' X hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi' (kSq_antitone' X hij))

theorem momentum_le_pole (hγ : 0 < γ) (hX : Admissible γ X) {j : ℕ} (hj : 1 ≤ j) :
    momentum X j ≤ pole X :=
  momentum_antitone X (kSq_ne_top' hγ hX le_rfl) le_rfl hj

/-- The moment for finite rank is the finite sum `∑_{j=1}^N (k_j²)^γ`. -/
theorem momentSum_coe_eq_sum (N : ℕ) (γ : ℝ) (X : Plane → ℝ) :
    momentSum (N : ℕ∞) γ X = ∑ j ∈ Finset.range N, kSq X (j + 1) ^ γ :=
  momentSum_natCast N γ X

/-- The finite-rank moments of an admissible potential are finite. -/
theorem momentSum_coe_ne_top (hγ : 0 < γ) (hX : Admissible γ X) (N : ℕ) :
    momentSum (N : ℕ∞) γ X ≠ ⊤ := by
  rw [momentSum_coe_eq_sum]
  refine ENNReal.sum_ne_top.2 fun j _ => ?_
  exact ENNReal.rpow_ne_top_of_nonneg hγ.le (kSq_ne_top' hγ hX (by omega))

theorem moment_coe_eq_sum (hγ : 0 < γ) (hX : Admissible γ X) (N : ℕ) :
    moment N γ X = ∑ j ∈ Finset.range N, momentum X (j + 1) ^ LTFixedRank.Exps.r γ := by
  rw [moment, momentSum_coe_eq_sum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [kSq_rpow_eq hγ hX (by omega), ENNReal.toReal_ofReal (Real.rpow_nonneg
      (momentum_nonneg X _) _)]
  · intro j _
    exact ENNReal.rpow_ne_top_of_nonneg hγ.le (kSq_ne_top' hγ hX (by omega))

theorem moment_nonneg (n : ℕ∞) (γ : ℝ) (X : Plane → ℝ) : 0 ≤ moment n γ X :=
  ENNReal.toReal_nonneg

theorem ofReal_moment {n : ℕ∞} (hn : momentSum n γ X ≠ ⊤) :
    ENNReal.ofReal (moment n γ X) = momentSum n γ X :=
  ENNReal.ofReal_toReal hn

/-- The rank-one moment is `k₁^r`. -/
theorem momentSum_one (hγ : 0 < γ) (hX : Admissible γ X) :
    momentSum 1 γ X = ENNReal.ofReal (pole X ^ LTFixedRank.Exps.r γ) := by
  have := momentSum_coe_eq_sum 1 γ X
  simp only [Nat.cast_one, Finset.sum_range_one, zero_add] at this
  rw [this, kSq_rpow_eq hγ hX le_rfl, pole]

end MomentAPI

/-! ### Basic API: Birman–Schwinger principle in terms of momenta -/

section BSAPI

variable {γ : ℝ} {X : Plane → ℝ} {k : ℝ}

theorem ofReal_sq_le_kSq_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 ≤ k) {j : ℕ}
    (hj : 1 ≤ j) : ENNReal.ofReal (k ^ 2) ≤ kSq X j ↔ k ≤ momentum X j := by
  rw [kSq_eq_ofReal hγ hX hj, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    pow_le_pow_iff_left₀ hk (momentum_nonneg X j) two_ne_zero]

theorem ofReal_sq_lt_kSq_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 ≤ k) {j : ℕ}
    (hj : 1 ≤ j) : ENNReal.ofReal (k ^ 2) < kSq X j ↔ k < momentum X j := by
  rw [kSq_eq_ofReal hγ hX hj, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _),
    pow_lt_pow_iff_left₀ hk (momentum_nonneg X j) two_ne_zero]

/-- Birman–Schwinger principle: `k ≤ k_j(X)` iff the `j`-th eigenvalue of `B_X(k)` is `≥ 1`. -/
theorem le_momentum_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) :
    k ≤ momentum X j ↔ 1 ≤ eig (bsMul X k) j := by
  rw [← ofReal_sq_le_kSq_iff hγ hX hk.le hj]
  exact LTFixedRank.bs_count hγ hX hk hj

/-- Birman–Schwinger principle, strict version: `k < k_j(X)` iff `eig (B_X(k)) j > 1`. -/
theorem lt_momentum_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) :
    k < momentum X j ↔ 1 < eig (bsMul X k) j := by
  rw [← ofReal_sq_lt_kSq_iff hγ hX hk.le hj]
  exact LTFixedRank.bs_count_lt hγ hX hk hj

theorem norm_bsMul_eq_eig_one (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) :
    ‖bsMul X k‖ = eig (bsMul X k) 1 :=
  LTFixedRank.Cells.norm_bsMul_eq_eig hγ hX.1 hX.2.1 hX.2.2.1 hk

/-- `k ≤ k₁(X)` iff `‖B_X(k)‖ ≥ 1`. -/
theorem le_pole_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) :
    k ≤ pole X ↔ 1 ≤ ‖bsMul X k‖ := by
  rw [norm_bsMul_eq_eig_one hγ hX hk]
  exact le_momentum_iff hγ hX hk le_rfl

/-- `k < k₁(X)` iff `‖B_X(k)‖ > 1`. -/
theorem lt_pole_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) :
    k < pole X ↔ 1 < ‖bsMul X k‖ := by
  rw [norm_bsMul_eq_eig_one hγ hX hk]
  exact lt_momentum_iff hγ hX hk le_rfl

/-- `j ≤ N_X(k)` iff `k_j(X) > k`. -/
theorem le_negCount_iff' (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℕ∞) ≤ negCount X k ↔ k < momentum X j :=
  (LTFixedRank.le_negCount_iff hγ hX hk hj).trans (ofReal_sq_lt_kSq_iff hγ hX hk.le hj)

/-- `(BS)`, first part: `‖B_X(k)‖ ≤ (𝒫(X)/k^r)^{1/p}` (paper, line 179); dividing `X` by
`‖B_X(k)‖` gives ground momentum `k`. -/
theorem norm_bsMul_le_price (hγ : 0 < γ) (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x)
    (hXp : MemLp X (ENNReal.ofReal (1 + γ))) (hk : 0 < k) :
    ‖bsMul X k‖ ≤
      (price γ X / k ^ LTFixedRank.Exps.r γ) ^ (1 / LTFixedRank.Exps.p γ) := by
  have hp := LTFixedRank.Exps.p_pos hγ
  have hkr : 0 < k ^ LTFixedRank.Exps.r γ := Real.rpow_pos_of_pos hk _
  by_cases h0 : X =ᵐ[volume] 0
  · rw [LTFixedRank.Cells.bsMul_eq_zero_of_ae h0, norm_zero]
    exact Real.rpow_nonneg (div_nonneg (price_nonneg hX0) hkr.le) _
  have h := LTFixedRank.scalar_bound hγ ⟨hXm, hX0, hXp, h0⟩ hk
  have h' : ‖bsMul X k‖ ^ LTFixedRank.Exps.p γ ≤ price γ X / k ^ LTFixedRank.Exps.r γ := by
    rw [le_div_iff₀ hkr, mul_comm]
    exact h
  calc ‖bsMul X k‖ = (‖bsMul X k‖ ^ LTFixedRank.Exps.p γ) ^ (1 / LTFixedRank.Exps.p γ) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h' (by positivity)

/-- `k₁(X)^r ≤ 𝒫(X)`: the rank-one inequality `M₁(X) ≤ L₁ ∫ X^p`. -/
theorem pole_rpow_le_price (hγ : 0 < γ) (hX : Admissible γ X) :
    pole X ^ LTFixedRank.Exps.r γ ≤ price γ X := by
  have hm : momentSum 1 γ X ≤ L 1 γ * potentialNorm γ X := by
    have h1 : momentSum 1 γ X / potentialNorm γ X ≤ L 1 γ := le_iSup₂_of_le X hX le_rfl
    exact (ENNReal.div_le_iff (LTFixedRank.potentialNorm_ne_zero' hγ hX)
      (LTFixedRank.potentialNorm_ne_top hγ hX)).1 h1
  rw [momentSum_one hγ hX, potentialNorm_eq, LTFixedRank.potentialNorm_eq_ofReal hγ hX,
    L_one_eq, ← ENNReal.ofReal_toReal (LTFixedRank.L_one_ne_top hγ),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hm
  rw [price_def]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
    (LTFixedRank.potInt_pos hγ hX).le)).1 hm

/-- An admissible potential has positive price (`0 < γ ≤ 1`). -/
theorem price_pos (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hX : Admissible γ X) : 0 < price γ X :=
  mul_pos (L1_pos hγ hγ1) (LTFixedRank.potInt_pos hγ hX)

theorem le_capCount_iff (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) {n : ℕ∞} {j : ℕ}
    (hj : 1 ≤ j) : (j : ℕ∞) ≤ capCount n X k ↔ (j : ℕ∞) ≤ n ∧ k < momentum X j := by
  rw [capCount, le_min_iff, le_negCount_iff' hγ hX hk hj]

end BSAPI

/-! ### Basic API: dilations -/

section RescaleAPI

variable {γ : ℝ} {X : Plane → ℝ} {t : ℝ}

theorem admissible_rescale (hγ : 0 < γ) (ht : 0 < t) (x : Plane) (hX : Admissible γ X) :
    Admissible γ (rescale t x X) :=
  LTFixedRank.Cells.admissible_rescale hγ ht x hX

theorem kSq_rescale (ht : 0 < t) (x : Plane) (X : Plane → ℝ) (j : ℕ) :
    kSq (rescale t x X) j = ENNReal.ofReal (t⁻¹ ^ 2) * kSq X j :=
  LTFixedRank.Cells.kSq_rescale ht x X j

/-- In units of momentum `t` the momenta are divided by `t`. -/
theorem momentum_rescale (ht : 0 < t) (x : Plane) (X : Plane → ℝ) (j : ℕ) :
    momentum (rescale t x X) j = t⁻¹ * momentum X j := by
  simp only [momentum]
  rw [LTFixedRank.Cells.kSq_rescale ht x X j, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem pole_rescale (ht : 0 < t) (x : Plane) (X : Plane → ℝ) :
    pole (rescale t x X) = t⁻¹ * pole X :=
  momentum_rescale ht x X 1

/-- In units of momentum `t` the price is multiplied by `t^{-r}`. -/
theorem price_rescale (ht : 0 < t) (x : Plane) (hX0 : ∀ y, 0 ≤ X y) :
    price γ (rescale t x X) = t ^ (-LTFixedRank.Exps.r γ) * price γ X :=
  LTFixedRank.Cells.price_rescale ht x hX0

/-- The mass is invariant under dilations. -/
theorem mass_rescale (ht : 0 < t) (x : Plane) (X : Plane → ℝ) :
    mass (rescale t x X) = mass X := by
  have := LTFixedRank.Cells.integral_mul_rescale ht x (fun _ => (1 : ℝ)) X
  simpa [mass] using this

/-- In units of momentum `t` the moments are multiplied by `t^{-r}`. -/
theorem momentSum_rescale (hγ : 0 < γ) (ht : 0 < t) (x : Plane) (n : ℕ∞) (X : Plane → ℝ) :
    momentSum n γ (rescale t x X) = ENNReal.ofReal (t ^ (-LTFixedRank.Exps.r γ)) * momentSum n γ X := by
  rw [momentSum, momentSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  split_ifs
  · rw [kSq_rescale ht x X j, ENNReal.mul_rpow_of_nonneg _ _ hγ.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ.le]
    congr 2
    rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_mul ht.le,
      ← Real.rpow_neg ht.le]
    simp [LTFixedRank.Exps.r]
  · rw [mul_zero]

theorem eig_bsMul_rescale (hγ : 0 < γ) (ht : 0 < t) (x : Plane) (hX : Measurable X)
    (hX0 : ∀ y, 0 ≤ X y) (hXp : MemLp X (ENNReal.ofReal (1 + γ))) {k : ℝ} (hk : 0 < k) {j : ℕ}
    (hj : 1 ≤ j) : eig (bsMul (rescale t x X) k) j = eig (bsMul X (t * k)) j :=
  LTFixedRank.Cells.eig_bsMul_rescale' hγ ht x hX hX0 hXp hk hj

theorem norm_bsMul_rescale (hγ : 0 < γ) (ht : 0 < t) (x : Plane) (hX : Measurable X)
    (hX0 : ∀ y, 0 ≤ X y) (hXp : MemLp X (ENNReal.ofReal (1 + γ))) {k : ℝ} (hk : 0 < k) :
    ‖bsMul (rescale t x X) k‖ = ‖bsMul X (t * k)‖ := by
  have hm : Measurable (rescale t x X) :=
    measurable_const.mul (hX.comp ((measurable_const_add x).comp (measurable_const_smul t⁻¹)))
  have h0 : ∀ y, 0 ≤ rescale t x X y := fun y => mul_nonneg (by positivity) (hX0 _)
  have hp : MemLp (rescale t x X) (ENNReal.ofReal (1 + γ)) := by
    by_cases hX' : X =ᵐ[volume] 0
    · exact (MemLp.zero).ae_eq ((LTFixedRank.Cells.rescale_ae_zero ht x hX hX0 hX').symm)
    · exact (admissible_rescale hγ ht x ⟨hX, hX0, hXp, hX'⟩).2.2.1
  rw [LTFixedRank.Cells.norm_bsMul_eq_eig hγ hm h0 hp hk,
    LTFixedRank.Cells.norm_bsMul_eq_eig hγ hX hX0 hXp (mul_pos ht hk),
    eig_bsMul_rescale hγ ht x hX hX0 hXp hk le_rfl]

end RescaleAPI

/-! ### Basic API: scales -/

namespace Scales

variable {g : ℝ}

theorem K_pos (hg : 0 < g) : 0 < K g := Real.rpow_pos_of_pos hg _
theorem J_pos (hg : 0 < g) : 0 < J g := Real.rpow_pos_of_pos hg _
theorem A_pos (hg : 0 < g) : 0 < A g := Real.rpow_pos_of_pos hg _
theorem F₀_pos (hg : 0 < g) : 0 < F₀ g := Real.rpow_pos_of_pos hg _
theorem H₀_pos (hg : 0 < g) : 0 < H₀ g := Real.rpow_pos_of_pos hg _
theorem T₀_pos (hg : 0 < g) : 0 < T₀ g := Real.rpow_pos_of_pos hg _
theorem d₀'_pos (hg : 0 < g) : 0 < d₀' g := Real.rpow_pos_of_pos hg _
theorem T_pos (hg : 0 < g) : 0 < T g := Real.rpow_pos_of_pos hg _
theorem δ_pos (c₀ g : ℝ) : 0 < δ c₀ g := Real.exp_pos _
theorem η_pos (c₀ g : ℝ) : 0 < η c₀ g := Real.rpow_pos_of_pos (δ_pos c₀ g) _
theorem τ_pos (g : ℝ) : 0 < τ g := Real.exp_pos _

theorem η_eq (c₀ g : ℝ) : η c₀ g = Real.exp (-(c₀ * K g) / 20) := by
  rw [η, δ, ← Real.exp_mul]; ring_nf

/-- For `0 < g < 1` the scales are ordered: `1 < K < J < A < F₀ < H₀ < T₀ < T`. -/
theorem one_lt_K (hg : 0 < g) (hg1 : g < 1) : 1 < K g :=
  Real.one_lt_rpow_of_pos_of_lt_one_of_neg hg hg1 (by norm_num)

theorem rpow_lt_rpow_of_neg {a b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hab : b < a) :
    g ^ a < g ^ b :=
  Real.rpow_lt_rpow_of_exponent_gt hg hg1 hab

theorem K_lt_J (hg : 0 < g) (hg1 : g < 1) : K g < J g := rpow_lt_rpow_of_neg hg hg1 (by norm_num)
theorem J_lt_A (hg : 0 < g) (hg1 : g < 1) : J g < A g := rpow_lt_rpow_of_neg hg hg1 (by norm_num)
theorem A_lt_F₀ (hg : 0 < g) (hg1 : g < 1) : A g < F₀ g :=
  rpow_lt_rpow_of_neg hg hg1 (by norm_num)
theorem F₀_lt_H₀ (hg : 0 < g) (hg1 : g < 1) : F₀ g < H₀ g :=
  rpow_lt_rpow_of_neg hg hg1 (by norm_num)
theorem H₀_lt_T₀ (hg : 0 < g) (hg1 : g < 1) : H₀ g < T₀ g :=
  rpow_lt_rpow_of_neg hg hg1 (by norm_num)
theorem T₀_lt_T (hg : 0 < g) (hg1 : g < 1) : T₀ g < T g := rpow_lt_rpow_of_neg hg hg1 (by norm_num)

/-- `g^{-a} → ∞` as `g → 0⁺` for `a > 0`. -/
theorem tendsto_rpow_neg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ => g ^ (-a)) (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_atTop ha).comp tendsto_inv_nhdsGT_zero
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  simp [Function.comp, Real.inv_rpow hg.le, Real.rpow_neg hg.le]

theorem tendsto_K : Tendsto K (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_J : Tendsto J (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_A : Tendsto A (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_F₀ : Tendsto F₀ (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_H₀ : Tendsto H₀ (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_T₀ : Tendsto T₀ (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)
theorem tendsto_T : Tendsto T (𝓝[>] 0) atTop := tendsto_rpow_neg_atTop (by norm_num)

/-- `g T^{10} = g^{1/5} → 0` (paper, line 163). -/
theorem g_mul_T_pow_ten (hg : 0 < g) : g * T g ^ 10 = g ^ (1 / 5 : ℝ) := by
  rw [T, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_one_add' hg.le (by norm_num)]
  norm_num

theorem tendsto_g_mul_T_pow_ten : Tendsto (fun g => g * T g ^ 10) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g : ℝ => g ^ (1 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 5) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  exact (g_mul_T_pow_ten hg).symm

end Scales

/-! ### Basic API: charge and neutral norms -/

section NeutralAPI

variable {X : Plane → ℝ}

theorem sqrtL2_of_memLp (h : MemLp (fun x => Real.sqrt (X x)) 2 volume) :
    sqrtL2 X = h.toLp _ := by
  simp [sqrtL2, h]

/-- `√X ∈ L²` for integrable `X ≥ 0`. -/
theorem memLp_sqrt_of_integrable (hXm : AEStronglyMeasurable X volume) (hX0 : ∀ x, 0 ≤ X x)
    (hX : Integrable X) : MemLp (fun x => Real.sqrt (X x)) 2 volume := by
  refine (memLp_two_iff_integrable_sq (hXm.aemeasurable.sqrt.aestronglyMeasurable)).2 ?_
  exact hX.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hX0 x)).symm)

theorem sqrtL2_ae_eq (hXm : AEStronglyMeasurable X volume) (hX0 : ∀ x, 0 ≤ X x)
    (hX : Integrable X) : sqrtL2 X =ᵐ[volume] fun x => Real.sqrt (X x) := by
  rw [sqrtL2_of_memLp (memLp_sqrt_of_integrable hXm hX0 hX)]
  exact MemLp.coeFn_toLp _

/-- `‖√X‖₂² = ∫ X`. -/
theorem norm_sqrtL2_sq (hXm : AEStronglyMeasurable X volume) (hX0 : ∀ x, 0 ≤ X x)
    (hX : Integrable X) : ‖sqrtL2 X‖ ^ 2 = mass X := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, mass]
  refine integral_congr_ae ?_
  filter_upwards [sqrtL2_ae_eq hXm hX0 hX] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hX0 x)]

theorem norm_charge (h : sqrtL2 X ≠ 0) : ‖charge X‖ = 1 := by
  rw [charge, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem mem_neutral_iff {f : L2} : f ∈ neutral X ↔ ⟪sqrtL2 X, f⟫_ℝ = 0 := by
  rw [neutral, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem norm_neutralProj_le (X : Plane → ℝ) : ‖neutralProj X‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

theorem neutralNorm_nonneg (X : Plane → ℝ) (k : ℝ) : 0 ≤ neutralNorm X k := norm_nonneg _

/-- The neutral norm is at most the norm. -/
theorem neutralNorm_le_norm (X : Plane → ℝ) (k : ℝ) : neutralNorm X k ≤ ‖bsMul X k‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_neutralProj_le X)).trans ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_neutralProj_le X)

end NeutralAPI

/-! ### Basic API: templates -/

section TemplateAPI

variable {γ ν b P₀ : ℝ} {X : Plane → ℝ}

theorem TemplateBounds.mono {ν' b' P₀' : ℝ} (h : TemplateBounds γ ν b P₀ X) (hν : ν ≤ ν')
    (hb : b' ≤ b) (hP : P₀ ≤ P₀') (hγ : 0 < γ) : TemplateBounds γ ν' b' P₀' X where
  admissible := h.admissible
  price_le := h.price_le.trans hP
  abs_mass_sub_le := h.abs_mass_sub_le.trans
    (mul_le_mul_of_nonneg_right hν (by positivity))
  support_subset := h.support_subset.trans (closedBall_subset_closedBall
    (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg hb) hγ.le)))
  neutralNorm_le k hk := (h.neutralNorm_le k hk).trans hν

/-- A translated dilated template of pole `t` has pole `t`. -/
theorem IsTemplateAt.pole_eq {t : ℝ} {x : Plane} {Y : Plane → ℝ} (ht : 0 < t)
    (h : IsTemplateAt γ ν b P₀ t x Y) : pole Y = t := by
  have h' : IsTemplate γ ν b P₀ (rescale t x Y) := h
  have := h'.pole_eq
  rw [pole_rescale ht] at this
  field_simp at this
  linarith

/-- A translated dilated template of pole `t` has price at most `P₀ t^r`. -/
theorem IsTemplateAt.price_le {t : ℝ} {x : Plane} {Y : Plane → ℝ} (ht : 0 < t)
    (hY0 : ∀ y, 0 ≤ Y y) (h : IsTemplateAt γ ν b P₀ t x Y) :
    price γ Y ≤ P₀ * t ^ LTFixedRank.Exps.r γ := by
  have h' : IsTemplate γ ν b P₀ (rescale t x Y) := h
  have h1 := h'.price_le
  rw [price_rescale ht x hY0, Real.rpow_neg ht.le, inv_mul_le_iff₀ (by positivity)] at h1
  linarith

end TemplateAPI

/-! ### The layer cake formula -/

section LayerCake

variable {γ : ℝ} {X : Plane → ℝ}

/-- The number of `j ≥ 1` with `j ≤ c`, for `c : ℕ∞`. -/
theorem tsum_ite_one_le_eq (c : ℕ∞) :
    ∑' j : ℕ, (if 1 ≤ j ∧ (j : ℕ∞) ≤ c then (1 : ℝ≥0∞) else 0) = c := by
  have hfin : ∀ N : ℕ,
      ∑' j : ℕ, (if 1 ≤ j ∧ (j : ℕ∞) ≤ N then (1 : ℝ≥0∞) else 0) = N := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      have : (Finset.range (N + 1)).filter (fun j : ℕ => 1 ≤ j ∧ (j : ℕ∞) ≤ N) = Finset.Icc 1 N := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.cast_le]
        omega
      rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      refine ite_eq_right fun h => ?_
      obtain ⟨-, h⟩ := h
      have := Nat.cast_le.1 h
      omega
  induction c using ENat.recTopCoe with
  | top =>
    refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (x : ℝ)
    refine le_trans ?_ (tsum_le_tsum fun j => ?_ :
      ∑' j : ℕ, (if 1 ≤ j ∧ (j : ℕ∞) ≤ N then (1 : ℝ≥0∞) else 0) ≤ _)
    · rw [hfin]
      exact_mod_cast hN.le
    · split_ifs with h1 h2 h2 <;> simp_all
  | coe N =>
    rw [hfin, ENat.toENNReal_coe]

theorem capCount_eq_tsum (hγ : 0 < γ) (hX : Admissible γ X) (n : ℕ∞) {k : ℝ} (hk : 0 < k) :
    (capCount n X k : ℝ≥0∞) =
      ∑' j : ℕ, (if (1 ≤ j ∧ (j : ℕ∞) ≤ n) ∧ k < momentum X j then (1 : ℝ≥0∞) else 0) := by
  rw [← tsum_ite_one_le_eq (capCount n X k)]
  refine tsum_congr fun j => ?_
  by_cases hj : 1 ≤ j
  · have := le_capCount_iff hγ hX hk (n := n) hj
    simp only [hj, true_and, this]
  · simp [hj]

/-- `∫_0^m d(k^r) = m^r`. -/
theorem lintegral_Ioo_rpow_density {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ k in Set.Ioo (0 : ℝ) m, ENNReal.ofReal (r * k ^ (r - 1)) = ENNReal.ofReal (m ^ r) := by
  have hint : IntervalIntegrable (fun k : ℝ => r * k ^ (r - 1)) volume 0 m :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
    field_simp
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hm).1 hint
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun k hk => ?_)
    exact mul_nonneg hr.le (Real.rpow_nonneg hk.1.le _)

/-- **Layer cake formula** `M_n = ∫_0^∞ N_X^n(k) d(k^r)` (paper, line 175). -/
theorem momentSum_eq_lintegral_capCount (hγ : 0 < γ) (hX : Admissible γ X) (n : ℕ∞) :
    momentSum n γ X =
      ∫⁻ k in Set.Ioi (0 : ℝ), (capCount n X k : ℝ≥0∞) *
        ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) := by
  have hr : 0 < LTFixedRank.Exps.r γ := LTFixedRank.Exps.r_pos hγ
  set w : ℝ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (by fun_prop : Measurable fun k : ℝ => k ^ (LTFixedRank.Exps.r γ - 1))
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun k (hk : 0 < k) => by
    rw [capCount_eq_tsum hγ hX n hk])]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun j => ?_]
  · rw [momentSum]
    refine tsum_congr fun j => ?_
    by_cases hj : 1 ≤ j ∧ (j : ℕ∞) ≤ n
    · simp only [hj, true_and, ite_true]
      rw [kSq_rpow_eq hγ hX hj.1]
      have : (fun k => (if k < momentum X j then (1 : ℝ≥0∞) else 0) * w k) =
          (Set.Iio (momentum X j)).indicator w := by
        ext k
        by_cases hk : k < momentum X j
        · simp [hk]
        · simp [hk]
      rw [this, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi]
      exact (lintegral_Ioo_rpow_density hr (momentum_nonneg X j)).symm
    · simp only [hj, false_and, ite_false, zero_mul, lintegral_const]
  · refine Measurable.aemeasurable (Measurable.mul ?_ hwm)
    by_cases hj : 1 ≤ j ∧ (j : ℕ∞) ≤ n
    · simp only [hj, true_and]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · simp only [hj, false_and, ite_false]
      exact measurable_const

end LayerCake

end LTSmallExp
