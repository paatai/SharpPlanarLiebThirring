import LTSmallExp.Basic.Defs
import LTSmallExp.Variation.NegCount

/-!
# The local problem (paper, lines 202–214)

The hypotheses (vp) (lines 203–208) on an admissible `Z` with `k₁(Z) = 1`, a functional `C_*` on
potentials, a multiplier `λ` and a tolerance `ε ≥ 0`, for the moment `M_n`: for all potentials
`Y, Y₁, Y₂`,
`C_*(Z) - C_*(Y) ≤ M_n(Z) - M_n(Y)`, `|(C_* - λ𝒫)(Y₁) - (C_* - λ𝒫)(Y₂)| ≤ ε 𝒟(Y₁, Y₂)` and
`1 - ε ≤ λ` (`LocalProblem`). Put `λ_± = λ ± ε` and `𝒞 = λ₊ 𝒫`.

* `price_add_le`: `𝒫(X) + 𝒫(Y) ≤ 𝒫(X + Y)` for potentials.
* `LocalProblem.price_le` (lines 210–212): for potentials `X ≤ Z` and `Y' ≥ Y = Z - X`,
  `λ₋ 𝒫(X) ≤ M_n(Z) - M_n(Y') + 𝒞(Y') - 𝒞(Y)`.
* `momentSum_le_add_of_capCount` (line 213): if `k₁(Z) ≤ 1` and `N_Z^n(k) ≤ N_{Y'}^n(k) + m`
  for `0 < k < 1`, then `M_n(Z) ≤ M_n(Y') + m`: a loss of `m` dimensions in the count up to
  momentum one costs at most `m`.
* `LocalProblem.price_le_of_capCount`: both together, `λ₋ 𝒫(X) ≤ m + 𝒞(Y') - 𝒞(Y)`.

Also: the layer cake formula for every potential (`momentSum_eq_lintegral_capCount'`), finiteness
of finite moments of potentials, and vanishing of the count above the pole.

The paper also assumes `λ ≤ C` and `ε = o(g^m)`; they are not used here. Plan:
`docs/blueprint/section2.md`, §3.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (negCount)

variable {γ : ℝ}

/-! ### Superadditivity of the price -/

/-- `𝒫(X) + 𝒫(Y) ≤ 𝒫(X + Y)` for potentials, since `a^p + b^p ≤ (a + b)^p` for `a, b ≥ 0`,
`p ≥ 1`. -/
theorem price_add_le (hγ : 0 < γ) {X Y : Plane → ℝ} (hX : IsPot γ X) (hY : IsPot γ Y) :
    price γ X + price γ Y ≤ price γ (X + Y) := by
  have hXi := integrable_rpow_p hγ hX.nonneg hX.memLp
  have hYi := integrable_rpow_p hγ hY.nonneg hY.memLp
  have hXY := hX.add hY
  have hXYi := integrable_rpow_p hγ hXY.nonneg hXY.memLp
  rw [price_eq, price_eq, price_eq, ← mul_add, ← integral_add hXi hYi]
  refine mul_le_mul_of_nonneg_left (integral_mono (hXi.add hYi) hXYi fun x => ?_) (L1_nonneg γ)
  show X x ^ _ + Y x ^ _ ≤ (X x + Y x) ^ _
  exact Real.add_rpow_le_rpow_add (hX.nonneg x) (hY.nonneg x)
    (by simp only [LTFixedRank.Exps.p]; linarith)

/-! ### Moments and counts of potentials -/

/-- A potential vanishing a.e. has all moments zero. -/
theorem momentSum_eq_zero_of_ae (hγ : 0 < γ) {X : Plane → ℝ} (h0 : X =ᵐ[volume] 0) (n : ℕ∞) :
    momentSum n γ X = 0 := by
  rw [momentSum]
  refine tsum_eq_zero_iff.2 fun j => ?_
  split_ifs with h
  · have : kSq X j = 0 := LTFixedRank.kSq_eq_zero_of_ae_zero h0 h.1
    rw [this, ENNReal.zero_rpow_of_pos hγ]
  · rfl

/-- Finite moments of potentials are finite. -/
theorem momentSum_coe_ne_top_of_isPot (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) (N : ℕ) :
    momentSum (N : ℕ∞) γ X ≠ ⊤ := by
  by_cases h0 : X =ᵐ[volume] 0
  · rw [momentSum_eq_zero_of_ae hγ h0]
    exact ENNReal.zero_ne_top
  · exact momentSum_coe_ne_top hγ (hX.admissible h0) N

/-- The layer cake formula `M_n = ∫_0^∞ N_X^n(k) d(k^r)` for every potential. -/
theorem momentSum_eq_lintegral_capCount' (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    (n : ℕ∞) :
    momentSum n γ X =
      ∫⁻ k in Set.Ioi (0 : ℝ), (capCount n X k : ℝ≥0∞) *
        ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) := by
  by_cases h0 : X =ᵐ[volume] 0
  · rw [momentSum_eq_zero_of_ae hγ h0]
    simp [capCount, negCount_eq_zero_of_ae h0]
  · exact momentSum_eq_lintegral_capCount hγ (hX.admissible h0) n

/-- The count vanishes from the pole on: `N_X(k) = 0` for `k ≥ k₁(X)`. -/
theorem negCount_eq_zero_of_pole_le (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {k : ℝ}
    (hk : 0 < k) (hXk : pole X ≤ k) : negCount X k = 0 := by
  by_cases h0 : X =ᵐ[volume] 0
  · exact negCount_eq_zero_of_ae h0 k
  · by_contra h
    have h1 : ((1 : ℕ) : ℕ∞) ≤ negCount X k := by
      rw [Nat.cast_one]
      exact Order.one_le_iff_ne_zero.2 h
    rw [le_negCount_iff' hγ (hX.admissible h0) hk le_rfl] at h1
    exact absurd hXk (not_le.2 h1)

/-! ### A loss of `m` dimensions -/

/-- **A loss of `m` dimensions in the count up to momentum one costs at most `m`** (paper,
line 213): if `k₁(Z) ≤ 1` and `N_Z^n(k) ≤ N_{Y'}^n(k) + m` for `0 < k < 1`, then
`M_n(Z) ≤ M_n(Y') + m`, since `N_Z = 0` from momentum one on and `∫_0^1 d(k^r) = 1`. -/
theorem momentSum_le_add_of_capCount (hγ : 0 < γ) {Z Y' : Plane → ℝ} (hZ : IsPot γ Z)
    (hY' : IsPot γ Y') (hZ1 : pole Z ≤ 1) {n : ℕ∞} {m : ℕ}
    (hcount : ∀ k : ℝ, 0 < k → k < 1 → capCount n Z k ≤ capCount n Y' k + m) :
    momentSum n γ Z ≤ momentSum n γ Y' + m := by
  have hr := LTFixedRank.Exps.r_pos hγ
  set w : ℝ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (by fun_prop : Measurable fun k : ℝ => k ^ (LTFixedRank.Exps.r γ - 1))
  rw [momentSum_eq_lintegral_capCount' hγ hZ, momentSum_eq_lintegral_capCount' hγ hY']
  have hpt : ∀ᵐ k ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (capCount n Z k : ℝ≥0∞) * w k ≤
        (capCount n Y' k : ℝ≥0∞) * w k + (m : ℝ≥0∞) * (Set.Ioo (0 : ℝ) 1).indicator w k := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun k (hk : 0 < k) => ?_)
    by_cases hk1 : k < 1
    · rw [Set.indicator_of_mem (Set.mem_Ioo.2 ⟨hk, hk1⟩), ← add_mul]
      refine mul_le_mul_left ?_ (w k)
      have := ENat.toENNReal_le.2 (hcount k hk hk1)
      rwa [ENat.toENNReal_add, ENat.toENNReal_coe] at this
    · have h0 : capCount n Z k = 0 := by
        rw [capCount, negCount_eq_zero_of_pole_le hγ hZ hk (hZ1.trans (not_lt.1 hk1))]
        simp
      rw [h0, ENat.toENNReal_zero, zero_mul]
      exact zero_le
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ ((hwm.indicator measurableSet_Ioo).const_mul _),
    lintegral_const_mul _ (hwm.indicator measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.Ioo_inter_Ioi, max_self, hw, lintegral_Ioo_rpow_density hr zero_le_one, Real.one_rpow,
    ENNReal.ofReal_one, mul_one]

/-- The real form of `momentSum_le_add_of_capCount`, for `M_n(Y') < ∞`. -/
theorem moment_le_add_of_capCount (hγ : 0 < γ) {Z Y' : Plane → ℝ} (hZ : IsPot γ Z)
    (hY' : IsPot γ Y') (hZ1 : pole Z ≤ 1) {n : ℕ∞} {m : ℕ}
    (hcount : ∀ k : ℝ, 0 < k → k < 1 → capCount n Z k ≤ capCount n Y' k + m)
    (hfin : momentSum n γ Y' ≠ ⊤) :
    moment n γ Z ≤ moment n γ Y' + m := by
  have h := momentSum_le_add_of_capCount hγ hZ hY' hZ1 hcount
  have hfin' : momentSum n γ Y' + m ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin, ENNReal.natCast_ne_top m⟩
  have := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin' h) hfin').2 h
  rwa [ENNReal.toReal_add hfin (ENNReal.natCast_ne_top m), ENNReal.toReal_natCast] at this

/-! ### The local problem -/

/-- The hypotheses (vp) of the local problem (paper, lines 203–208) for the moment `M_n`, a
functional `C_*` on potentials (`Cs`), a multiplier `λ` (`lam`) and a tolerance `ε`, at an
admissible `Z` with `k₁(Z) = 1`. The moments are real values (`moment`). -/
structure LocalProblem (γ : ℝ) (n : ℕ∞) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) :
    Prop where
  admissible : Admissible γ Z
  pole_eq : pole Z = 1
  vp : ∀ Y : Plane → ℝ, IsPot γ Y → Cs Z - Cs Y ≤ moment n γ Z - moment n γ Y
  lip : ∀ Y₁ Y₂ : Plane → ℝ, IsPot γ Y₁ → IsPot γ Y₂ →
    |(Cs Y₁ - lam * price γ Y₁) - (Cs Y₂ - lam * price γ Y₂)| ≤ ε * priceDist γ Y₁ Y₂
  eps_nonneg : 0 ≤ ε
  one_sub_le : 1 - ε ≤ lam

/-- **The local inequality** (paper, lines 210–212): for `ε ≤ 1/2` and potentials `X ≤ Z` and
`Y' ≥ Y = Z - X`, `λ₋ 𝒫(X) ≤ M_n(Z) - M_n(Y') + 𝒞(Y') - 𝒞(Y)` with `λ_± = λ ± ε`,
`𝒞 = λ₊ 𝒫`. -/
theorem LocalProblem.price_le (hγ : 0 < γ) {n : ℕ∞} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    {Z : Plane → ℝ} (h : LocalProblem γ n Cs lam ε Z) (hε : ε ≤ 1 / 2) {X Y' : Plane → ℝ}
    (hX : IsPot γ X) (hY' : IsPot γ Y') (hXZ : ∀ x, X x ≤ Z x)
    (hYY' : ∀ x, Z x - X x ≤ Y' x) :
    (lam - ε) * price γ X ≤
      moment n γ Z - moment n γ Y' + (lam + ε) * price γ Y' - (lam + ε) * price γ (Z - X) := by
  have hZ := h.admissible.isPot
  have hY : IsPot γ (Z - X) := hZ.sub_of_le hX hXZ
  have hvp := h.vp Y' hY'
  have hlip := (abs_le.1 (h.lip Z Y' hZ hY')).1
  have hD : priceDist γ Z Y' ≤
      (price γ Z - price γ (Z - X)) + (price γ Y' - price γ (Z - X)) := by
    have h1 := priceDist_triangle hγ hZ.nonneg hZ.memLp hY.nonneg hY.memLp hY'.nonneg hY'.memLp
    rwa [priceDist_eq_sub_of_le hγ hZ.nonneg hZ.memLp hY.nonneg hY.memLp
        (fun x => sub_le_self _ (hX.nonneg x)), priceDist_comm γ (Z - X) Y',
      priceDist_eq_sub_of_le hγ hY'.nonneg hY'.memLp hY.nonneg hY.memLp hYY'] at h1
  have hsum : price γ X + price γ (Z - X) ≤ price γ Z := by
    have := price_add_le hγ hX hY
    rwa [show X + (Z - X) = Z by ext x; simp] at this
  have hlam : 0 ≤ lam - ε := by linarith [h.one_sub_le]
  linarith [mul_le_mul_of_nonneg_left hD h.eps_nonneg, mul_le_mul_of_nonneg_left hsum hlam]

/-- **The local inequality with a loss of `m` dimensions** (paper, lines 210–213): under (vp),
for `ε ≤ 1/2`, potentials `X ≤ Z` and `Y' ≥ Y = Z - X` with `M_n(Y') < ∞` and
`N_Z^n(k) ≤ N_{Y'}^n(k) + m` for `0 < k < 1`: `λ₋ 𝒫(X) ≤ m + 𝒞(Y') - 𝒞(Y)`. -/
theorem LocalProblem.price_le_of_capCount (hγ : 0 < γ) {n : ℕ∞} {Cs : (Plane → ℝ) → ℝ}
    {lam ε : ℝ} {Z : Plane → ℝ} (h : LocalProblem γ n Cs lam ε Z) (hε : ε ≤ 1 / 2)
    {X Y' : Plane → ℝ} (hX : IsPot γ X) (hY' : IsPot γ Y') (hXZ : ∀ x, X x ≤ Z x)
    (hYY' : ∀ x, Z x - X x ≤ Y' x) (hfin : momentSum n γ Y' ≠ ⊤) {m : ℕ}
    (hcount : ∀ k : ℝ, 0 < k → k < 1 → capCount n Z k ≤ capCount n Y' k + m) :
    (lam - ε) * price γ X ≤ m + (lam + ε) * price γ Y' - (lam + ε) * price γ (Z - X) := by
  have h1 := h.price_le hγ hε hX hY' hXZ hYY'
  have h2 := moment_le_add_of_capCount hγ h.admissible.isPot hY' h.pole_eq.le hcount hfin
  linarith

end LTSmallExp
